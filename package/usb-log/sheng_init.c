#define _GNU_SOURCE
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <glob.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

static char status_buf[16384];
static size_t status_len = 0;
static int console_fd = -1;

static void logmsg(const char *fmt, ...) {
    char line[2048];
    va_list ap;
    va_start(ap, fmt);
    int n = vsnprintf(line, sizeof(line) - 2, fmt, ap);
    va_end(ap);
    if (n < 0) return;
    line[n++] = '\n';
    line[n] = 0;
    if (console_fd >= 0) (void)!write(console_fd, line, n);
    if (status_len + (size_t)n < sizeof(status_buf)) {
        memcpy(status_buf + status_len, line, n);
        status_len += n;
    }
}

static uint16_t rd16(const unsigned char *p) { return p[0] | (p[1] << 8); }
static uint32_t rd32(const unsigned char *p) { return (uint32_t)p[0] | ((uint32_t)p[1]<<8) | ((uint32_t)p[2]<<16) | ((uint32_t)p[3]<<24); }
static uint64_t rd64(const unsigned char *p) { return rd32(p) | ((uint64_t)rd32(p+4) << 32); }
static void wr16(unsigned char *p, uint16_t v) { p[0] = v & 0xff; p[1] = (v >> 8) & 0xff; }
static void wr32(unsigned char *p, uint32_t v) { p[0]=v&0xff; p[1]=(v>>8)&0xff; p[2]=(v>>16)&0xff; p[3]=(v>>24)&0xff; }

static int put(const char *path, const char *text) {
    int fd = open(path, O_WRONLY | O_CLOEXEC);
    if (fd < 0) return -1;
    ssize_t w = write(fd, text, strlen(text));
    close(fd);
    return w == (ssize_t)strlen(text) ? 0 : -1;
}

static int insmod_file(const char *path) {
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) return -errno;
    int r = syscall(SYS_finit_module, fd, "", 0);
    int e = errno;
    close(fd);
    return r == 0 ? 0 : -e;
}

static void set_usb_role_device(void) {
    glob_t g = {0};
    if (glob("/sys/class/usb_role/*/role", 0, NULL, &g) == 0) {
        for (size_t i = 0; i < g.gl_pathc; i++) {
            int r = put(g.gl_pathv[i], "device");
            logmsg("usb_role %s -> device (%d)", g.gl_pathv[i], r);
        }
    }
    globfree(&g);
}

static int build_fat16(const char *out_path,
                       const char **names, const unsigned char **datas, const uint32_t *sizes, int nfiles) {
    uint32_t cluster_bytes = 1024; // spc = 2 sectors of 512
    uint32_t total_clusters_needed = 0;
    for (int i = 0; i < nfiles; i++) {
        uint32_t c = (sizes[i] + cluster_bytes - 1) / cluster_bytes;
        total_clusters_needed += (c ? c : 1);
    }
    uint32_t root_ents = 512;
    uint32_t root_secs = (root_ents * 32 + 511) / 512;
    uint32_t reserved = 1, nfats = 2, spc = 2;
    uint32_t data_sectors = total_clusters_needed * spc + 128;
    uint32_t fatsz = 256;
    for (;;) {
        uint32_t overhead = reserved + nfats * fatsz + root_secs;
        if (data_sectors < overhead + 200) data_sectors = overhead + 200;
        uint32_t clusters = (data_sectors - overhead) / spc;
        uint32_t need_fatsz = ((clusters + 2) * 2 + 511) / 512;
        if (need_fatsz > fatsz) { fatsz = need_fatsz; continue; }
        uint32_t tot_sec = overhead + clusters * spc;
        if (tot_sec > 200000) return -1;
        uint64_t total_bytes = (uint64_t)tot_sec * 512;
        unsigned char *img = calloc(1, total_bytes);
        if (!img) return -2;
        img[0] = 0xeb; img[1] = 0x3c; img[2] = 0x90;
        memcpy(img + 3, "SHENGLOG", 8);
        wr16(img + 11, 512);
        img[13] = spc;
        wr16(img + 14, reserved);
        img[16] = nfats;
        wr16(img + 17, root_ents);
        wr16(img + 19, tot_sec < 65500 ? tot_sec : 0);
        wr32(img + 32, tot_sec);
        img[21] = 0xf8;
        wr16(img + 22, fatsz);
        wr16(img + 24, 1);
        wr16(img + 26, 1);
        img[36] = 0x80;
        img[38] = 0x29;
        wr32(img + 39, 0x53484c47);
        memcpy(img + 43, "SHENGLOG   ", 11);
        memcpy(img + 54, "FAT16   ", 8);
        img[510] = 0x55; img[511] = 0xaa;

        unsigned char *fat1 = img + reserved * 512;
        // FAT[0], FAT[1]
        fat1[0]=0xf8; fat1[1]=0xff; fat1[2]=0xff; fat1[3]=0xff;
        uint32_t next_cl = 2;
        unsigned char *root_dir = img + (reserved + nfats * fatsz) * 512;
        unsigned char *data_area = img + (reserved + nfats * fatsz + root_secs) * 512;
        for (int i = 0; i < nfiles; i++) {
            uint32_t size = sizes[i];
            uint32_t ncl = (size + cluster_bytes - 1) / cluster_bytes;
            if (ncl == 0) ncl = 1;
            uint32_t first_cl = next_cl;
            for (uint32_t c = 0; c < ncl; c++) {
                uint32_t cl = first_cl + c;
                uint32_t val = (c == ncl - 1) ? 0xffff : (cl + 1);
                wr16(fat1 + cl * 2, (uint16_t)val);
            }
            unsigned char *dent = root_dir + i * 32;
            memset(dent, 0x20, 11);
            const char *nm = names[i]; // 11 chars exactly
            memcpy(dent, nm, 11);
            dent[11] = 0x20;
            wr16(dent + 26, (uint16_t)first_cl);
            wr32(dent + 28, size);
            if (size > 0) memcpy(data_area + (first_cl - 2) * cluster_bytes, datas[i], size);
            next_cl += ncl;
        }
        // copy fat1 to fat2
        memcpy(fat1 + fatsz * 512, fat1, fatsz * 512);
        int fd = open(out_path, O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd < 0) { free(img); return -3; }
        size_t left = total_bytes;
        unsigned char *p = img;
        while (left) {
            ssize_t w = write(fd, p, left > (1u<<20) ? (1u<<20) : left);
            if (w <= 0) break;
            p += w; left -= w;
        }
        fsync(fd);
        close(fd);
        free(img);
        logmsg("FAT16 written: %llu bytes, fatsz=%u, clusters=%u", (unsigned long long)(total_bytes), fatsz, next_cl - 2);
        return 0;
    }
}

static int usb_export_disk(const char *img_path) {
    set_usb_role_device();
    const char *base = "/config/usb_gadget/ramlog";
    // clean existing gadget if partially created
    if (mkdir(base, 0755) != 0 && errno != EEXIST) {
        logmsg("mkdir gadget failed errno=%d", errno);
        return -1;
    }
    if (chdir(base)) return -2;
    mkdir("strings/0x409", 0755);
    mkdir("configs/c.1", 0755);
    mkdir("configs/c.1/strings/0x409", 0755);
    mkdir("functions/mass_storage.0", 0755);
    put("idVendor", "0x0781");
    put("idProduct", "0x5567");
    put("strings/0x409/serialnumber", "shengmaclogv4");
    put("strings/0x409/manufacturer", "Sheng Log");
    put("strings/0x409/product", "Sheng Mac Log Disk");
    put("configs/c.1/strings/0x409/configuration", "mass storage");
    put("functions/mass_storage.0/lun.0/removable", "1");
    put("functions/mass_storage.0/lun.0/ro", "1");
    put("functions/mass_storage.0/lun.0/nofua", "1");
    if (put("functions/mass_storage.0/lun.0/file", img_path)) {
        logmsg("put lun file failed errno=%d", errno);
    }
    if (symlink("/config/usb_gadget/ramlog/functions/mass_storage.0", "configs/c.1/log") != 0 && errno != EEXIST) {
        logmsg("symlink function failed errno=%d", errno);
    }
    for (int attempt = 0; attempt < 25; attempt++) {
        DIR *d = opendir("/sys/class/udc");
        if (d) {
            struct dirent *e;
            while ((e = readdir(d))) {
                if (e->d_name[0] != '.') {
                    char udc[256];
                    snprintf(udc, sizeof(udc), "%s", e->d_name);
                    closedir(d);
                    logmsg("binding UDC %s (attempt %d)", udc, attempt);
                    int r = put("UDC", udc);
                    logmsg("put UDC result=%d errno=%d", r, errno);
                    return r == 0 ? 0 : -5;
                }
            }
            closedir(d);
        }
        sleep(1);
    }
    logmsg("no UDC found after 25s");
    return -4;
}

static int find_macos_and_dump(unsigned char *log_out, size_t *log_sz, unsigned char *parts_out, size_t *parts_sz) {
    char devname[32] = {0};
    uint64_t p_first = 0, p_last = 0;
    uint32_t lba_sz = 0;

    for (char d = 'a'; d <= 'z'; d++) {
        char path[64];
        snprintf(path, sizeof(path), "/dev/sd%c", d);
        int fd = open(path, O_RDONLY | O_CLOEXEC);
        if (fd < 0) continue;
        unsigned char *head = malloc(65536);
        if (!head) { close(fd); return -10; }
        ssize_t r = pread(fd, head, 65536, 0);
        if (r >= 8192) {
            size_t goff = (head[512+0]=='E' && memcmp(head+512, "EFI PART", 8)==0) ? 512 :
                          (memcmp(head+4096, "EFI PART", 8)==0 ? 4096 : 0);
            if (goff) {
                uint32_t ls = rd32(head + goff + 12);
                uint64_t elba = rd64(head + goff + 72);
                uint32_t nent = rd32(head + goff + 80);
                uint32_t esz = rd32(head + goff + 84);
                logmsg("%s GPT found (hdr_off=%zu): lba_size=%u entry_lba=%llu nent=%u esz=%u", path, goff, ls, (unsigned long long)elba, nent, esz);
                if (ls == 512 || ls == 4096) {
                    if (nent * esz > 32768) nent = 32768 / esz;
                    unsigned char *ents = malloc(nent * esz);
                    uint64_t ent_off = elba * ls;
                    if (ents && pread(fd, ents, nent * esz, ent_off) == (ssize_t)(nent * esz)) {
                        for (uint32_t i = 0; i < nent; i++) {
                            unsigned char *e = ents + i * esz;
                            int nonzero = 0;
                            for (int k = 0; k < 16; k++) if (e[k]) nonzero = 1;
                            if (!nonzero) continue;
                            char pname[40];
                            int pi = 0;
                            for (int k = 0; k < 36; k++) {
                                uint16_t ch = rd16(e + 56 + k * 2);
                                if (ch == 0) break;
                                pname[pi++] = (ch < 128) ? (char)ch : '?';
                            }
                            pname[pi] = 0;
                            uint64_t f_lba = rd64(e + 32), l_lba = rd64(e + 40);
                            if (strcmp(pname, "macos") == 0 || strcmp(pname, "userdata") == 0) {
                                logmsg("  part[%u] %s: first=%llu last=%llu", i, pname, (unsigned long long)f_lba, (unsigned long long)l_lba);
                            }
                            if (strcmp(pname, "macos") == 0) {
                                strcpy(devname, path);
                                p_first = f_lba; p_last = l_lba; lba_sz = ls;
                            }
                        }
                        free(ents);
                    }
                    if (devname[0]) {
                        // copy first 64KB of disk into parts_out (header portion)
                        memcpy(parts_out, head, 65536);
                        free(head);
                        close(fd);
                        break;
                    }
                }
            }
        }
        free(head);
        close(fd);
    }

    if (!devname[0]) {
        logmsg("macos partition NOT found on any /dev/sdX");
        return -1;
    }

    // Also dump first 4KB of macos partition (manifest header)
    int fd = open(devname, O_RDONLY | O_CLOEXEC);
    if (fd < 0) { logmsg("open %s failed", devname); return -2; }
    unsigned char *ph = malloc(lba_sz);
    if (ph) {
        if (pread(fd, ph, lba_sz, (off_t)(p_first * lba_sz)) == (ssize_t)lba_sz) {
            memcpy(parts_out + 65536, ph, lba_sz < 4096 ? lba_sz : 4096);
        }
        free(ph);
    }

    const uint64_t log_bytes = 32ULL * 1024 * 1024;
    uint64_t part_end_bytes = (p_last + 1) * lba_sz;
    uint64_t part_start_bytes = p_first * lba_sz;
    if (part_end_bytes < log_bytes || part_end_bytes - log_bytes < part_start_bytes) {
        logmsg("macos partition too small (%llu bytes)", (unsigned long long)(part_end_bytes - part_start_bytes));
        close(fd); return -3;
    }
    uint64_t log_off = part_end_bytes - log_bytes;
    size_t got = 0;
    while (got < log_bytes) {
        ssize_t n = pread(fd, log_out + got, log_bytes - got, (off_t)(log_off + got));
        if (n <= 0) { logmsg("pread failed at %zu: n=%zd errno=%d", got, n, errno); break; }
        got += n;
    }
    close(fd);
    *log_sz = got;
    *parts_sz = 65536 + 4096;
    logmsg("read %zu bytes log window from %s offset %llu (0x%llx)", got, devname, (unsigned long long)log_off, (unsigned long long)log_off);

    // find SHLOG001 magic
    for (size_t off = 0; off + 8 <= got; off += 512) {
        if (memcmp(log_out + off, "SHLOG001", 8) == 0) {
            logmsg("FOUND SHLOG001 magic at window offset 0x%zx (disk byte offset 0x%llx)", off, (unsigned long long)(log_off + off));
            break;
        }
    }
    return 0;
}

int main(void) {
    mkdir("/dev", 0755); mkdir("/proc", 0755); mkdir("/sys", 0755);
    mkdir("/run", 0755); mkdir("/config", 0755); mkdir("/mods", 0755);
    mount("devtmpfs", "/dev", "devtmpfs", 0, "");
    console_fd = open("/dev/console", O_RDWR);
    mount("proc", "/proc", "proc", 0, "");
    mount("sysfs", "/sys", "sysfs", 0, "");
    mount("tmpfs", "/run", "tmpfs", 0, "");
    mount("configfs", "/config", "configfs", 0, "");
    logmsg("=== sheng stock-GKI log exporter v4 ===");

    // 1. load modules in dependency order
    FILE *mf = fopen("/mod_order.txt", "r");
    int pass = 0;
    for (pass = 0; pass < 2; pass++) {
        if (!mf) { mf = fopen("/mod_order.txt", "r"); }
        if (mf) rewind(mf);
        char name[256];
        int ok = 0, fail = 0;
        while (mf && fgets(name, sizeof(name), mf)) {
            name[strcspn(name, "\r\n")] = 0;
            if (!name[0]) continue;
            char p[512];
            snprintf(p, sizeof(p), "/mods/%s", name);
            int r = insmod_file(p);
            if (r == 0 || r == -17) ok++; else { fail++; if (pass == 0) logmsg("insmod %s ret=%d", name, r); }
        }
        logmsg("module pass %d: ok=%d fail=%d", pass, ok, fail);
        if (pass == 0) sleep(2);
    }

    set_usb_role_device();
    sleep(3);

    // list /proc/partitions
    FILE *pf = fopen("/proc/partitions", "r");
    if (pf) {
        char l[256];
        logmsg("--- /proc/partitions ---");
        while (fgets(l, sizeof(l), pf)) {
            size_t n = strlen(l); if (n && l[n-1] == '\n') l[n-1] = 0;
            logmsg("%s", l);
        }
        fclose(pf);
    }

    unsigned char *log_buf = malloc(32 * 1024 * 1024);
    unsigned char *parts_buf = calloc(1, 65536 + 4096);
    size_t log_sz = 0, parts_sz = 0;
    int snap = -1;
    if (log_buf && parts_buf) {
        snap = find_macos_and_dump(log_buf, &log_sz, parts_buf, &parts_sz);
    }
    logmsg("snapshot result=%d log_sz=%zu", snap, log_sz);

    static const char *names[3] = {"MACLOG  BIN", "PARTS   BIN", "STATUS  TXT"};
    unsigned char *status_p = (unsigned char *)status_buf;
    const unsigned char *datas[3] = {log_buf, parts_buf, status_p};
    uint32_t sizes[3] = {(uint32_t)log_sz, (uint32_t)parts_sz, (uint32_t)status_len};

    int fb = build_fat16("/run/disk.img", names, datas, sizes, 3);
    logmsg("build_fat16 ret=%d", fb);

    int u = usb_export_disk("/run/disk.img");
    logmsg("usb_export_disk ret=%d", u);

    // Wait up to 120s; also rewrite STATUS.TXT isn't needed since U disk reads /run/disk.img once.
    sleep(120);
    syscall(SYS_sync);
    logmsg("rebooting to bootloader now");
    syscall(SYS_reboot, 0xfee1dead, 672274793, 0xa1b2c3d4, "bootloader");
    syscall(SYS_reboot, 0xfee1dead, 672274793, 0x01234567, NULL);
    for (;;) sleep(60);
    return 0;
}
