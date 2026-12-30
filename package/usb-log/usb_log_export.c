// PID1: read last 32 MiB of the "macos" partition and export it as a read-only FAT16 USB disk (MACLOG.BIN + STATUS.TXT).
// Then reboot back to bootloader after 100 seconds (or Linux native reboot with "bootloader" via nvmem-reboot-mode).
#define _GNU_SOURCE
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <glob.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

#define SECTOR 512
#define TOT_SECTORS 66000
#define FAT_SECS 130
#define ROOT_ENTRIES 512
#define ROOT_SECTORS 32
#define DATA_START_SECTOR (1 + 2 * FAT_SECS + ROOT_SECTORS)   // 293
#define DATA_SECTORS (TOT_SECTORS - DATA_START_SECTOR)
#define CLUSTER_SECTORS 2
#define TOTAL_CLUSTERS (DATA_SECTORS / CLUSTER_SECTORS)
#define LOG_BYTES (32u * 1024u * 1024u)
#define LOG_CLUSTERS (LOG_BYTES / (SECTOR * CLUSTER_SECTORS))   // 32768
#define LOG_FIRST_CLUSTER 2u
#define STATUS_CLUSTER (LOG_FIRST_CLUSTER + LOG_CLUSTERS)       // 32770
#define FAT_DATA_OFFSET (DATA_START_SECTOR * SECTOR)
#define STATUS_OFFSET (FAT_DATA_OFFSET + (uint64_t)(STATUS_CLUSTER - 2) * SECTOR * CLUSTER_SECTORS)

static uint32_t crc32(const unsigned char *data, size_t size) {
    uint32_t crc = UINT32_MAX;
    for (size_t i = 0; i < size; i++) {
        crc ^= data[i];
        for (unsigned bit = 0; bit < 8; bit++)
            crc = (crc >> 1) ^ ((crc & 1) ? 0xedb88320u : 0u);
    }
    return ~crc;
}

static int put(const char *path, const char *text) {
    int fd = open(path, O_WRONLY | O_CLOEXEC);
    if (fd < 0) return -1;
    size_t size = strlen(text);
    ssize_t done = write(fd, text, size);
    close(fd);
    return done == (ssize_t)size ? 0 : -1;
}

static int subdir(const char *path) { return mkdir(path, 0755); }

static void set_fat_entry(unsigned char *img, unsigned cluster, unsigned value) {
    // Two FAT tables at sector 1 and sector 1 + FAT_SECS
    for (int f = 0; f < 2; f++) {
        unsigned off = (1 + f * FAT_SECS) * SECTOR + cluster * 2;
        img[off] = value & 0xff;
        img[off + 1] = (value >> 8) & 0xff;
    }
}

static void set_dirent(unsigned char *img, unsigned index, const char name11[11], unsigned attr, unsigned first_cluster, unsigned size) {
    unsigned off = (1 + 2 * FAT_SECS) * SECTOR + index * 32;
    memcpy(img + off, name11, 11);
    img[off + 11] = attr;
    img[off + 26] = first_cluster & 0xff;
    img[off + 27] = (first_cluster >> 8) & 0xff;
    img[off + 28] = size & 0xff;
    img[off + 29] = (size >> 8) & 0xff;
    img[off + 30] = (size >> 16) & 0xff;
    img[off + 31] = (size >> 24) & 0xff;
}

static unsigned char *make_fat_image(void) {
    uint64_t bytes = (uint64_t)TOT_SECTORS * SECTOR;
    unsigned char *img = calloc(1, bytes);
    if (!img) return NULL;
    img[0] = 0xeb; img[1] = 0x3c; img[2] = 0x90;
    memcpy(img + 3, "SHENGLOG", 8);
    img[11] = 0x00; img[12] = 0x02;                 // 512 bytes/sector
    img[13] = CLUSTER_SECTORS;                     // sectors per cluster
    img[14] = 1; img[15] = 0;                      // reserved sectors
    img[16] = 2;                                   // number of FATs
    img[17] = 0x00; img[18] = 0x02;                // root entries = 512
    img[19] = TOT_SECTORS & 0xff; img[20] = (TOT_SECTORS >> 8) & 0xff;
    img[21] = 0xf8;                                // media descriptor
    img[22] = FAT_SECS & 0xff; img[23] = (FAT_SECS >> 8) & 0xff;
    img[24] = 32; img[25] = 0;                     // sectors per track
    img[26] = 64; img[27] = 0;                     // heads
    img[38] = 0x80; img[39] = 0x00; img[40] = 0x29;
    memcpy(img + 43, "SHENGLOG   ", 11);
    memcpy(img + 54, "FAT16   ", 8);
    img[510] = 0x55; img[511] = 0xaa;

    set_fat_entry(img, 0, 0xfff8);
    set_fat_entry(img, 1, 0xffff);
    for (unsigned i = 0; i < LOG_CLUSTERS; i++) {
        unsigned c = LOG_FIRST_CLUSTER + i;
        set_fat_entry(img, c, (i == LOG_CLUSTERS - 1) ? 0xffff : (c + 1));
    }
    set_fat_entry(img, STATUS_CLUSTER, 0xffff);
    set_dirent(img, 0, "SHENGLOG   ", 0x08, 0, 0);
    set_dirent(img, 1, "MACLOG  BIN", 0x20, LOG_FIRST_CLUSTER, LOG_BYTES);
    set_dirent(img, 2, "STATUS  TXT", 0x20, STATUS_CLUSTER, 1024);
    return img;
}

static int find_macos(char *part_name, size_t cap, char *all_parts, size_t all_cap) {
    DIR *d = opendir("/sys/class/block");
    if (!d) return -1;
    struct dirent *e;
    size_t used = 0;
    all_parts[0] = 0;
    while ((e = readdir(d))) {
        if (e->d_name[0] == '.') continue;
        char p[512];
        snprintf(p, sizeof p, "/sys/class/block/%s/uevent", e->d_name);
        int fd = open(p, O_RDONLY);
        if (fd < 0) continue;
        char buf[4096];
        ssize_t n = read(fd, buf, sizeof buf - 1);
        close(fd);
        if (n <= 0) continue;
        buf[n] = 0;
        char *line = strtok(buf, "\n");
        while (line) {
            if (strncmp(line, "PARTNAME=", 9) == 0) {
                if (strlen(all_parts) + strlen(line) + 2 < all_cap) {
                    strcat(all_parts, line);
                    strcat(all_parts, ";");
                }
                if (strcmp(line + 9, "unixnu") == 0) {
                    snprintf(part_name, cap, "%s", e->d_name);
                    closedir(d);
                    return 0;
                }
            }
            line = strtok(NULL, "\n");
        }
    }
    closedir(d);
    return -1;
}

static int snapshot_into(unsigned char *img, char *status, size_t scap) {
    char part[64] = {0};
    static char all_parts[8192];
    char path[128];
    int found = find_macos(part, sizeof part, all_parts, sizeof all_parts);
    uint64_t part_bytes = 0;
    ssize_t got = -1;
    uint32_t crc = 0;
    int err = 0;
    char head_hex[129];
    memset(head_hex, 0, sizeof head_hex);
    if (found == 0) {
        snprintf(path, sizeof path, "/dev/%s", part);
        int fd = open(path, O_RDONLY | O_CLOEXEC);
        if (fd < 0) { err = errno; }
        else {
            unsigned long long sz = 0;
            if (ioctl(fd, 0x80081272UL, &sz) == 0) part_bytes = sz; // BLKGETSIZE64
            else { unsigned long secs = 0; if (ioctl(fd, 0x1260, &secs) == 0) part_bytes = (uint64_t)secs * 512ULL; } // BLKGETSIZE
            if (part_bytes >= LOG_BYTES) {
                off_t off = (off_t)(part_bytes - LOG_BYTES);
                unsigned char *dst = img + FAT_DATA_OFFSET;
                size_t total = 0;
                while (total < LOG_BYTES) {
                    ssize_t r = pread(fd, dst + total, LOG_BYTES - total, off + total);
                    if (r <= 0) { err = r < 0 ? errno : -1; break; }
                    total += r;
                }
                got = (ssize_t)total;
                if (got > 0) {
                    crc = crc32(dst, got > 1048576 ? 1048576 : got);
                    for (int i = 0; i < 64; i++) sprintf(head_hex + i * 2, "%02x", dst[i]);
                }
            } else {
                err = -100; // partition smaller than 32 MiB
            }
            close(fd);
        }
    } else {
        err = -2;
    }
    int n = snprintf(status, 1024,
        "reader=sheng-usb-macos-log\nfound=%d\npart=%s\npart_bytes=%llu\nread_bytes=%zd\nerrno=%d\ncrc32_first1m=%08x\nhead64=%s\nparts_seen=%s\n",
        found, part, (unsigned long long)part_bytes, got, err, crc, head_hex, all_parts);
    if (n < 0) n = 0;
    if ((size_t)n > 1024) n = 1024;
    memcpy(img + STATUS_OFFSET, status, n);
    return found == 0 && got == LOG_BYTES ? 0 : -1;
}

static void load_reset_module(void) {
    int fd = open("/nvmem-reboot-mode.ko", O_RDONLY | O_CLOEXEC);
    if (fd >= 0) {
        syscall(SYS_finit_module, fd, "", 0);
        close(fd);
    }
}

static int usb_disk(void) {
    glob_t roles = {0};
    if (glob("/sys/class/usb_role/*/role", 0, NULL, &roles) == 0)
        for (size_t i = 0; i < roles.gl_pathc; i++) put(roles.gl_pathv[i], "device");
    globfree(&roles);
    const char *base = "/config/usb_gadget/ramlog";
    if (mkdir(base, 0755) || chdir(base)) return -1;
    if (subdir("strings/0x409") || subdir("configs/c.1") || subdir("functions/mass_storage.0")) return -1;
    if (put("idVendor", "0x0781") || put("idProduct", "0x5567")) return -1;
    if (put("strings/0x409/serialnumber", "shengnativelog1") || put("strings/0x409/manufacturer", "Sheng diag") || put("strings/0x409/product", "Sheng Log Disk")) return -1;
    if (put("functions/mass_storage.0/lun.0/removable", "1")) return -1;
    if (put("functions/mass_storage.0/lun.0/ro", "1")) return -1;
    if (put("functions/mass_storage.0/lun.0/file", "/run/disk.img")) return -1;
    if (symlink("/config/usb_gadget/ramlog/functions/mass_storage.0", "configs/c.1/log")) return -1;
    for (unsigned attempt = 0; attempt < 30; attempt++) {
        DIR *directory = opendir("/sys/class/udc");
        if (directory) {
            struct dirent *entry;
            while ((entry = readdir(directory))) {
                if (entry->d_name[0] != '.') {
                    int result = put("UDC", entry->d_name);
                    closedir(directory);
                    return result;
                }
            }
            closedir(directory);
        }
        sleep(1);
    }
    return -1;
}

int main(void) {
    const char *dirs[] = {"/dev", "/proc", "/sys", "/run", "/config", "/sys/kernel/config"};
    for (size_t i = 0; i < sizeof(dirs)/sizeof(dirs[0]); i++) mkdir(dirs[i], 0755);
    mount("devtmpfs", "/dev", "devtmpfs", 0, "");
    int console = open("/dev/console", O_RDWR);
    if (console >= 0) {
        dup2(console, 0); dup2(console, 1); dup2(console, 2);
        if (console > 2) close(console);
    }
    mount("proc", "/proc", "proc", 0, "");
    mount("sysfs", "/sys", "sysfs", 0, "");
    // Also mount tmpfs on /run for RAM-backed disk image so backing store is RAM, not initramfs rootfs
    mount("tmpfs", "/run", "tmpfs", 0, "");
    load_reset_module();

    unsigned char *img = make_fat_image();
    if (!img) { dprintf(2, "no memory for fat image\n"); for (;;) sleep(60); }
    char status[1024];
    memset(status, 0, sizeof status);
    int snap_ok = snapshot_into(img, status, sizeof status);
    printf("SNAPSHOT ok=%d status=%s\n", snap_ok, status);

    // Write image to /run/disk.img so we don't modify rootfs pages
    int wfd = open("/run/disk.img", O_WRONLY | O_CREAT | O_TRUNC, 0600);
    if (wfd >= 0) {
        size_t left = TOT_SECTORS * SECTOR;
        unsigned char *p = img;
        while (left) {
            ssize_t w = write(wfd, p, left > (1u<<20) ? (1u<<20) : left);
            if (w <= 0) break;
            p += w; left -= w;
        }
        close(wfd);
        fsync(wfd);
    }

    // Expose via mass storage (backing file /run/disk.img)
    int mnt_cfg = mount("configfs", "/config", "configfs", 0, "");
    printf("configfs mount errno/ret=%d\n", mnt_cfg);
    int uok = usb_disk();
    printf("USB mass_storage setup result=%d (read-only U disk on Windows)\n", uok);

    sleep(100);
    syscall(SYS_sync);
    syscall(SYS_reboot, 0xfee1dead, 672274793, 0xa1b2c3d4, "bootloader");
    for (;;) sleep(60);
    return 0;
}
