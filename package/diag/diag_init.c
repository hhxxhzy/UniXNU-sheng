#define _GNU_SOURCE
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <glob.h>
#include <linux/reboot.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/sysmacros.h>
#include <sys/types.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define SLOT_SIZE 4096
#define SLOT_MAGIC 0x31444853u /* 'SHD1' */
#define RING_SLOTS 8192u
#define RING_BASE_BYTES (32ULL * 1024ULL * 1024ULL)
#define PREV_DUMP_MAX_SLOTS 1024u
#define PAYLOAD_MAX (SLOT_SIZE - 24)

typedef struct {
    uint32_t magic;
    uint32_t len;
    uint64_t seq;
    uint32_t boot_id;
    uint32_t flags;
} slot_hdr_t;

static pthread_mutex_t log_mtx = PTHREAD_MUTEX_INITIALIZER;
static int tty0_fd = -1;
static int ttygs0_fd = -1;
static int ring_fd = -1;
static uint64_t ring_dev_off = RING_BASE_BYTES;
static uint64_t next_seq = 1;
static uint32_t boot_id = 0;
static int use_odirect = 0;
static char ring_dev[64] = {0};
static char *pending_buf = NULL;
static size_t pending_len = 0;
static unsigned char *slot_buf = NULL;
static unsigned char *prev_dump_buf = NULL;
static size_t prev_dump_len = 0;
static uint64_t prev_max_seq = 0;
static volatile int prev_dump_sent = 0;
static int wd_fd = -1;

static void find_ring_device(void);
static void dump_pstore(void);
static void set_usb_role_device(void);

static uint32_t rd32(const unsigned char *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static int put_file(const char *path, const char *text) {
    int fd = open(path, O_WRONLY | O_CLOEXEC);
    if (fd < 0) return -errno;
    ssize_t w = write(fd, text, strlen(text));
    int e = errno;
    close(fd);
    return (w == (ssize_t)strlen(text)) ? 0 : (w < 0 ? -e : -EIO);
}

static void ensure_ttygs_node(const char *name, const char *path) {
    if (access(path, F_OK) == 0) return;
    char devpath[128];
    snprintf(devpath, sizeof(devpath), "/sys/class/tty/%s/dev", name);
    FILE *f = fopen(devpath, "r");
    if (!f) return;
    unsigned ma = 0, mi = 0;
    if (fscanf(f, "%u:%u", &ma, &mi) == 2) {
        unlink(path);
        mknod(path, S_IFCHR | 0600, makedev(ma, mi));
    }
    fclose(f);
}

static void write_serial_best_effort(int fd, const char *data, size_t n) {
    if (fd < 0) return;
    size_t off = 0;
    int spins = 0;
    while (off < n && spins < 50) {
        ssize_t w = write(fd, data + off, n - off);
        if (w > 0) { off += (size_t)w; spins = 0; continue; }
        if (w < 0 && errno == EINTR) continue;
        if (w < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) { usleep(2000); spins++; continue; }
        break;
    }
}

static void ring_flush_locked(void) {
    if (ring_fd < 0 || !pending_len || !pending_buf || !slot_buf) return;
    size_t pos = 0;
    while (pos < pending_len) {
        size_t chunk = pending_len - pos;
        if (chunk > PAYLOAD_MAX) chunk = PAYLOAD_MAX;
        memset(slot_buf, 0, SLOT_SIZE);
        slot_hdr_t *h = (slot_hdr_t *)slot_buf;
        h->magic = SLOT_MAGIC;
        h->len = (uint32_t)chunk;
        h->seq = next_seq;
        h->boot_id = boot_id;
        memcpy(slot_buf + 24, pending_buf + pos, chunk);
        uint64_t idx = next_seq % RING_SLOTS;
        ssize_t w = pwrite(ring_fd, slot_buf, SLOT_SIZE, (off_t)(ring_dev_off + idx * SLOT_SIZE));
        if (w == SLOT_SIZE) {
            if (!use_odirect) fdatasync(ring_fd);
            next_seq++;
        } else {
            /* stop trying to write to broken ring to avoid spam */
            ring_dev[0] = 0;
            break;
        }
        pos += chunk;
    }
    pending_len = 0;
    if (pending_buf) pending_buf[0] = 0;
}

static void emit_log_nolock(const char *msg, size_t n, int to_console, int urgent) {
    /* Build CRLF line for serial/tty output */
    char *line = malloc(n + 4);
    if (line) {
        size_t j = 0;
        while (j < n && (msg[j] == '\n' || msg[j] == '\r')) j++;
        memcpy(line, msg + j, n - j);
        line[n - j] = '\r';
        line[n - j + 1] = '\n';
        if (ttygs0_fd >= 0) write_serial_best_effort(ttygs0_fd, line, n - j + 2);
        if (to_console && tty0_fd >= 0) write(tty0_fd, line, n - j + 2);
        free(line);
    }
    if (pending_buf) {
        /* buffer early logs even before UFS ring is ready; flush once ring_fd >= 0 */
#define PENDING_CAP (1024u * 1024u)
        size_t copy = n < 4096 ? n : 4096;
        if (pending_len + copy + 2 >= PENDING_CAP) {
            if (ring_fd >= 0) {
                ring_flush_locked();
            } else {
                /* ring not ready yet: drop oldest half so newest boot logs survive */
                memmove(pending_buf, pending_buf + PENDING_CAP / 2, PENDING_CAP / 2);
                pending_len = PENDING_CAP / 2;
            }
        }
        memcpy(pending_buf + pending_len, msg, copy);
        pending_len += copy;
        if (pending_len && pending_buf[pending_len - 1] != '\n') pending_buf[pending_len++] = '\n';
        if (ring_fd >= 0 && (urgent || pending_len > 3000)) ring_flush_locked();
    }
}

static void log_line_ex(const char *fmt, ...) {
    char buf[3584];
    va_list ap;
    va_start(ap, fmt);
    int n = vsnprintf(buf, sizeof(buf), fmt, ap);
    va_end(ap);
    if (n < 0) return;
    if ((size_t)n >= sizeof(buf)) n = sizeof(buf) - 1;
    int urgent = (strstr(buf, "panic") || strstr(buf, "BUG") || strstr(buf, "Oops") ||
                  strstr(buf, "Call trace") || strstr(buf, "CRIT") || strstr(buf, "MOD ")) != NULL;
    pthread_mutex_lock(&log_mtx);
    emit_log_nolock(buf, (size_t)n, 1, urgent);
    pthread_mutex_unlock(&log_mtx);
}

static void log_diag(const char *fmt, ...) {
    char buf[3500];
    va_list ap;
    va_start(ap, fmt);
    int n = vsnprintf(buf, sizeof(buf), fmt, ap);
    va_end(ap);
    if (n < 0) return;
    if ((size_t)n >= sizeof(buf)) n = sizeof(buf) - 1;
    int urgent = (strstr(buf, "MOD ") || strstr(buf, "CRIT")) != NULL;
    char tagged[3600];
    int tn = snprintf(tagged, sizeof(tagged), "[DIAG] %s", buf);
    if (tn < 0 || tn >= (int)sizeof(tagged)) tn = (int)sizeof(tagged) - 1;
    pthread_mutex_lock(&log_mtx);
    emit_log_nolock(tagged, (size_t)tn, 1, urgent);
    pthread_mutex_unlock(&log_mtx);
}

static void *watchdog_thread(void *arg) {
    (void)arg;
    for (;;) {
        if (wd_fd < 0) {
            int fd = open("/dev/watchdog", O_WRONLY | O_CLOEXEC);
            if (fd < 0) fd = open("/dev/watchdog0", O_WRONLY | O_CLOEXEC);
            if (fd >= 0) {
                wd_fd = fd;
                log_diag("watchdog fd=%d opened (petting every 1s)", fd);
            }
        }
        if (wd_fd >= 0) {
            ssize_t r = write(wd_fd, "0", 1);
            if (r < 0 && errno != EINTR) {
                log_diag("watchdog write failed errno=%d (will reopen)", errno);
                close(wd_fd);
                wd_fd = -1;
            }
        }
        sleep(1);
    }
    return NULL;
}

static void *ring_flusher_thread(void *arg) {
    (void)arg;
    for (;;) {
        usleep(500000); /* 500 ms */
        pthread_mutex_lock(&log_mtx);
        ring_flush_locked();
        pthread_mutex_unlock(&log_mtx);
    }
    return NULL;
}

static void find_ring_device(void) {
    DIR *d = opendir("/sys/class/block");
    if (!d) { log_diag("cannot open /sys/class/block"); return; }
    struct dirent *e;
    char found[64] = {0};
    unsigned long long sectors = 0;
    while ((e = readdir(d))) {
        if (e->d_name[0] == '.') continue;
        if (strncmp(e->d_name, "sd", 2) != 0) continue;
        char up[256], line[256];
        snprintf(up, sizeof(up), "/sys/class/block/%s/uevent", e->d_name);
        FILE *f = fopen(up, "r");
        if (!f) continue;
        int is_macos = 0;
        while (fgets(line, sizeof(line), f)) {
            if (strncmp(line, "PARTNAME=macos\n", 15) == 0 || strcmp(line, "PARTNAME=macos\r\n") == 0) is_macos = 1;
        }
        fclose(f);
        if (is_macos) {
            char sp[256];
            snprintf(sp, sizeof(sp), "/sys/class/block/%s/size", e->d_name);
            FILE *sf = fopen(sp, "r");
            if (sf) { fscanf(sf, "%llu", &sectors); fclose(sf); }
            strncpy(found, e->d_name, sizeof(found) - 1);
            break;
        }
    }
    closedir(d);
    if (!found[0] || sectors == 0) {
        log_diag("CRIT: macos block device not found via PARTNAME (sectors=%llu)", sectors);
        return;
    }
    snprintf(ring_dev, sizeof(ring_dev), "/dev/%s", found);
    uint64_t part_bytes = sectors * 512ULL;
    if (part_bytes < RING_BASE_BYTES + RING_SLOTS * SLOT_SIZE + 1024 * 1024ULL) {
        log_diag("CRIT: macos partition too small (%llu bytes)", (unsigned long long)part_bytes);
        ring_dev[0] = 0;
        return;
    }
    int fd = open(ring_dev, O_RDWR | O_SYNC | O_DIRECT | O_CLOEXEC);
    use_odirect = 1;
    if (fd < 0) {
        fd = open(ring_dev, O_RDWR | O_SYNC | O_CLOEXEC);
        use_odirect = 0;
    }
    if (fd < 0) {
        log_diag("CRIT: cannot open ring device %s errno=%d", ring_dev, errno);
        ring_dev[0] = 0;
        return;
    }
    ring_fd = fd;
    /* Scan ring for max seq (we will not write yet, just record prev_max_seq) */
    uint64_t max_seq = 0;
    for (uint32_t i = 0; i < RING_SLOTS; i++) {
        ssize_t r = pread(ring_fd, slot_buf, SLOT_SIZE, (off_t)(ring_dev_off + (uint64_t)i * SLOT_SIZE));
        if (r == SLOT_SIZE && rd32(slot_buf) == SLOT_MAGIC) {
            uint64_t s = ((uint64_t *)slot_buf)[1]; /* after magic,len -> seq */
            if (s > max_seq) max_seq = s;
        }
    }
    prev_max_seq = max_seq;
    next_seq = max_seq + 1;
    if (prev_max_seq > 0 && prev_dump_buf) {
        uint64_t lo = (prev_max_seq > PREV_DUMP_MAX_SLOTS) ? (prev_max_seq - PREV_DUMP_MAX_SLOTS + 1) : 1;
        size_t off = 0;
        for (uint64_t s = lo; s <= prev_max_seq; s++) {
            uint64_t idx = s % RING_SLOTS;
            ssize_t r = pread(ring_fd, slot_buf, SLOT_SIZE, (off_t)(ring_dev_off + idx * SLOT_SIZE));
            if (r == SLOT_SIZE && rd32(slot_buf) == SLOT_MAGIC && ((uint64_t *)slot_buf)[1] == s) {
                uint32_t len = rd32(slot_buf + 4);
                if (len > PAYLOAD_MAX) continue;
                if (off + len + 64 < 8 * 1024 * 1024) {
                    int hn = snprintf((char *)prev_dump_buf + off, 64, "\n--- seq=%llu ---\n", (unsigned long long)s);
                    off += hn > 0 ? (size_t)hn : 0;
                    memcpy(prev_dump_buf + off, slot_buf + 24, len);
                    off += len;
                }
            }
        }
        prev_dump_len = off;
    }
    log_diag("ring ready on %s part=%lluMB base=+%lluMB max_prev_seq=%llu prev_dump_bytes=%zu odirect=%d",
             ring_dev, (unsigned long long)(part_bytes >> 20), (unsigned long long)(RING_BASE_BYTES >> 20),
             (unsigned long long)prev_max_seq, prev_dump_len, use_odirect);
}

static int insmod_file(const char *path) {
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) return -errno;
    int r = (int)syscall(SYS_finit_module, fd, "", 0);
    int e = errno;
    close(fd);
    return r == 0 ? 0 : -e;
}

static void load_modules_list(const char *list_path, const char *label) {
    FILE *f = fopen(list_path, "r");
    if (!f) { log_diag("CRIT: missing %s", list_path); return; }
    char mods[256][128];
    int nm = 0;
    char line[256];
    while (nm < 256 && fgets(line, sizeof(line), f)) {
        line[strcspn(line, "\r\n")] = 0;
        if (line[0]) { strncpy(mods[nm], line, 127); mods[nm][127] = 0; nm++; }
    }
    fclose(f);
    log_diag("loading %s list: %d modules (%s)", label, nm, list_path);
    int still_fail[256];
    for (int i = 0; i < nm; i++) still_fail[i] = 1;
    int ok = 0;
    for (int pass = 0; pass < 2; pass++) {
        int nok = 0, nfail = 0;
        for (int i = 0; i < nm; i++) {
            if (!still_fail[i]) { nok++; continue; }
            char p[512];
            snprintf(p, sizeof(p), "/lib/modules/%s", mods[i]);
            int r = insmod_file(p);
            if (r == -ENOENT || r == -20) {
                snprintf(p, sizeof(p), "/mods/%s", mods[i]);
                r = insmod_file(p);
            }
            if (r == 0 || r == -17) { still_fail[i] = 0; nok++; }
            else { nfail++; if (pass == 1) log_diag("  mod fail %s ret=%d (%s)", mods[i], r, strerror(-r)); }
        }
        log_diag("module %s pass%d: ok=%d fail=%d", label, pass + 1, nok, nfail);
        if (pass == 0) usleep(300000);
    }
}

static void *bg_storage_thread(void *arg) {
    (void)arg;
    sleep(3); /* give USB gadget a clean head start without concurrent module probe storm */
    load_modules_list("/diag_mod_order.txt", "all-ufs");
    find_ring_device();
    if (ring_fd >= 0) {
        pthread_mutex_lock(&log_mtx);
        ring_flush_locked();
        pthread_mutex_unlock(&log_mtx);
    }
    dump_pstore();
    log_diag("background UFS ring + pstore setup complete");
    return NULL;
}

static void *role_keepalive_thread(void *arg) {
    (void)arg;
    for (int i = 0; i < 45; i++) {
        set_usb_role_device();
        sleep(2);
    }
    return NULL;
}

static void log_udc_states(const char *prefix) {
    DIR *d = opendir("/sys/class/udc");
    if (!d) { log_diag("%s: no /sys/class/udc", prefix); return; }
    struct dirent *e;
    while ((e = readdir(d))) {
        if (e->d_name[0] == '.') continue;
        char sp[256];
        snprintf(sp, sizeof(sp), "/sys/class/udc/%s/state", e->d_name);
        FILE *f = fopen(sp, "r");
        char st[64] = "?";
        if (f) { if (fgets(st, sizeof(st), f)) st[strcspn(st, "\r\n")] = 0; fclose(f); }
        log_diag("%s: UDC %s state=%s", prefix, e->d_name, st);
    }
    closedir(d);
}

static void *kmsg_thread(void *arg) {
    (void)arg;
    int fd = open("/dev/kmsg", O_RDONLY | O_NONBLOCK | O_CLOEXEC);
    if (fd < 0) { log_diag("cannot open /dev/kmsg errno=%d", errno); return NULL; }
    lseek(fd, 0, SEEK_SET);
    char buf[16384];
    for (;;) {
        ssize_t n = read(fd, buf, sizeof(buf) - 1);
        if (n < 0) {
            if (errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR) { usleep(30000); continue; }
            usleep(200000); continue;
        }
        if (n <= 0) { usleep(50000); continue; }
        buf[n] = 0;
        char *semi = strchr(buf, ';');
        if (!semi) continue;
        char *msg = semi + 1;
        /* strip trailing newline(s) */
        while (n > 0 && (msg[n - (msg - buf) - 1] == '\n' || msg[n - (msg - buf) - 1] == '\r')) n--;
        size_t mlen = (size_t)((buf + n) - msg);
        unsigned long long ts_us = strtoull(buf + (strchr(buf, ',') ? 2 : 0), NULL, 10);
        char *c1 = strchr(buf, ',');
        if (c1) ts_us = strtoull(c1 + 1, NULL, 10);
        char out[16500];
        int on = snprintf(out, sizeof(out), "[k %llu.%06llu] %.*s", ts_us / 1000000ULL, ts_us % 1000000ULL, (int)mlen, msg);
        if (on <= 0) continue;
        if ((size_t)on >= sizeof(out)) on = (int)sizeof(out) - 1;
        int urgent = (strstr(out, "panic") || strstr(out, "BUG") || strstr(out, "Oops") ||
                      strstr(out, "Call trace") || strstr(out, "Internal error") || strstr(out, "Unhandled")) != NULL;
        pthread_mutex_lock(&log_mtx);
        emit_log_nolock(out, (size_t)on, 0, urgent);
        pthread_mutex_unlock(&log_mtx);
    }
    return NULL;
}

static void dump_pstore(void) {
    mkdir("/sys/fs/pstore", 0755);
    if (mount("pstore", "/sys/fs/pstore", "pstore", 0, NULL) != 0 && errno != EBUSY) {
        log_diag("pstore mount failed errno=%d", errno);
        return;
    }
    DIR *d = opendir("/sys/fs/pstore");
    if (!d) { log_diag("pstore dir open failed"); return; }
    int cnt = 0;
    struct dirent *e;
    while ((e = readdir(d))) {
        if (e->d_name[0] == '.') continue;
        char p[512];
        snprintf(p, sizeof(p), "/sys/fs/pstore/%s", e->d_name);
        int fd = open(p, O_RDONLY | O_CLOEXEC);
        if (fd < 0) continue;
        struct stat st;
        fstat(fd, &st);
        size_t sz = st.st_size > 0 ? (size_t)st.st_size : (256 * 1024);
        if (sz > 4 * 1024 * 1024) sz = 4 * 1024 * 1024;
        char *b = malloc(sz + 1);
        if (b) {
            ssize_t got = 0, r;
            while ((size_t)got < sz && (r = read(fd, b + got, sz - got)) > 0) got += r;
            if (got > 0) {
                b[got] = 0;
                log_diag("=== PSTORE BEGIN %s (%zd bytes) ===", e->d_name, got);
                /* push to ring + serial in chunks so lines survive even huge files */
                size_t off = 0;
                while (off < (size_t)got) {
                    size_t cl = (size_t)got - off;
                    if (cl > 1024) cl = 1024;
                    pthread_mutex_lock(&log_mtx);
                    emit_log_nolock(b + off, cl, 0, 1);
                    ring_flush_locked();
                    pthread_mutex_unlock(&log_mtx);
                    off += cl;
                }
                log_diag("=== PSTORE END %s ===", e->d_name);
                cnt++;
            }
            free(b);
        }
        close(fd);
    }
    closedir(d);
    log_diag("pstore scan done: %d files dumped", cnt);
}

static void set_usb_role_device(void) {
    glob_t g = {0};
    if (glob("/sys/class/usb_role/*/role", 0, NULL, &g) == 0) {
        for (size_t i = 0; i < g.gl_pathc; i++) {
            int r = put_file(g.gl_pathv[i], "device");
            log_diag("usb_role %s -> device (%d)", g.gl_pathv[i], r);
        }
    }
    globfree(&g);
}

static int setup_usb_acm_gadget(void) {
    set_usb_role_device();
    mkdir("/sys/kernel/config", 0755);
    if (mount("configfs", "/sys/kernel/config", "configfs", 0, NULL) != 0 && errno != EBUSY) {
        log_diag("configfs mount failed errno=%d", errno);
    }
    const char *base = "/sys/kernel/config/usb_gadget/diag";
    mkdir(base, 0755);
    /* best effort unbind previous */
    put_file("/sys/kernel/config/usb_gadget/diag/UDC", "");
    char p[512];
#define MKDIRP_REL(rel) do { snprintf(p, sizeof(p), "%s/%s", base, rel); mkdir(p, 0755); } while (0)
    MKDIRP_REL("strings/0x409");
    MKDIRP_REL("configs/c.1");
    MKDIRP_REL("configs/c.1/strings/0x409");
    MKDIRP_REL("functions/acm.usb0");
    MKDIRP_REL("functions/acm.usb1");

#define PUT_REL(rel, val) do { snprintf(p, sizeof(p), "%s/%s", base, rel); put_file(p, val); } while (0)
    PUT_REL("idVendor", "0x0525");
    PUT_REL("idProduct", "0xa4a7");
    PUT_REL("bcdUSB", "0x0200");
    PUT_REL("bcdDevice", "0x0201");
    PUT_REL("strings/0x409/serialnumber", "shengdiag01");
    PUT_REL("strings/0x409/manufacturer", "ShengDiag");
    PUT_REL("strings/0x409/product", "Sheng USB Dual ACM");
    PUT_REL("configs/c.1/strings/0x409/configuration", "dual-acm");
    PUT_REL("configs/c.1/MaxPower", "250");
    PUT_REL("configs/c.1/bmAttributes", "128");

    char l1[512], l2[512];
    snprintf(l1, sizeof(l1), "%s/configs/c.1/acm0", base);
    snprintf(l2, sizeof(l2), "%s/configs/c.1/acm1", base);
    unlink(l1); unlink(l2);
    char f1[512], f2[512];
    snprintf(f1, sizeof(f1), "%s/functions/acm.usb0", base);
    snprintf(f2, sizeof(f2), "%s/functions/acm.usb1", base);
    int sr1 = symlink(f1, l1);
    int sr2 = symlink(f2, l2);
    log_diag("gadget symlink acm0=%d acm1=%d", sr1, sr2);

    for (int t = 0; t < 60; t++) {
        set_usb_role_device();
        DIR *ud = opendir("/sys/class/udc");
        if (ud) {
            struct dirent *ue = readdir(ud);
            while (ue && ue->d_name[0] == '.') ue = readdir(ud);
            if (ue) {
                char udcname[128];
                strncpy(udcname, ue->d_name, sizeof(udcname) - 1);
                udcname[sizeof(udcname) - 1] = 0;
                closedir(ud);
                if (t % 5 == 0) log_udc_states("bind-try");
                int r = put_file("/sys/kernel/config/usb_gadget/diag/UDC", udcname);
                int e = r ? -r : 0;
                log_diag("bind UDC %s ret=%d (%s)", udcname, r, r ? strerror(e) : "OK");
                if (r == 0) { log_udc_states("bound"); return 0; }
                sleep(1);
                continue;
            }
            closedir(ud);
        }
        if (t % 5 == 0) log_diag("waiting for UDC... (%d/60)", t);
        sleep(1);
    }
    log_udc_states("final");
    log_diag("CRIT: no UDC found or bind failed");
    return -1;
}

static void send_prev_dump_once(int fd) {
    if (prev_dump_sent) return;
    prev_dump_sent = 1;
    if (prev_dump_len > 0 && prev_dump_buf) {
        const char *hdr = "\n=== BEGIN PREVIOUS BOOT UFS RING DUMP ===\n";
        write_serial_best_effort(fd, hdr, strlen(hdr));
        for (size_t off = 0; off < prev_dump_len;) {
            size_t rem = prev_dump_len - off;
            size_t chunk = rem > 4096 ? 4096 : rem;
            write_serial_best_effort(fd, (char *)prev_dump_buf + off, chunk);
            off += chunk;
        }
        const char *ftr = "\n=== END PREVIOUS BOOT UFS RING DUMP ===\n";
        write_serial_best_effort(fd, ftr, strlen(ftr));
        log_diag("previous UFS ring dump sent to serial (%zu bytes)", prev_dump_len);
    }
}

static void *serial_log_setup_thread(void *arg) {
    (void)arg;
    for (;;) {
        ensure_ttygs_node("ttyGS0", "/dev/ttyGS0");
        int fd = open("/dev/ttyGS0", O_RDWR | O_NOCTTY | O_NONBLOCK | O_CLOEXEC);
        if (fd >= 0) {
            pthread_mutex_lock(&log_mtx);
            ttygs0_fd = fd;
            pthread_mutex_unlock(&log_mtx);
            log_diag("LOG PORT OPENED: /dev/ttyGS0 (USB serial kernel log stream ready)");
            send_prev_dump_once(fd);
            /* keep fd open forever (never close so ttyGS driver stays bound) */
            return NULL;
        }
        sleep(1);
    }
    return NULL;
}

static void *shell_thread(void *arg) {
    (void)arg;
    for (;;) {
        ensure_ttygs_node("ttyGS1", "/dev/ttyGS1");
        int fd = open("/dev/ttyGS1", O_RDWR | O_NOCTTY | O_NONBLOCK);
        if (fd < 0) { sleep(2); continue; }
        /* switch to blocking for shell stdin/stdout */
        int fl = fcntl(fd, F_GETFL, 0);
        fcntl(fd, F_SETFL, fl & ~O_NONBLOCK);
        pid_t pid = fork();
        if (pid == 0) {
            setsid();
            ioctl(fd, TIOCSCTTY, 1);
            dup2(fd, 0); dup2(fd, 1); dup2(fd, 2);
            if (fd > 2) close(fd);
            chdir("/");
            setenv("PATH", "/bin:/sbin", 1);
            setenv("HOME", "/", 1);
            setenv("TERM", "vt100", 1);
            const char *banner = "\r\nShengDiag shell on ttyGS1. Commands: ls/cat/dmesg/mount/dd | /init fastboot | /init reboot\r\n";
            (void)!write(1, banner, strlen(banner));
            char *argv[] = { "/bin/sh", "-i", NULL };
            execve("/bin/sh", argv, environ);
            /* fallback direct busybox */
            char *bargv[] = { "/bin/busybox", "sh", "-i", NULL };
            execve("/bin/busybox", bargv, environ);
            _exit(127);
        } else if (pid > 0) {
            close(fd);
            int st = 0;
            waitpid(pid, &st, 0);
            sleep(2);
        } else {
            close(fd);
            sleep(2);
        }
    }
    return NULL;
}

static void setup_busybox_links(void) {
    mkdir("/bin", 0755);
    const char *apps[] = {
        "sh", "ash", "ls", "cat", "echo", "pwd", "ps", "kill", "dmesg", "mount", "umount",
        "dd", "hexdump", "hd", "od", "grep", "egrep", "find", "mkdir", "rmdir", "rm", "cp", "mv",
        "ln", "mknod", "chmod", "sleep", "usleep", "uname", "id", "whoami", "reboot", "poweroff",
        "halt", "sync", "free", "df", "top", "lsof", "insmod", "lsmod", "rmmod", "modprobe",
        "lsblk", "blkid", "fdisk", "strings", "tail", "head", "wc", "awk", "sed", "cut", "tr",
        "tee", "date", "time", "getty", "setsid", "stty", "reset", "clear", "which", "env", "printenv"
    };
    for (size_t i = 0; i < sizeof(apps) / sizeof(apps[0]); i++) {
        char dst[128];
        snprintf(dst, sizeof(dst), "/bin/%s", apps[i]);
        unlink(dst);
        symlink("/bin/busybox", dst);
    }
}

int main(int argc, char **argv) {
    if (argc > 1) {
        sync();
        if (!strcmp(argv[1], "fastboot") || !strcmp(argv[1], "bootloader")) {
            syscall(SYS_reboot, LINUX_REBOOT_MAGIC1, LINUX_REBOOT_MAGIC2, LINUX_REBOOT_CMD_RESTART2, (void *)"bootloader");
            syscall(SYS_reboot, 0xfee1dead, 672274793, LINUX_REBOOT_CMD_RESTART, NULL);
        } else if (!strcmp(argv[1], "poweroff")) {
            syscall(SYS_reboot, LINUX_REBOOT_MAGIC1, LINUX_REBOOT_MAGIC2, LINUX_REBOOT_CMD_POWER_OFF, NULL);
        }
        syscall(SYS_reboot, LINUX_REBOOT_MAGIC1, LINUX_REBOOT_MAGIC2, LINUX_REBOOT_CMD_RESTART, NULL);
        return 0;
    }

    mkdir("/dev", 0755); mkdir("/proc", 0755); mkdir("/sys", 0755);
    mkdir("/run", 0755); mkdir("/tmp", 0755); mkdir("/dev/pts", 0755);
    mount("devtmpfs", "/dev", "devtmpfs", 0, NULL);
    mount("proc", "/proc", "proc", 0, NULL);
    mount("sysfs", "/sys", "sysfs", 0, NULL);
    mount("devpts", "/dev/pts", "devpts", 0, NULL);
    mount("tmpfs", "/tmp", "tmpfs", 0, NULL);
    tty0_fd = open("/dev/tty0", O_WRONLY | O_NOCTTY | O_NONBLOCK | O_CLOEXEC);

    setup_busybox_links();
    syscall(SYS_getrandom, &boot_id, sizeof(boot_id), 0);
    pending_buf = malloc(1024 * 1024 + 64);
    slot_buf = aligned_alloc(SLOT_SIZE, SLOT_SIZE);
    prev_dump_buf = malloc(8 * 1024 * 1024);

    log_diag("======================================================");
    log_diag("ShengDiag init v2 (USB-first) starting (boot_id=0x%x)", boot_id);
    struct utsname un;
    if (uname(&un) == 0) log_diag("kernel: %s %s %s", un.sysname, un.release, un.machine);

    /* kmsg streamer + ring flusher run from second 0 */
    pthread_t th;
    pthread_create(&th, NULL, ring_flusher_thread, NULL);
    pthread_detach(th);
    pthread_create(&th, NULL, kmsg_thread, NULL);
    pthread_detach(th);
    pthread_create(&th, NULL, serial_log_setup_thread, NULL);
    pthread_detach(th);
    pthread_create(&th, NULL, shell_thread, NULL);
    pthread_detach(th);

    /* 1. load non-UFS modules (USB controller, UCSI/role-switch, glink, clk, phy, WDT) FIRST */
    load_modules_list("/mod_nonufs.txt", "usb-priority");

    /* 2. watchdog keepalive + USB role keep-device enforcement */
    pthread_create(&th, NULL, watchdog_thread, NULL);
    pthread_detach(th);
    pthread_create(&th, NULL, role_keepalive_thread, NULL);
    pthread_detach(th);

    /* 3. bring up USB ACM dual gadget IMMEDIATELY (no UFS wait) */
    int gu = setup_usb_acm_gadget();
    log_diag("usb gadget setup result=%d", gu);
    log_udc_states("after-gadget");

    /* 4. UFS + rest modules + log ring + pstore in background thread */
    pthread_create(&th, NULL, bg_storage_thread, NULL);
    pthread_detach(th);

    log_diag("ShengDiag v2 main init complete (bg UFS continuing). serial gadget=%s", gu == 0 ? "ready" : "failed");

    /* keep /init alive (PID 1 must not exit or kernel panics!) */
    for (;;) sleep(60);
    return 0;
}
