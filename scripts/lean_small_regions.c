/* Optional Linux resource setting for the non-module Verso compiler
   on hosts with a low vm.max_map_count. See docs/STACKS_RUNTIME.md.
   Request Lean’s own read(2) fallback only for small file-backed,
   fixed-address compiler metadata. No proof file is edited or omitted.
   Build locally and use only for the affected command. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <limits.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

static int ends_with(const char *s, const char *ext) {
    const size_t n = strlen(s), k = strlen(ext);
    return n >= k && !strcmp(s + n - k, ext);
}

static int small_metadata(int fd) {
    char link[64], path[PATH_MAX + 1];
    snprintf(link, sizeof link, "/proc/self/fd/%d", fd);
    const ssize_t n = readlink(link, path, sizeof path - 1);
    if (n <= 0 || n >= PATH_MAX) return 0;
    path[n] = 0;
    return ends_with(path, ".ir.sig") || ends_with(path, ".ir") || ends_with(path, ".olean.server");
}

void *mmap(void *addr, size_t size, int prot, int flags, int fd, off_t off) {
    if (size < 16384 && fd >= 0 && !off && addr &&
        flags == (MAP_FIXED_NOREPLACE | MAP_PRIVATE) &&
        prot == (PROT_READ | PROT_WRITE) && small_metadata(fd)) {
        errno = ENOMEM;
        return MAP_FAILED;
    }
    void *(*system_map)(void *, size_t, int, int, int, off_t) = dlsym(RTLD_NEXT, "mmap");
    if (!system_map) {
        errno = ENOSYS;
        return MAP_FAILED;
    }
    return system_map(addr, size, prot, flags, fd, off);
}
