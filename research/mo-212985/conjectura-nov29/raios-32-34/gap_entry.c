/* A freestanding Windows build needs a DLL entry point. */
int scan_dll_entry(void *module, unsigned long reason, void *reserved) {
    (void)module;
    (void)reason;
    (void)reserved;
    return 1;
}
