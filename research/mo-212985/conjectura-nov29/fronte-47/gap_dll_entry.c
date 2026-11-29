/* The Windows gap scanner requires no CRT initialization. */
int gap_dll_entry(void *module, unsigned long reason, void *reserved) {
    (void) module;
    (void) reason;
    (void) reserved;
    return 1;
}
