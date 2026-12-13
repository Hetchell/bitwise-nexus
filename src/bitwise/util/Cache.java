package bitwise.util;

import java.util.concurrent.atomic.AtomicLongArray;

final class Cache {
    private static final long TAG = ~0xFFFFFFL; // top 40 bits = key tag, bits 8..23 = generation, low 8 = payload
    private static final long K1 = 0x9E3779B97F4A7C15L, K2 = 0xC2B2AE3D27D4EB4FL, K3 = 0x165667B19E3779F9L, K4 = 0x27D4EB2F165667C5L;

    private final AtomicLongArray t;
    private final int mask;
    /** Written only by the main thread while workers are idle (the Semaphore handoff makes it visible). */
    private int gen = 1;

    Cache(int size) {
        if (size < 1 || (size & (size - 1)) != 0) throw new IllegalArgumentException("Cache size must be a power of two");
        t = new AtomicLongArray(size);
        mask = size - 1;
    }

    static long hash(long a, long b, long c, long d) {
        long h = a * K1;
        h = (h ^ (h >>> 29)) + b * K2;
        h = (h ^ (h >>> 29)) + c * K3;
        h = (h ^ (h >>> 29)) + d * K4;
        h ^= h >>> 32;
        h *= 0xD6E8FEB86659FD93L;
        h ^= h >>> 32;
        return h;
    }

    /** Instantly hides every entry. Main thread only, while no render worker is running. */
    void invalidate() {
        if (++gen > 0xFFFF) {
            gen = 1;
            for (int i = 0; i < t.length(); i++) t.lazySet(i, 0L);
        }
    }

    /** Payload 0..255, or -1 on a miss. */
    int get(long h) {
        long e = t.get((int) h & mask);
        return ((e ^ h) & TAG) == 0 && ((int) (e >>> 8) & 0xFFFF) == gen ? (int) (e & 0xFF) : -1;
    }

    void commit(long h, int v, boolean complete) {
        if (!complete) return;
        t.lazySet((int) h & mask, (h & TAG) | ((long) gen << 8) | (v & 0xFFL));
    }
}
