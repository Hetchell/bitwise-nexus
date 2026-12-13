package bitwise;

import static bitwise.Nexus.streamVer;
import static bitwise.Nexus.worldVer;

import java.util.Arrays;

import bitwise.Nexus.Pos3;

public final class World {
    static final Octree UNLOADED = new Octree(0);
    int w;
    long[] kx, ky, kz, seen;
    boolean[] present, dirty, user, changed;
    int[] changedList;
    int changedN;
    boolean fullDirty = true;   // set on resize/clear: consumers must rescan everything
    Octree[] data;
    int epoch;

    World(int radius) { resize(radius); }

    void mark(int s) { if (!changed[s]) { changed[s] = true; changedList[changedN++] = s; } }

    void resize(int radius) {
        final long[] okx = kx, oky = ky, okz = kz, oseen = seen;
        final boolean[] op = present, od = dirty, ou = user;
        final Octree[] odata = data;
        w = 2 * radius + 1;
        final int n = w * w * w;
        kx = new long[n]; ky = new long[n]; kz = new long[n]; seen = new long[n];
        present = new boolean[n]; dirty = new boolean[n]; user = new boolean[n];
        changed = new boolean[n]; changedList = new int[n]; changedN = 0; fullDirty = true;
        data = new Octree[n];
        if (op != null)
            for (int i = 0; i < op.length; i++) {
                if (!op[i]) continue;
                final int s = slot(okx[i], oky[i], okz[i]);
                if (present[s]) continue;
                kx[s] = okx[i]; ky[s] = oky[i]; kz[s] = okz[i];
                present[s] = true; data[s] = odata[i]; dirty[s] = od[i]; user[s] = ou[i]; seen[s] = oseen[i];
            }
        worldVer++;
        streamVer++;
    }

    void clear() {
        epoch++;
        Arrays.fill(present, false);
        Arrays.fill(data, null);
        Arrays.fill(dirty, false);
        Arrays.fill(user, false);
        fullDirty = true;
        worldVer++;
    }

    public static long seed(long cx, long cy, long cz) { return (cx & 0x1FFFFF) << 42 | (cy & 0x1FFFFF) << 21 | (cz & 0x1FFFFF); }
    static Pos3 fromLegacy(long k) { return new Pos3(k << 1 >> 43, k << 22 >> 43, k << 43 >> 43); }

    int slot(long cx, long cy, long cz) {
        return (Math.floorMod(cx, w) * w + Math.floorMod(cy, w)) * w + Math.floorMod(cz, w);
    }

    boolean matches(int s, long cx, long cy, long cz) { return present[s] && kx[s] == cx && ky[s] == cy && kz[s] == cz; }
    Pos3 keyAt(int s) { return new Pos3(kx[s], ky[s], kz[s]); }
    boolean has(long cx, long cy, long cz) { return matches(slot(cx, cy, cz), cx, cy, cz); }

    Octree chunk(long cx, long cy, long cz) {
        final int s = slot(cx, cy, cz);
        return matches(s, cx, cy, cz) ? data[s] : UNLOADED;
    }

    void put(long cx, long cy, long cz, Octree d) {
        final int s = slot(cx, cy, cz);
        data[s] = d; dirty[s] = false; user[s] = false;
        kx[s] = cx; ky[s] = cy; kz[s] = cz; present[s] = true;
        seen[s] = System.currentTimeMillis();
        mark(s);
        streamVer++;
    }

    void vacate(int s) {
        present[s] = false; data[s] = null; dirty[s] = false; user[s] = false;
        mark(s);
        streamVer++;
    }
}
