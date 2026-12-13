package bitwise;

import java.util.Arrays;

import bitwise.Nexus.Cold;

public final class Octree implements Cold {
    static final int LEAF = 0x80000000, PACKED = 0xC0000000, PBIT = 0x40000000, PMASK = 0x3FFFFFFF;
    static final long ONES = 0x0101010101010101L;
    static final int[] EMPTY_I = new int[0];
    static final long[] EMPTY_L = new long[0];
    private static final int[] OFF = { 0, 1, 64, 65, 4096, 4097, 4160, 4161 };
    private static final int[] P_BLOCK = new int[8], P_ENTRY = new int[8]; // main-thread edits only
    private static final Octree[] UNIFORM = new Octree[256];
    private static final ThreadLocal<Octree> SCRATCH = ThreadLocal.withInitial(() -> new Octree(2048));
    private static final ThreadLocal<int[][]> SC = ThreadLocal.withInitial(() -> new int[7][8]);
    volatile byte[] blob;
    static {
        for (int i = 0; i < 256; i++) {
            Octree o = new Octree(0);
            o.root = LEAF | i;
            o.shared = true;
            UNIFORM[i] = o;
        }
    }

    int[] n;
    long[] cells = EMPTY_L;
    int root = LEAF; // LEAF = all air
    int top, free = -1, ctop, cfree = -1;
    boolean shared;  // immutable shared uniform chunk: copy() before editing
    int ver; private java.lang.ref.SoftReference<Octree> froze; private int frozeVer = -1;

    Octree(int cap) { n = cap == 0 ? EMPTY_I : new int[cap]; }

    static Octree uniform(int id) { return UNIFORM[id & 0xFF]; }

    boolean isEmpty() { return root == LEAF; }

    int memoryBytes() { return n.length * 4 + cells.length * 8 + 48; }

    /** Fresh editable copy of a shared uniform chunk. */
    Octree copy() {
        Octree o = new Octree(64);
        o.root = root;
        return o;
    }
    
    /** Plain copy for a worker thread. Unlike frozen(), nothing is cached, so no memory is retained. */
	Octree snapshot() {
		if (shared) return this;
		Octree o = new Octree(0);
		o.root = root; o.top = top; o.ctop = ctop;
		o.n = Arrays.copyOf(n, top);
		o.cells = ctop == 0 ? EMPTY_L : Arrays.copyOf(cells, ctop);
		return o;
	}

    interface GlowSink { void accept(int id, long x0, long y0, long z0, long x1, long y1, long z1); }

    /** Reports every emitting leaf cube / packed voxel inside the inclusive world box, clipped to it. */
    void forEachGlow(long bx, long by, long bz, long cx0, long cy0, long cz0, long cx1, long cy1, long cz1, GlowSink sink) {
        glowWalk(root, 0, 0, 0, 64, Nexus.GLOW, bx, by, bz, cx0, cy0, cz0, cx1, cy1, cz1, sink);
    }

    private void glowWalk(int v, int x, int y, int z, int size, float[] glow, long bx, long by, long bz,
                          long cx0, long cy0, long cz0, long cx1, long cy1, long cz1, GlowSink sink) {
        final long wx = bx + x, wy = by + y, wz = bz + z;
        if (wx > cx1 || wx + size - 1 < cx0 || wy > cy1 || wy + size - 1 < cy0 || wz > cz1 || wz + size - 1 < cz0) return;
        if (v < 0) {
            if ((v & PBIT) != 0) {
                long p = cells[v & PMASK];
                for (int i = 0; i < 8; i++) {
                    int id = (int) (p >>> (i << 3)) & 0xFF;
                    if (id >= glow.length || glow[id] <= 0) continue;
                    long vx = wx + (i & 1), vy = wy + ((i >> 1) & 1), vz = wz + ((i >> 2) & 1);
                    if (vx >= cx0 && vx <= cx1 && vy >= cy0 && vy <= cy1 && vz >= cz0 && vz <= cz1)
                        sink.accept(id, vx, vy, vz, vx, vy, vz);
                }
                return;
            }
            int id = v & 0xFF;
            if (id < glow.length && glow[id] > 0)
                sink.accept(id, Math.max(wx, cx0), Math.max(wy, cy0), Math.max(wz, cz0),
                        Math.min(wx + size - 1, cx1), Math.min(wy + size - 1, cy1), Math.min(wz + size - 1, cz1));
            return;
        }
        final int h = size >> 1;
        for (int i = 0; i < 8; i++)
            glowWalk(n[v + i], x + ((i & 1) != 0 ? h : 0), y + ((i & 2) != 0 ? h : 0), z + ((i & 4) != 0 ? h : 0), h,
                    glow, bx, by, bz, cx0, cy0, cz0, cx1, cy1, cz1, sink);
    }

    /** Drop spare capacity (call when a chunk goes to cold storage). */
    void compact() {
        if (top < n.length) n = Arrays.copyOf(n, top);
        if (ctop < cells.length) cells = ctop == 0 ? EMPTY_L : Arrays.copyOf(cells, ctop);
    }

    void reset() {
        root = LEAF; top = 0; free = -1; ctop = 0; cfree = -1;
    }

    /** Block at local coordinates (0..63). */
    byte get(byte x, byte y, byte z) {
        int v = root, sh = 6;
        final int[] a = n;
        while (v >= 0) {
            sh--;
            v = a[v + (((x >> sh) & 1) | (((y >> sh) & 1) << 1) | (((z >> sh) & 1) << 2))];
        }
        if ((v & PBIT) != 0)
            return (byte) (cells[v & PMASK] >>> (((x & 1) | ((y & 1) << 1) | ((z & 1) << 2)) << 3));
        return (byte) v;
    }

    /**
     * Uniform cube containing the voxel: returns (log2 size << 8 | id) (>= 0),
     * or the raw PACKED entry (< 0) when the voxel lies in a mixed 2x2x2 cell.
     */
    int find(int x, int y, int z) {
        int v = root, lg = 6;
        final int[] a = n;
        while (v >= 0) {
            lg--;
            v = a[v + (((x >> lg) & 1) | (((y >> lg) & 1) << 1) | (((z >> lg) & 1) << 2))];
        }
        if ((v & PBIT) != 0)
            return v;
        return lg << 8 | (v & 0xFF);
    }

    private int alloc(int v) {
        int b;
        if (free >= 0) {
            b = free;
            free = n[b];
        } else {
            b = top;
            top += 8;
            if (top > n.length)
                n = Arrays.copyOf(n, Math.max(64, n.length * 2));
        }
        Arrays.fill(n, b, b + 8, v);
        return b;
    }

    private void release(int b) {
        n[b] = free;
        free = b;
    }

    private int allocCell(long v) {
        int i;
        if (cfree >= 0) {
            i = cfree;
            cfree = (int) cells[i];
        } else {
            i = ctop++;
            if (i >= cells.length)
                cells = Arrays.copyOf(cells, Math.max(16, cells.length * 2));
        }
        cells[i] = v;
        return i;
    }

    private void releaseCell(int i) {
        cells[i] = cfree;
        cfree = i;
    }

    /** Drops the cached frozen copy and encoded blob. They are rebuilt on the next save. */
    void dropCaches() {
        froze = null;
        frozeVer = -1;
        if (!shared) blob = null;
    }

    /** Sets a voxel; splits uniform leaves on demand and re-merges uniform siblings. Returns true if changed. */
    boolean set(int x, int y, int z, byte b) {
        ver++;
        final int id = b & 0xFF, lv = LEAF | id;
        if (root < 0) {
            if (root == lv) return false;
            root = alloc(root);
        }
        int node = root, entry = -1, d = 0, sh = 5;
        for (;;) {
            P_BLOCK[d] = node;
            P_ENTRY[d] = entry;
            d++;
            int idx = node + (((x >> sh) & 1) | (((y >> sh) & 1) << 1) | (((z >> sh) & 1) << 2));
            int v = n[idx];
            if (v >= 0) {
                node = v; entry = idx; sh--;
                continue;
            }
            int sub = ((x & 1) | ((y & 1) << 1) | ((z & 1) << 2)) << 3;
            if ((v & PBIT) != 0) { // edit inside a packed cell
                int ci = v & PMASK;
                long old = cells[ci];
                if (((old >>> sub) & 0xFF) == id) return false;
                long nv = (old & ~(0xFFL << sub)) | ((long) id << sub);
                if (nv != (nv & 0xFF) * ONES) {
                    cells[ci] = nv;
                    return true;
                }
                releaseCell(ci); // became uniform again
                n[idx] = LEAF | (int) (nv & 0xFF);
                break;
            }
            if (v == lv) return false;
            if (sh == 1) { // uniform 2x2x2 leaf -> packed cell
                long base = (long) (v & 0xFF) * ONES;
                long nv = (base & ~(0xFFL << sub)) | ((long) id << sub);
                n[idx] = PACKED | allocCell(nv);
                return true;
            }
            int c = alloc(v);
            n[idx] = c;
            node = c; entry = idx; sh--;
        }
        for (int i = d - 1; i >= 0; i--) { // merge uniform blocks back into leaves
            int blk = P_BLOCK[i], f = n[blk];
            if (f >= 0 || (f & PBIT) != 0)
                break;
            boolean same = true;
            for (int k = 1; k < 8; k++)
                if (n[blk + k] != f) { same = false; break; }
            if (!same)
                break;
            release(blk);
            if (P_ENTRY[i] < 0) root = f; else n[P_ENTRY[i]] = f;
        }
        return true;
    }

    /** Compress a dense chunk (index = x | y<<6 | z<<12). null = entirely air; uniform chunks are shared. */
    public static Octree build(byte[] d) {
        Octree s = SCRATCH.get();
        s.reset();
        int r = s.make(d, 0, 0, 0, 6, SC.get());
        Octree res;
        if (r < 0) {
            int id = r & 0xFF;
            res = id == 0 ? null : uniform(id);
        } else {
            res = new Octree(0);
            res.root = r;
            res.n = Arrays.copyOf(s.n, s.top);
            res.cells = s.ctop == 0 ? EMPTY_L : Arrays.copyOf(s.cells, s.ctop);
            res.top = s.top;
            res.ctop = s.ctop;
        }
        if (s.n.length > 65536) s.n = new int[2048];
        if (s.cells.length > 8192) s.cells = EMPTY_L;
        return res;
    }

    private int make(byte[] d, int x, int y, int z, int lg, int[][] sc) {
        if (lg == 1) {
            int base = x | (y << 6) | (z << 12);
            byte f = d[base];
            if (d[base + 1] == f && d[base + 64] == f && d[base + 65] == f && d[base + 4096] == f
                    && d[base + 4097] == f && d[base + 4160] == f && d[base + 4161] == f)
                return LEAF | (f & 0xFF);
            long p = 0;
            for (int i = 0; i < 8; i++)
                p |= (long) (d[base + OFF[i]] & 0xFF) << (i << 3);
            return PACKED | allocCell(p);
        }
        int[] c = sc[lg];
        int h = 1 << (lg - 1);
        for (int i = 0; i < 8; i++)
            c[i] = make(d, x + ((i & 1) != 0 ? h : 0), y + ((i & 2) != 0 ? h : 0), z + ((i & 4) != 0 ? h : 0), lg - 1, sc);
        int f = c[0];
        boolean uni = f < 0 && (f & PBIT) == 0;
        for (int k = 1; k < 8 && uni; k++)
            if (c[k] != f) {
                uni = false;
                break;
            }
        if (uni)
            return f;
        int b = alloc(0);
        System.arraycopy(c, 0, n, b, 8);
        return b;
    }

    /** Expand into a dense array (length 64^3). */
    void toDense(byte[] out) {
        Arrays.fill(out, (byte) 0);
        expand(root, 0, 0, 0, 64, out);
    }

    private void expand(int v, int x, int y, int z, int size, byte[] out) {
        if (v < 0) {
            if ((v & PBIT) != 0) {
                long p = cells[v & PMASK];
                for (int i = 0; i < 8; i++) {
                    byte id = (byte) (p >>> (i << 3));
                    if (id != 0)
                        out[(x + (i & 1)) | ((y + ((i >> 1) & 1)) << 6) | ((z + ((i >> 2) & 1)) << 12)] = id;
                }
                return;
            }
            byte id = (byte) v;
            if (id == 0) return;
            for (int zz = z; zz < z + size; zz++)
                for (int yy = y; yy < y + size; yy++) {
                    int b = x | (yy << 6) | (zz << 12);
                    Arrays.fill(out, b, b + size, id);
                }
            return;
        }
        int h = size >> 1;
        for (int i = 0; i < 8; i++)
            expand(n[v + i], x + ((i & 1) != 0 ? h : 0), y + ((i & 2) != 0 ? h : 0), z + ((i & 4) != 0 ? h : 0), h, out);
    }

    Octree frozen() {
        if (shared) return this;
        Octree f = froze == null ? null : froze.get();
        if (f != null && frozeVer == ver) return f; // unchanged since last snapshot: reuse
        Octree o = new Octree(0);
        o.root = root;
        o.top = top;
        o.ctop = ctop;
        o.n = Arrays.copyOf(n, top);
        o.cells = ctop == 0 ? EMPTY_L : Arrays.copyOf(cells, ctop);
        froze = new java.lang.ref.SoftReference<>(o);
        frozeVer = ver;
        return o;
    }

    private int glowVer = -1;
    private boolean glowFlag;

    /** True if the chunk may hold an emitting block. Conservative: freed nodes can give a false positive, never a false negative. */
    boolean mayGlow() {
        if (glowVer == ver) return glowFlag;
        boolean f = false;
        if (root < 0) {
            int id = root & 0xFF; f = id < Nexus.GLOW.length && Nexus.GLOW[id] > 0;
        } else {
            int nodeLimit = Math.max(0, Math.min(top, n == null ? 0 : n.length));
            for (int i = 0; i < nodeLimit && !f; i++) {
                int v = n[i];
                if (v >= 0) continue;
                if ((v & PBIT) != 0) {
                    int ci = v & PMASK;
                    if (cells == null || ci >= cells.length) continue; // ignore stale/corrupt packed-cell references
                    long p = cells[ci];
                    for (int k = 0; k < 8 && !f; k++) { int id = (int) (p >>> (k << 3)) & 0xFF; f = id < Nexus.GLOW.length && Nexus.GLOW[id] > 0; }
                } else { int id = v & 0xFF; f = id < Nexus.GLOW.length && Nexus.GLOW[id] > 0; }
            }
        }
        glowFlag = f; glowVer = ver;
        return f;
    }
}

