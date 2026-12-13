package bitwise;

import static bitwise.Nexus.AIR;
import static bitwise.Nexus.AMETHYST;
import static bitwise.Nexus.AO_STRENGTH;
import static bitwise.Nexus.BLOCK_COUNT;
import static bitwise.Nexus.DIAMOND;
import static bitwise.Nexus.DYNAMITE;
import static bitwise.Nexus.EMERALD;
import static bitwise.Nexus.FOG_SKIP;
import static bitwise.Nexus.GLASS;
import static bitwise.Nexus.GLOW;
import static bitwise.Nexus.MAGMA;
import static bitwise.Nexus.MASK;
import static bitwise.Nexus.OPAQUE;
import static bitwise.Nexus.RHODONITE;
import static bitwise.Nexus.RUBY;
import static bitwise.Nexus.SAPPHIRE;
import static bitwise.Nexus.SHADOW_GRID;
import static bitwise.Nexus.SHADOW_LOD;
import static bitwise.Nexus.SHADOW_REFRESH_TICKS;
import static bitwise.Nexus.SHIFT;
import static bitwise.Nexus.TANZANITE;
import static bitwise.Nexus.TOPAZ;
import static bitwise.Nexus.ambColor;
import static bitwise.Nexus.atlas;
import static bitwise.Nexus.breakStage;
import static bitwise.Nexus.breakX;
import static bitwise.Nexus.breakY;
import static bitwise.Nexus.breakZ;
import static bitwise.Nexus.buffer;
import static bitwise.Nexus.classic;
import static bitwise.Nexus.cosPitch;
import static bitwise.Nexus.cosYaw;
import static bitwise.Nexus.crackOverlay;
import static bitwise.Nexus.display;
import static bitwise.Nexus.dist;
import static bitwise.Nexus.focal;
import static bitwise.Nexus.getType;
import static bitwise.Nexus.height;
import static bitwise.Nexus.hideEverything;
import static bitwise.Nexus.hoveredType;
import static bitwise.Nexus.hoveredX;
import static bitwise.Nexus.hoveredY;
import static bitwise.Nexus.hoveredZ;
import static bitwise.Nexus.lanternEnabled;
import static bitwise.Nexus.light;
import static bitwise.Nexus.lightQ;
import static bitwise.Nexus.newDirX;
import static bitwise.Nexus.newDirY;
import static bitwise.Nexus.newDirZ;
import static bitwise.Nexus.newHoverX;
import static bitwise.Nexus.newHoverY;
import static bitwise.Nexus.newHoverZ;
import static bitwise.Nexus.reach;
import static bitwise.Nexus.resX;
import static bitwise.Nexus.resY;
import static bitwise.Nexus.sinPitch;
import static bitwise.Nexus.sinYaw;
import static bitwise.Nexus.skyColor;
import static bitwise.Nexus.sunColor;
import static bitwise.Nexus.width;
import static bitwise.Nexus.world;

import java.util.Arrays;
import java.util.concurrent.Callable;
import java.util.concurrent.Semaphore;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.atomic.AtomicReferenceArray;

import bitwise.noise.Noises;


final class Render implements Callable<Void> {
    static int[] out;
    static int w, h;
    static double[] colX = new double[0], rowY = new double[0];
    static float[] invLen = new float[0];
    static double maxDist, px, py, pz, lx, ly, lz, rpx, rpy, rpz;
    static long pbx, pby, pbz;
    static double cachedFocal = Double.NaN;
    static int cachedW, cachedH;
    static double sunR, sunG, sunB, ambR, ambG, ambB, skyR, skyG, skyB;
    static boolean cls, hl;
    static long hvX, hvY, hvZ, lastStreamTick;
    static final AtomicInteger next = new AtomicInteger();
    static final double INF = Double.POSITIVE_INFINITY, EPS = 1e-4;
    static float[] depth = new float[0];
    static double xScale, yScale, shadowDist;
    static int cachedWinW, cachedWinH;
    static final int SHADOW_RANGE = 128;
    static boolean[] opaque = new boolean[256];
    private int seenWorld = -1, seenStream = -1;
    Semaphore go;
    static final byte TILE = 16;
    static int tilesX, tilesTotal, fogStamp, sunVer, effStream = -1;
    static int[] tileOrder = new int[0];
    static long ceilY;
    static double marchDist;
    private long fqx = Long.MIN_VALUE, fqy, fqz;
    private int fogSeen = -1;
    static double slx, sly, slz;
    static long sunTick = Long.MIN_VALUE;
    /** Minimum skylight / ambient base once fully underground (surface values are 0.78 and 0.18). Lower = darker caves. */
    static final double CAVE_SKY_MIN = 0.035, CAVE_AMB_BASE = 0.045;
    static final int SKY_RAY = 256;          // sky-light ray length (was 64)
    private boolean hUnloaded;               // set by march(): the ray ended in an unloaded chunk
    private boolean shadowUnloaded;          // provisional shadow result crossed an unloaded chunk
    private boolean skyUnloaded;             // one or more sky samples crossed an unloaded chunk
    private double skyOpen = 1;              // fraction of sky rays that escaped (set by skyLight)
    private int seenLight = -1;
    private boolean lightProvisional;   // this block-light result used an unloaded chunk: don't cache it
    private double blR, blG, blB;
    /** How far (blocks) emitted light reaches, and how strong it is. */
    static final int LIGHT_R = 15;
    static final double BLOCK_LIGHT_GAIN = 0.6;     // the sphere is larger, so this is lowered to keep walls from clipping
    static final double LIGHT_NEAR = 64, LIGHT_FAR = 128; // exact nearby, then 2-block / 4-block cached light cells
    /** Hard ceiling on the emitted-light contribution per colour channel (the old code allowed 2.0). */
    static final double BLOCK_LIGHT_MAX = 1.0;
    static volatile boolean warmIncomplete;
    static long warmDeadline = Long.MAX_VALUE;
    static final long WARM_BUDGET_NS = 1_000_000_000L;
    private boolean fast;
    /** Light colour per emitter (default white). */
    static final double[][] GLOW_TINT = new double[BLOCK_COUNT][];
    private static final int LCACHE = 1 << 15;
    private final long[] lKey = new long[LCACHE];
    private final int[] lVal = new int[LCACHE];
    static volatile boolean shadowProvisional; // some shadow ray crossed an unloaded chunk this frame
    static boolean gpuActive;
    static int[] gpuHit = new int[0];
    private double gpuAo = -1;   // -1 = not provided by the GPU
    private int gpuSh = -1;      // -1 = not provided, else 0/1
    private int gpuBl = -1;      // -1 = not provided, else packed 10:10:10 block light
    static {
        for (byte i = 0; i < BLOCK_COUNT; i++) GLOW_TINT[i] = new double[] { 1, 1, 1 };
        GLOW_TINT[MAGMA]     = new double[] { 1.0, 0.50, 0.12 };
        GLOW_TINT[RUBY]      = new double[] { 1.0, 0.20, 0.30 };
        GLOW_TINT[AMETHYST]  = new double[] { 0.70, 0.30, 1.0 };
        GLOW_TINT[SAPPHIRE]  = new double[] { 0.30, 0.50, 1.0 };
        GLOW_TINT[TOPAZ]     = new double[] { 1.0, 0.85, 0.30 };
        GLOW_TINT[DIAMOND]   = new double[] { 0.60, 0.90, 1.0 };
        GLOW_TINT[EMERALD]   = new double[] { 0.30, 1.0, 0.40 };
        GLOW_TINT[TANZANITE] = new double[] { 0.0,  0.0,  1.0 };
        GLOW_TINT[RHODONITE] = new double[] { 1.0,  0.0,  1.0 };
        GLOW_TINT[DYNAMITE]  = new double[] { 1.0,  0.0,  0.0 };
    }

    private static int tileOrderX = -1, tileOrderY = -1;
    static boolean specClip;

    static void buildTileOrder(int tilesY) {
        if (tileOrder.length == tilesTotal && tileOrderX == tilesX && tileOrderY == tilesY) return;
        if (tileOrder.length != tilesTotal) tileOrder = new int[tilesTotal];
        int centreX = tilesX / 2, centreY = tilesY / 2, written = 0;
        int maxRing = Math.max(tilesX, tilesY);
        for (int ring = 0; ring < maxRing && written < tilesTotal; ring++) {
            int minX = centreX - ring, maxX = centreX + ring, minY = centreY - ring, maxY = centreY + ring;
            for (int tx = minX; tx <= maxX; tx++) {
                if (minY >= 0 && minY < tilesY && tx >= 0 && tx < tilesX) tileOrder[written++] = minY * tilesX + tx;
                if (maxY != minY && maxY >= 0 && maxY < tilesY && tx >= 0 && tx < tilesX) tileOrder[written++] = maxY * tilesX + tx;
            }
            for (int ty = minY + 1; ty < maxY; ty++) {
                if (ty < 0 || ty >= tilesY) continue;
                if (minX >= 0 && minX < tilesX) tileOrder[written++] = ty * tilesX + minX;
                if (maxX != minX && maxX >= 0 && maxX < tilesX) tileOrder[written++] = ty * tilesX + maxX;
            }
        }
        tileOrderX = tilesX; tileOrderY = tilesY;
    }

    private boolean fromGpu(int pixel, double dx, double dy, double dz) {
        final int o = pixel * 7, meta = gpuHit[o + 3];
        if ((meta & (1 << 12)) == 0) return false;
        final int step = ((meta >> 10) & 3) - 1;
        final float t = Float.intBitsToFloat(gpuHit[o + 4]);
        hBx = pbx + gpuHit[o]; hBy = pby + gpuHit[o + 1]; hBz = pbz + gpuHit[o + 2];
        hId = (byte) (meta & 0xFF); hAxis = (byte) ((meta >> 8) & 3); hSign = (byte) -step;
        hT = t;
        hHx = rpx + dx * t; hHy = rpy + dy * t; hHz = rpz + dz * t;
        final int c = gpuHit[o + 5];
        hR = (c >> 16 & 0xFF) / 255.0; hG = (c >> 8 & 0xFF) / 255.0; hB = (c & 0xFF) / 255.0;
        gpuSh = (meta & (1 << 24)) != 0 ? (meta >> 13) & 1 : -1;
        if ((meta & (1 << 14)) != 0) shadowProvisional = true;
        gpuAo = (meta & (1 << 15)) != 0 ? ((meta >> 16) & 0xFF) / 255.0 : -1;
        gpuBl = (meta & (1 << 25)) != 0 ? gpuHit[o + 6] : -1;
        return true;
    }

    /** True if the voxel the ray just stepped out of is glass (cheap: reuses the leaf cache). */
    private boolean glassBehind(long bx, long by, long bz, int axis, int sx, int sy, int sz) {
        int p = probe(bx - (axis == 0 ? sx : 0), by - (axis == 1 ? sy : 0), bz - (axis == 2 ? sz : 0));
        return p >= 0 && (p & 0xFF) == GLASS;
    }

    static volatile int dropGen;
    private int seenDrop;

    /** Drops the shared emitter lists. Per-thread buffers are dropped lazily by each thread (see call()). */
    static void releaseCaches() {
        for (int i = 0; i < SHARED_SLOTS; i++) SHARED.set(i, null);
        emitEpoch++;
        dropGen++;
        if (!gpuActive) gpuHit = new int[0];
    }

    static void prepare() {
        out = buffer;
        w = resX;
        h = resY;
        final int ww = width, wh = height;
        if (colX.length != w) colX = new double[w];
        if (rowY.length != h) rowY = new double[h];
        if (invLen.length != w * h) invLen = new float[w * h];
        if (depth.length != w * h) depth = new float[w * h];
        double invFocal = 1.0 / focal;
        xScale = invFocal * ww / (4.0 * w);
        yScale = invFocal * wh / (4.0 * h);
        if (cachedW != w || cachedH != h || cachedFocal != focal || cachedWinW != ww || cachedWinH != wh) {
            double xOrigin = w * 0.5, yOrigin = h * 0.5;
            for (int i = 0; i < w; i++)
                colX[i] = (i - xOrigin) * xScale;
            for (int j = 0; j < h; j++)
                rowY[j] = (j - yOrigin) * yScale;
            for (int row = 0; row < h; row++) {
                double fy = rowY[row];
                int base = row * w;
                for (int col = 0; col < w; col++) {
                    double fx = colX[col];
                    invLen[base + col] = (float) (1.0 / Math.sqrt(fx * fx + fy * fy + 1.0));
                }
            }
            cachedW = w;
            cachedH = h;
            cachedFocal = focal;
            cachedWinW = ww;
            cachedWinH = wh;
        }
        shadowDist = Math.min(dist, SHADOW_RANGE);
        maxDist = dist;
        marchDist = maxDist / (1.0 + 0.6 * Nexus.caveMix);  // fog is opaque by then (min density 1.0 outside, 1.6 in caves)
        ceilY = Math.min(Nexus.topBound(), Nexus.userTopY); // nothing exists above this row
        cls = classic;
        opaque = Nexus.OPAQUE;
        hl = display;
        hvX = hoveredX;
        hvY = hoveredY;
        hvZ = hoveredZ;
        pbx = Nexus.floorOf(Nexus.viewX);
        pby = Nexus.floorOf(Nexus.viewY);
        pbz = Nexus.floorOf(Nexus.viewZ);
        rpx = Nexus.fracOf(Nexus.viewX);
        rpy = Nexus.fracOf(Nexus.viewY);
        rpz = Nexus.fracOf(Nexus.viewZ);
        specClip = false;
        if (Nexus.gamemode == Nexus.Gamemode.SPECTATOR) {
            long cx = pbx >> SHIFT, cy = pby >> SHIFT, cz = pbz >> SHIFT;
            Octree c = world.chunk(cx, cy, cz);
            if (c != null && c != World.UNLOADED) {
                int info = c.find((int) (pbx & MASK), (int) (pby & MASK), (int) (pbz & MASK));
                int id = info < 0
                        ? (int) ((c.cells[info & Octree.PMASK] >>> ((int) ((pbx & 1) | ((pby & 1) << 1) | ((pbz & 1) << 2)) << 3)) & 0xFF)
                        : (info & 0xFF);
                specClip = id != AIR && id != GLASS && id < opaque.length && opaque[id];
            }
        }
        lx = light.x;
        ly = light.y;
        lz = light.z;
        long tk = Nexus.time;
        if (SHADOW_REFRESH_TICKS <= 0 || sunTick == Long.MIN_VALUE || tk < sunTick || tk - sunTick >= SHADOW_REFRESH_TICKS) {
            sunTick = tk;
            slx = lx; sly = ly; slz = lz;
            sunVer++;
            SHADOW.invalidate();
        }
        sunR = sunColor.x; sunG = sunColor.y; sunB = sunColor.z;
        ambR = ambColor.x; ambG = ambColor.y; ambB = ambColor.z;
        skyR = skyColor.x; skyG = skyColor.y; skyB = skyColor.z;
        final long nowMs = System.currentTimeMillis();
        final int wv = Nexus.worldVer, sv = Nexus.streamVer;
        if (sv != effStream && nowMs - lastStreamTick >= 500) { effStream = sv; lastStreamTick = nowMs; }
        if (wv != cacheWorld || effStream != cacheStream) {
            cacheWorld = wv; cacheStream = effStream;
            SKY.invalidate(); AO.invalidate(); SHADOW.invalidate();
        }
        final int lv = Nexus.lightVer;
        if (wv != emitWorld || effStream != emitStream || lv != emitLight) {
            emitWorld = wv; emitStream = effStream; emitLight = lv;
            emitEpoch++;
        }
        prepareFog();
        tilesX = (w + TILE - 1) / TILE;
        tilesTotal = tilesX * ((h + TILE - 1) / TILE);
        buildTileOrder((h + TILE - 1) / TILE);
        warmIncomplete = false;
        warmDeadline = Nexus.lightWarming() ? System.nanoTime() + WARM_BUDGET_NS : Long.MAX_VALUE;
        next.set(0);
    }

    private long ccx, ccy, ccz;
    private Octree cchunk;
    // leaf cache: an aligned cube (uniform id, or a packed 2x2x2 cell whose 8 bytes are in cval)
    private long cox, coy, coz, csz, cval;
    private int cinfo;
    private boolean cpk;
    // last hit
    private double hT, hHx, hHy, hHz, hR, hG, hB;
    private byte hAxis, hSign, hId;
    static double cave, fLR = 1, fLG = 1, fLB = 1, fogCamR, fogCamG, fogCamB;
    static final Fog camFog = new Fog();
    private final Fog fog = new Fog();
    private long hBx, hBy, hBz;

    @Override
    public Void call() {
        if (seenDrop != dropGen) {
            seenDrop = dropGen;
            lastBucket = null;
            scratch.d = EMPTY_D; scratch.n = 0; scratch.valid = false;
        }
        if (!gpuActive) { gpuAo = -1; gpuSh = -1; gpuBl = -1; }
        if (seenLight != Nexus.lightVer || seenWorld != Nexus.worldVer || seenStream != effStream) {
            Arrays.fill(lKey, 0L);
            seenLight = Nexus.lightVer; seenWorld = Nexus.worldVer; seenStream = effStream;
        }
        ccx = ccy = ccz = Long.MIN_VALUE;
        cchunk = null;
        csz = 0;
        int tile;
        while ((tile = next.getAndIncrement()) < tilesTotal) {
            tile = tileOrder[tile];
            fast = Nexus.lightWarming() && System.nanoTime() < warmDeadline;
            if (fast) warmIncomplete = true;
            int c0 = (tile % tilesX) * TILE, r0 = (tile / tilesX) * TILE;
            int c1 = Math.min(w, c0 + TILE), r1 = Math.min(h, r0 + TILE);
            for (int row = r0; row < r1; row++)
                renderRow(row, c0, c1);
        }
        return null;
    }

    /** v + s, but stays at v instead of wrapping when it would overflow. */
    private static long sat(long v, int s) {
        long r = v + s;
        return ((v ^ r) & (s ^ r)) < 0 ? v : r;
    }

    private static long tex16(double v) {
        return ((long) Math.floor(v)) & 15;
    }

    /** Main thread only, call while workers are idle. */
    void beginParticleLight() { ccx = ccy = ccz = Long.MIN_VALUE; cchunk = null; csz = 0; }

    static final double PARTICLE_RAY_DIST = 64;

    int litParticle(int c, long bx, long by, long bz, double dist) {
        fog.at(bx, 0.5, by, 0.5, bz, 0.5);
        final double ft = Math.min(1.0, dist * fog.dens / maxDist);
        final double fr = (c >> 16 & 255) / 255.0, fg = (c >> 8 & 255) / 255.0, fb = (c & 255) / 255.0;
        double lr, lg, lb;
        if (cls) {
            lr = lg = lb = 0.78;                       // classic blocks average about this
        } else {
            double open = 1;
            if (cave > 0.5) open = 0;                  // same rule as shadeModern
            else if (lightQ >= 2 && dist < PARTICLE_RAY_DIST) { skyLight(bx, by, bz); open = skyOpen; }
            // Ambient uses full sky outside caves, exactly like shadeModern; only the sun depends on cover.
            double shade = cave;
            double sky = 0.78 + (CAVE_SKY_MIN - 0.78) * shade;
            double base = 0.18 + (CAVE_AMB_BASE - 0.18) * shade;
            double amb = base + (1 - base) * Math.max(sky, 1.0 - shade);
            double sun = 0.45 * open;
            lr = ambR * amb + sunR * sun;
            lg = ambG * amb + sunG * sun;
            lb = ambB * amb + sunB * sun;
            if (Nexus.blockLightingEnabled && lightQ >= 1) {
                blockLightVoxel(bx, by, bz);
                lr += blR; lg += blG; lb += blB;
            }
        }
        int r = (int) ((fr * lr * (1 - ft) + fog.r * ft) * 255.0);
        int g = (int) ((fg * lg * (1 - ft) + fog.g * ft) * 255.0);
        int b = (int) ((fb * lb * (1 - ft) + fog.b * ft) * 255.0);
        r = Math.clamp(r, 0, 255);
        g = Math.clamp(g, 0, 255);
        b = Math.clamp(b, 0, 255);
        return r << 16 | g << 8 | b;
    }

    private int probe(long bx, long by, long bz) {
        if (csz > 0
                && (bx & -csz) == cox
                && (by & -csz) == coy
                && (bz & -csz) == coz) {
            return cpk ? (int) ((cval >>> ((int) ((bx & 1) | ((by & 1) << 1) | ((bz & 1) << 2)) << 3)) & 0xFF) : cinfo;
        }
        long cx = bx >> SHIFT, cy = by >> SHIFT, cz = bz >> SHIFT;
        if (cx != ccx || cy != ccy || cz != ccz) {
            ccx = cx; ccy = cy; ccz = cz;
            cchunk = world.chunk(cx, cy, cz);
        }
        Octree c = cchunk;
        if (c == World.UNLOADED)
            return -1;
        int info = c == null ? 6 << 8 : c.find((int) (bx & MASK), (int) (by & MASK), (int) (bz & MASK));
        if (info < 0) { // mixed 2x2x2 cell: remember all 8 voxels
            cval = c.cells[info & Octree.PMASK];
            cpk = true;
            csz = 2;
            cox = bx & ~1L; coy = by & ~1L; coz = bz & ~1L;
            return (int) ((cval >>> ((int) ((bx & 1) | ((by & 1) << 1) | ((bz & 1) << 2)) << 3)) & 0xFF);
        }
        cpk = false;
        long sz = 1L << (info >> 8), m = -sz;
        cox = bx & m; coy = by & m; coz = bz & m;
        csz = sz;
        cinfo = info;
        return info;
    }

    private void renderRow(int row, int c0, int c1) {
        int base = row * w;
        double fy = rowY[row];
        double sp = sinPitch, cp = cosPitch, sy = sinYaw, cy = cosYaw;
        double temp = cp + fy * sp;
        double dyBase = fy * cp - sp;
        final int centerCol = w / 2, centerRow = h / 2;
        final boolean centerRowHit = row == centerRow;
        for (int col = c0; col < c1; col++) {
            double fx = colX[col];
            double inv = invLen[base + col];
            double dx = (fx * cy + temp * sy) * inv;
            double dy = dyBase * inv;
            double dz = (temp * cy - fx * sy) * inv;
            final boolean center = centerRowHit && col == centerCol;
            double r, g, b;
            depth[base + col] = Float.MAX_VALUE;
            //if (gpuActive ? fromGpu(base + col, dx, dy, dz) : march(rpx, rpy, rpz, dx, dy, dz, marchDist, true, center)) {
            if ((gpuActive && !specClip) ? fromGpu(base + col, dx, dy, dz) : march(rpx, rpy, rpz, dx, dy, dz, marchDist, true, center)) {    
            	depth[base + col] = (float) hT;
                if (cls) shadeClassic(); else shadeModern();
                r = hR; g = hG; b = hB;
            } else if (cls) {
                r = fogCamR; g = fogCamG; b = fogCamB;
            } else if (dx * lx + dy * ly + dz * lz > 0.99) {
                r = sunR; g = sunG; b = sunB;
            } else { // sky blends into the biome fog at the horizon (and into cave fog underground)
                double k = Math.max(cave, 0.85 * Math.max(0, 1 - Math.abs(dy) * 3));
                r = skyR + (fogCamR - skyR) * k;
                g = skyG + (fogCamG - skyG) * k;
                b = skyB + (fogCamB - skyB) * k;
            }
            int ri = (int) (r * 255.0);
            int gi = (int) (g * 255.0);
            int bi = (int) (b * 255.0);
            if (ri < 0) ri = 0; else if (ri > 255) ri = 255;
            if (gi < 0) gi = 0; else if (gi > 255) gi = 255;
            if (bi < 0) bi = 0; else if (bi > 255) bi = 255;
            int rgb = (ri << 16) | (gi << 8) | bi;
            out[base + col] = rgb;
        }
    }

    /** Number of voxel-boundary crossings on one axis that happen strictly before te (at most cap). */
    private static long crossed(double tm, double td, double te, long cap) {
        if (tm >= te)
            return 0;
        long k = (long) Math.floor((te - tm) / td) + 1;
        while (k > 0 && tm + (k - 1) * td >= te) k--; // fix rounding in both directions
        while (tm + k * td < te) k++;
        return Math.min(k, cap);
    }

    private boolean occluded(double ox, double oy, double oz, double dx, double dy, double dz, double maxT) {
        if (dy < 0) {
            final double top = (double) (ceilY - pby);
            if (oy >= top) {
                double tUp = (oy - top) / -dy;
                if (tUp < maxT) maxT = tUp + 1e-6;
            }
        }
        long rx = (long) Math.floor(ox), ry = (long) Math.floor(oy), rz = (long) Math.floor(oz);
        long bx = pbx + rx, by = pby + ry, bz = pbz + rz;
        int sx = dx > 0 ? 1 : dx < 0 ? -1 : 0;
        int sy = dy > 0 ? 1 : dy < 0 ? -1 : 0;
        int sz = dz > 0 ? 1 : dz < 0 ? -1 : 0;
        double tdx = sx == 0 ? INF : 1.0 / Math.abs(dx);
        double tdy = sy == 0 ? INF : 1.0 / Math.abs(dy);
        double tdz = sz == 0 ? INF : 1.0 / Math.abs(dz);
        double tmx = sx == 0 ? INF : (sx > 0 ? (double) (rx + 1) - ox : ox - rx) * tdx;
        double tmy = sy == 0 ? INF : (sy > 0 ? (double) (ry + 1) - oy : oy - ry) * tdy;
        double tmz = sz == 0 ? INF : (sz > 0 ? (double) (rz + 1) - oz : oz - rz) * tdz;

        for (int steps = (int) (3 * maxT) + 16; steps-- > 0;) {
            byte axis;
            double t;
            if (tmx < tmy) {
                if (tmx < tmz) { axis = 0; t = tmx; } else { axis = 2; t = tmz; }
            } else {
                if (tmy < tmz) { axis = 1; t = tmy; } else { axis = 2; t = tmz; }
            }
            if (t >= maxT)
                return false;
            switch (axis) {
                case 0: bx = sat(bx, sx); tmx += tdx; break;
                case 1: by = sat(by, sy); tmy += tdy; break;
                default: bz = sat(bz, sz); tmz += tdz; break;
            }
            int info;
            for (;;) {
                info = probe(bx, by, bz);
                if (info < 0) {
                    shadowUnloaded = true;
                    return false; // unloaded: shadow rays under cover treat it as solid
                }
                int lg = info >> 8, cid = info & 0xFF;
                if ((cid != AIR && cid != GLASS) || lg == 0)
                    break;
                long S = 1L << lg, M = -S;
                long x0c = bx & M, y0c = by & M, z0c = bz & M;
                long nx = sx > 0 ? x0c + S - bx : sx < 0 ? bx - x0c + 1 : 0;
                long ny = sy > 0 ? y0c + S - by : sy < 0 ? by - y0c + 1 : 0;
                long nz = sz > 0 ? z0c + S - bz : sz < 0 ? bz - z0c + 1 : 0;
                double ex = sx == 0 ? INF : tmx + (nx - 1) * tdx;
                double ey = sy == 0 ? INF : tmy + (ny - 1) * tdy;
                double ez = sz == 0 ? INF : tmz + (nz - 1) * tdz;
                byte ea;
                double te;
                if (ex <= ey && ex <= ez) { ea = 0; te = ex; }
                else if (ey <= ez) { ea = 1; te = ey; }
                else { ea = 2; te = ez; }
                if (te >= maxT)
                    return false;
                long kx = ea == 0 ? nx : (sx == 0 ? 0 : crossed(tmx, tdx, te, nx - 1));
                long ky = ea == 1 ? ny : (sy == 0 ? 0 : crossed(tmy, tdy, te, ny - 1));
                long kz = ea == 2 ? nz : (sz == 0 ? 0 : crossed(tmz, tdz, te, nz - 1));
                if (kx != 0) { bx += sx * kx; tmx += kx * tdx; }
                if (ky != 0) { by += sy * ky; tmy += ky * tdy; }
                if (kz != 0) { bz += sz * kz; tmz += kz * tdz; }
                axis = ea;
                t = te;
            }
            byte id = (byte) (info & 0xFF);
            if (id == AIR || id == GLASS)
                continue;
            if (opaque[id])
                return true;
            // leaves / glass: same texel test as march()
            double hx = ox + dx * t, hy = oy + dy * t, hz = oz + dz * t;
            int texX, texY;
            if (axis == 1) {
                texX = (int) tex16(hx * 16);
                texY = (int) tex16(hz * 16);
                if (dy < 0.0)
                    texY += 32;
            } else {
                texX = (int) tex16((hx + hz) * 16);
                texY = (int) tex16(hy * 16) + 16;
            }
            if ((atlas[texX + texY * 16 + id * 768] & 0xFFFFFF) != 0)
                return true;
        }
        return false;
    }

    /** Sub-cell index of (pb + h) at resolution G; wraps harmlessly past 2^59. */
    private static long cellIdx(long pb, double h, int G) {
        double f = Math.floor(h);
        return (pb + (long) f) * G + (long) Math.floor((h - f) * G);
    }

    /** Centre of sub-cell c, relative to the camera block pb. */
    private static double cellCentre(long c, long pb, int G) {
        return ((c - pb * G) + 0.5) / G;
    }

    private boolean inShadow(double hx, double hy, double hz, byte axis, byte sign, long fx, long fy, long fz, double t) {
        int G = SHADOW_GRID;
        double ox = hx, oy = hy, oz = hz;
        long key = 0;
        if (G > 0) {
            double fp = t * Math.max(xScale, yScale);
            while (G > 4 && G * fp * SHADOW_LOD > 1.0)
                G >>= 1;
            long cu, cv, nw;
            switch (axis) {
                case 0:
                    cu = cellIdx(pby, hy, G); cv = cellIdx(pbz, hz, G); nw = fx;
                    oy = cellCentre(cu, pby, G); oz = cellCentre(cv, pbz, G);
                    break;
                case 1:
                    cu = cellIdx(pbx, hx, G); cv = cellIdx(pbz, hz, G); nw = fy;
                    ox = cellCentre(cu, pbx, G); oz = cellCentre(cv, pbz, G);
                    break;
                default:
                    cu = cellIdx(pbx, hx, G); cv = cellIdx(pby, hy, G); nw = fz;
                    ox = cellCentre(cu, pbx, G); oy = cellCentre(cv, pby, G);
            }
            // world/stream/sun versions are handled by SHADOW.invalidate() in prepare()
            key = Cache.hash(cu, cv, nw, ((long) G << 4) ^ (axis << 1) ^ (sign > 0 ? 1L : 0L));
            int c = SHADOW.get(key);
            if (c >= 0)
                return c != 0;
        }
        double nx = axis == 0 ? sign : 0, ny = axis == 1 ? sign : 0, nz = axis == 2 ? sign : 0;
        shadowUnloaded = false;
        boolean s = occluded(ox + nx * EPS, oy + ny * EPS, oz + nz * EPS, slx, sly, slz, shadowDist);
        if (G > 0)
            SHADOW.commit(key, s ? 1 : 0, !shadowUnloaded);
        if (shadowUnloaded) shadowProvisional = true;
        return s;
    }

    private boolean march(double ox, double oy, double oz, double dx, double dy, double dz, double maxT, boolean primary, boolean center) {
        hUnloaded = false;
        final double tBase = 0;
        final double top = (double) (ceilY - pby);
        if (dy < 0 && oy >= top) {              // heading up from inside the terrain band: it can never hit anything past the ceiling
            double tUp = (oy - top) / -dy;
            if (tUp < maxT) maxT = tUp + 1e-6;
        }
        long rx = (long) Math.floor(ox), ry = (long) Math.floor(oy), rz = (long) Math.floor(oz);
        long bx = pbx + rx, by = pby + ry, bz = pbz + rz;
        int sx = dx > 0 ? 1 : dx < 0 ? -1 : 0;
        int sy = dy > 0 ? 1 : dy < 0 ? -1 : 0;
        int sz = dz > 0 ? 1 : dz < 0 ? -1 : 0;

        double tdx = sx == 0 ? INF : 1.0 / Math.abs(dx);
        double tdy = sy == 0 ? INF : 1.0 / Math.abs(dy);
        double tdz = sz == 0 ? INF : 1.0 / Math.abs(dz);
        double tmx = sx == 0 ? INF : (sx > 0 ? (double) (rx + 1) - ox : ox - rx) * tdx;
        double tmy = sy == 0 ? INF : (sy > 0 ? (double) (ry + 1) - oy : oy - ry) * tdy;
        double tmz = sz == 0 ? INF : (sz > 0 ? (double) (rz + 1) - oz : oz - rz) * tdz;
        boolean hoverPending = primary && center;
        boolean prevSolid = primary && specClip;
        for (int steps = (int) (3 * maxT) + 16; steps-- > 0;) {
            byte axis;
            double t;
            if (tmx < tmy) {
                if (tmx < tmz) { axis = 0; t = tmx; } else { axis = 2; t = tmz; }
            } else {
                if (tmy < tmz) { axis = 1; t = tmy; } else { axis = 2; t = tmz; }
            }
            if (t >= maxT)
                return false;
            switch (axis) {
                case 0: bx = sat(bx, sx); tmx += tdx; break;
                case 1: by = sat(by, sy); tmy += tdy; break;
                default: bz = sat(bz, sz); tmz += tdz; break;
            }
            int info;
            for (;;) {
                info = probe(bx, by, bz);
                if (info < 0) { hUnloaded = true; return false; }
                int lg = info >> 8, cid = info & 0xFF;
                if (cid == AIR || cid >= opaque.length || !opaque[cid]) prevSolid = false;
                // Air is skipped. Glass is skipped too when it is invisible to this ray (sky rays),
                // or when the ray is already inside glass (interior faces are never drawn).
                boolean skip = cid == AIR || (cid == GLASS && (!primary || glassBehind(bx, by, bz, axis, sx, sy, sz)));
                if (!skip || lg == 0)
                    break;
                // Air cube of side 2^lg: jump to where the ray leaves it.
                long S = 1L << lg, M = -S;
                long x0c = bx & M, y0c = by & M, z0c = bz & M;
                long nx = sx > 0 ? x0c + S - bx : sx < 0 ? bx - x0c + 1 : 0;
                long ny = sy > 0 ? y0c + S - by : sy < 0 ? by - y0c + 1 : 0;
                long nz = sz > 0 ? z0c + S - bz : sz < 0 ? bz - z0c + 1 : 0;
                double ex = sx == 0 ? INF : tmx + (nx - 1) * tdx;
                double ey = sy == 0 ? INF : tmy + (ny - 1) * tdy;
                double ez = sz == 0 ? INF : tmz + (nz - 1) * tdz;
                byte ea;
                double te;
                if (ex <= ey && ex <= ez) { ea = 0; te = ex; }
                else if (ey <= ez) { ea = 1; te = ey; }
                else { ea = 2; te = ez; }
                if (te >= maxT)
                    return false;
                long kx = ea == 0 ? nx : (sx == 0 ? 0 : crossed(tmx, tdx, te, nx - 1));
                long ky = ea == 1 ? ny : (sy == 0 ? 0 : crossed(tmy, tdy, te, ny - 1));
                long kz = ea == 2 ? nz : (sz == 0 ? 0 : crossed(tmz, tdz, te, nz - 1));
                if (kx != 0) { bx += sx * kx; tmx += kx * tdx; }
                if (ky != 0) { by += sy * ky; tmy += ky * tdy; }
                if (kz != 0) { bz += sz * kz; tmz += kz * tdz; }
                axis = ea;
                t = te;
            }
            byte id = (byte) (info & 0xFF);
            if (id == AIR || (id == GLASS && (!primary || glassBehind(bx, by, bz, axis, sx, sy, sz))))
                continue;
            if (primary && specClip && id < opaque.length && opaque[id]) {
                if (prevSolid) continue;
                prevSolid = true;
            } else {
                prevSolid = false;
            }
            double hx = ox + dx * t, hy = oy + dy * t, hz = oz + dz * t;
            int texX, texY;
            if (axis == 1) {
                texX = (int) tex16(hx * 16);
                texY = (int) tex16(hz * 16);
                if (dy < 0.0)
                    texY += 32;
            } else {
                texX = (int) tex16((hx + hz) * 16);
                texY = (int) tex16(hy * 16) + 16;
            }
            byte step = (byte) (axis == 0 ? sx : axis == 1 ? sy : sz);

            if (hoverPending) {
                hoverPending = false;
                if (t + tBase < reach) {
                    newHoverX = bx;
                    newHoverY = by;
                    newHoverZ = bz;
                    hoveredType = getType(id);
                    newDirX = axis == 0 ? -step : 0;
                    newDirY = axis == 1 ? -step : 0;
                    newDirZ = axis == 2 ? -step : 0;
                }
            }

            int raw = atlas[texX + texY * 16 + id * 768];
            boolean blockEdge = texX == 0 || (texY & 15) == 0 || texX == 15 || (texY & 15) == 15;
            boolean selectedEdge = primary && hl && !hideEverything && bx == hvX && by == hvY && bz == hvZ && blockEdge;
            // Draw the selection outline over transparent leaf texels too, so it stays a
            // continuous block-edge outline instead of tracing only the leaf texture.
            if ((raw & 0xFFFFFF) == 0 && !selectedEdge)
                continue; // Keep cutout transparency exact everywhere except the selection outline.
            int c;
            if (selectedEdge)
                c = 0xFFFFFF;
            else
                c = raw;
            final int bsg = breakStage;
            if (bsg >= 0 && !selectedEdge && bx == breakX && by == breakY && bz == breakZ)
                c = crackOverlay(c, texX, texY & 15, bsg);

            hT = t + tBase;
            hBx = bx;
            hBy = by;
            hBz = bz;
            hId = id;
            hAxis = axis;
            hSign = (byte) -step;
            hHx = hx;
            hHy = hy;
            hHz = hz;
            hR = (c >> 16 & 0xFF) / 255.0;
            hG = (c >> 8 & 0xFF) / 255.0;
            hB = (c & 0xFF) / 255.0;
            return true;
        }
        return false;
    }

    /** Per-frame fog setup: time-of-day tint for fog colors and the camera's own fog color. */
    static void prepareFog() {
        cave = Nexus.caveMix;
        if (cls) {
            fLR = fLG = fLB = 1;
        } else {
            double lv = 0.12 + 0.88 * Noises.smoothstep(-0.2, 0.35, -light.y);
            double m = Math.max(1e-3, Math.max(skyR, Math.max(skyG, skyB)));
            fLR = lv * (0.65 + 0.35 * skyR / m);
            fLG = lv * (0.65 + 0.35 * skyG / m);
            fLB = lv * (0.65 + 0.35 * skyB / m);
        }
        camFog.at(pbx, rpx, pby, rpy, pbz, rpz);
        fogCamR = camFog.r; fogCamG = camFog.g; fogCamB = camFog.b;
    }

    // Snapshot of the sponge sites around the renderer's current 1024x1024 column cell.
    // Built locally and assigned in one go, so a half-built list is never visible.
    private long pgx = Long.MIN_VALUE, pgz;
    private int pgVer = -1;
    private Nexus.MengerSite[] pSites = new Nexus.MengerSite[0];

    private boolean flatPorousLighting(long x, long y, long z) {
        final long gx = Math.floorDiv(x, (long) Nexus.MENGER_CELL), gz = Math.floorDiv(z, (long) Nexus.MENGER_CELL);
        if (gx != pgx || gz != pgz || pgVer != Nexus.worldVer) {
            Nexus.MengerSite[] tmp = new Nexus.MengerSite[9];
            int n = 0;
            for (long a = gx - 1; a <= gx + 1; a++)
                for (long b = gz - 1; b <= gz + 1; b++) {
                    Nexus.MengerSite s = Nexus.mengerSite(a, b);
                    if (s.valid) tmp[n++] = s;
                }
            pSites = Arrays.copyOf(tmp, n);
            pgx = gx; pgz = gz; pgVer = Nexus.worldVer;
        }
        for (Nexus.MengerSite s : pSites) {
            final long x0 = s.ax - s.size / 2, z0 = s.az - s.size / 2, topY = s.surface - s.size + 1;
            if (x >= x0 && x < x0 + s.size && z >= z0 && z < z0 + s.size && y >= topY && y <= s.surface)
                return true;
        }
        return false;
    }

    private void shadeClassic() {
        final double hx = hHx, hy = hHy, hz = hHz;
        final byte axis = hAxis, sign = hSign;

        fogAt(hx, hy, hz);

        final double ft = Math.min(1.0, hT * fog.dens / maxDist);

        if (ft < FOG_SKIP && flatPorousLighting(hBx, hBy, hBz)) {
            final double flat = 0.78 * (1.0 - ft);
            hR = hR * flat + fog.r * ft;
            hG = hG * flat + fog.g * ft;
            hB = hB * flat + fog.b * ft;
            return;
        }

        double shade = (0xFF - (axis + 2) % 3 * 50) / 255.0;
        shade *= 1.0 - ft;

        if (ft < FOG_SKIP
                && !fast
                && lightQ >= 1
                && AO_STRENGTH > 0.0
                && withinAORange(hx, hy, hz)
                && hId >= 0
                && hId < OPAQUE.length
                && OPAQUE[hId]) {

            final long fx = hBx + (axis == 0 ? sign : 0);
            final long fy = hBy + (axis == 1 ? sign : 0);
            final long fz = hBz + (axis == 2 ? sign : 0);

            shade *= faceAO(
                    hx, hy, hz, axis, fx, fy, fz,
                    AO_STRENGTH * 0.5
            );
        }

        hR = hR * shade + fog.r * ft;
        hG = hG * shade + fog.g * ft;
        hB = hB * shade + fog.b * ft;
    }

    private void shadeModern() {
        // the skylight rays overwrite the h* fields, so copy everything first
        final double hx = hHx, hy = hHy, hz = hHz, t = hT, cr = hR, cg = hG, cb = hB;
        final byte axis = hAxis, sign = hSign, id = hId;
        final boolean fastTile = fast;
        final int q = fastTile ? 0 : lightQ;
        fogAt(hx, hy, hz);
        final double ft = Math.min(1, t * fog.dens / maxDist);
        final double gl = GLOW[id];

        if (ft >= FOG_SKIP) { // almost pure fog: flat ambient light is indistinguishable here
            hR = cr * (ambR * 0.55 + gl) * (1 - ft) + fog.r * ft;
            hG = cg * (ambG * 0.55 + gl) * (1 - ft) + fog.g * ft;
            hB = cb * (ambB * 0.55 + gl) * (1 - ft) + fog.b * ft;
            return;
        }

        final long fx = hBx + (axis == 0 ? sign : 0), fy = hBy + (axis == 1 ? sign : 0), fz = hBz + (axis == 2 ? sign : 0);
        if (flatPorousLighting(hBx, hBy, hBz)) {
            // Flat, bright light: ambient plus a fixed share of the sun, faded out at night / underground.
            final double day = Noises.smoothstep(-0.1, 0.4, -ly) * (1.0 - cave);
            final double dim = 1.0 - 0.6 * cave;
            final double lr = ambR * dim + sunR * 0.55 * day;
            final double lg = ambG * dim + sunG * 0.55 * day;
            final double lb = ambB * dim + sunB * 0.55 * day;
            hR = cr * (lr + gl) * (1 - ft) + fog.r * ft;
            hG = cg * (lg + gl) * (1 - ft) + fog.g * ft;
            hB = cb * (lb + gl) * (1 - ft) + fog.b * ft;
            return;
        }

        double sky = 1, open = 1;
        // Ignore sky leakage in tall cave chambers while the camera is classified underground.
        if (cave > 0.5) { sky = 0; open = 0; }

        double sun = Math.max(0, sign * (axis == 0 ? lx : axis == 1 ? ly : lz));
        if (sun > 0.02) {
            if (fastTile) sun *= 0.6;                       // placeholder until this tile is refined
            else if (open < 0.05) sun = 0;                  // fully roofed over: no direct outside light
            else if (gpuSh >= 0 ? gpuSh == 1 : inShadow(hx, hy, hz, axis, sign, fx, fy, fz, t)) sun = 0;
        }

        double ao = 1.0;

        if (AO_STRENGTH > 0.0
                && q >= 1
                && id < OPAQUE.length
                && OPAQUE[id]
                && withinAORange(hx, hy, hz)) {

            ao = faceAO(
                    hx, hy, hz, axis, fx, fy, fz,
                    AO_STRENGTH
            );
        }

        final double enclosed = 1 - Noises.smoothstep(0.0, 0.85, sky);
        final double shade = Math.max(cave, 0.35 * enclosed);
        sky = Math.max(0.78 + (CAVE_SKY_MIN - 0.78) * shade, sky);
        double softAO = 1.0 - (1.0 - ao) * 0.55;
        double base = 0.18 + (CAVE_AMB_BASE - 0.18) * shade;
        double amb = (base + (1.0 - base) * sky) * softAO;
        double k = sun * 0.55 * (0.78 + 0.22 * softAO);
        double lamp = lanternEnabled && !classic ? (1 - sky) * Math.max(0, 1 - t / 18.0) * 0.7 : 0;

        double bR = 0, bG = 0, bB = 0;
        if (Nexus.blockLightingEnabled && q >= 1 && ft < LIGHT_FOG_SKIP) {
            if (gpuBl >= 0) unpackLight(gpuBl); else blockLightFace(hx, hy, hz, axis, sign, fx, fy, fz, t);
            bR = blR; bG = blG; bB = blB;
        }

        double lr = ambR * amb + sunR * k + lamp + bR;
        double lg = ambG * amb + sunG * k + lamp * 0.8 + bG;
        double lb = ambB * amb + sunB * k + lamp * 0.5 + bB;

        hR = cr * (lr + gl) * (1 - ft) + fog.r * ft;
        hG = cg * (lg + gl) * (1 - ft) + fog.g * ft;
        hB = cb * (lb + gl) * (1 - ft) + fog.b * ft;
    }

    private boolean solid(long x, long y, long z) {
        int p = probe(x, y, z);
        if (p < 0) { solidUnloaded = true; return false; }
        int id = p & 0xFF;
        return id < OPAQUE.length && OPAQUE[id];
    }

    private double faceAO(double hx, double hy, double hz, byte axis, long fx, long fy, long fz, double strength) {
        if (gpuAo >= 0) {
            final double s = Math.clamp(gpuAo, 0.02, 1.0);
            return strength == 1.0 ? s : Math.max(0.02, Math.pow(s, strength));
        }
        if (strength <= 0.0) return 1.0;

        final double u = axis == 0 ? hy : hx;
        final double v = axis == 2 ? hy : hz;
        final double fu = u - Math.floor(u);
        final double fv = v - Math.floor(v);
        final double sample = Math.clamp(aoAt(fx, fy, fz, axis, fu, fv), 0.02, 1.0);

        return strength == 1.0 ? sample : Math.max(0.02, Math.pow(sample, strength));
    }

    private boolean withinAORange(double x, double y, double z) {
        final double dx = x - px;
        final double dy = y - py;
        final double dz = z - pz;

        return dx * dx + dy * dy + dz * dz <= 262144.0;
    }

    private double aoAt(long x, long y, long z, byte a, double fu, double fv) {
        final long key = Cache.hash(x, y, z, 0xA0L | a);
        int p = AO.get(key);
        if (p < 0) {
            solidUnloaded = false;
            final int um, up, vm, vp;
            switch (a) {
                case 0:
                    um = solid(x, y - 1, z) ? 1 : 0; up = solid(x, y + 1, z) ? 1 : 0;
                    vm = solid(x, y, z - 1) ? 1 : 0; vp = solid(x, y, z + 1) ? 1 : 0;
                    break;
                case 1:
                    um = solid(x - 1, y, z) ? 1 : 0; up = solid(x + 1, y, z) ? 1 : 0;
                    vm = solid(x, y, z - 1) ? 1 : 0; vp = solid(x, y, z + 1) ? 1 : 0;
                    break;
                default:
                    um = solid(x - 1, y, z) ? 1 : 0; up = solid(x + 1, y, z) ? 1 : 0;
                    vm = solid(x, y - 1, z) ? 1 : 0; vp = solid(x, y + 1, z) ? 1 : 0;
                    break;
            }
            p = cornerAO(x, y, z, a, -1, -1, um, vm)
                    | cornerAO(x, y, z, a,  1, -1, up, vm) << 2
                    | cornerAO(x, y, z, a, -1,  1, um, vp) << 4
                    | cornerAO(x, y, z, a,  1,  1, up, vp) << 6;
            AO.commit(key, p, !solidUnloaded);
        }
        final int a00 = p & 3, a10 = (p >> 2) & 3, a01 = (p >> 4) & 3, a11 = (p >> 6) & 3;
        final double lo = a00 + (a10 - a00) * fu;
        final double hi = a01 + (a11 - a01) * fu;
        return (lo + (hi - lo) * fv) / 3.0;
    }

    private int cornerAO(long x, long y, long z, byte axis, int i, int j, int s1, int s2) {
        if (s1 == 1 && s2 == 1) {
            return 0;
        }

        final boolean c = switch (axis) {
            case 0 -> solid(x, y + i, z + j);
            case 1 -> solid(x + i, y, z + j);
            default -> solid(x + i, y + j, z);
        };

        return 3 - (s1 + s2 + (c ? 1 : 0));
    }

    private static final double[][] SKY_OFFSETS = { { 0, 0, 1 } }; // {dx, dz, weight}
    private static final Cache SKY = new Cache(1 << 17), SHADOW = new Cache(1 << 17), AO = new Cache(1 << 18);
    private static int cacheWorld = -1, cacheStream = -1;
    private boolean solidUnloaded; // set by solid() when a probe hit an unloaded chunk

    private int skyRay(long cx, long fy, long cz) {
        final long key = Cache.hash(cx, fy, cz, 13L);
        int p = SKY.get(key);
        if (p >= 0) return p;
        boolean blocked = march((cx - pbx) + 0.5, (fy - pby) + 0.5, (cz - pbz) + 0.5, 0, -1, 0, SKY_RAY, false, false);
        if (blocked) p = (int) Math.round(Math.min(1, hT / 24.0) * 0.5 * 250);
        else if (hUnloaded && cave > 0.5) p = 125;
        else p = 255;
        if (hUnloaded) skyUnloaded = true;
        SKY.commit(key, p, !hUnloaded);
        return p;
    }

    private void skyLight(long fx, long fy, long fz) {
        final long key = Cache.hash(fx, fy, fz, 0x51L), key2 = Cache.hash(fx, fy, fz, 0x52L);
        int c = SKY.get(key), o = SKY.get(key2);
        if (c >= 0 && o >= 0) {
            skyOpen = o / 255.0;
            return;
        }
        double total = 0, wsum = 0, openW = 0;
        skyUnloaded = false;
        for (double[] off : SKY_OFFSETS) {
            long cx = fx + (long) off[0], cz = fz + (long) off[1];
            double w = off[2];
            if (w != 2 && solid(cx, fy, cz)) continue;
            int p = skyRay(cx, fy, cz);
            wsum += w;
            if (p == 255) { total += w; openW += w; } else total += w * p / 250.0;
        }
        int q = (int) Math.round(total / wsum * 255);
        skyOpen = openW / wsum;
        boolean done = !skyUnloaded;
        SKY.commit(key, q, done);
        SKY.commit(key2, (int) Math.round(skyOpen * 255), done);
    }

    /** fog.at() for a hit; neighbouring pixels landing in the same quarter-block reuse the result. */
    private void fogAt(double hx, double hy, double hz) {
        long qx = cellIdx(pbx, hx, 4), qy = cellIdx(pby, hy, 4), qz = cellIdx(pbz, hz, 4);
        if (qx == fqx && qy == fqy && qz == fqz && fogSeen == fogStamp)
            return;
        fog.at(pbx, hx, pby, hy, pbz, hz);
        fqx = qx; fqy = qy; fqz = qz; fogSeen = fogStamp;
    }

    // ---- per-texel block light ----
    static final double TEXEL_LOD = 1.0;            // texel cell ~ this fraction of a pixel footprint (higher = coarser/faster)
    static final double TEXEL_OFFSET = 1.0 / 32;    // sample sits half a texel in front of the face
    static final int EMIT_MAX = 96, BUCKET_SHIFT = 3, ACC = 256;
    private static final int[] GATHER_K = { 0, 2, 3, 4 };   // exact voxels, then 4/8/16-block clusters until <= EMIT_MAX
    private static final double[] EMPTY_D = new double[0];

    private static final class EmitList { long ox, oy, oz; int n, epoch; double[] d = EMPTY_D; boolean valid; }

    static final int SHARED_SLOTS = 4096;
    /** Immutable, epoch-stamped lists shared by every render thread. */
    private static final AtomicReferenceArray<EmitList> SHARED = new AtomicReferenceArray<>(SHARED_SLOTS);
    static int emitEpoch = 1;                                  // bumped in prepare() when world/stream/light versions move
    private static int emitWorld = -1, emitStream = -1, emitLight = -1;
    private static final double LIGHT_FOG_SKIP = 0.92;         // faces fogged beyond this skip block light entirely
    private final EmitList scratch = new EmitList();           // per-thread build buffer; also holds uncacheable (unloaded-chunk) results
    private EmitList lastBucket;
    private final Octree.GlowSink sink = this::addGlowBox;
    private final long[] accKey = new long[ACC];
    private final double[] accW = new double[ACC], accX = new double[ACC], accY = new double[ACC], accZ = new double[ACC],
            accR = new double[ACC], accG = new double[ACC], accB = new double[ACC];
    private final int[] accUsed = new int[EMIT_MAX];
    private int accCount, gk;
    private long accOx, accOy, accOz;
    private boolean accOverflow;

    private void accReset() {
        for (int j = 0; j < accCount; j++) accKey[accUsed[j]] = 0;
        accCount = 0; accOverflow = false;
    }

    private void accAdd(long key, double w, double px, double py, double pz, double[] tint) {
        if (key == 0) key = 1;
        int i = Long.hashCode(key) & (ACC - 1);
        for (;;) {
            if (accKey[i] == 0) {
                if (accCount >= EMIT_MAX) { accOverflow = true; return; }
                accKey[i] = key; accUsed[accCount++] = i;
                accW[i] = accX[i] = accY[i] = accZ[i] = accR[i] = accG[i] = accB[i] = 0;
                break;
            }
            if (accKey[i] == key) break;
            i = (i + 1) & (ACC - 1);
        }
        accW[i] += w; accX[i] += w * px; accY[i] += w * py; accZ[i] += w * pz;
        accR[i] += w * tint[0]; accG[i] += w * tint[1]; accB[i] += w * tint[2];
    }

    /** Fills e for its bucket origin. e.valid is false if an unloaded chunk was touched (result must not be cached). */
    private void gatherEmitters(EmitList e) {
        accOx = e.ox; accOy = e.oy; accOz = e.oz;
        final long x0 = e.ox - LIGHT_R - 1, y0 = e.oy - LIGHT_R - 1, z0 = e.oz - LIGHT_R - 1;
        final long x1 = e.ox + 8 + LIGHT_R, y1 = e.oy + 8 + LIGHT_R, z1 = e.oz + 8 + LIGHT_R;
        boolean unloaded = false;
        for (int k : GATHER_K) {
            accReset(); gk = k; unloaded = false;
            scan:
            for (long cz = z0 >> SHIFT; cz <= z1 >> SHIFT; cz++)
                for (long cy = y0 >> SHIFT; cy <= y1 >> SHIFT; cy++)
                    for (long cx = x0 >> SHIFT; cx <= x1 >> SHIFT; cx++) {
                        Octree c = world.chunk(cx, cy, cz);
                        if (c == World.UNLOADED) { unloaded = true; continue; }
                        if (c == null || !c.mayGlow()) continue;
                        c.forEachGlow(cx << SHIFT, cy << SHIFT, cz << SHIFT, x0, y0, z0, x1, y1, z1, sink);
                        if (accOverflow) break scan;
                    }
            if (!accOverflow) break;
        }
        final int n = accCount;
        if (e.d.length < n * 6) e.d = new double[n * 6];
        for (int j = 0; j < n; j++) {
            final int i = accUsed[j], o = j * 6;
            final double inv = 1.0 / accW[i];
            e.d[o] = accX[i] * inv; e.d[o + 1] = accY[i] * inv; e.d[o + 2] = accZ[i] * inv;
            e.d[o + 3] = accR[i]; e.d[o + 4] = accG[i]; e.d[o + 5] = accB[i];
        }
        e.n = n;
        e.valid = !unloaded;
        accReset();
    }

    /** True if the box [ax,bx) x [ay,by) x [az,bz) cannot reach any point of the current bucket. */
    private boolean farFromBucket(long ax, long ay, long az, long bx, long by, long bz) {
        final long dx = Math.max(0, Math.max(ax - (accOx + 8), accOx - bx));
        final long dy = Math.max(0, Math.max(ay - (accOy + 8), accOy - by));
        final long dz = Math.max(0, Math.max(az - (accOz + 8), accOz - bz));
        return dx * dx + dy * dy + dz * dz >= (long) LIGHT_R * LIGHT_R;
    }

    private void addGlowBox(int id, long x0, long y0, long z0, long x1, long y1, long z1) {
        if (accOverflow || farFromBucket(x0, y0, z0, x1 + 1, y1 + 1, z1 + 1)) return;
        final long vol = (x1 - x0 + 1) * (y1 - y0 + 1) * (z1 - z0 + 1);
        final int k = (gk < 2 && vol > 8) ? 2 : gk;
        final long m = (1L << k) - 1;
        final double unit = GLOW[id] * BLOCK_LIGHT_GAIN;
        final double[] tint = GLOW_TINT[id];
        for (long cz = z0 >> k; cz <= z1 >> k; cz++) {
            final long lz0 = Math.max(z0, cz << k), lz1 = Math.min(z1, (cz << k) + m);
            for (long cy = y0 >> k; cy <= y1 >> k; cy++) {
                final long ly0 = Math.max(y0, cy << k), ly1 = Math.min(y1, (cy << k) + m);
                for (long cx = x0 >> k; cx <= x1 >> k; cx++) {
                    final long lx0 = Math.max(x0, cx << k), lx1 = Math.min(x1, (cx << k) + m);
                    if (farFromBucket(lx0, ly0, lz0, lx1 + 1, ly1 + 1, lz1 + 1)) continue;
                    final double w = (double) ((lx1 - lx0 + 1) * (ly1 - ly0 + 1) * (lz1 - lz0 + 1)) * unit;
                    accAdd(Cache.hash(cx, cy, cz, k), w,
                            (lx0 + lx1 + 1) * 0.5 - accOx, (ly0 + ly1 + 1) * 0.5 - accOy, (lz0 + lz1 + 1) * 0.5 - accOz, tint);
                    if (accOverflow) return;
                }
            }
        }
    }

    /** Cached emitter list for the 8^3 bucket containing world voxel (wx, wy, wz). Built once, shared by all threads. */
    private EmitList emittersFor(long wx, long wy, long wz) {
        final long bx = wx >> BUCKET_SHIFT, by = wy >> BUCKET_SHIFT, bz = wz >> BUCKET_SHIFT;
        final long ox = bx << BUCKET_SHIFT, oy = by << BUCKET_SHIFT, oz = bz << BUCKET_SHIFT;
        final int epoch = emitEpoch;
        EmitList e = lastBucket;
        if (e != null && e.valid && e.epoch == epoch && e.ox == ox && e.oy == oy && e.oz == oz) return e;
        final int slot = (int) (Cache.hash(bx, by, bz, 0xE1L) >>> 24) & (SHARED_SLOTS - 1);
        e = SHARED.get(slot);
        if (e != null && e.epoch == epoch && e.ox == ox && e.oy == oy && e.oz == oz) return lastBucket = e;

        scratch.ox = ox; scratch.oy = oy; scratch.oz = oz;
        gatherEmitters(scratch);
        if (!scratch.valid) return lastBucket = scratch;   // touched an unloaded chunk: use it now, never publish it

        final EmitList f = new EmitList();
        f.ox = ox; f.oy = oy; f.oz = oz; f.n = scratch.n; f.epoch = epoch; f.valid = true;
        f.d = scratch.n == 0 ? EMPTY_D : Arrays.copyOf(scratch.d, scratch.n * 6);
        SHARED.set(slot, f);                               // volatile publish: readers see a fully built list
        return lastBucket = f;
    }

    /** Falloff shape: 1.0 = linear, 2.0 = squared (gradual, closer to real light). Only 1.0 and 2.0 are supported. */
    static final boolean FALLOFF_SQUARED = true;

    /** t = distance / LIGHT_R in [0, 1). Returns 1 at the emitter, 0 at the edge of its reach. */
    private static double falloff(double t) {
        final double u = 1.0 - t;
        return FALLOFF_SQUARED ? u * u : u;
    }

    private void sumEmitters(EmitList e, double qx, double qy, double qz) {
        final double[] d = e.d;
        final double R2 = (double) LIGHT_R * LIGHT_R, invR = 1.0 / LIGHT_R;
        double sr = 0, sg = 0, sb = 0;
        for (int i = 0, end = e.n * 6; i < end; i += 6) {
            final double dx = d[i] - qx, dy = d[i + 1] - qy, dz = d[i + 2] - qz;
            final double q = dx * dx + dy * dy + dz * dz;
            if (q >= R2) continue;
            final double w = falloff(Math.sqrt(q) * invR);
            sr += w * d[i + 3]; sg += w * d[i + 4]; sb += w * d[i + 5];
        }
        final double peak = Math.max(sr, Math.max(sg, sb));
        if (peak > BLOCK_LIGHT_MAX) { final double k = BLOCK_LIGHT_MAX / peak; sr *= k; sg *= k; sb *= k; }
        blR = sr; blG = sg; blB = sb;
    }

    private void unpackLight(int v) {
        final double u = BLOCK_LIGHT_MAX / 1023.0;
        blR = (v & 1023) * u; blG = ((v >> 10) & 1023) * u; blB = ((v >> 20) & 1023) * u;
    }

    private void storeLight(int slot, long key) {
        if (lightProvisional) return;
        final double inv = 1023.0 / BLOCK_LIGHT_MAX;
        lVal[slot] = (int) Math.round(blR * inv) | (int) Math.round(blG * inv) << 10 | (int) Math.round(blB * inv) << 20;
        lKey[slot] = key;
    }

    /** Light at one lit texel of a face. (hx,hy,hz) = hit point relative to the camera block; (fx,fy,fz) = voxel in front of the face. */
    private void blockLightFace(double hx, double hy, double hz, byte axis, byte sign, long fx, long fy, long fz, double t) {
        blR = blG = blB = 0;
        if (t >= LIGHT_NEAR) { // far: cached 2- or 4-block cells, sampled at the cell centre
            final int s = t < LIGHT_FAR ? 1 : 2, half = (1 << s) >> 1;
            final long qx = fx >> s, qy = fy >> s, qz = fz >> s, ox = qx << s, oy = qy << s, oz = qz << s;
            final EmitList e = emittersFor(ox + half, oy + half, oz + half);
            lightProvisional = !e.valid;
            if (e.n == 0) return;
            final long key = Cache.hash(qx, qy, qz, 0x100L + s);
            final int slot = (int) (key >>> 20) & (LCACHE - 1);
            if (lKey[slot] == key) { unpackLight(lVal[slot]); return; }
            sumEmitters(e, ox - e.ox + half, oy - e.oy + half, oz - e.oz + half);
            storeLight(slot, key);
            return;
        }
        final EmitList e = emittersFor(fx, fy, fz); // the sample always lies inside the front voxel
        lightProvisional = !e.valid;
        if (e.n == 0) return;                       // the common case: nothing glows nearby
        int G = Nexus.blockLightDensity;
        final double fp = t * Math.max(xScale, yScale);
        while (G > 1 && G * fp * TEXEL_LOD > 1.0) G >>= 1;
        final long cu, cv, nw;
        final double px, py, pz;
        final double off = sign * TEXEL_OFFSET;
        switch (axis) {
            case 0:
                cu = cellIdx(pby, hy, G); cv = cellIdx(pbz, hz, G); nw = fx;
                px = (fx + (sign < 0 ? 1 : 0) - pbx) + off; py = cellCentre(cu, pby, G); pz = cellCentre(cv, pbz, G);
                break;
            case 1:
                cu = cellIdx(pbx, hx, G); cv = cellIdx(pbz, hz, G); nw = fy;
                px = cellCentre(cu, pbx, G); py = (fy + (sign < 0 ? 1 : 0) - pby) + off; pz = cellCentre(cv, pbz, G);
                break;
            default:
                cu = cellIdx(pbx, hx, G); cv = cellIdx(pby, hy, G); nw = fz;
                px = cellCentre(cu, pbx, G); py = cellCentre(cv, pby, G); pz = (fz + (sign < 0 ? 1 : 0) - pbz) + off;
        }
        final long key = Cache.hash(cu, cv, nw, ((long) G << 4) ^ (axis << 1) ^ (sign > 0 ? 1L : 0L) ^ 0x4000L);
        final int slot = (int) (key >>> 20) & (LCACHE - 1);
        if (lKey[slot] == key) { unpackLight(lVal[slot]); return; }
        sumEmitters(e, (pbx - e.ox) + px, (pby - e.oy) + py, (pbz - e.oz) + pz);
        storeLight(slot, key);
    }

    /** Light at the centre of a voxel (used for particles). */
    private void blockLightVoxel(long bx, long by, long bz) {
        blR = blG = blB = 0;
        final EmitList e = emittersFor(bx, by, bz);
        lightProvisional = !e.valid;
        if (e.n == 0) return;
        sumEmitters(e, bx - e.ox + 0.5, by - e.oy + 0.5, bz - e.oz + 0.5);
    }
}
