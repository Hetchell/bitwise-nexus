package bitwise.terraingen;

import bitwise.GpuTracer;
import bitwise.noise.Noises;

import static bitwise.Nexus.*;

public class Caves {
	
	 // Cave tuning
    public static final int CAVE_STEP = 4;
    public static final int CAVE_N = Terrain.SIZE / CAVE_STEP + 1;
    static final double CAVE_W = 0.195, CAVE_XZ = 1 / 40.0, CAVE_Y = 1 / 56.0;
    // Extra noise-field thickness for magma cave walls; ~20 blocks at the cave noise scale.
    private static final double MAGMA_WALL_THICKNESS = 0.5;
    private static final double CAVE_SURFACE_Y = 160;
    private static final double CAVE_FULL_DENSITY_Y = 1000;
    private static final double CAVE_SURFACE_WIDTH = 0.05;
    public static final ThreadLocal<float[]> GEN_G = ThreadLocal.withInitial(() -> new float[CAVE_N * (CAVE_N + 2) * CAVE_N]);
    public static final ThreadLocal<double[]> GEN_LIFT = ThreadLocal.withInitial(() -> new double[CAVE_N * CAVE_N]);
    public static final ThreadLocal<float[]> GEN_COL = ThreadLocal.withInitial(() -> new float[CAVE_N + 2]);
    private static final ThreadLocal<float[][]> CAVE_G = ThreadLocal.withInitial(() -> new float[2][CAVE_N * CAVE_N * CAVE_N]);
    private static final double MOSS_Y0 = 192, MOSS_Y1 = 256, MOSS_Y2 = 512, MOSS_Y3 = 768, MOSS_K = 2;
    private static final byte[] ORES        = { COAL_ORE, COPPER_ORE, IRON_ORE, GRAVEL, COAL, COPPER, IRON, RUBY, SAPPHIRE, AMETHYST, EMERALD, GOLD, GOLD_ORE, DIAMOND, TANZANITE, RHODONITE, QUARTZ, TOPAZ };
    private static final byte[] ORE_HOST    = { STONE, STONE, STONE, STONE, SLATE, SLATE, SLATE, MAGMA, MAGMA, MAGMA, MOSS, SLATE, STONE, MAGMA, MAGMA, MAGMA, MAGMA, MAGMA };
    private static final int[] ORE_PERCENT  = { 70, 45, 40, 25, 10, 6, 6, 2, 2, 2, 5, 5, 10, 4, 3, 3, 4, 3 };
    private static final double[] ORE_R_MIN = { 1.5, 1.5, 1.5, 2.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 0.8, 1.0, 1.0, 0.8, 1.0 };
    private static final double[] ORE_R_MAX = { 3.0, 2.5, 2.5, 2.5, 2.0, 1.8, 1.8, 1.6, 1.6, 1.6, 1.0, 1.8, 1.8, 1.4, 1.6, 1.6, 1.4, 1.6 };
    private static final double LAYER1 = 128, LAYER2 = 1024, LAYER_BLEND = 8;
    // layer1 / layer2 never leave these ranges (see layer1 and layer2)
    private static final double L1_MIN = LAYER1 - 60, L1_MAX = LAYER1 + 60, L2_MIN = LAYER2 - 250, L2_MAX = LAYER2 + 250;
    
    static void fillCaveGrids(float[] ga, float[] gb, long baseX, long baseY, long baseZ) {
        if (GpuTracer.caveGrids(ga, gb, baseX, baseY, baseZ)) return;
        caveGridsCpu(ga, gb, baseX, baseY, baseZ);
    }

    public static void caveGridsCpu(float[] ga, float[] gb, long baseX, long baseY, long baseZ) {
        final int n = CAVE_N, step = CAVE_STEP, nn = n * n;
        for (int gz = 0; gz < n; gz++)
            for (int gy = 0; gy < n; gy++)
                for (int gx = 0; gx < n; gx++) {
                    double wx = (baseX + gx * step) * CAVE_XZ;
                    double wy = (baseY + gy * step) * CAVE_Y;
                    double wz = (baseZ + gz * step) * CAVE_XZ;
                    int i = gz * nn + gy * n + gx;
                    ga[i] = (float) (Noises.noise3(wx, wy, wz, 0x2A) * 2 - 1);
                    gb[i] = (float) (Noises.noise3(wx, wy, wz, 0x6B) * 2 - 1);
                }
    }
    
    public static byte uniformLayer(double depTop, double depBot) {
        if (depBot <= L1_MIN - LAYER_BLEND) return STONE;
        if (depTop >= L1_MAX + LAYER_BLEND && depBot <= L2_MIN - LAYER_BLEND) return SLATE;
        if (depTop >= L2_MAX + LAYER_BLEND) return MAGMA;
        return AIR; // crosses a (ragged) boundary: do it voxel by voxel
    }

    // Cave biomes (moss already existed; the other three are new)
    public static final int CB_NONE = 0, CB_MOSS = 1, CB_SNOW = 2, CB_OBSIDIAN = 3, CB_CRYSTAL = 4, CB_BASALT = 5;
    public static final int[] CB_ORDER = { CB_CRYSTAL, CB_OBSIDIAN, CB_BASALT, CB_SNOW, CB_MOSS }; // priority
    public static final byte[] CB_BLOCK = { AIR, MOSS, SNOW, OBSIDIAN, ASH, BASALT };
    public static final double BASIN_MAX_Y = 700, CRYSTAL_MAX_Y = 5000, OBSIDIAN_MAX_Y = 10000, BASALT_MAX_Y = 20000;

    private static double mossBand(double y) {
        return Noises.smoothstep(MOSS_Y0, MOSS_Y1, y) * (1 - Noises.smoothstep(MOSS_Y2, MOSS_Y3, y));
    }

    private static boolean inMagma(double wx, double y, double wz) {
        return !(y - TBASE > layer2(wx, wz) + LAYER_BLEND);
    }

    /** Hard on/off zone: no smoothstep, so edges are sharp. Magma layer only, and never deeper than maxY. */
    private static double hardZone(double wx, double cy, double wz, int seed, double scale, double threshold, double maxY) {
        if (cy > maxY || inMagma(wx, cy, wz))
            return 0;
        // Hard biome boundary: every sample is either fully inside or fully outside.
        double n = Noises.noise3(wx / scale, cy / (scale * 0.6), wz / scale, seed);
        return n >= threshold ? 1.0 : 0.0;
    }

    /** 0 = not in this biome, up to 1 = fully inside. wx/wz are cell origins, cy the cell centre. */
    private static double zoneWeight(int biome, double wx, double cy, double wz) {
        switch (biome) {
            case CB_MOSS: {
                double band = mossBand(cy);
                return band <= 0 ? 0 : band * Noises.smoothstep(0.6, 0.78, Noises.noise3(wx / 220.0, cy / 90.0, wz / 220.0, 0x4D));
            }
            case CB_SNOW: {
                double band = mossBand(cy); // same Y range as moss
                if (band <= 0) return 0;
                // Feather the snow-biome edge so fog does not pop at the 1.4 threshold.
                double snowRegion = Noises.smoothstep(1.36, 1.44, Noises.noise(wx / 512.0, wz / 512.0));
                return band * snowRegion * Noises.smoothstep(0.5, 0.7, Noises.noise3(wx / 160.0, cy / 90.0, wz / 160.0, 0x4E));
            }
            case CB_OBSIDIAN: return hardZone(wx, cy, wz, 0x4F, 80.0, 0.78, OBSIDIAN_MAX_Y); // rarer
            case CB_CRYSTAL:  return hardZone(wx, cy, wz, 0x50, 135.0, 0.76, CRYSTAL_MAX_Y); // slightly broader crystal-cave regions
            case CB_BASALT:  return hardZone(wx, cy, wz, 0x51, 96.0, 0.84, BASALT_MAX_Y); // very rare magma caves
        }
        return 0;
    }

    /** Fog biome weight sampled at voxel centres, not the coarser cave-carving grid.
     * Keeping the noise continuous here avoids visible 4x4x4 "sections" in fog.
     */
    public static double zoneAt(int biome, long x, long y, long z) {
        return zoneWeight(biome, x + 0.5, y + 0.5, z + 0.5);
    }

    /** Crystal growth is restricted to the interior of a crystal region, away from its hard border. */
    public static boolean deepCrystalZone(long x, long y, long z) {
        double wx = x + 0.5, cy = y + 0.5, wz = z + 0.5;
        if (cy > CRYSTAL_MAX_Y || inMagma(wx, cy, wz))
            return false;
        return Noises.noise3(wx / 135.0, cy / (135.0 * 0.6), wz / 135.0, 0x50) >= 0.84;
    }

    private static boolean replaceable(int biome, byte cur) {
        if (biome >= CB_OBSIDIAN)
            return cur == MAGMA; // obsidian/crystal only ever replace magma
        return cur == STONE || cur == SLATE || cur == DIRT; // never the surface biome layer
    }

    /** Stone/slate boundary depth for this column. */
    public static double layer1(double wx, double wz) {
        return LAYER1 + (Noises.noise3(wx / 70.0, 0, wz / 70.0, 0x5A) - 0.5) * 96 + (Noises.noise3(wx / 20.0, 0, wz / 20.0, 0x5C) - 0.5) * 24;
    }

    /** Slate/magma boundary depth for this column. */
    public static double layer2(double wx, double wz) {
        return LAYER2 + (Noises.noise3(wx / 200.0, 0, wz / 200.0, 0x5B) - 0.5) * 500;
    }

    public static byte layerBlock(double dep, double b1, double b2, int wx, int wy, int wz) {
        double d1 = dep - b1;
        if (d1 <= -LAYER_BLEND)
            return STONE;
        if (d1 < LAYER_BLEND) // ragged stone/slate edge
            return Noises.hash3(wx, wy, wz, 0x71A) < (d1 + LAYER_BLEND) / (2 * LAYER_BLEND) ? SLATE : STONE;
        double d2 = dep - b2;
        if (d2 <= -LAYER_BLEND)
            return SLATE;
        if (d2 < LAYER_BLEND) // ragged slate/magma edge
            return Noises.hash3(wx, wy, wz, 0x71B) < (d2 + LAYER_BLEND) / (2 * LAYER_BLEND) ? MAGMA : SLATE;
        return MAGMA;
    }

    private static double tri(float[] g, int i, double fx, double fy, double fz) {
        int nn = 289;
        double c00 = g[i] + fx * (g[i + 1] - g[i]);
        double c10 = g[i + 17] + fx * (g[i + 17 + 1] - g[i + 17]);
        double c01 = g[i + nn] + fx * (g[i + nn + 1] - g[i + nn]);
        double c11 = g[i + nn + 17] + fx * (g[i + nn + 17 + 1] - g[i + nn + 17]);
        double c0 = c00 + fy * (c10 - c00), c1 = c01 + fy * (c11 - c01);
        return c0 + fz * (c1 - c0);
    }

    private static boolean isMossZone(long wx, long wy, long wz) {
        long step = CAVE_STEP;

        long cellX = Math.floorDiv(wx, step) * step;
        long cellY0 = Math.floorDiv(wy, step) * step;
        long cellZ = Math.floorDiv(wz, step) * step;

        double cellY = cellY0 + step / 2.0;

        double band = Noises.smoothstep(MOSS_Y0, MOSS_Y1, cellY) * (1.0 - Noises.smoothstep(MOSS_Y2, MOSS_Y3, cellY));

        if (band <= 0.0) {
            return false;
        }

        double cellMoss = band * Noises.smoothstep(0.6, 0.78, Noises.noise3(cellX / 220.0, cellY / 90.0, cellZ / 220.0, 0x4D));

        return cellMoss > 0.1 + 0.4 * Noises.hash3((int) wx, (int) wy, (int) wz, 0x4D);
    }

    public static void placeOres(byte[] data, long cx, long cy, long cz) {
        final long baseX = cx * SIZE, baseY = cy * SIZE, baseZ = cz * SIZE;
        // Skip ore families whose host block does not occur in this chunk.
        // This one linear scan can avoid all blob work in empty/upper chunks.
        boolean[] hostPresent = new boolean[BLOCK_COUNT];
        for (byte block : data) hostPresent[block & 0xFF] = true;
        final int CELL = 16, PAD = 4; // PAD must exceed the largest blob radius
        long gx0 = Math.floorDiv(baseX - PAD, (long) CELL), gx1 = Math.floorDiv(baseX + SIZE - 1 + PAD, (long) CELL);
        long gy0 = Math.floorDiv(baseY - PAD, (long) CELL), gy1 = Math.floorDiv(baseY + SIZE - 1 + PAD, (long) CELL);
        long gz0 = Math.floorDiv(baseZ - PAD, (long) CELL), gz1 = Math.floorDiv(baseZ + SIZE - 1 + PAD, (long) CELL);

        for (int t = 0; t < ORES.length; t++) {
            if (!hostPresent[ORE_HOST[t] & 0xFF]) continue;
            final int seed = 0x300 + t * 8;
            for (long gx = gx0; gx <= gx1; gx++)
                for (long gy = gy0; gy <= gy1; gy++)
                    for (long gz = gz0; gz <= gz1; gz++) {
                        int ix = (int) gx, iy = (int) gy, iz = (int) gz;
                        if (Noises.hash3(ix, iy, iz, seed) * 100 >= ORE_PERCENT[t])
                            continue;
                        double ox = (gx + Noises.hash3(ix, iy, iz, seed + 1)) * CELL;
                        double oy = (gy + Noises.hash3(ix, iy, iz, seed + 2)) * CELL;
                        double oz = (gz + Noises.hash3(ix, iy, iz, seed + 3)) * CELL;
                        double rad = ORE_R_MIN[t] + (ORE_R_MAX[t] - ORE_R_MIN[t]) * Noises.hash3(ix, iy, iz, seed + 4);
                        double r2 = rad * rad;

                        long x0 = Math.max(baseX, (long) Math.floor(ox - rad)), x1 = Math.min(baseX + SIZE - 1, (long) Math.ceil(ox + rad));
                        long y0 = Math.max(baseY, (long) Math.floor(oy - rad)), y1 = Math.min(baseY + SIZE - 1, (long) Math.ceil(oy + rad));
                        long z0 = Math.max(baseZ, (long) Math.floor(oz - rad)), z1 = Math.min(baseZ + SIZE - 1, (long) Math.ceil(oz + rad));

                        for (long x = x0; x <= x1; x++)
                            for (long y = y0; y <= y1; y++)
                                for (long z = z0; z <= z1; z++) {
                                    double dx = x + 0.5 - ox, dy = y + 0.5 - oy, dz = z + 0.5 - oz;
                                    double d2 = dx * dx + dy * dy + dz * dz;
                                    if (d2 > r2)
                                        continue;
                                    if (d2 > r2 * 0.5 && Noises.hash3((int) x, (int) y, (int) z, seed + 5) < 0.4)
                                        continue; // ragged edges
                                    int idx = (int) (x - baseX) | ((int) (y - baseY) << SHIFT) | ((int) (z - baseZ) << (2 * SHIFT));
                                    if (data[idx] != ORE_HOST[t])
                                        continue;

                                    if (ORES[t] == GOLD_ORE) {
                                        double depth = y - TBASE;
                                        double boundary = layer1(x, z);
                                        if (depth < boundary - 64 || depth >= boundary - LAYER_BLEND)
                                            continue;
                                    }

                                    if (ORE_HOST[t] != MOSS && isMossZone(x, y, z))
                                        continue;

                                    data[idx] = ORES[t];
                                }
                    }
        }
    }

    public static void carveCaves(byte[] data, long cx, long cy, long cz) {
        long baseX = cx * SIZE, baseY = cy * SIZE, baseZ = cz * SIZE;

        final int n = CAVE_N;
        final int step = CAVE_STEP;
        final int nn = n * n;

        float[][] bufs = CAVE_G.get();
        float[] ga = bufs[0], gb = bufs[1];

        fillCaveGrids(ga, gb, baseX, baseY, baseZ);

        int cells = SIZE / step;

        int[] off = {
                0, 1, n, n + 1,
                nn, nn + 1, nn + n, nn + n + 1
        };

        for (int kz = 0; kz < cells; kz++)
            for (int ky = 0; ky < cells; ky++)
                for (int kx = 0; kx < cells; kx++) {
                    int i = kz * nn + ky * n + kx;

                    float amin = Float.MAX_VALUE;
                    float amax = -Float.MAX_VALUE;
                    float bmin = Float.MAX_VALUE;
                    float bmax = -Float.MAX_VALUE;

                    for (int o : off) {
                        float a = ga[i + o];
                        float b = gb[i + o];

                        if (a < amin) amin = a;
                        if (a > amax) amax = a;
                        if (b < bmin) bmin = b;
                        if (b > bmax) bmax = b;
                    }

                    long cwx = baseX + kx * step, cwy = baseY + ky * step, cwz = baseZ + kz * step;
                    double cellY = cwy + step / 2.0;

                    // widest possible shell, so the early-out is valid for every biome
                    double lim = CAVE_W + MAGMA_WALL_THICKNESS;
                    if (amin > lim || amax < -lim || bmin > lim || bmax < -lim)
                        continue;

                    int biome = CB_NONE;
                    double cellMoss = 0; // "zone weight" for whichever biome won
                    for (int b : CB_ORDER) {
                        cellMoss = zoneWeight(b, cwx, cellY, cwz);
                        if (cellMoss > 0) { biome = b; break; }
                    }
                    boolean magmaCave = biome == CB_OBSIDIAN || biome == CB_CRYSTAL || biome == CB_BASALT;
                    double shellMul = 1 + (MOSS_K - 1) * cellMoss;

                    for (int lz = 0; lz < step; lz++)
                        for (int ly = 0; ly < step; ly++)
                            for (int lx = 0; lx < step; lx++) {
                                int x = kx * step + lx;
                                int y = ky * step + ly;
                                int z = kz * step + lz;

                                int idx = x | (y << SHIFT) | (z << (2 * SHIFT));

                                if (data[idx] == AIR)
                                    continue;

                                // Smooth transition from thin surface caves to full-width deep caves.
                                double worldY = baseY + y;
                                double t = (worldY - CAVE_SURFACE_Y) / (CAVE_FULL_DENSITY_Y - CAVE_SURFACE_Y);
                                t = Math.clamp(t, 0.0, 1.0);
                                t = t * t * (3.0 - 2.0 * t);

                                double caveWidth = CAVE_SURFACE_WIDTH + (CAVE_W - CAVE_SURFACE_WIDTH) * t;
                                double shell = magmaCave ? caveWidth + MAGMA_WALL_THICKNESS : caveWidth * shellMul;

                                double fx = lx / (double) step;
                                double fy = ly / (double) step;
                                double fz = lz / (double) step;

                                double a = tri(ga, i, fx, fy, fz);
                                if (a > shell || a < -shell)
                                    continue;

                                double b = tri(gb, i, fx, fy, fz);
                                if (b > shell || b < -shell)
                                    continue;

                                if (a <= caveWidth && a >= -caveWidth && b <= caveWidth && b >= -caveWidth) {
                                    data[idx] = AIR;
                                } else if (biome == CB_OBSIDIAN || biome == CB_CRYSTAL || biome == CB_BASALT || cellMoss > 0.1 + 0.4 * Noises.hash3((int) (baseX + x), (int) (baseY + y), (int) (baseZ + z), 0x4D)) {
                                    if (replaceable(biome, data[idx]))
                                        data[idx] = CB_BLOCK[biome];
                                }
                            }
                }
    }
    

    /** Same width curve as carveCaves. */
    public static double caveWidthAt(double wy) {
        double t = Math.clamp((wy - CAVE_SURFACE_Y) / (CAVE_FULL_DENSITY_Y - CAVE_SURFACE_Y), 0.0, 1.0);
        t = t * t * (3.0 - 2.0 * t);
        return CAVE_SURFACE_WIDTH + (CAVE_W - CAVE_SURFACE_WIDTH) * t;
    }

    /** True if the two cave noise fields are both near zero here (inside a tunnel, with some margin). */
    public static boolean caveAir(double x, double y, double z) {
        double lim = caveWidthAt(y) * 0.8;
        double a = Noises.noise3(x * CAVE_XZ, y * CAVE_Y, z * CAVE_XZ, 0x2A) * 2 - 1;
        if (Math.abs(a) > lim)
            return false;
        double b = Noises.noise3(x * CAVE_XZ, y * CAVE_Y, z * CAVE_XZ, 0x6B) * 2 - 1;
        return Math.abs(b) <= lim;
    }

}
