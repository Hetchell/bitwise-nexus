package bitwise.terraingen;

import static bitwise.terraingen.Caves.BASIN_MAX_Y;
import static bitwise.terraingen.Caves.CB_MOSS;
import static bitwise.terraingen.Caves.CB_NONE;
import static bitwise.terraingen.Caves.CB_SNOW;
import static bitwise.terraingen.Caves.layer1;
import static bitwise.terraingen.Caves.layer2;
import static bitwise.noise.Noises.*;
import static bitwise.terraingen.Terrain.*;

import java.util.concurrent.ConcurrentHashMap;

import bitwise.Nexus;

public class Basin {
	
	static byte SNOW = Nexus.SNOW;
	static byte GRASS = Nexus.GRASS;
	static byte MOSS = Nexus.MOSS;
	static byte DIRT = Nexus.DIRT;
	
	// Cave basins: big open chambers inside the slate layer
    public static final int BASIN_CELL = 160, BASIN_PAD = 64, BASIN_PERCENT = 22; // % of cells that hold a basin
    public static final int BASIN_TRIES = 160, BASIN_TREE_TRIES = 14;
    public static final int[] DOWN = { 0, 1, 0 }, UP = { 0, -1, 0 }; // +y is down in this world

    private record BasinEntry(long gx, long gz, double[] b) { }
    private static final ConcurrentHashMap<Long, BasinEntry> BASIN_CACHE = new ConcurrentHashMap<>();
    
    public static void clear() {
    	BASIN_CACHE.clear();
    }

    /** {ox, oy, oz, rx, ry, rz, biome} for the basin owned by this 2D cell, or null. Returned arrays are read-only. */
    public static double[] basinAt(long gx, long gz) {
        long k = gx * 0x9E3779B97F4A7C15L ^ Long.rotateLeft(gz * 0xC2B2AE3D27D4EB4FL, 31);
        BasinEntry e = BASIN_CACHE.get(k);
        if (e != null && e.gx == gx && e.gz == gz) return e.b;
        double[] b = computeBasin(gx, gz);
        if (BASIN_CACHE.size() > 8192) BASIN_CACHE.clear();
        BASIN_CACHE.put(k, new BasinEntry(gx, gz, b));
        return b;
    }

    /** {ox, oy, oz, rx, ry, rz, biome} for the basin owned by this 2D cell, or null. */
    private static double[] computeBasin(long gx, long gz) {
        int ix = (int) gx, iz = (int) gz;
        if (hash3(ix, 0, iz, 0xBA5) * 100 >= BASIN_PERCENT)
            return null;
        double ox = (gx + 0.2 + 0.6 * hash3(ix, 0, iz, 0xBA6)) * BASIN_CELL;
        double oz = (gz + 0.2 + 0.6 * hash3(ix, 0, iz, 0xBA7)) * BASIN_CELL;
        double rx = 22 + 18 * hash3(ix, 0, iz, 0xBA8), rz = 22 + 18 * hash3(ix, 0, iz, 0xBA9);
        double ry = 14 + 8 * hash3(ix, 0, iz, 0xBAA); // tall enough for trees
        double lo = layer1(ox, oz) + ry + 24;
        double hi = Math.min(layer2(ox, oz) - ry - 8, BASIN_MAX_Y - TBASE - ry); // oy = TBASE + (lo..hi)
        if (hi <= lo)
            return null;
        double oy = TBASE + lo + (hi - lo) * hash3(ix, 0, iz, 0xBAB);
        int biome = noise(ox / 512.0, oz / 512.0) > 1.4 ? CB_SNOW : CB_MOSS; // snow only under snowy biomes
        return new double[] { ox, oy, oz, rx, ry, rz, biome };
    }

    private static double basinRaw(double[] b, double x, double y, double z) {
        double dx = (x - b[0]) / b[3], dy = (y - b[1]) / b[4], dz = (z - b[2]) / b[5];
        return dx * dx + dy * dy + dz * dz;
    }

    /** Ellipsoid distance (<= 1 is inside) with a noisy, lumpy outline. */
    public static double basinShape(double[] b, double x, double y, double z) {
        double wob = 1 + 0.25 * (noise3(x / 18.0, y / 14.0, z / 18.0, 0xBAC) - 0.5);
        return basinRaw(b, x, y, z) / (wob * wob);
    }

    /** Flat-ish floor with gentle bumps. */
    private static double basinFloor(double[] b, double x, double z) {
        return b[1] + 0.4 * b[4] + (noise3(x / 12.0, 0, z / 12.0, 0xBAD) - 0.5) * 3;
    }

    private static byte basinBlock(double[] b, double fd) {
        boolean snow = (int) b[6] == CB_SNOW;
        if (fd > 0) // floor
            return snow ? SNOW : (fd <= 1 ? GRASS : DIRT); // grass floor so trees can grow
        return snow ? SNOW : MOSS;
    }

   public static void carveBasins(byte[] data, long cx, long cy, long cz) {
        if (cy * SIZE > BASIN_MAX_Y + 64)
            return;
        long baseX = cx * SIZE, baseY = cy * SIZE, baseZ = cz * SIZE;
        if (baseY + SIZE - 1 < TBASE + 40)
            return; // basins never get this shallow
        for (long gx = Math.floorDiv(baseX - BASIN_PAD, (long) BASIN_CELL); gx <= Math.floorDiv(baseX + SIZE - 1 + BASIN_PAD, (long) BASIN_CELL); gx++)
            for (long gz = Math.floorDiv(baseZ - BASIN_PAD, (long) BASIN_CELL); gz <= Math.floorDiv(baseZ + SIZE - 1 + BASIN_PAD, (long) BASIN_CELL); gz++) {
                double[] b = basinAt(gx, gz);
                if (b != null)
                    shapeBasin(data, b, baseX, baseY, baseZ);
            }
    }

    /** Returns the nearest basin's cave-biome fog type near/inside a basin. */
    public static int basinFogBiome(long wx, long wy, long wz) {
        if (wy > BASIN_MAX_Y + 64 || wy < TBASE + 40)
            return CB_NONE;
        long gx0 = Math.floorDiv(wx, (long) BASIN_CELL), gz0 = Math.floorDiv(wz, (long) BASIN_CELL);
        double best = Double.POSITIVE_INFINITY;
        int result = CB_NONE;
        for (long gx = gx0 - 1; gx <= gx0 + 1; gx++)
            for (long gz = gz0 - 1; gz <= gz0 + 1; gz++) {
                double[] basin = basinAt(gx, gz);
                if (basin == null) continue;
                double shape = basinShape(basin, wx + 0.5, wy + 0.5, wz + 0.5);
                // Expand the basin's biome influence into nearby cave space. The fog
                // renderer uses this as a hard override, so adjacent cave types cannot
                // create competing dark patches around a basin.
                if (shape < best && shape < 3.0) { best = shape; result = (int) basin[6]; }
            }
        return result;
    }

    /** Smooth influence around the basin edge; prevents abrupt fog patches in nearby caves. */
    public static double basinFogWeight(long wx, long wy, long wz) {
        if (wy > BASIN_MAX_Y + 64 || wy < TBASE + 40) return 0;
        long gx0 = Math.floorDiv(wx, (long) BASIN_CELL), gz0 = Math.floorDiv(wz, (long) BASIN_CELL);
        double weight = 0;
        for (long gx = gx0 - 1; gx <= gx0 + 1; gx++)
            for (long gz = gz0 - 1; gz <= gz0 + 1; gz++) {
                double[] basin = basinAt(gx, gz);
                if (basin == null) continue;
                double shape = basinShape(basin, wx + 0.5, wy + 0.5, wz + 0.5);
                // Full basin tint in the chamber, feathered out over the irregular rim.
                weight = Math.max(weight, 1.0 - smoothstep(0.78, 1.65, shape));
            }
        return weight;
    }

    /** Locate a real cave-noise air point near the basin; candidates are deterministic. */
    private static double[] basinCaveTarget(double[] b) {
        double best = Double.POSITIVE_INFINITY;
        double[] target = null;
        int[] dirs = { 0, 1, 2, 3, 4, 5, 6, 7 };
        for (int d : dirs) {
            double angle = d * (Math.PI / 4.0);
            for (int dist = (int) Math.ceil(Math.max(b[3], b[5])) + 4; dist <= Math.max(b[3], b[5]) + 36; dist += 4)
                for (int yo = -16; yo <= 16; yo += 8) {
                    double x = b[0] + Math.cos(angle) * dist;
                    double y = b[1] + yo;
                    double z = b[2] + Math.sin(angle) * dist;
                    if (y < TBASE + 40 || y > BASIN_MAX_Y + 64 || basinShape(b, x, y, z) <= 1.15 || !Caves.caveAir(x, y, z))
                        continue;
                    double score = dist * dist + yo * yo;
                    if (score < best) {
                        best = score;
                        target = new double[] { x, y, z };
                    }
                }
        }
        return target;
    }

    private static void shapeBasin(byte[] data, double[] b, long baseX, long baseY, long baseZ) {
        long x0 = Math.max(baseX, (long) Math.floor(b[0] - b[3] * 1.5)), x1 = Math.min(baseX + SIZE - 1, (long) Math.ceil(b[0] + b[3] * 1.5));
        long y0 = Math.max(baseY, (long) Math.floor(b[1] - b[4] * 1.5)), y1 = Math.min(baseY + SIZE - 1, (long) Math.ceil(b[1] + b[4] * 1.2));
        long z0 = Math.max(baseZ, (long) Math.floor(b[2] - b[5] * 1.5)), z1 = Math.min(baseZ + SIZE - 1, (long) Math.ceil(b[2] + b[5] * 1.5));
        double floorCap = b[1] + 0.4 * b[4];
        for (long x = x0; x <= x1; x++)
            for (long y = y0; y <= y1; y++)
                for (long z = z0; z <= z1; z++) {
                    double px = x + 0.5, py = y + 0.5, pz = z + 0.5;
                    if (basinRaw(b, px, Math.min(py, floorCap), pz) > 1.7)
                        continue; // cheap cull before any noise
                    int idx = (int) (x - baseX) | ((int) (y - baseY) << SHIFT) | ((int) (z - baseZ) << (2 * SHIFT));
                    if (data[idx] == Nexus.AIR)
                        continue;
                    double fl = basinFloor(b, px, pz), s = basinShape(b, px, py, pz), fd = py - fl;
                    if (fd <= 0 && s <= 1) {
                        data[idx] = Nexus.AIR;
                        continue;
                    }
                    // coat the shell: ceiling/walls (fd <= 0) or the 3 blocks under the floor
                    boolean shell = fd > 0 ? fd <= 3 && basinShape(b, px, floorCap, pz) <= 1.3 : s <= 1.3;
                    byte cur = data[idx];
                    if (shell && (cur == Nexus.STONE || cur == Nexus.SLATE))
                        data[idx] = basinBlock(b, fd);
                }

        // Short connector: find an actual point in the generated cave noise just
        // outside the basin, then carve only the path needed to reach that cave.
        double[] target = basinCaveTarget(b);
        if (target != null) {
            double dx = target[0] - b[0], dy = target[1] - b[1], dz = target[2] - b[2];
            int steps = (int) Math.ceil(Math.sqrt(dx * dx + dy * dy + dz * dz) * 1.5);
            for (int i = 0; i <= steps; i++) {
                double t = i / (double) Math.max(1, steps);
                double px = b[0] + dx * t, py = b[1] + dy * t, pz = b[2] + dz * t;
                long ax = (long) Math.floor(px - 2.5), bx = (long) Math.ceil(px + 2.5);
                long ay = (long) Math.floor(py - 2.5), by = (long) Math.ceil(py + 2.5);
                long az = (long) Math.floor(pz - 2.5), bz = (long) Math.ceil(pz + 2.5);
                for (long x = Math.max(baseX, ax); x <= Math.min(baseX + SIZE - 1, bx); x++)
                    for (long y = Math.max(baseY, ay); y <= Math.min(baseY + SIZE - 1, by); y++)
                        for (long z = Math.max(baseZ, az); z <= Math.min(baseZ + SIZE - 1, bz); z++) {
                            double qx = x + 0.5 - px, qy = y + 0.5 - py, qz = z + 0.5 - pz;
                            if (qx*qx + qy*qy + qz*qz <= 6.25) {
                                int idx = (int) (x - baseX) | ((int) (y - baseY) << SHIFT) | ((int) (z - baseZ) << (2 * SHIFT));
                                data[idx] = Nexus.AIR;
                            }
                        }
            }
        }
    }

}
