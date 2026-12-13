package bitwise;

import static bitwise.terraingen.Caves.CB_BASALT;
import static bitwise.terraingen.Caves.CB_CRYSTAL;
import static bitwise.terraingen.Caves.CB_MOSS;
import static bitwise.terraingen.Caves.CB_NONE;
import static bitwise.terraingen.Caves.CB_OBSIDIAN;
import static bitwise.terraingen.Caves.CB_SNOW;
import static bitwise.noise.Noises.smoothstep;

import java.util.Arrays;

import bitwise.terraingen.Basin;

final class Fog {
    double r, g, b, dens; // result of the last at()
    // rgb + density: none, moss, snow, obsidian, crystal, basalt (indexed by CB_*)
    private static final double[][] CAVE = {
            { .03, .04, .06, 2.4 }, { .10, .34, .14, 2.0 }, { .45, .65, .90, 1.6 }, { .17, .06, .28, 2.4 }, { .03, .04, .06, 2.4 }, { .10, .08, .07, 2.8 } };
    private static final int[] ASC = { CB_MOSS, CB_SNOW, CB_BASALT, CB_OBSIDIAN, CB_CRYSTAL }; // ascending priority
    private static final int N = 8192;
    private final double[] cache = new double[N * 4];
    private double sr, sg, sb, sd;
    private final double[] caveBlend = new double[4];
    // Per-renderer cache of biome-noise lattice samples. Interpolation keeps the
    // tint continuous while avoiding a full noise evaluation for every pixel.
    private static final int BIOME_CACHE_SIZE = 4096;
    private final long[] biomeX = new long[BIOME_CACHE_SIZE], biomeZ = new long[BIOME_CACHE_SIZE];
    private final double[] biomeNoise = new double[BIOME_CACHE_SIZE];
    private final boolean[] biomeUsed = new boolean[BIOME_CACHE_SIZE];

    /** Cached lattice samples plus bilinear interpolation: smooth across cells, cheap per pixel. */
    private double biomeSample(long gx, long gz) {
        long h = gx * 0x9E3779B97F4A7C15L ^ Long.rotateLeft(gz * 0xC2B2AE3D27D4EB4FL, 29);
        int i = Long.hashCode(h) & (BIOME_CACHE_SIZE - 1);
        if (biomeUsed[i] && biomeX[i] == gx && biomeZ[i] == gz)
            return biomeNoise[i];
        double v = Nexus.biomeVal(gx * 16.0, gz * 16.0);
        biomeUsed[i] = true; biomeX[i] = gx; biomeZ[i] = gz; biomeNoise[i] = v;
        return v;
    }

    private void surface(long bx, double ox, long bz, double oz) {
        double fox = Math.floor(ox), foz = Math.floor(oz);
        long ix = bx + (long) fox, iz = bz + (long) foz;
        long gx = Math.floorDiv(ix, 16L), gz = Math.floorDiv(iz, 16L);
        double fx = ((ix - gx * 16) + (ox - fox)) / 16.0, fz = ((iz - gz * 16) + (oz - foz)) / 16.0;
        fx = fx * fx * (3 - 2 * fx);
        fz = fz * fz * (3 - 2 * fz);
        double a = biomeSample(gx, gz), b = biomeSample(gx + 1, gz);
        double c = biomeSample(gx, gz + 1), d = biomeSample(gx + 1, gz + 1);
        double v = (a + (b - a) * fx) + ((c + (d - c) * fx) - (a + (b - a) * fx)) * fz;
        double dry = 1 - smoothstep(0.55, 0.75, v);
        double ice = smoothstep(1.75, 1.95, v);
        double snow = smoothstep(1.3, 1.5, v) * (1 - ice);
        double plain = Math.max(0, 1 - dry - snow - ice);
        sr = dry * .85 + plain * Nexus.red   + snow * .82 + ice * .55;
        sg = dry * .72 + plain * Nexus.green + snow * .90 + ice * .82;
        sb = dry * .48 + plain * Nexus.blue  + snow * .97 + ice;
        sd = dry + plain + snow * 1.3 + ice * 1.7;
    }

    private double[] cave(long bx, double ox, long by, double oy, long bz, double oz) {
        double gx = ox - 0.5, gy = oy - 0.5, gz = oz - 0.5;
        double flx = Math.floor(gx), fly = Math.floor(gy), flz = Math.floor(gz);
        long x0 = bx + (long) flx, y0 = by + (long) fly, z0 = bz + (long) flz;
        double fx = gx - flx, fy = gy - fly, fz = gz - flz;
        double[] out = caveBlend;
        Arrays.fill(out, 0.0);
        for (byte dx = 0; dx <= 1; dx++)
            for (byte dy = 0; dy <= 1; dy++)
                for (byte dz = 0; dz <= 1; dz++) {
                    double w = (dx == 0 ? 1 - fx : fx) * (dy == 0 ? 1 - fy : fy) * (dz == 0 ? 1 - fz : fz);
                    int o = caveVoxel(x0 + dx, y0 + dy, z0 + dz);
                    for (byte j = 0; j < 4; j++) out[j] += cache[o + j] * w;
                }
        return out;
    }

    /** Fog colour and density at block (bx,by,bz) plus an offset (ox,oy,oz) that may stray outside 0..1. */
    void at(long bx, double ox, long by, double oy, long bz, double oz) {
        surface(bx, ox, bz, oz);
        r = sr * Render.fLR; g = sg * Render.fLG; b = sb * Render.fLB; dens = sd;
        double c = Render.cave;
        if (c > 0.002) {
            double[] k = cave(bx, ox, by, oy, bz, oz);
            r += (k[0] - r) * c; g += (k[1] - g) * c; b += (k[2] - b) * c; dens += (k[3] - dens) * c;
        }
    }

    private final long[] kx = new long[N], ky = new long[N], kz = new long[N];
    private final boolean[] used = new boolean[N];

    private int caveVoxel(long x, long y, long z) {
        final int i = (int) (Cache.hash(x, y, z, 0xF06L) >>> 51); // 13 bits
        final int o = i << 2;
        if (!used[i] || kx[i] != x || ky[i] != y || kz[i] != z) {
            used[i] = true; kx[i] = x; ky[i] = y; kz[i] = z;
            System.arraycopy(CAVE[0], 0, cache, o, 4);
            for (int b : ASC) {
                double w = Nexus.zone(b, x, y, z);
                if (w > 0)
                    for (int j = 0; j < 4; j++)
                        cache[o + j] += (CAVE[b][j] - cache[o + j]) * w;
            }
            int basinBiome = Basin.basinFogBiome(x, y, z);
            if (basinBiome != CB_NONE) {
                double w = Basin.basinFogWeight(x, y, z);
                for (int j = 0; j < 4; j++)
                    cache[o + j] += (CAVE[basinBiome][j] - cache[o + j]) * w;
            }
        }
        return o;
    }
    
    private static final ThreadLocal<double[]> CAVE_TMP = ThreadLocal.withInitial(() -> new double[4]);
    
    /** Fog colour + density of cave voxel (x,y,z). Pure, so any thread may call it. */
	static void caveNode(long x, long y, long z, float[] dst, int o) {
		final double[] c = CAVE_TMP.get();
		System.arraycopy(CAVE[0], 0, c, 0, 4);
		for (int b : ASC) {
			final double w = Nexus.zone(b, x, y, z);
			if (w > 0) for (int j = 0; j < 4; j++) c[j] += (CAVE[b][j] - c[j]) * w;
		}
		final int basin = Nexus.basinFogBiome(x, y, z);
		if (basin != CB_NONE) {
			final double w = Nexus.basinFogWeight(x, y, z);
			for (int j = 0; j < 4; j++) c[j] += (CAVE[basin][j] - c[j]) * w;
		}
		for (int j = 0; j < 4; j++) dst[o + j] = (float) c[j];
	}
    
}