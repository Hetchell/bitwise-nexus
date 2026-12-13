package bitwise.terraingen;

import bitwise.GpuTracer;
import bitwise.Nexus;
import bitwise.Octree;
import bitwise.noise.Noises;
import bitwise.pekora.Config;
import bitwise.pekora.Gen;
import bitwise.pekora.GenVer;
import bitwise.pekora.beta.LevelRandomSourceBeta;

public class Terrain extends GenVer {
	
    static final int PYR_CELL = 256, PYR_H = 100, PYR_SKIRT = 12, PYR_MENGER_GAP = 1000; // PYR_CELL: multiple of 64, >= 2*PYR_H
    static final double PYR_CHANCE = 1.0 / 10000;
    public final static int SIZE = 64;
    public final static int SHIFT = 6;
    final static int MASK = 63;
    final static int VOL = SIZE * SIZE * SIZE;
    public static final double TBASE = 160;
    public static final double TDIV = 24;
    public static final double TK = 10;
    public static final double MTN_H = 512;
    static final double MTN_SCALE = 2048;
    static final double MTN_LO = 0.7;
    static final double MTN_HI = 0.8;
    static double amp = Nexus.amp;
    public static GenVer GEN;
	
	public static Octree generate(long cx, long cy, long cz, long seed) {
		//data has size [VOL] = [SIZE*SIZE*SIZE] = [64*64*64]
		byte[] data = new byte[Nexus.VOL];
		switch (Config.SRC) {
		case DEFAULT:
			if (GEN == null) {
				GEN = new Terrain();
			}
			data = Nexus.terrain3D ? generate3D(cx, cy, cz) : generate2D(cx, cy, cz);
			break;
		case MINECRAFT_1_11:
			break;
		case MINECRAFT_1_18_1:
			break;
		case MINECRAFT_1_20:
			break;
		case MINECRAFT_BETA:
			if (GEN == null) {
				GEN = new LevelRandomSourceBeta(seed);
			}
			GEN.populate(data, cx, cy, cz);
			break;
		default:
			break;
		}
        if (data != null) {
            if (Nexus.caves) {
                Caves.carveCaves(data, cx, cy, cz);
                Basin.carveBasins(data, cx, cy, cz);
            }
            Caves.placeOres(data, cx, cy, cz);
        }
        final long cells = PYR_CELL / SIZE; // chunks per cell edge
        Pyramid.PyramidSite pyr = Pyramid.pyramidSite(Math.floorDiv(cx, cells), Math.floorDiv(cz, cells));
        if (pyr != null) data = Pyramid.stampPyramid(data, pyr, cx, cy, cz);
        return data == null ? null : Octree.build(data);
    }
	
	public static double terrain3Dht(long bx, long bz, double amp) {
		double half = 0.5 * TK * Math.abs(amp) * TDIV;
        double lift = mountainLift(bx, bz), plains = plainsAt(bx, bz);
        double lo = Math.floor(TBASE - half - lift) - 1, hi = Math.ceil(TBASE + half) + 1;
        final int N = 4096;
        double prev = lo;
        for (int i = 0; i <= N; i++) {
            double yy = lo + (hi - lo) * i / N;
            if (density(bx, yy, bz, plains, lift) > 0) {
                double a = prev, b = yy;
                for (int k = 0; k < 64 && b - a > 1; k++) {
                    double m = Math.floor(a + (b - a) / 2);
                    if (m <= a) break;
                    if (density(bx, m, bz, plains, lift) > 0) b = m; else a = m;
                }
                return b - 1.54;
            }
            prev = yy;
        }
        return TBASE - 1.54;
	}
	

    public static long terrainHeight(long wx, long wz) {
        return (long) ((Math.round(128 + Noises.noise(wx / 128.0, wz / 128.0) * amp * 50) - 1) * amp);
    }
    
    public static double plainsAt(double wx, double wz) {
        return Noises.smoothstep(0.58, 0.82, Noises.noise3(wx / 800.0, 0, wz / 800.0, 0x71));
    }

    /** Raw mountain-region noise; 0.86+ only happens in a few spots (thousands of blocks wide). */
    public static double mountainRaw(double wx, double wz) {
        return Noises.noise3(wx / MTN_SCALE, 0, wz / MTN_SCALE, 0x6D);
    }

    /** Cheap chunk-level test: the noise is so smooth that 0.06 of margin covers a whole chunk. */
    public static boolean mountainNear(double wx, double wz) {
        return mountainRaw(wx, wz) >= MTN_LO - 0.06;
    }

    /** Blocks the terrain is raised at this column (0 .. MTN_H). */
    public static double mountainLift(double wx, double wz) {
        double m = Noises.smoothstep(MTN_LO, MTN_HI, mountainRaw(wx, wz));
        if (m <= 0) return 0;
        double ridge = 1 - Math.abs(2 * Noises.noise3(wx / 450.0, 0, wz / 450.0, 0x6E) - 1); // ridged peaks
        double detail = Noises.noise3(wx / 90.0, 0, wz / 90.0, 0x6F);
        return MTN_H * m * (0.30 + 0.60 * ridge * ridge + 0.10 * detail);
    }

    /** Biome noise with mountain regions pulled into the snowy range (1.4..1.85). */
    public static double biomeAt(double wx, double wz) {
        double v = Noises.noise(wx / 512.0, wz / 512.0);
        if (!Nexus.terrain3D) return v;
        double m = Noises.smoothstep(MTN_LO, MTN_HI, mountainRaw(wx, wz));
        return m <= 0 ? v : v + (1.6 - v) * m;
    }

    public static double density(double wx, double wy, double wz, double plains, double lift) {
        double rough = 0, flat = 0;
        if (plains < 1.0)
            rough = 0.50 * Noises.noise3(wx / 180.0, wy / 150.0, wz / 180.0, 0x11)
                    + 0.30 * Noises.noise3(wx / 64.0,  wy / 56.0,  wz / 64.0,  0x22)
                    + 0.20 * Noises.noise3(wx / 24.0,  wy / 28.0,  wz / 24.0,  0x33);
        if (plains > 0.0)
            flat = 0.5 + 0.055 * Noises.noise3(wx / 300.0, wy / 240.0, wz / 300.0, 0x91);
        double terrainNoise = rough * (1.0 - plains) + flat * plains;
        return (wy - TBASE) / TDIV + TK * amp * (terrainNoise - 0.5) + lift / TDIV;
    }
    
    public static byte[] generate3D(long cx, long cy, long cz) {
        return Gen.blockstateGenerator(cx, cy, cz, new Gen.Transfer() {

            @Override
            public boolean mountainNear(double x, double z) {
                return Terrain.mountainNear(x, z);
            }

            @Override
            public double mountainLift(double x, double z) {
                return Terrain.mountainLift(x, z);
            }

            @Override
            public byte uniformLayer(double x, double z) {
                return Caves.uniformLayer(x, z);
            }

            @Override
            public byte[] denseBuf() {
                return Nexus.denseBuf();
            }

            @Override
            public void fillDensityGrid(float[] a, double[] b, long x, long y, long z) {
            	Terrain.fillDensityGrid(a, b, x, y, z);
            }

            @Override
            public double noise3withseed(double x, double y, double z, int seed) {
                return Noises.noise3(x, y, z, seed);
            }

            @Override
            public double noise2(double x, double z) {
                return Noises.noise(x, z);
            }

            @Override
            public double biomeAt(double x, double z) {
                return Terrain.biomeAt(x, z);
            }

            @Override
            public boolean isAutumnForest(long x, long z, double r) {
                return Nexus.isAutumnForest(x, z, r);
            }

            @Override
            public double smoothstep(double x, double y, double z) {
                return Noises.smoothstep(x, y, z);
            }

            @Override
            public double hash3(int x, int y, int z, int seed) {
                return Noises.hash3(x, y, z, seed);
            }

            @Override
            public double layer1(double x, double z) {
                return Caves.layer1(x, z);
            }

            @Override
            public double layer2(double x, double z) {
                return Caves.layer2(x, z);
            }

            @Override
            public byte layerBlock(double u, double v, double w, int x, int y, int z) {
                return Caves.layerBlock(u, v, w, x, y, z);
            }
        });
//        boolean layerSet;
//        double b1 = 0, b2 = 0;
//        long baseX = cx * SIZE, baseY = cy * SIZE, baseZ = cz * SIZE;
//        double half = 0.5 * TK * Math.abs(amp) * TDIV;
//        if (baseY + SIZE - 1 < TBASE - half - MTN_H)
//            return null; // above even the tallest possible mountain
//        final int n = CAVE_N, ny = n + 2, nyn = ny * n;
//        float[] g = GEN_G.get();
//        double[] lift = GEN_LIFT.get();
//        double maxLift = 0;
//        if (mountainNear(baseX + SIZE / 2.0, baseZ + SIZE / 2.0)) {
//            for (int gz = 0; gz < n; gz++)
//                for (int gx = 0; gx < n; gx++) {
//                    double l = mountainLift(baseX + gx * CAVE_STEP, baseZ + gz * CAVE_STEP);
//                    lift[gz * n + gx] = l;
//                    if (l > maxLift) maxLift = l;
//                }
//        } else Arrays.fill(lift, 0.0);
//        final boolean nearMtn = maxLift > 0;
//        if (baseY + SIZE - 1 < TBASE - half - maxLift)
//            return null; // entirely above the highest terrain in this chunk
//        if (baseY - 8 >= TBASE + half) {
//            byte u = uniformLayer(baseY - TBASE, baseY + SIZE - 1 - TBASE);
//            if (u != AIR) {
//                byte[] solid = denseBuf();
//                Arrays.fill(solid, u);
//                return solid;
//            }
//            Arrays.fill(g, 1f);
//        } else {
//            fillDensityGrid(g, lift, baseX, baseY, baseZ);
//        }
//        byte[] data = null;
//        float[] col = GEN_COL.get();
//        for (byte lz = 0; lz < SIZE; lz++) {
//            int kz = lz >> 2;
//            float fz = (lz & 3) * 0.25f;
//            long wz = baseZ + lz;
//            for (byte lx = 0; lx < SIZE; lx++) {
//                int kx = lx >> 2;
//                float fx = (lx & 3) * 0.25f;
//                final double colLift = lift[kz * n + kx];
//                int base = kz * nyn + kx;
//                boolean any = false;
//                for (byte gy = 0; gy < ny; gy++) {
//                    int i = base + gy * n;
//                    float a = g[i] + fx * (g[i + 1] - g[i]);
//                    float b = g[i + nyn] + fx * (g[i + nyn + 1] - g[i + nyn]);
//                    col[gy] = a + fz * (b - a);
//                    if (col[gy] > 0) any = true;
//                }
//                if (!any)
//                    continue;
//                layerSet = false;
//                boolean biomeSet = false;
//                byte top = GRASS, sub = DIRT;
//                int run = 0;
//                final double wob = colLift > 1 ? (noise3((baseX + lx) / 60.0, 0, wz / 60.0, 0x70) - 0.5) * 50 : 0;
//                for (byte ly = -8; ly < SIZE; ly++) {
//                    int t = ly + 8, cell = t >> 2;
//                    float d = col[cell] + (t & 3) * 0.25f * (col[cell + 1] - col[cell]);
//                    if (d <= 0) {
//                        run = 0;
//                        continue;
//                    }
//                    run++;
//                    if (ly < 0)
//                        continue;
//                    byte block;
//                    if (run <= 5) {
//                        if (!biomeSet) {
//                            biomeSet = true;
//                            double val = nearMtn ? biomeAt(baseX + lx, wz) : noise((baseX + lx) / 512.0, wz / 512.0);
//                            if (val < 0.65) top = sub = SAND;
//                            else if (val > 1.4 && val < 1.85) top = sub = SNOW;
//                            else if (val > 1.85) top = sub = ICE;
//                            else if (isAutumnForest(baseX + lx, wz, val)) top = AUTUMN_GRASS;
//                        }
//                        byte tp = top, sb = sub;
//                        if (colLift > 1) { // mountain: stone patches fade in, then snow fades in on top
//                            double alt = TBASE - (baseY + ly) + wob; // blocks above the base level
//                            double snowP = smoothstep(0.38 * MTN_H, 0.52 * MTN_H, alt);
//                            double rockP = smoothstep(0.20 * MTN_H, 0.34 * MTN_H, alt);
//                            int hx = (int) (baseX + lx), hy = (int) (baseY + ly), hz = (int) wz;
//                            if (hash3(hx, hy, hz, 0x72) < snowP) tp = sb = SNOW;
//                            else if (hash3(hx, hy, hz, 0x73) < rockP) tp = sb = STONE;
//                        }
//                        block = run == 1 ? tp : sb;
//                    } else {
//                        if (!layerSet) {
//                            layerSet = true;
//                            b1 = layer1(baseX + lx, wz);
//                            b2 = layer2(baseX + lx, wz);
//                        }
//                        block = layerBlock(baseY + ly - TBASE, b1, b2, (int) (baseX + lx), (int) (baseY + ly), (int) wz);
//                    }
//                    if (data == null)
//                        data = denseBuf();
//                    data[lx | (ly << SHIFT) | (lz << 2 * SHIFT)] = block;
//                }
//            }
//        }
//        return data;
    }
    
    public static byte[] generate2D(long cx, long cy, long cz) {
        byte[] data = null;
        long baseX = cx * SIZE, baseY = cy * SIZE, baseZ = cz * SIZE;
        for (int lz = 0; lz < SIZE; lz++) {
            long wz = baseZ + lz;
            for (int lx = 0; lx < SIZE; lx++) {
                long wx = baseX + lx;
                long terrainY;
                byte top, sub;
                double val = Noises.noise(wx / 512.0, wz / 512.0);
                terrainY = terrainHeight(wx, wz);
                if (val < 0.65) {
                    top = sub = Nexus.SAND;
                } else if (val > 1.4 && val < 1.85) {
                    top = sub = Nexus.SNOW;
                } else if (val > 1.85) {
                    top = sub = Nexus.ICE;
                } else if (Nexus.isAutumnForest(wx, wz, val)) {
                    top = Nexus.AUTUMN_GRASS;
                    sub = Nexus.DIRT;
                } else {
                    top = Nexus.GRASS;
                    sub = Nexus.DIRT;
                }
                long first = Math.max(0, terrainY - baseY);
                if (first >= SIZE)
                    continue;
                for (int ly = (int) first; ly < SIZE; ly++) {
                    double b1 = Caves.layer1(wx, wz), b2 = Caves.layer2(wx, wz);
                    long depth = baseY + ly - terrainY;
                    byte block;
                    if (depth == 0) block = top;
                    else if (depth <= 4) block = sub;
                    else block = Caves.layerBlock(depth, b1, b2, (int) wx, (int) (baseY + ly), (int) wz);
                    if (data == null)
                        data = Nexus.denseBuf();
                    data[lx | (ly << SHIFT) | (lz << 2 * SHIFT)] = block;
                }
            }
        }
        return data;
    }
    
    // ---- terrain noise fields: GPU first, CPU fallback (bit-identical, verified at startup) ----
    public static void fillDensityGrid(float[] g, double[] lift, long baseX, long baseY, long baseZ) {
        if (GpuTracer.densityGrid(g, lift, baseX, baseY, baseZ)) return;
        GpuTracer.genCpu.incrementAndGet();
        densityGridCpu(g, lift, baseX, baseY, baseZ);
    }

    public static void densityGridCpu(float[] g, double[] lift, long baseX, long baseY, long baseZ) {
        final int n = Caves.CAVE_N, ny = n + 2, nyn = ny * n;
        for (int gz = 0; gz < n; gz++)
            for (int gx = 0; gx < n; gx++) {
                double wx = baseX + gx * Caves.CAVE_STEP, wz = baseZ + gz * Caves.CAVE_STEP;
                double plains = plainsAt(wx, wz), l = lift[gz * n + gx];
                for (int gy = 0; gy < ny; gy++)
                    g[gz * nyn + gy * n + gx] = (float) density(wx, baseY - 8 + gy * Caves.CAVE_STEP, wz, plains, l);
            }
    }

	@Override
	public void remove() {
		// TODO Auto-generated method stub
		
	}

	@Override
	public void populate(byte[] data, long cx, long cy, long cz) {
		// TODO Auto-generated method stub
		
	}

}
