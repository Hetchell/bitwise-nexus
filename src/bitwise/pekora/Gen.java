package bitwise.pekora;

import bitwise.Nexus;

import java.util.Arrays;

public class Gen {

    public static byte[] blockstateGenerator(long cx, long cy, long cz, Transfer trf) {
        boolean layerSet;
        double b1 = 0, b2 = 0;
        long baseX = cx * Nexus.SIZE, baseY = cy * Nexus.SIZE, baseZ = cz * Nexus.SIZE;
        double half = 0.5 * Nexus.TK * Math.abs(Nexus.amp) * Nexus.TDIV;
        if (baseY + Nexus.SIZE - 1 < Nexus.TBASE - half - Nexus.MTN_H)
            return null; // above even the tallest possible mountain
        final int n = Nexus.CAVE_N, ny = n + 2, nyn = ny * n;
        float[] g = Nexus.GEN_G.get();
        double[] lift = Nexus.GEN_LIFT.get();
        double maxLift = 0;
        if (trf.mountainNear(baseX + Nexus.SIZE / 2.0, baseZ + Nexus.SIZE / 2.0)) {
            for (int gz = 0; gz < n; gz++)
                for (int gx = 0; gx < n; gx++) {
                    double l = trf.mountainLift(baseX + gx * Nexus.CAVE_STEP, baseZ + gz * Nexus.CAVE_STEP);
                    lift[gz * n + gx] = l;
                    if (l > maxLift) maxLift = l;
                }
        } else Arrays.fill(lift, 0.0);
        final boolean nearMtn = maxLift > 0;
        if (baseY + Nexus.SIZE - 1 < Nexus.TBASE - half - maxLift)
            return null; // entirely above the highest terrain in this chunk
        if (baseY - 8 >= Nexus.TBASE + half) {
            byte u = trf.uniformLayer(baseY - Nexus.TBASE, baseY + Nexus.SIZE - 1 - Nexus.TBASE);
            if (u != Nexus.AIR) {
                byte[] solid = trf.denseBuf();
                Arrays.fill(solid, u);
                return solid;
            }
            Arrays.fill(g, 1f);
        } else {
            trf.fillDensityGrid(g, lift, baseX, baseY, baseZ);
        }
        byte[] data = null;
        float[] col = Nexus.GEN_COL.get(); //size only. Value not important. Unless...
        for (int i = 0; i < col.length; i++) {
            col[i] = 0.125f;
        }
        for (byte lz = 0; lz < Nexus.SIZE; lz++) {
            int kz = lz >> 2;
            float fz = (lz & 3) * 0.25f;
            long wz = baseZ + lz;
            for (byte lx = 0; lx < Nexus.SIZE; lx++) {
                int kx = lx >> 2;
                float fx = (lx & 3) * 0.25f;
                final double colLift = lift[kz * n + kx];
                int base = kz * nyn + kx;
                boolean any = false;
                for (byte gy = 0; gy < ny; gy++) {
                    int i = base + gy * n;
                    float a = g[i] + fx * (g[i + 1] - g[i]);
                    float b = g[i + nyn] + fx * (g[i + nyn + 1] - g[i + nyn]);
                    col[gy] = a + fz * (b - a);
                    if (col[gy] > 0) any = true;
                }
                if (!any)
                    continue;
                layerSet = false;
                boolean biomeSet = false;
                byte top = Nexus.GRASS, sub = Nexus.DIRT;
                int run = 0;
                final double wob = colLift > 1 ? (trf.noise3withseed((baseX + lx) / 60.0, 0, wz / 60.0, 0x70) - 0.5) * 50 : 0;
                for (byte ly = -8; ly < Nexus.SIZE; ly++) {
                    int t = ly + 8, cell = t >> 2;
                    float d = col[cell] + (t & 3) * 0.25f * (col[cell + 1] - col[cell]);
                    if (d <= 0) {
                        run = 0;
                        continue;
                    }
                    run++;
                    if (ly < 0)
                        continue;
                    byte block;
                    if (run <= 5) {
                        if (!biomeSet) {
                            biomeSet = true;
                            double val = nearMtn ? trf.biomeAt(baseX + lx, wz) : trf.noise2((baseX + lx) / 512.0, wz / 512.0);
                            if (val < 0.65) top = sub = Nexus.SAND;
                            else if (val > 1.4 && val < 1.85) top = sub = Nexus.SNOW;
                            else if (val > 1.85) top = sub = Nexus.ICE;
                            else if (trf.isAutumnForest(baseX + lx, wz, val)) top = Nexus.AUTUMN_GRASS;
                        }
                        byte tp = top, sb = sub;
                        if (colLift > 1) { // mountain: stone patches fade in, then snow fades in on top
                            double alt = Nexus.TBASE - (baseY + ly) + wob; // blocks above the base level
                            double snowP = trf.smoothstep(0.38 * Nexus.MTN_H, 0.52 * Nexus.MTN_H, alt);
                            double rockP = trf.smoothstep(0.20 * Nexus.MTN_H, 0.34 * Nexus.MTN_H, alt);
                            int hx = (int) (baseX + lx), hy = (int) (baseY + ly), hz = (int) wz;
                            if (trf.hash3(hx, hy, hz, 0x72) < snowP) tp = sb = Nexus.SNOW;
                            else if (trf.hash3(hx, hy, hz, 0x73) < rockP) tp = sb = Nexus.STONE;
                        }
                        block = (byte)(run == 1 ? tp : sb);
                    } else {
                        if (!layerSet) {
                            layerSet = true;
                            b1 = trf.layer1(baseX + lx, wz);
                            b2 = trf.layer2(baseX + lx, wz);
                        }
                        block = trf.layerBlock(baseY + ly - Nexus.TBASE, b1, b2, (int) (baseX + lx), (int) (baseY + ly), (int) wz);
                    }
                    if (data == null)
                        data = trf.denseBuf();
                    data[lx | (ly << Nexus.SHIFT) | (lz << 2 * Nexus.SHIFT)] = (byte)block;
                }
            }
        }
        return data;
    }

    @FunctionalInterface
    public interface Predicate2D {

        boolean get(double x, double z);

    }

    @FunctionalInterface
    public interface Double2DFunction {

        double get(double x, double z);

    }

    @FunctionalInterface
    public interface Byte2DFunction {

        byte get(double x, double z);

    }

    @FunctionalInterface
    public interface Double3DFunction {

        double get(double x, double y, double z);

    }

    @FunctionalInterface
    public interface HashFunction {

        double get(int x, int y, int z, int seed);

    }

    public interface Transfer {

        boolean mountainNear(double x, double z);

        double mountainLift(double x, double z);

        byte uniformLayer(double x, double z);

        byte[] denseBuf();

        void fillDensityGrid(float[] a, double[] b, long x, long y, long z);

        double noise3withseed(double x, double y, double z, int seed);

        double noise2(double x, double z);

        double biomeAt(double x, double z);

        boolean isAutumnForest(long x, long z, double r);

        double smoothstep(double x, double y, double z);

        double hash3(int x, int y, int z, int seed);

        double layer1(double x, double z);

        double layer2(double x, double z);

        byte layerBlock(double u, double v, double w, int x, int y, int z);

    }
    
    public enum GenType {
    	DEFAULT, MINECRAFT_BETA, MINECRAFT_1_11, MINECRAFT_1_18_1, MINECRAFT_1_20
    }

}
