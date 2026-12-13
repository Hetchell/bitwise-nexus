package bitwise.terraingen;

import java.util.Random;
import java.util.concurrent.ConcurrentHashMap;

import bitwise.Nexus;
import bitwise.Nexus.MengerSite;
import bitwise.noise.Noises;
import bitwise.World;

public class Pyramid {
	
    public static final int PYR_CELL = 256, PYR_H = 100, PYR_SKIRT = 12, PYR_MENGER_GAP = 1000; // PYR_CELL: multiple of 64, >= 2*PYR_H
    static final double PYR_CHANCE = 1.0 / 10000;

    public record PyramidSite(long ax, long az, long baseY, byte block) { }
    public static final PyramidSite NO_PYRAMID = new PyramidSite(0, 0, 0, Nexus.AIR);
    private static final ConcurrentHashMap<Long, PyramidSite> PYRAMIDS = new ConcurrentHashMap<>();
    
    public static void clear() {
    	PYRAMIDS.clear();
    }

    public static PyramidSite pyramidSite(long gx, long gz) {
        if (Noises.hash3((int) gx, 0, (int) gz, 0x9A7A) >= PYR_CHANCE) return null;
        final long key = (gx << 32) ^ (gz & 0xFFFFFFFFL);
        PyramidSite s = PYRAMIDS.get(key);
        if (s == null) {
            if (PYRAMIDS.size() > 4096) PYRAMIDS.clear();
            s = computePyramid(gx, gz);
            PYRAMIDS.put(key, s);
        }
        return s == NO_PYRAMID ? null : s;
    }

    private static PyramidSite computePyramid(long gx, long gz) {
        int ix = (int) gx, iz = (int) gz;
        // The centre is jittered so the whole footprint stays inside this cell.
        long ax = gx * PYR_CELL + PYR_H + (long) (Noises.hash3(ix, 0, iz, 0x9A7B) * (PYR_CELL - 2 * PYR_H));
        long az = gz * PYR_CELL + PYR_H + (long) (Noises.hash3(ix, 0, iz, 0x9A7C) * (PYR_CELL - 2 * PYR_H));
        final double gap2 = (double) PYR_MENGER_GAP * PYR_MENGER_GAP;
        for (long mx = Math.floorDiv(ax - PYR_MENGER_GAP, (long) Nexus.MENGER_CELL); mx <= Math.floorDiv(ax + PYR_MENGER_GAP, (long) Nexus.MENGER_CELL); mx++)
            for (long mz = Math.floorDiv(az - PYR_MENGER_GAP, (long) Nexus.MENGER_CELL); mz <= Math.floorDiv(az + PYR_MENGER_GAP, (long) Nexus.MENGER_CELL); mz++) {
                MengerSite m = Nexus.mengerSite(mx, mz);
                if (!m.valid) continue;
                double dx = m.ax - ax, dz = m.az - az;
                if (dx * dx + dz * dz < gap2) return NO_PYRAMID; // too close to a sponge
            }
        long base = Long.MIN_VALUE; // lowest ground (largest y, +y is down) under the footprint
        for (int i = -1; i <= 1; i++)
            for (int j = -1; j <= 1; j++)
                base = Math.max(base, Nexus.mengerSurfaceY(ax + i * (PYR_H - 10), az + j * (PYR_H - 10)));
        byte block = new Random(World.seed(gx, 0, gz) ^ 0x7079L).nextBoolean() ? Nexus.CHECKERBOARD : Nexus.TILE;
        return new PyramidSite(ax, az, base, block);
    }

    /** Writes this chunk's slice of the pyramid into the dense array (allocating it if the chunk was empty). */
    public static byte[] stampPyramid(byte[] data, PyramidSite s, long cx, long cy, long cz) {
        final long bx = cx * Nexus.SIZE, by = cy * Nexus.SIZE, bz = cz * Nexus.SIZE;
        final long yBot = s.baseY + PYR_SKIRT;
        if (by > yBot || by + Nexus.SIZE - 1 < s.baseY - (PYR_H - 1)) return data;
        final long x0 = Math.max(bx, s.ax - (PYR_H - 1)), x1 = Math.min(bx + Nexus.SIZE - 1, s.ax + (PYR_H - 1));
        final long z0 = Math.max(bz, s.az - (PYR_H - 1)), z1 = Math.min(bz + Nexus.SIZE - 1, s.az + (PYR_H - 1));
        if (x0 > x1 || z0 > z1) return data;
        if (data == null) data = Nexus.denseBuf();
        for (long z = z0; z <= z1; z++)
            for (long x = x0; x <= x1; x++) {
                long d = Math.max(Math.abs(x - s.ax), Math.abs(z - s.az));
                long ya = Math.max(by, s.baseY - (PYR_H - 1 - d)); // layer height shrinks by 1 per block from the centre
                long yb = Math.min(by + Nexus.SIZE - 1, yBot);
                if (ya > yb) continue;
                int i = (int) (x - bx) | ((int) (ya - by) << Nexus.SHIFT) | ((int) (z - bz) << (2 * Nexus.SHIFT));
                for (long y = ya; y <= yb; y++, i += Nexus.SIZE) data[i] = s.block;
            }
        return data;
    }

}
