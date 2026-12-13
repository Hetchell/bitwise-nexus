package bitwise;

import static bitwise.Nexus.AIR;
import static bitwise.Nexus.MASK;
import static bitwise.Nexus.SHIFT;
import static bitwise.Nexus.atlas;
import static bitwise.Nexus.cosPitch;
import static bitwise.Nexus.cosYaw;
import static bitwise.Nexus.dist;
import static bitwise.Nexus.sinPitch;
import static bitwise.Nexus.sinYaw;
import static bitwise.Nexus.workers;
import static bitwise.Nexus.world;

import java.util.Arrays;
import java.util.random.RandomGenerator;

import bitwise.Nexus.Gamemode;

/** Fixed-capacity struct-of-arrays particle pool. Main thread only. World +y is down, so "up" is negative vy. */
final class Particles {
    static final int CAP = 65536;
    static int cap = 2048;
    static final double GRAVITY = 0.002, DRAG = 0.995;
    static double[] pX = new double[cap], pY = new double[cap], pZ = new double[cap];
    static double[] vX = new double[cap], vY = new double[cap], vZ = new double[cap];
    static float[] size = new float[cap];
    static int[] color = new int[cap], life = new int[cap];
    static int count, overwrite;
    static final RandomGenerator R = RandomGenerator.getDefault();
    static long oX, oY, oZ;
    private static final long REBASE = 1L << 20;

    static void clear() {
        count = 0;
    }

    /** Shrinks the pool back to its starting size once it is empty. */
    static void shrink() {
        if (count != 0 || cap <= 2048) return;
        cap = 2048; overwrite = 0;
        pX = new double[cap]; pY = new double[cap]; pZ = new double[cap];
        vX = new double[cap]; vY = new double[cap]; vZ = new double[cap];
        size = new float[cap]; color = new int[cap]; life = new int[cap];
    }

    private static void grow() {
        int nc = Math.min(CAP, cap << 1);
        pX = Arrays.copyOf(pX, nc); pY = Arrays.copyOf(pY, nc); pZ = Arrays.copyOf(pZ, nc);
        vX = Arrays.copyOf(vX, nc); vY = Arrays.copyOf(vY, nc); vZ = Arrays.copyOf(vZ, nc);
        size = Arrays.copyOf(size, nc); color = Arrays.copyOf(color, nc); life = Arrays.copyOf(life, nc);
        cap = nc;
    }

    private static void anchor(long bx, long by, long bz) {
        if (count == 0) { oX = bx; oY = by; oZ = bz; return; }
        long dx = bx - oX, dy = by - oY, dz = bz - oZ;
        if (Math.abs(dx) < REBASE && Math.abs(dy) < REBASE && Math.abs(dz) < REBASE)
            return;
        for (int i = 0; i < count; i++) { pX[i] -= dx; pY[i] -= dy; pZ[i] -= dz; }
        oX = bx; oY = by; oZ = bz;
    }

    /** Position = block (bx,by,bz) + offset (fx,fy,fz); offsets may stray outside 0..1. */
    static void spawn(long bx, long by, long bz, double fx, double fy, double fz, double vx, double vy, double vz, int rgb, double sz2, int ttl) {
        anchor(bx, by, bz);
        int i;
        if (count < cap) {
            i = count++;
        } else if (cap < CAP) {
            grow();
            i = count++;
        } else {
            i = overwrite;
            overwrite = (overwrite + 1) & (CAP - 1);
        }
        pX[i] = (bx - oX) + fx; pY[i] = (by - oY) + fy; pZ[i] = (bz - oZ) + fz;
        vX[i] = vx; vY[i] = vy; vZ[i] = vz;
        color[i] = rgb;
        size[i] = (float) sz2;
        life[i] = ttl;
    }

    static int sample(int id) {
        for (byte t = 0; t < 24; t++) {
            int c = atlas[R.nextInt(16) + (16 + R.nextInt(16)) * 16 + id * 768];
            if ((c >>> 24) != 0 && (c & 0xFFFFFF) != 0) {
                double s = 0.7 + R.nextDouble() * 0.3;
                return (int) ((c >> 16 & 0xFF) * s) << 16 | (int) ((c >> 8 & 0xFF) * s) << 8 | (int) ((c & 0xFF) * s);
            }
        }
        return switch (id) {
            case Nexus.LEAVES -> 0x398A32;
            case Nexus.RED_LEAVES -> 0xB52D24;
            case Nexus.ORANGE_LEAVES -> 0xD97818;
            case Nexus.YELLOW_LEAVES -> 0xC9AD1B;
            default -> 0;
        };
    }

    static void burst(long bx, long by, long bz, byte id) {
        if (id == AIR)
            return;
        for (byte i = 0; i < 14; i++)
            spawn(bx, by, bz, R.nextDouble(), R.nextDouble(), R.nextDouble(),
                    (R.nextDouble() - 0.5) * 0.04, (R.nextDouble() - 0.8) * 0.04, (R.nextDouble() - 0.5) * 0.04,
                    sample(id), 0.08 + R.nextDouble() * 0.08, 60 + R.nextInt(80));
    }

    private static double sprintDistance;

    static void sprintTrail(byte below, double moved) {
        if (!Nexus.sprint || below == AIR || moved < 1e-4 || Nexus.gamemode == Gamemode.SPECTATOR) {
            if (!Nexus.sprint || below == AIR)
                sprintDistance = 0;
            return;
        }
        sprintDistance += moved;
        if (sprintDistance < 0.22)
            return;
        sprintDistance %= 0.22;

        double dx = Nexus.diff(Nexus.x, Nexus.prevX), dz = Nexus.diff(Nexus.z, Nexus.prevZ);
        double len = Math.max(1e-6, Math.hypot(dx, dz));
        long bx = Nexus.floorOf(Nexus.x), by = Nexus.floorOf(Nexus.y), bz = Nexus.floorOf(Nexus.z);
        double fx = Nexus.fracOf(Nexus.x), fy = Nexus.fracOf(Nexus.y), fz = Nexus.fracOf(Nexus.z);
        for (byte n = 0; n < 2; n++) {
            double spreadX = (R.nextDouble() - 0.5) * 0.018;
            double spreadZ = (R.nextDouble() - 0.5) * 0.018;
            spawn(bx, by, bz,
                    fx + (R.nextDouble() - 0.5) * 0.42,
                    fy + 1.48 + R.nextDouble() * 0.05,
                    fz + (R.nextDouble() - 0.5) * 0.42,
                    -dx / len * (0.012 + R.nextDouble() * 0.012) + spreadX,
                    -0.012 - R.nextDouble() * 0.012,
                    -dz / len * (0.012 + R.nextDouble() * 0.012) + spreadZ,
                    sample(below), 0.025 + R.nextDouble() * 0.035, 12 + R.nextInt(13));
        }
    }

    static void debris(long bx, long by, long bz, byte id, long cx, long cy, long cz) {
        if (id == AIR || R.nextInt(3) != 0)
            return;
        double dx = (bx - cx) + 0.5, dy = (by - cy) + 0.5, dz = (bz - cz) + 0.5;
        double len = Math.sqrt(dx * dx + dy * dy + dz * dz) + 1e-6;
        double s = 0.03 + R.nextDouble() * 0.05;
        spawn(bx, by, bz, 0.5, 0.5, 0.5, dx / len * s, dy / len * s - 0.02, dz / len * s, sample(id), 0.1 + R.nextDouble() * 0.1, 80 + R.nextInt(100));
    }

    private static long qx = Long.MIN_VALUE, qy, qz;
    private static Octree qc; // chunk cache, valid for one update() pass

    private static boolean solidAt(long bx, long by, long bz) {
        long cx = bx >> SHIFT, cy = by >> SHIFT, cz = bz >> SHIFT;
        if (cx != qx || cy != qy || cz != qz) {
            qx = cx; qy = cy; qz = cz;
            qc = world.chunk(cx, cy, cz);
        }
        Octree c = qc;
        if (c == null || c == World.UNLOADED)
            return false;
        return c.get((byte) (bx & MASK), (byte) (by & MASK), (byte) (bz & MASK)) != AIR;
    }

    /** x/y/z are particle-local coordinates (relative to the origin block). */
    private static boolean solid(double x, double y, double z) {
        return solidAt(oX + (long) Math.floor(x), oY + (long) Math.floor(y), oZ + (long) Math.floor(z));
    }

    static void update() {
        qx = Long.MIN_VALUE; // invalidate cache: chunks may have changed since last tick
        for (int i = 0; i < count;) {
            if (--life[i] <= 0) {
                remove(i);
                continue;
            }
            double x = pX[i], y = pY[i], z = pZ[i];
            double vx = vX[i] * DRAG, vz = vZ[i] * DRAG, vy = vY[i] * DRAG + GRAVITY;

            double nx = x + vx; // only test blocks when the particle enters a new cell
            if (Math.floor(nx) != Math.floor(x) && solid(nx, y, z)) vx = -vx * 0.4; else x = nx;
            double nz = z + vz;
            if (Math.floor(nz) != Math.floor(z) && solid(x, y, nz)) vz = -vz * 0.4; else z = nz;
            double ny = y + vy;
            if (Math.floor(ny) != Math.floor(y) && solid(x, ny, z)) {
                if (vy > 0) { vx *= 0.7; vz *= 0.7; }
                vy = Math.abs(vy) < 0.006 ? 0 : -vy * 0.4;
            } else y = ny;

            pX[i] = x; pY[i] = y; pZ[i] = z;
            vX[i] = vx; vY[i] = vy; vZ[i] = vz;
            i++;
        }
        trim();
    }

    static void render() {
        if (count == 0)
            return;
        final int[] out = Render.out;
        final float[] depth = Render.depth;
        final int w = Render.w, h = Render.h;
        final double syw = sinYaw, cyw = cosYaw, sp = sinPitch, cp = cosPitch;
        final double invXS = 1.0 / Render.xScale, invYS = 1.0 / Render.yScale;
        final double maxK = dist; // beyond the fog distance nothing is visible anyway
        final double offX = oX - Render.pbx, offY = oY - Render.pby, offZ = oZ - Render.pbz; // origin relative to the camera block
        final Render lr = !workers.isEmpty() ? workers.getFirst() : null;
        if (lr != null) lr.beginParticleLight();
        for (int i = 0; i < count; i++) {
            double rx = offX + pX[i] - Render.rpx, ry = offY + pY[i] - Render.rpy, rz = offZ + pZ[i] - Render.rpz;
            double zc = rz * cyw + rx * syw, xc = rx * cyw - rz * syw;
            double k = zc * cp - ry * sp;
            if (k < 0.1 || k > maxK)
                continue;
            double scrX = xc / k * invXS + w * 0.5;
            double scrY = (ry * cp + zc * sp) / k * invYS + h * 0.5;
            double half = size[i] * Math.min(1.0, life[i] / 20.0) * 0.5 / k;
            int hx = Math.clamp((int) Math.round(half * invXS), 1, 12);
            int hy = Math.clamp((int) Math.round(half * invYS), 1, 12);
            int cx = (int) Math.floor(scrX), cy = (int) Math.floor(scrY);
            if (cx + hx < 0 || cx - hx >= w || cy + hy < 0 || cy - hy >= h)
                continue; // off-screen: skip before the sqrt
            int x0 = Math.max(0, cx - hx), x1 = Math.min(w - 1, cx + hx);
            int y0 = Math.max(0, cy - hy), y1 = Math.min(h - 1, cy + hy);
            float d = (float) Math.sqrt(rx * rx + ry * ry + rz * rz);
            int col = color[i];
            if (lr != null) col = lr.litParticle(col, oX + (long) Math.floor(pX[i]), oY + (long) Math.floor(pY[i]), oZ + (long) Math.floor(pZ[i]), d);
            for (int yy = y0; yy <= y1; yy++) {
                int row = yy * w;
                for (int xx = x0; xx <= x1; xx++)
                    if (d < depth[row + xx])
                        out[row + xx] = col;
            }
        }
    }

    private static void remove(int i) {
        int l = --count;
        if (i == l)
            return;
        pX[i] = pX[l]; pY[i] = pY[l]; pZ[i] = pZ[l];
        vX[i] = vX[l]; vY[i] = vY[l]; vZ[i] = vZ[l];
        size[i] = size[l]; color[i] = color[l]; life[i] = life[l];
    }

    private static int idle;
    /** Halves the pool every ~5 s while it is mostly empty. */
    static void trim() {
        if (cap <= 2048 || count > cap / 8) { idle = 0; return; }
        if (++idle < 500) return;
        idle = 0;
        int nc = cap >> 1;
        pX = Arrays.copyOf(pX, nc); pY = Arrays.copyOf(pY, nc); pZ = Arrays.copyOf(pZ, nc);
        vX = Arrays.copyOf(vX, nc); vY = Arrays.copyOf(vY, nc); vZ = Arrays.copyOf(vZ, nc);
        size = Arrays.copyOf(size, nc); color = Arrays.copyOf(color, nc); life = Arrays.copyOf(life, nc);
        cap = nc;
        if (overwrite >= nc) overwrite = 0;
    }
}
