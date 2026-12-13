package bitwise;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.concurrent.Callable;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.atomic.AtomicBoolean;

public class CaveFog {
	
	static final byte S = 16, MIN_R = 6, MAX_R = 32, HYST = 3;
	static final double[] DEFAULT = { .03, .04, .06, 2.4 };

	static final class Field {
		final int n; final long gx0, gy0, gz0, x0, y0, z0; final float[] v;
		Field(int n, long gx0, long gy0, long gz0, float[] v) {
			this.n = n; this.gx0 = gx0; this.gy0 = gy0; this.gz0 = gz0;
			x0 = gx0 * S; y0 = gy0 * S; z0 = gz0 * S; this.v = v;
		}
	}

	static volatile Field field;
	private static volatile int gen;
	private static final AtomicBoolean busy = new AtomicBoolean();
	private static final ExecutorService pool = Executors.newFixedThreadPool(Math.clamp(Nexus.THREADS / 2, 1, 4),
			Thread.ofPlatform().name("nexus-cavefog-", 0).daemon().priority(3).factory());

	static int radiusFor(int dist) { return Math.clamp((int) Math.ceil(dist / 1.6 / S) + 2, MIN_R, MAX_R); }

	static void clear() { gen++; field = null; }

	/** Main thread, cheap. Starts a rebuild only when the camera has drifted from the lattice centre. */
	static void request(long bx, long by, long bz, int r) {
		final long gx = Math.floorDiv(bx, (long) S), gy = Math.floorDiv(by, (long) S), gz = Math.floorDiv(bz, (long) S);
		final Field f = field;
		if (f != null && f.n == 2 * r + 1 && Math.abs(gx - (f.gx0 + r)) <= HYST
				&& Math.abs(gy - (f.gy0 + r)) <= HYST && Math.abs(gz - (f.gz0 + r)) <= HYST) return;
		if (!busy.compareAndSet(false, true)) return;
		final int g = gen;
		Thread.ofPlatform().name("nexus-cavefog").daemon().priority(3).start(() -> {
			try { build(gx, gy, gz, r, g); }
			catch (Throwable e) { e.printStackTrace(); }
			finally { busy.set(false); }
		});
	}

	private static void build(long cgx, long cgy, long cgz, int r, int g) throws Exception {
		final int n = 2 * r + 1;
		final long ox = cgx - r, oy = cgy - r, oz = cgz - r;
		final Field old = field;
		final float[] v = new float[n * n * n * 4];
		final List<Callable<Void>> jobs = new ArrayList<>(n);
		for (int z = 0; z < n; z++) {
			final int zz = z;
			jobs.add(() -> { slice(v, n, ox, oy, oz, zz, old); return null; });
		}
		for (Future<Void> f : pool.invokeAll(jobs)) f.get();
		if (g == gen) field = new Field(n, ox, oy, oz, v);
	}

	/** Nodes that already exist in the previous lattice are copied; only newly covered ones are computed. */
	private static void slice(float[] v, int n, long ox, long oy, long oz, int z, Field old) {
		final long gz = oz + z;
		final int on = old == null ? 0 : old.n;
		final long lz = old == null ? -1 : gz - old.gz0;
		for (int y = 0; y < n; y++) {
			final long gy = oy + y, ly = old == null ? -1 : gy - old.gy0;
			for (int x = 0; x < n; x++) {
				final long gx = ox + x, lx = old == null ? -1 : gx - old.gx0;
				final int o = ((z * n + y) * n + x) << 2;
				if (old != null && lx >= 0 && lx < on && ly >= 0 && ly < on && lz >= 0 && lz < on)
					System.arraycopy(old.v, (int) (((lz * on + ly) * on + lx) << 2), v, o, 4);
				else
					Fog.caveNode(gx * S, gy * S, gz * S, v, o);
			}
		}
	}

	/** Trilinear lookup, clamped at the lattice edge. Same maths as caveAt() in the kernel. */
	static double[] sample(long bx, double ox, long by, double oy, long bz, double oz, double[] out) {
		final Field f = field;
		if (f == null) { System.arraycopy(DEFAULT, 0, out, 0, 4); return out; }
		final int n = f.n;
		final double lim = n - 1 - 1e-3;
		final double tx = Math.clamp((bx - f.x0 + ox - 0.5) / S, 0.0, lim);
		final double ty = Math.clamp((by - f.y0 + oy - 0.5) / S, 0.0, lim);
		final double tz = Math.clamp((bz - f.z0 + oz - 0.5) / S, 0.0, lim);
		final int ix = (int) tx, iy = (int) ty, iz = (int) tz;
		final double fx = tx - ix, fy = ty - iy, fz = tz - iz;
		final float[] v = f.v;
		Arrays.fill(out, 0.0);
		for (int dz = 0; dz <= 1; dz++)
			for (int dy = 0; dy <= 1; dy++)
				for (int dx = 0; dx <= 1; dx++) {
					final double w = (dx == 0 ? 1 - fx : fx) * (dy == 0 ? 1 - fy : fy) * (dz == 0 ? 1 - fz : fz);
					final int o = (((iz + dz) * n + iy + dy) * n + ix + dx) << 2;
					for (int j = 0; j < 4; j++) out[j] += v[o + j] * w;
				}
		return out;
	}

}
