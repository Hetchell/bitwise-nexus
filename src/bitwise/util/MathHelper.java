package bitwise.util;

import java.util.Arrays;

public class MathHelper {
	
	/** Moves the n smallest of a[0..m) to a[0..n), sorted ascending. */
    public static void selectSmallest(long[] a, int m, int n) {
        if (n >= m) { Arrays.sort(a, 0, m); return; }
        Arrays.sort(a, 0, n);
        long max = a[n - 1];
        for (int i = n; i < m; i++) {
            long v = a[i];
            if (v >= max) continue;
            int j = n - 1;
            while (j > 0 && a[j - 1] > v) { a[j] = a[j - 1]; j--; }
            a[j] = v;
            max = a[n - 1];
        }
    }
    
    public static double smoothstep(double edge0, double edge1, double x) {
		double t = (x - edge0) / (edge1 - edge0);
		t = Math.clamp(t, 0.0, 1.0);
		return t * t * (3.0 - 2.0 * t);
	}
    
	public static int fastfloor(double x) {
		return x > 0.0 ? (int)x : (int)x - 1;
	}

	public static double dot(int[] g, double x, double y) {
		return g[0] * x + g[1] * y;
	}
    
    /**
     * inner loop y, middle loop z, outer loop x
     */
    public static int getIndex(int x, int y, int z, int xSize, int ySize, int zSize) {
        return y + z*ySize + x*ySize*zSize;
    }

    public static double mapCoord(int i, int outN, int inN, boolean cellCentred) {
        double coord = cellCentred ? ((i + 0.5D)*inN/(double)outN) - 0.5D : i*(inN - 1.0D)/(outN - 1.0D);
        return Math.max(0.0D, Math.min(coord, inN - 1.0D));
    }

    public static double lerp(double t, double a, double b) {
        return a + t * (b - a);
    }

    public static double grad2(int hash, double x, double z) {
        int var6 = hash & 15;
        double var7 = (1 - ((var6 & 8) >> 3)) * x;
        double var9 = var6 < 4 ? 0.0 : (var6 != 12 && var6 != 14 ? z : x);
        return ((var6 & 1) == 0 ? var7 : -var7) + ((var6 & 2) == 0 ? var9 : -var9);
    }

    public static double grad(int hash, double x, double y, double z) {
        int var8 = hash & 15;
        double var9 = var8 < 8 ? x : y;
        double var11 = var8 < 4 ? y : (var8 != 12 && var8 != 14 ? z : x);
        return ((var8 & 1) == 0 ? var9 : -var9) + ((var8 & 2) == 0 ? var11 : -var11);
    }

    public static double smoothstep(double t) {
        return t * t * (3.0 - 2.0 * t);
    }

    public static double smootherstep(double t) {
        return t*t*t*(10 - t*(15 - 6*t));
    }

    public static double catmullRom(double p0, double p1, double p2, double p3, double t) {
        double t2 = t * t;
        double t3 = t2 * t;
        return 0.5 * (
                (2.0 * p1) +
                        (-p0 + p2) * t +
                        (2.0 * p0 - 5.0 * p1 + 4.0 * p2 - p3) * t2 +
                        (-p0 + 3.0 * p1 - 3.0 * p2 + p3) * t3
        );
    }

    public static int clampIndex(int idx, int size) {
        if (idx < 0) return 0;
        if (idx >= size) return size - 1;
        return idx;
    }

    public static double clampto1(double t) {
        if (t < 0.0) return 0.0;
        if (t > 1.0) return 1.0;
        return t;
    }

    public static double bSpline(double p0, double p1, double p2, double p3, double t) {
        double invT = 1.0 - t;
        double t2 = t * t;
        double t3 = t2 * t;
        double w0 = (invT * invT * invT) / 6.0;
        double w1 = (3.0 * t3 - 6.0 * t2 + 4.0) / 6.0;
        double w2 = (-3.0 * t3 + 3.0 * t2 + 3.0 * t + 1.0) / 6.0;
        double w3 = t3 / 6.0;
        return w0 * p0 + w1 * p1 + w2 * p2 + w3 * p3;
    }

    @FunctionalInterface
    public interface Sep1DIntpFn {

        double calc(double a, double b, double c, double d, double e);

    }

}
