package bitwise.noise;

import java.util.Random;

public class Noises {
	
	final static byte perlinRes = 127;
    static final double[] PERLIN = new double[perlinRes + 1];
	static {
		Random r = new Random(0);
	    for (byte i = 0; i < perlinRes; i++) {
	        PERLIN[i] = r.nextDouble();
	    }
	}
	
	public static double noise(double x, double y) {
        long xi = (long) Math.floor(x);
        long yi = (long) Math.floor(y);
        double xd = x - xi;
        double yd = y - yi;
        double r = 0;
        for (int i = 0; i < 2; i++) {
            int of = (int) (((xi + (yi << 4)) % perlinRes + perlinRes) % perlinRes);
            double rx = (1 - Math.cos(xd * Math.PI)) * 0.5;
            double ry = (1 - Math.cos(yd * Math.PI)) * 0.5;
            double n1 = PERLIN[of];
            n1 += rx * (PERLIN[(of + 1) % perlinRes] - n1);
            double n2 = PERLIN[(of + 16) % perlinRes];
            n2 += rx * (PERLIN[(of + 17) % perlinRes] - n2);
            r += (n1 + ry * (n2 - n1));
            xi <<= 1;
            xd *= 2;
            yi <<= 1;
            yd *= 2;
            if (xd >= 1) { xi++; xd--; }
            if (yd >= 1) { yi++; yd--; }
        }
        return r;
    }
	
	public static double texNoise(double x, double y) {
        int xi = (int) Math.floor(x);
        int yi = (int) Math.floor(y);
        double xd = x - xi;
        double yd = y - yi;
        double r = 0;
        double a = 0.5;
        for (int i = 0; i < 4; i++) {
            int of = xi + (yi << 4);
            double rx = (1 - Math.cos(xd * Math.PI)) * 0.5;
            double ry = (1 - Math.cos(yd * Math.PI)) * 0.5;
            int wrapped = Math.floorMod(of, perlinRes);
            double n1 = PERLIN[wrapped];
            double n2 = PERLIN[Math.floorMod(wrapped + 1, perlinRes)];
            double n3 = PERLIN[Math.floorMod(wrapped + 16, perlinRes)];
            double n4 = PERLIN[Math.floorMod(wrapped + 17, perlinRes)];
            n1 += rx * (n2 - n1);
            n3 += rx * (n4 - n3);
            r += (n1 + ry * (n3 - n1)) * a;
            a *= 0.5;
            xi <<= 1;
            xd *= 2;
            yi <<= 1;
            yd *= 2;
            if (xd >= 1) {
                xi++;
                xd -= 1;
            }
            if (yd >= 1) {
                yi++;
                yd -= 1;
            }
        }
        return r;
    }
	
    // ---- 3D value noise (hash based, works for any coordinate) ----

	public static double hash3(int x, int y, int z, int seed) {
        int h = x * 374761393 + y * 668265263 + z * 1274126177 + seed * 362437;
        h = (h ^ (h >>> 13)) * 1274126177;
        h ^= h >>> 16;
        return (h & 0xFFFFFF) * (1.0 / 0x1000000);
    }

    /** Smooth 3D value noise in [0, 1). */
	public static double noise3(double x, double y, double z, int seed) {
        int xi = (int) (long) Math.floor(x), yi = (int) (long) Math.floor(y), zi = (int) (long) Math.floor(z);
        double xf = x - xi, yf = y - yi, zf = z - zi;
        xf = xf * xf * (3 - 2 * xf);
        yf = yf * yf * (3 - 2 * yf);
        zf = zf * zf * (3 - 2 * zf);
        double c000 = hash3(xi, yi, zi, seed), c100 = hash3(xi + 1, yi, zi, seed);
        double c010 = hash3(xi, yi + 1, zi, seed), c110 = hash3(xi + 1, yi + 1, zi, seed);
        double c001 = hash3(xi, yi, zi + 1, seed), c101 = hash3(xi + 1, yi, zi + 1, seed);
        double c011 = hash3(xi, yi + 1, zi + 1, seed), c111 = hash3(xi + 1, yi + 1, zi + 1, seed);
        double x00 = c000 + xf * (c100 - c000), x10 = c010 + xf * (c110 - c010);
        double x01 = c001 + xf * (c101 - c001), x11 = c011 + xf * (c111 - c011);
        double y0 = x00 + yf * (x10 - x00), y1 = x01 + yf * (x11 - x01);
        return y0 + zf * (y1 - y0);
    }
	

    public static double smoothstep(double edge0, double edge1, double x) {
        double t = (x - edge0) / (edge1 - edge0);
        t = Math.clamp(t, 0.0, 1.0);
        return t * t * (3.0 - 2.0 * t);
    }

}
