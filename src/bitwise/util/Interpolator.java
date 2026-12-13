package bitwise.util;

import java.util.function.ToDoubleFunction;

public class Interpolator {

	public static double[] interpolate(double[] sample,
			int inX, int inY, int inZ,
			int outX, int outY, int outZ,
			boolean cellCentered, boolean samesum,
			ToDoubleFunction<Double> map) {
		double d0 = 0.0D;
		if (samesum) {
			for (double v : sample) {
				d0 += v;
			}
		}
		double dstSum = 0.0;
		double[] dst = new double[outX * outY * outZ];

		for (int i = 0; i < outX; i++) {
			double gx = MathHelper.mapCoord(i, outX, inX, cellCentered);
			int x0 = (int) Math.floor(gx);
			int x1 = Math.min(x0 + 1, inX - 1);
			double tx = gx - x0;

			for (int j = 0; j < outZ; j++) {
				double gz = MathHelper.mapCoord(j, outZ, inZ, cellCentered);
				int z0 = (int) Math.floor(gz);
				int z1 = Math.min(z0 + 1, inZ - 1);
				double tz = gz - z0;

				for (int k = 0; k < outY; k++) {
					double gy = MathHelper.mapCoord(k, outY, inY, cellCentered);
					int y0 = (int) Math.floor(gy);
					int y1 = Math.min(y0 + 1, inY - 1);
					double ty = gy - y0;

					// 8 corner densities: (x0/x1, y0/y1, z0/z1)
					double c000 = sample[MathHelper.getIndex(x0, y0, z0, inX, inY, inZ)];
					double c100 = sample[MathHelper.getIndex(x1, y0, z0, inX, inY, inZ)];
					double c010 = sample[MathHelper.getIndex(x0, y1, z0, inX, inY, inZ)];
					double c110 = sample[MathHelper.getIndex(x1, y1, z0, inX, inY, inZ)];
					double c001 = sample[MathHelper.getIndex(x0, y0, z1, inX, inY, inZ)];
					double c101 = sample[MathHelper.getIndex(x1, y0, z1, inX, inY, inZ)];
					double c011 = sample[MathHelper.getIndex(x0, y1, z1, inX, inY, inZ)];
					double c111 = sample[MathHelper.getIndex(x1, y1, z1, inX, inY, inZ)];
					double ux = map.applyAsDouble(tx);
					double uy = map.applyAsDouble(ty);
					double uz = map.applyAsDouble(tz);
					// 1. Interpolate along X (4 edges)
					double c00 = c000 + ux * (c100 - c000);
					double c10 = c010 + ux * (c110 - c010);
					double c01 = c001 + ux * (c101 - c001);
					double c11 = c011 + ux * (c111 - c011);

					// 2. Interpolate along Y (using ty)
					double c0 = c00 + uy * (c10 - c00);
					double c1 = c01 + uy * (c11 - c01);

					// 3. Interpolate along Z (using tz)
					double val = c0 + uz * (c1 - c0);

					int dstIdx = MathHelper.getIndex(i, k, j, outX, outY, outZ);
					dst[dstIdx] = val;
					dstSum += val;
				}
			}
		}

		if (samesum && dstSum != 0.0) {
			double srcMean = d0 / (inX * inY * inZ);
			double dstMean = dstSum / (outX * outY * outZ);
			double scale = srcMean / dstMean;
			for (int n = 0; n < dst.length; n++) {
				dst[n] *= scale;
			}
		}
		return dst;
	}

	public static double[] interpolate(double[] sample,
			int inX, int inY, int inZ,
			int outX, int outY, int outZ,
			boolean cellCentered, boolean samesum) {
		return interpolate(sample, inX, inY, inZ, outX, outY, outZ, cellCentered, samesum, x -> x);
	}

	public static double[] intp_smoothstep(double[] sample,
			int inX, int inY, int inZ,
			int outX, int outY, int outZ,
			boolean cellCentered, boolean samesum) {
		return interpolate(sample, inX, inY, inZ, outX, outY, outZ, cellCentered, samesum, MathHelper::smoothstep);
	}

	public static double[] intp_smootherstep(double[] sample,
			int inX, int inY, int inZ,
			int outX, int outY, int outZ,
			boolean cellCentered, boolean samesum) {
		return interpolate(sample, inX, inY, inZ, outX, outY, outZ, cellCentered, samesum, MathHelper::smootherstep);
	}

	public static double[] intp_sep1d(double[] sample,
			int inX, int inY, int inZ,
			int outX, int outY, int outZ,
			boolean cellCentered, boolean samesum,
			MathHelper.Sep1DIntpFn fn) {
		double srcSum = 0.0;
		if (samesum) {
			for (double v : sample) {
				srcSum += v;
			}
		}

		// Pass 1: X -> (outX, inY, inZ)
		double[] passX = new double[outX * inY * inZ];
		int[] xIdx0 = new int[outX];
		int[] xIdx1 = new int[outX];
		int[] xIdx2 = new int[outX];
		int[] xIdx3 = new int[outX];
		double[] xFrac = new double[outX];

		for (int i = 0; i < outX; i++) {
			double gx = MathHelper.mapCoord(i, outX, inX, cellCentered);
			int base = (int) Math.floor(gx);
			xFrac[i] = MathHelper.clampto1(gx - base);
			xIdx1[i] = MathHelper.clampIndex(base, inX);
			xIdx0[i] = MathHelper.clampIndex(base - 1, inX);
			xIdx2[i] = MathHelper.clampIndex(base + 1, inX);
			xIdx3[i] = MathHelper.clampIndex(base + 2, inX);
		}

		for (int iz = 0; iz < inZ; iz++) {
			for (int iy = 0; iy < inY; iy++) {
				for (int i = 0; i < outX; i++) {
					double p0 = sample[MathHelper.getIndex(xIdx0[i], iy, iz, inX, inY, inZ)];
					double p1 = sample[MathHelper.getIndex(xIdx1[i], iy, iz, inX, inY, inZ)];
					double p2 = sample[MathHelper.getIndex(xIdx2[i], iy, iz, inX, inY, inZ)];
					double p3 = sample[MathHelper.getIndex(xIdx3[i], iy, iz, inX, inY, inZ)];
					double val = fn.calc(p0, p1, p2, p3, xFrac[i]);
					passX[MathHelper.getIndex(i, iy, iz, outX, inY, inZ)] = val;
				}
			}
		}

		// Pass 2: Y -> (outX, outY, inZ)
		double[] passXY = new double[outX * outY * inZ];
		int[] yIdx0 = new int[outY];
		int[] yIdx1 = new int[outY];
		int[] yIdx2 = new int[outY];
		int[] yIdx3 = new int[outY];
		double[] yFrac = new double[outY];

		for (int k = 0; k < outY; k++) {
			double gy = MathHelper.mapCoord(k, outY, inY, cellCentered);
			int base = (int) Math.floor(gy);
			yFrac[k] = MathHelper.clampto1(gy - base);
			yIdx1[k] = MathHelper.clampIndex(base, inY);
			yIdx0[k] = MathHelper.clampIndex(base - 1, inY);
			yIdx2[k] = MathHelper.clampIndex(base + 1, inY);
			yIdx3[k] = MathHelper.clampIndex(base + 2, inY);
		}

		for (int iz = 0; iz < inZ; iz++) {
			for (int i = 0; i < outX; i++) {
				for (int k = 0; k < outY; k++) {
					double p0 = passX[MathHelper.getIndex(i, yIdx0[k], iz, outX, inY, inZ)];
					double p1 = passX[MathHelper.getIndex(i, yIdx1[k], iz, outX, inY, inZ)];
					double p2 = passX[MathHelper.getIndex(i, yIdx2[k], iz, outX, inY, inZ)];
					double p3 = passX[MathHelper.getIndex(i, yIdx3[k], iz, outX, inY, inZ)];
					double val = fn.calc(p0, p1, p2, p3, yFrac[k]);
					passXY[MathHelper.getIndex(i, k, iz, outX, outY, inZ)] = val;
				}
			}
		}

		// Pass 3: Z -> (outX, outY, outZ)
		double[] dst = new double[outX * outY * outZ];
		int[] zIdx0 = new int[outZ];
		int[] zIdx1 = new int[outZ];
		int[] zIdx2 = new int[outZ];
		int[] zIdx3 = new int[outZ];
		double[] zFrac = new double[outZ];

		for (int j = 0; j < outZ; j++) {
			double gz = MathHelper.mapCoord(j, outZ, inZ, cellCentered);
			int base = (int) Math.floor(gz);
			zFrac[j] = MathHelper.clampto1(gz - base);
			zIdx1[j] = MathHelper.clampIndex(base, inZ);
			zIdx0[j] = MathHelper.clampIndex(base - 1, inZ);
			zIdx2[j] = MathHelper.clampIndex(base + 1, inZ);
			zIdx3[j] = MathHelper.clampIndex(base + 2, inZ);
		}

		double dstSum = 0.0;
		for (int i = 0; i < outX; i++) {
			for (int k = 0; k < outY; k++) {
				for (int j = 0; j < outZ; j++) {
					double p0 = passXY[MathHelper.getIndex(i, k, zIdx0[j], outX, outY, inZ)];
					double p1 = passXY[MathHelper.getIndex(i, k, zIdx1[j], outX, outY, inZ)];
					double p2 = passXY[MathHelper.getIndex(i, k, zIdx2[j], outX, outY, inZ)];
					double p3 = passXY[MathHelper.getIndex(i, k, zIdx3[j], outX, outY, inZ)];
					double val = fn.calc(p0, p1, p2, p3, zFrac[j]);
					dst[MathHelper.getIndex(i, k, j, outX, outY, outZ)] = val;
					dstSum += val;
				}
			}
		}

		if (samesum && dstSum != 0.0) {
			double srcMean = srcSum / ((double) inX * inY * inZ);
			double dstMean = dstSum / ((double) outX * outY * outZ);
			double scale = srcMean / dstMean;
			for (int n = 0; n < dst.length; n++) {
				dst[n] *= scale;
			}
		}

		return dst;
	}

	public static double[] intp_CatmullRom(double[] sample,
			int inX, int inY, int inZ,
			int outX, int outY, int outZ,
			boolean cellCentered, boolean samesum) {
		return intp_sep1d(sample, inX, inY, inZ, outX, outY, outZ, cellCentered, samesum, MathHelper::catmullRom);
	}

	public static double[] intp_Bspl(double[] sample,
			int inX, int inY, int inZ,
			int outX, int outY, int outZ,
			boolean cellCentered, boolean samesum) {
		return intp_sep1d(sample, inX, inY, inZ, outX, outY, outZ, cellCentered, samesum, MathHelper::bSpline);
	}

}
