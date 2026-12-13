package bitwise.noise.beta;

import java.util.Random;

import bitwise.util.MathHelper;

public class SimplexNoise {
	private static int[][] grad3 = new int[][]{
		{1, 1, 0}, {-1, 1, 0}, {1, -1, 0}, {-1, -1, 0}, {1, 0, 1}, {-1, 0, 1}, {1, 0, -1}, {-1, 0, -1}, {0, 1, 1}, {0, -1, 1}, {0, 1, -1}, {0, -1, -1}
	};
	private int[] p = new int[512];
	public double xo;
	public double yo;
	public double zo;
	private static final double F2 = 0.5 * (Math.sqrt(3.0) - 1.0);
	private static final double G2 = (3.0 - Math.sqrt(3.0)) / 6.0;

	public SimplexNoise() {
		this(new Random());
	}

	public SimplexNoise(Random random) {
		this.xo = random.nextDouble() * 256.0;
		this.yo = random.nextDouble() * 256.0;
		this.zo = random.nextDouble() * 256.0;
		int var2 = 0;

		while (var2 < 256) {
			this.p[var2] = var2++;
		}

		for (int var5 = 0; var5 < 256; var5++) {
			int var3 = random.nextInt(256 - var5) + var5;
			int var4 = this.p[var5];
			this.p[var5] = this.p[var3];
			this.p[var3] = var4;
			this.p[var5 + 256] = this.p[var5];
		}
	}

	public void add(double[] buffer, double _x, double _y, int xSize, int ySize, double xs, double ys, double pow) {
		int var14 = 0;

		for (int var15 = 0; var15 < xSize; var15++) {
			double var16 = (_x + var15) * xs + this.xo;

			for (int var18 = 0; var18 < ySize; var18++) {
				double var19 = (_y + var18) * ys + this.yo;
				double var27 = (var16 + var19) * F2;
				int var29 = MathHelper.fastfloor(var16 + var27);
				int var30 = MathHelper.fastfloor(var19 + var27);
				double var31 = (var29 + var30) * G2;
				double var33 = var29 - var31;
				double var35 = var30 - var31;
				double var37 = var16 - var33;
				double var39 = var19 - var35;
				byte var41;
				byte var42;
				if (var37 > var39) {
					var41 = 1;
					var42 = 0;
				} else {
					var41 = 0;
					var42 = 1;
				}

				double var43 = var37 - var41 + G2;
				double var45 = var39 - var42 + G2;
				double var47 = var37 - 1.0 + 2.0 * G2;
				double var49 = var39 - 1.0 + 2.0 * G2;
				int var51 = var29 & 0xFF;
				int var52 = var30 & 0xFF;
				int var53 = this.p[var51 + this.p[var52]] % 12;
				int var54 = this.p[var51 + var41 + this.p[var52 + var42]] % 12;
				int var55 = this.p[var51 + 1 + this.p[var52 + 1]] % 12;
				double var56 = 0.5 - var37 * var37 - var39 * var39;
				double var21;
				if (var56 < 0.0) {
					var21 = 0.0;
				} else {
					var56 *= var56;
					var21 = var56 * var56 * MathHelper.dot(grad3[var53], var37, var39);
				}

				double var58 = 0.5 - var43 * var43 - var45 * var45;
				double var23;
				if (var58 < 0.0) {
					var23 = 0.0;
				} else {
					var58 *= var58;
					var23 = var58 * var58 * MathHelper.dot(grad3[var54], var43, var45);
				}

				double var60 = 0.5 - var47 * var47 - var49 * var49;
				double var25;
				if (var60 < 0.0) {
					var25 = 0.0;
				} else {
					var60 *= var60;
					var25 = var60 * var60 * MathHelper.dot(grad3[var55], var47, var49);
				}

				buffer[var14++] += 70.0 * (var21 + var23 + var25) * pow;
			}
		}
	}
}
