package bitwise.noise.beta;

import java.util.Random;

import bitwise.pekora.GenVer;

public class PerlinNoise extends Synth {
	private ImprovedNoise[] noiseLevels;
	private int levels;

	public PerlinNoise(Random random, int levels) {
		this.levels = levels;
		this.noiseLevels = new ImprovedNoise[levels];

		for (int var3 = 0; var3 < levels; var3++) {
			this.noiseLevels[var3] = new ImprovedNoise(random);
		}
	}

	public double getValue(double x, double y) {
		double var5 = 0.0;
		double var7 = 1.0;

		for (int var9 = 0; var9 < this.levels; var9++) {
			var5 += this.noiseLevels[var9].getValue(x * var7, y * var7) / var7;
			var7 /= 2.0;
		}

		return var5;
	}

	public double[] getRegion(double[] buffer, double x, double y, double z, int xSize, int ySize, int zSize, double xScale, double yScale, double zScale) {
		if (buffer == null) {
			buffer = new double[xSize * ySize * zSize];
		} else {
			for (int var17 = 0; var17 < buffer.length; var17++) {
				buffer[var17] = 0.0;
			}
		}

		double var20 = 1.0;

		for (int var19 = 0; var19 < this.levels; var19++) {
			this.noiseLevels[var19].add(buffer, x, y, z, xSize, ySize, zSize, xScale * var20, yScale * var20, zScale * var20, var20);
			var20 /= 2.0;
		}

		return buffer;
	}
	
	public void getRegion(
			GenVer.ArrayFiller filler,
			double x, double y, double z,
			int xSize, int ySize, int zSize,
			double xScale, double yScale, double zScale) {
		int size = xSize * ySize * zSize;
		double[] buffer = filler.fill(size);
		double var20 = 1.0;
		for (int var19 = 0; var19 < this.levels; var19++) {
			this.noiseLevels[var19].add(buffer, x, y, z, xSize, ySize, zSize, xScale * var20, yScale * var20, zScale * var20, var20);
			var20 /= 2.0;
		}
	}
	
	public void getRegion(
			GenVer.ArrayFiller filler,
			double x, double z,
			int xSize, int zSize,
			double xScale, double zScale) {
		this.getRegion(filler, x, 10.0D, z, xSize, 1, zSize, xScale, 1.0D, zScale);
	}

	public double[] getRegion(double[] sr, int x, int z, int xSize, int zSize, double xScale, double zScale, double pow) {
		return this.getRegion(sr, x, 10.0, z, xSize, 1, zSize, xScale, 1.0, zScale);
	}
}
