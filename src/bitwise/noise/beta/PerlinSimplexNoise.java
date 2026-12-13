package bitwise.noise.beta;

import java.util.Random;

public class PerlinSimplexNoise extends Synth {
	private SimplexNoise[] noiseLevels;
	private int octaves;

	public PerlinSimplexNoise(Random random, int levels) {
		this.octaves = levels;
		this.noiseLevels = new SimplexNoise[levels];

		for (int var3 = 0; var3 < levels; var3++) {
			this.noiseLevels[var3] = new SimplexNoise(random);
		}
	}

	public double[] getRegion(double[] buffer, double x, double y, int xSize, int ySize, double xScale, double yScale, double sizeScale) {
		return this.getRegion(buffer, x, y, xSize, ySize, xScale, yScale, sizeScale, 0.5);
	}

	public double[] getRegion(double[] buffer, double x, double y, int xSize, int ySize, double xScale, double yScale, double sizeScale, double powScale) {
		xScale /= 1.5;
		yScale /= 1.5;
		if (buffer != null && buffer.length >= xSize * ySize) {
			for (int var16 = 0; var16 < buffer.length; var16++) {
				buffer[var16] = 0.0;
			}
		} else {
			buffer = new double[xSize * ySize];
		}

		double var23 = 1.0;
		double var18 = 1.0;

		for (int var20 = 0; var20 < this.octaves; var20++) {
			this.noiseLevels[var20].add(buffer, x, y, xSize, ySize, xScale * var18, yScale * var18, 0.55 / var23);
			var18 *= sizeScale;
			var23 *= powScale;
		}

		return buffer;
	}
}
