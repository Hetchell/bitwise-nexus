package bitwise.pekora.beta;

import java.util.Arrays;
import java.util.Random;

import bitwise.Nexus;
import bitwise.noise.Noises;
import bitwise.noise.beta.PerlinNoise;
import bitwise.pekora.Config;
import bitwise.pekora.GenVer;
import bitwise.terraingen.Caves;
import bitwise.terraingen.Terrain;
import bitwise.util.Interpolator;
import bitwise.util.MathHelper;
import bitwise.pekora.GenVer;

public class LevelRandomSourceBeta extends GenVer {
	
	public LevelRandomSourceBeta(long seed) {
		this.random = new Random(seed);
		this.lperlinNoise1 = new PerlinNoise(this.random, 16);
		this.lperlinNoise2 = new PerlinNoise(this.random, 16);
		this.perlinNoise1 = new PerlinNoise(this.random, 8);
		this.perlinNoise2 = new PerlinNoise(this.random, 4);
		this.perlinNoise3 = new PerlinNoise(this.random, 4);
		this.scaleNoise = new PerlinNoise(this.random, 10);
		this.depthNoise = new PerlinNoise(this.random, 16);
		this.forestNoise = new PerlinNoise(this.random, 8);
	}
	
	public double[] fillArr(byte[] data, long cx, long cy, long cz) {
        final int size = Config.CHUNK_SIZE[0]; // 64
        final int inX = 5, inY = 17, inZ = 5;
        final double stepXZ = (double) size / (inX - 1); // 64.0 / 4.0  = 16.0
        final double stepY  = (double) size / (inY - 1); // 64.0 / 16.0 =  4.0

        int baseX = (int)cx *  4;
        int baseY = (int) cy *  65; //don't know why this 65(not 64)20 removes 2-block shelf per 64 interval.
        int baseZ = (int) cz * 4;

        double[] coarse = this.getHeightsLegacyModded(null,
                baseX, baseY, baseZ, stepXZ, stepY, inX, inY, inZ);
        double[] density = Interpolator.interpolate(coarse, inX, inY, inZ, size, size, size, false, false);

        // 3. Populate chunk blocks: (i = X, j = Z, k = Y)
        for (int i = 0; i < size; i++) {
            for (int j = 0; j < size; j++) {
                for (int k = 0; k < size; k++) {
                    double d0 = density[MathHelper.getIndex(i, k, j, size, size, size)];
                    byte block = (d0 > 0.0D) ? Nexus.STONE : Nexus.AIR;
                    data[i | (k << 6) | (j << 12)] = block;
                }
            }
        }
		return density;
    }
	
	public void populate(byte[] data, long cx, long cy, long cz) {
		double[] p_102303k_ = this.fillArr(data, cx, cy, cz);
		this.biomeFill(data, p_102303k_, cx, cy, cz);
	}

	public void biomeFill(byte[] data, double[] density, long cx, long cy, long cz) {
		final int dirtDepth = 4;
		final int size = Config.CHUNK_SIZE[0]; // 64
		for (int i = 0; i < size; i++) {
			for (int j = 0; j < size; j++) {
				long wx = cx*size + i;
				long wz = cz*size + j;

				int run = 0;
				boolean biomeSet = false;
				boolean layerSet = false;
				byte top = Nexus.GRASS;
				byte sub = Nexus.DIRT;
				double b1 = 0.0, b2 = 0.0;

				// Optional: per-column mountain lift / wobble if your density generator computes it
				double colLift = density[i + j] * density[i + j*i];
				colLift = density[MathHelper.getIndex(i, 40, j, size, size, size)];
				double wob = 10;

				for (int k = 0; k < size; k++) {
					double d0 = density[MathHelper.getIndex(i, k, j, size, size, size)];
					byte block;

					if (d0 <= 0.0D) {
						block = Nexus.AIR;
						run = 0;
					} else {
						long wy = cy*size + k;
						run++;

						if (run <= 5) {
							if (!biomeSet) {
								biomeSet = true;
								double val = Noises.noise((double)wx /1400, (double)wz /1400) + d0*d0/191203;
								//System.out.println(wx + "," + wz + "," + val);
								if (val < 0.85) {
									top = sub = Nexus.SAND;
								} else if (val > 1.4 && val < 1.85) {
									top = sub = Nexus.SNOW;
								} else if (val > 1.85) {
									top = sub = Nexus.ICE;
								} else if (Nexus.isAutumnForest(wx, wz, val)) {
									top = Nexus.AUTUMN_GRASS;
								}
							}

							byte tp = top;
							byte sb = sub;

							if (colLift > 1.0) {
								double alt = Nexus.TBASE - wy + wob;
								double snowP = MathHelper.smoothstep(0.38 * Nexus.MTN_H, 0.52 * Nexus.MTN_H, alt);
								double rockP = MathHelper.smoothstep(0.20 * Nexus.MTN_H, 0.34 * Nexus.MTN_H, alt);
								int hx = (int) wx, hy = (int) wy, hz = (int) wz;
								if (Noises.hash3(hx, hy, hz, 0x72) < snowP) {
									tp = sb = Nexus.SNOW;
								} else if (Noises.hash3(hx, hy, hz, 0x73) < rockP) {
									tp = sb = Nexus.STONE;
								}
							}

							block = (byte) (run == 1 ? tp : sb);
						} else {
							if (!layerSet) {
								layerSet = true;
								b1 = Caves.layer1(wx, wz);
								b2 = Caves.layer2(wx, wz);
							}
							block = Caves.layerBlock(wy - Nexus.TBASE, b1, b2, (int) wx, (int) wy, (int) wz);
						}
					}

					data[i | (k << 6) | (j << 12)] = block;
				}
			}
		}
	}
	
	
	private void populate1(byte[] data, long cx, long cy, long cz) {
		//this.getChunk((int)x, (int)z, data);
		final int size = Nexus.SIZE; // 64
	    final int periodY = size * 4; // 256-block vertical repeat
	    final int coarseX = 4, coarseY = 16, coarseZ = 4;
	    final int gxN = coarseX + 1, gyN = coarseY + 1, gzN = coarseZ + 1;

	    // Keep cx and cz unclamped so Beta's Far Lands behavior stays intact.
	    this.buffer = this.getHeights2(this.buffer, (int) cx * coarseX, 0, (int) cz * coarseZ, gxN, gyN, gzN);

	    // Precompute interpolated 128-step Beta density column for each (ix, iz) coarse cell
	    // across Beta's 16 coarse Y intervals * 8 substeps = 128 vertical samples.
	    double[][][] colDens = new double[coarseX * 4][coarseZ * 4][128];

	    for (int ix = 0; ix < coarseX; ix++) {
	        for (int iz = 0; iz < coarseZ; iz++) {
	            for (int iy = 0; iy < coarseY; iy++) {
	                double n000 = this.buffer[((ix + 0) * gzN + (iz + 0)) * gyN + (iy + 0)];
	                double n010 = this.buffer[((ix + 0) * gzN + (iz + 1)) * gyN + (iy + 0)];
	                double n100 = this.buffer[((ix + 1) * gzN + (iz + 0)) * gyN + (iy + 0)];
	                double n110 = this.buffer[((ix + 1) * gzN + (iz + 1)) * gyN + (iy + 0)];

	                double n001 = this.buffer[((ix + 0) * gzN + (iz + 0)) * gyN + (iy + 1)];
	                double n011 = this.buffer[((ix + 0) * gzN + (iz + 1)) * gyN + (iy + 1)];
	                double n101 = this.buffer[((ix + 1) * gzN + (iz + 0)) * gyN + (iy + 1)];
	                double n111 = this.buffer[((ix + 1) * gzN + (iz + 1)) * gyN + (iy + 1)];

	                for (int sy = 0; sy < 8; sy++) {
	                    double vy = sy / 8.0;
	                    double v00 = n000 + (n001 - n000) * vy;
	                    double v01 = n010 + (n011 - n010) * vy;
	                    double v10 = n100 + (n101 - n100) * vy;
	                    double v11 = n110 + (n111 - n110) * vy;

	                    int byIdx = iy * 8 + sy; // 0..127
	                    for (int sx = 0; sx < 4; sx++) {
	                        double vx = sx / 4.0;
	                        double u0 = v00 + (v10 - v00) * vx;
	                        double u1 = v01 + (v11 - v01) * vx;

	                        for (int sz = 0; sz < 4; sz++) {
	                            double vz = sz / 4.0;
	                            colDens[ix * 4 + sx][iz * 4 + sz][byIdx] = u0 + (u1 - u0) * vz;
	                        }
	                    }
	                }
	            }
	        }
	    }

	    // Fill the 64x64x64 chunk using a 256-block repeating vertical phase.
	    // 256 Nexus Y blocks map onto 128 Beta vertical samples (2 blocks per Beta sample).
	    for (int lx = 0; lx < size; lx++) {
	        int bxSample = Math.min(15, lx / 4);
	        for (int lz = 0; lz < size; lz++) {
	            int bzSample = Math.min(15, lz / 4);
	            double[] betaCol = colDens[bxSample][bzSample];

	            for (int ly = 0; ly < size; ly++) {
	                long wy = cy * 64L + ly;
	                int phase256 = (int) Math.floorMod(wy, periodY); // 0..255, repeats every 256 blocks
	                int betaIdx = Math.min(127, phase256 / 2);      // 0..127 across 256 blocks
	                double dens = betaCol[betaIdx];

	                int idx = lx | (ly << 6) | (lz << 12);
	                data[idx] = dens > 0.0 ? Nexus.STONE : Nexus.AIR;
	            }
	        }
	    }
	    this.surface(data, cx, cy, cz, size, periodY, colDens);
	}
	
	public void surface(byte[] data, long cx, long cy, long cz, int size, int periodY, double[][][] colDens) {
	    // Surface pass: check above (wy - 1) in the same 256-block cycle so surfaces stay accurate
	    // even when terrain starts/ends across chunk boundaries.
	    this.sandBuffer = this.perlinNoise2.getRegion(this.sandBuffer, (int) cx * 16, (int) cz * 16, 0.0, 16, 16, 1, 0.03125, 0.03125, 1.0);
	    this.gravelBuffer = this.perlinNoise2.getRegion(this.gravelBuffer, (int) cx * 16, 109.0134, (int) cz * 16, 16, 1, 16, 0.03125, 1.0, 0.03125);
	    this.depthBuffer = this.perlinNoise3.getRegion(this.depthBuffer, (int) cx * 16, (int) cz * 16, 0.0, 16, 16, 1, 0.0625, 0.0625, 0.0625);

	    for (int lx = 0; lx < size; lx++) {
	        int sxIdx = Math.min(15, lx / 4);
	        for (int lz = 0; lz < size; lz++) {
	            int szIdx = Math.min(15, lz / 4);
	            int bufIdx = sxIdx + szIdx * 16;

	            boolean hasSand = this.sandBuffer[bufIdx] + this.random.nextDouble() * 0.2 > 0.0;
	            boolean hasGravel = this.gravelBuffer[bufIdx] + this.random.nextDouble() * 0.2 > 3.0;
	            int depth = (int) (this.depthBuffer[bufIdx] / 3.0 + 3.0 + this.random.nextDouble() * 0.25);

	            int run = -1;
	            byte topBlock = Nexus.GRASS;
	            byte fillerBlock = Nexus.DIRT;

	            // If the block immediately above ly = 0 (at wy - 1 in the 256 cycle) is solid stone,
	            // we are already underground at the top of this chunk.
	            long wyTop = cy * 64L;
	            int abovePhase = (int) Math.floorMod(wyTop - 1L, periodY);
	            double aboveDens = colDens[sxIdx][szIdx][Math.min(127, abovePhase / 2)];
	            boolean alreadyUnderground = aboveDens > 0.0;
	            if (alreadyUnderground) {
	                run = depth;
	                fillerBlock = hasSand ? Nexus.SAND : (hasGravel ? Nexus.GRAVEL : Nexus.DIRT);
	            }

	            for (int ly = 0; ly < size; ly++) {
	                int idx = lx | (ly << 6) | (lz << 12);
	                byte cur = data[idx];
	                if (cur == Nexus.AIR) {
	                    run = -1;
	                } else if (cur == Nexus.STONE) {
	                    if (run == -1) {
	                        if (depth <= 0) {
	                            topBlock = Nexus.AIR;
	                            fillerBlock = Nexus.STONE;
	                        } else if (hasSand) {
	                            topBlock = Nexus.SAND;
	                            fillerBlock = Nexus.SAND;
	                        } else if (hasGravel) {
	                            topBlock = Nexus.GRAVEL;
	                            fillerBlock = Nexus.GRAVEL;
	                        } else {
	                            topBlock = Nexus.GRASS;
	                            fillerBlock = Nexus.DIRT;
	                        }
	                        run = depth;
	                        if (topBlock != Nexus.AIR) data[idx] = topBlock;
	                    } else if (run > 0) {
	                        run--;
	                        data[idx] = fillerBlock;
	                        if (run == 0 && fillerBlock == Nexus.SAND) {
	                            run = this.random.nextInt(4);
	                            fillerBlock = Nexus.CLAY;
	                        }
	                    }
	                }
	            }
	        }
	    }
	}
	
	private Random random;
	private PerlinNoise lperlinNoise1;
	private PerlinNoise lperlinNoise2;
	private PerlinNoise perlinNoise1;
	private PerlinNoise perlinNoise2;
	private PerlinNoise perlinNoise3;
	public PerlinNoise scaleNoise;
	public PerlinNoise depthNoise;
	public PerlinNoise forestNoise;
	private double[] buffer;
	private double[] sandBuffer = new double[256];
	private double[] gravelBuffer = new double[256];
	private double[] depthBuffer = new double[256];
	double[] pnr;
	double[] ar;
	double[] br;
	double[] sr;
	double[] dr;
	ThreadLocal<double[]> pnr_loc = ThreadLocal.withInitial(() -> new double[0]);
	ThreadLocal<double[]> ar_loc = ThreadLocal.withInitial(() -> new double[0]);
	ThreadLocal<double[]> br_loc = ThreadLocal.withInitial(() -> new double[0]);
	ThreadLocal<double[]> sr_loc = ThreadLocal.withInitial(() -> new double[0]);
	ThreadLocal<double[]> dr_loc = ThreadLocal.withInitial(() -> new double[0]);

	public void remove() {
		this.pnr_loc.remove();
		this.ar_loc.remove();
		this.br_loc.remove();
		this.sr_loc.remove();
		this.dr_loc.remove();
	}
	
	public void prepareHeights(int xOffs, int zOffs, byte[] blocks) {
		byte var6 = 4;
		byte var7 = 16;
		int var8 = var6 + 1;
		int var9 = var7 + 1;
		int var10 = var6 + 1;
		this.buffer = this.getHeights(this.buffer, xOffs * var6, 0, zOffs * var6, var8, var9, var10);

		for (int var11 = 0; var11 < var6; var11++) {
			for (int var12 = 0; var12 < var6; var12++) {
				for (int var13 = 0; var13 < var7; var13++) {
					double var14 = 0.125;
					double var16 = this.buffer[((var11 + 0) * var10 + var12 + 0) * var9 + var13 + 0];
					double var18 = this.buffer[((var11 + 0) * var10 + var12 + 1) * var9 + var13 + 0];
					double var20 = this.buffer[((var11 + 1) * var10 + var12 + 0) * var9 + var13 + 0];
					double var22 = this.buffer[((var11 + 1) * var10 + var12 + 1) * var9 + var13 + 0];
					double var24 = (this.buffer[((var11 + 0) * var10 + var12 + 0) * var9 + var13 + 1] - var16) * var14;
					double var26 = (this.buffer[((var11 + 0) * var10 + var12 + 1) * var9 + var13 + 1] - var18) * var14;
					double var28 = (this.buffer[((var11 + 1) * var10 + var12 + 0) * var9 + var13 + 1] - var20) * var14;
					double var30 = (this.buffer[((var11 + 1) * var10 + var12 + 1) * var9 + var13 + 1] - var22) * var14;

					for (int var32 = 0; var32 < 8; var32++) {
						double var33 = 0.25;
						double var35 = var16;
						double var37 = var18;
						double var39 = (var20 - var16) * var33;
						double var41 = (var22 - var18) * var33;

						for (int var43 = 0; var43 < 4; var43++) {
							int var44 = var43 + var11 * 4 << 11 | 0 + var12 * 4 << 7 | var13 * 8 + var32;
							short var45 = 128;
							double var46 = 0.25;
							double var48 = var35;
							double var50 = (var37 - var35) * var46;

							for (int var52 = 0; var52 < 4; var52++) {
								//double var53 = temperatures[(var11 * 4 + var43) * 16 + var12 * 4 + var52];
								int var55 = 0;
								if (var48 > 0.0) {
									var55 = Nexus.STONE;
								}

								blocks[var44] = (byte)var55;
								var44 += var45;
								var48 += var50;
							}

							var35 += var39;
							var37 += var41;
						}

						var16 += var24;
						var18 += var26;
						var20 += var28;
						var22 += var30;
					}
				}
			}
		}
	}

	public void buildSurfaces(int xOffs, int zOffs, byte[] blocks) {
		double var6 = 0.03125;
		this.sandBuffer = this.perlinNoise2.getRegion(this.sandBuffer, xOffs * 16, zOffs * 16, 0.0, 16, 16, 1, var6, var6, 1.0);
		this.gravelBuffer = this.perlinNoise2.getRegion(this.gravelBuffer, xOffs * 16, 109.0134, zOffs * 16, 16, 1, 16, var6, 1.0, var6);
		this.depthBuffer = this.perlinNoise3.getRegion(this.depthBuffer, xOffs * 16, zOffs * 16, 0.0, 16, 16, 1, var6 * 2.0, var6 * 2.0, var6 * 2.0);
		int xs = 16;
		int zs = 16;
		int ys = 128 - 1;
		for (int var8 = 0; var8 < xs; var8++) {
			for (int var9 = 0; var9 < zs; var9++) {
				boolean var11 = this.sandBuffer[var8 + var9 * 16] + this.random.nextDouble() * 0.2 > 0.0;
				boolean var12 = this.gravelBuffer[var8 + var9 * 16] + this.random.nextDouble() * 0.2 > 3.0;
				int var13 = (int)(this.depthBuffer[var8 + var9 * 16] / 3.0 + 3.0 + this.random.nextDouble() * 0.25);
				int var14 = -1;
				byte var15 = Nexus.GRASS;
				byte var16 = Nexus.DIRT;

				for (int var17 = ys; var17 >= 0; var17--) {
					int var18 = (var9 * 16 + var8) * 128 + var17;
					if (var17 <= 0 + this.random.nextInt(5)) {
						//blocks[var18] = (byte)Tile.BEDROCK.id;
					} else {
						byte var19 = blocks[var18];
						if (var19 == 0) {
							var14 = -1;
						} else if (var19 == Nexus.STONE) {
							if (var14 == -1) {
								if (var13 <= 0) {
									var15 = 0;
									var16 = Nexus.STONE;
								}
								var14 = var13;
								blocks[var18] = var16;
							} else if (var14 > 0) {
								var14--;
								blocks[var18] = var16;
								if (var14 == 0 && var16 == Nexus.SAND) {
									var14 = this.random.nextInt(4);
									var16 = (byte)Nexus.CLAY;
								}
							}
						}
					}
				}
			}
		}
	}
	
	public void getChunk(int x, int z, byte[] var3) {
		this.prepareHeights(x, z, var3);
		this.buildSurfaces(x, z, var3);
	}
	
	private double[] getHeights1(double[] buffer, int x, int y, int z, int xSize, int ySize, int zSize) {
		if (buffer == null) {
			buffer = new double[xSize * ySize * zSize];
		}

		double midY = ySize / 2.0;
		double amplitude = ySize / 4.0;
		double freqX = 0.1; // larger = tighter wave in X
		double freqZ = 0.1; // larger = tighter wave in Z

		int var14 = 0;
		for (int var17 = 0; var17 < xSize; var17++) {
			double wx = x + var17;
			for (int var19 = 0; var19 < zSize; var19++) {
				double wz = z + var19;
				double waveHeight = midY + amplitude * Math.sin(wx * freqX) * Math.cos(wz * freqZ);

				for (int var33 = 0; var33 < ySize; var33++) {
					// Positive below waveHeight, negative above waveHeight
					buffer[var14++] = -(waveHeight - var33);
				}
			}
		}

		return buffer;
	}

	private double[] getHeights(double[] buffer, int x, int y, int z, int xSize, int ySize, int zSize) {
		if (buffer == null) {
			buffer = new double[xSize * ySize * zSize];
		}

		double var8 = 684.412;
		double var10 = 684.412;
		this.sr = this.scaleNoise.getRegion(this.sr, x, z, xSize, zSize, 1.121, 1.121, 0.5);
		this.dr = this.depthNoise.getRegion(this.dr, x, z, xSize, zSize, 200.0, 200.0, 0.5);
		this.pnr = this.perlinNoise1.getRegion(this.pnr, x, y, z, xSize, ySize, zSize, var8 / 80.0, var10 / 160.0, var8 / 80.0);
		this.ar = this.lperlinNoise1.getRegion(this.ar, x, y, z, xSize, ySize, zSize, var8, var10, var8);
		this.br = this.lperlinNoise2.getRegion(this.br, x, y, z, xSize, ySize, zSize, var8, var10, var8);
		int var14 = 0;
		int var15 = 0;
		//int var16 = 16 / xSize;

		for (int var17 = 0; var17 < xSize; var17++) {
			//int var18 = var17 * var16 + var16 / 2;

			for (int var19 = 0; var19 < zSize; var19++) {
				//int var20 = var19 * var16 + var16 / 2;
				double var21 = 0;
				double var23 = 0 * var21;
				double var25 = 1.0 - var23;
				var25 *= var25;
				var25 *= var25;
				var25 = 1.0 - var25;
				double var27 = (this.sr[var15] + 256.0) / 512.0;
				var27 *= var25;
				if (var27 > 1.0) {
					var27 = 1.0;
				}

				double var29 = this.dr[var15] / 8000.0;
				if (var29 < 0.0) {
					var29 = -var29 * 0.3;
				}

				var29 = var29 * 3.0 - 2.0;
				if (var29 < 0.0) {
					var29 /= 2.0;
					if (var29 < -1.0) {
						var29 = -1.0;
					}

					var29 /= 1.4;
					var29 /= 2.0;
					var27 = 0.0;
				} else {
					if (var29 > 1.0) {
						var29 = 1.0;
					}

					var29 /= 8.0;
				}

				if (var27 < 0.0) {
					var27 = 0.0;
				}

				var27 += 0.5;
				var29 = var29 * ySize / 16.0;
				double var31 = ySize / 2.0 + var29 * 4.0;
				var15++;

				for (int var33 = 0; var33 < ySize; var33++) {
					double var34 = 0.0;
					double var36 = (var33 - var31) * 12.0 / var27;
					if (var36 < 0.0) {
						var36 *= 4.0;
					}

					double var38 = this.ar[var14] / 512.0;
					double var40 = this.br[var14] / 512.0;
					double var42 = (this.pnr[var14] / 10.0 + 1.0) / 2.0;
					if (var42 < 0.0) {
						var34 = var38;
					} else if (var42 > 1.0) {
						var34 = var40;
					} else {
						var34 = var38 + (var40 - var38) * var42;
					}
					var34 = 0.0d;
					var34 -= var36;
					if (var33 > ySize - 4) {
						double var44 = (var33 - (ySize - 4)) / 3.0F;
						var34 = var34 * (1.0 - var44) + -10.0 * var44;
					}

					buffer[var14] = -var34;
					var14++;
				}
			}
		}

		return buffer;
	}
	
	private double[] getHeights2(double[] buffer, int x, int y, int z, int xSize, int ySize, int zSize) {
		if (buffer == null) {
	        buffer = new double[xSize * ySize * zSize];
	    }

	    this.sr = this.scaleNoise.getRegion(this.sr, x, z, xSize, zSize, 1.121, 1.121, 0.5);
	    this.dr = this.depthNoise.getRegion(this.dr, x, z, xSize, zSize, 200.0, 200.0, 0.5);

	    int idx3D = 0;
	    int idx2D = 0;

	    for (int ix = 0; ix < xSize; ++ix) {
	        for (int iz = 0; iz < zSize; ++iz) {
	            // Keep both dr and sr gentle so adjacent 16-block coarse cells don't jump sharply
	            double depthOffset = (this.dr[idx2D] / 8000.0) * 2.0;
	            double scaleFactor = 1.0 + (this.sr[idx2D] / 1024.0);
	            if (scaleFactor < 0.5) scaleFactor = 0.5;
	            if (scaleFactor > 2.0) scaleFactor = 2.0;
	            ++idx2D;

	            double baseHeight = (ySize * 0.5) + depthOffset;

	            for (int iy = 0; iy < ySize; ++iy) {
	                // Matches your working var33 - waveHeight direction, scaled gently
	                double dens = ((iy - baseHeight) / scaleFactor) * 0.5;
	                buffer[idx3D++] = dens;
	            }
	        }
	    }

	    return buffer;
	}
	
	public double[] getHeightsLegacyModded(double[] buffer,
			int coarseXOrigin, int baseY, int coarseZOrigin,
			double stepXZ, double stepY,
			int xSize, int ySize, int zSize) {
		int total3D = xSize * ySize * zSize;
		if (buffer == null || buffer.length != total3D) {
			buffer = new double[total3D];
		}

		final double var8 = 684.412;
		final double var10 = 684.412;

		this.scaleNoise.getRegion(n-> this.setReturnArray(this.sr_loc, n), coarseXOrigin, coarseZOrigin, xSize, zSize, 1.121, 1.121);
		this.depthNoise.getRegion(n-> this.setReturnArray(this.dr_loc, n), coarseXOrigin, coarseZOrigin, xSize, zSize, 200.0, 200.0);
		this.perlinNoise1.getRegion(n-> this.setReturnArray(this.pnr_loc, n), coarseXOrigin, baseY, coarseZOrigin, xSize, ySize, zSize, var8 / 80.0, var10 / 160.0, var8 / 80.0);
		this.lperlinNoise1.getRegion(n-> this.setReturnArray(this.ar_loc, n), coarseXOrigin, baseY, coarseZOrigin, xSize, ySize, zSize, var8, var10, var8);
		this.lperlinNoise2.getRegion(n-> this.setReturnArray(this.br_loc, n), coarseXOrigin, baseY, coarseZOrigin, xSize, ySize, zSize, var8, var10, var8);

		// Map world Y into the classic 17-step Beta vertical reference (e.g., sea/mid level at worldY = 128 -> lattice 8.5)
		final double latticeMid = ySize / 2.0;
		final double worldMidY = 0;
		final double blocksPerLatticeStep = 8.0; // 128 blocks / 16 steps in classic Beta

		int var14 = 0;
		int var15 = 0;
		int var16 = (xSize > 0 && 16 / xSize > 0) ? (16 / xSize) : 1;

		for (int var17 = 0; var17 < xSize; var17++) {
			int var18 = var17 * var16 + var16 / 2;

			for (int var19 = 0; var19 < zSize; var19++) {
				int var20 = var19 * var16 + var16 / 2;

				double var21 = 0.5;
				double var23 = 0.25;
				double var25 = 1.0 - var23;
				var25 *= var25;
				var25 *= var25;
				var25 = 1.0 - var25;

				double var27 = (this.sr_loc.get()[var15] + 256.0) / 512.0;
				var27 *= var25;
				if (var27 > 1.0) {
					var27 = 1.0;
				}

				double var29 = this.dr_loc.get()[var15] / 8000;//8000
				if (Config.REDUCE_HT) {
					if (var29 < 0.0) {
						var29 = -var29 * 0.3;
					}

					var29 = var29 * 3.0 - 2.0;
					if (var29 < 0.0) {
						var29 /= 2.0;
						if (var29 < -1.0) {
							var29 = -1.0;
						}

						var29 /= 1.4;
						var29 /= 2.0;
						//var27 = 0.0;
					} else {
						if (var29 > 1.0) {
							var29 = 1.0;
						}

						var29 /= 8.0;
					}
				}
				if (var27 < 0.0) {
					var27 = 0.0; //this stops monoliths from occasionally appearing (inverted world phenomenon)
				}
				var27 += 0.1; //if small enough monoliths can appear (<0.2, tried 0.1)
				var29 = var29 * ySize;
				double var31 = latticeMid + var29 * 4.0;
				var15++;

				for (int var33 = 0; var33 < ySize; var33++) {
					double wy = baseY + var33 * stepY;
					// Convert world Y into the same lattice-height scale as var31 so stacked cy chunks agree
					double latY = latticeMid + (wy - worldMidY) / blocksPerLatticeStep;

					double var34 = 0.0;
					double var36 = (latY - var31) * 12.0 / var27;
					if (var36 < 0.0) {
						var36 *= 4.0;
					}

					double var38 = this.ar_loc.get()[var14] / 512.0;
					double var40 = this.br_loc.get()[var14] / 512.0;
					double var42 = (this.pnr_loc.get()[var14] / 10.0 + 1.0) / 2.0;
					if (var42 < 0.0) {
						var34 = var38;
					} else if (var42 > 1.0) {
						var34 = var40;
					} else {
						var34 = var38 + (var40 - var38) * var42;
					}

					var34 -= var36;
					//var34 = var38;
					//var34 = -var36;
					// Apply top-of-world cap only near the world ceiling (not at the top of every stacked cy chunk)
					if (Config.FLOOR) {
						final double worldCeilingY = 256.0;
						if (wy > worldCeilingY - 24.0) {
							double var44 = (wy - (worldCeilingY - 24.0)) / 24.0;
							if (var44 > 1.0) var44 = 1.0;
							var34 = var34 * (1.0 - var44) + (-10.0) * var44;
						}
					}
					//int idx3D = GenExp.getIndex(var17, var33, var19, xSize, ySize, zSize);
					buffer[var14] = -var34;
					var14++;
				}
			}
		}

		return buffer;
	}

}
