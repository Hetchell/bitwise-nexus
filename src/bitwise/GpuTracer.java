package bitwise;

import static bitwise.Nexus.AO_STRENGTH;
import static bitwise.Nexus.BLOCK_COUNT;
import static bitwise.Nexus.BREAK_STAGES;
import static bitwise.Nexus.CAVE_N;
import static bitwise.Nexus.CAVE_XZ;
import static bitwise.Nexus.CAVE_Y;
import static bitwise.Nexus.CRACK;
import static bitwise.Nexus.GLOW;
import static bitwise.Nexus.MASK;
import static bitwise.Nexus.MENGER_CELL;
import static bitwise.Nexus.NO_POS;
import static bitwise.Nexus.OPAQUE;
import static bitwise.Nexus.RING;
import static bitwise.Nexus.SHADOW_GRID;
import static bitwise.Nexus.SHADOW_LOD;
import static bitwise.Nexus.SHIFT;
import static bitwise.Nexus.SIZE;
import static bitwise.Nexus.TK;
import static bitwise.Nexus.THREADS;
import static bitwise.Nexus.amp;
import static bitwise.Nexus.atlas;
import static bitwise.Nexus.atlasVer;
import static bitwise.Nexus.biomeVal;
import static bitwise.Nexus.blockLightingEnabled;
import static bitwise.Nexus.blue;
import static bitwise.Nexus.breakStage;
import static bitwise.Nexus.breakX;
import static bitwise.Nexus.breakY;
import static bitwise.Nexus.breakZ;
import static bitwise.terraingen.Caves.caveGridsCpu;
import static bitwise.Nexus.cosPitch;
import static bitwise.Nexus.cosYaw;
import static bitwise.terraingen.Terrain.densityGridCpu;
import static bitwise.Nexus.getType;
import static bitwise.Nexus.gpuEnabled;
import static bitwise.Nexus.green;
import static bitwise.Nexus.hideEverything;
import static bitwise.Nexus.hoveredType;
import static bitwise.Nexus.lightQ;
import static bitwise.Nexus.mengerSite;
import static bitwise.Nexus.newDirX;
import static bitwise.Nexus.newDirY;
import static bitwise.Nexus.newDirZ;
import static bitwise.Nexus.newHoverX;
import static bitwise.Nexus.newHoverY;
import static bitwise.Nexus.newHoverZ;
import static bitwise.Nexus.reach;
import static bitwise.Nexus.red;
import static bitwise.Nexus.say;
import static bitwise.Nexus.sinPitch;
import static bitwise.Nexus.sinYaw;
import static bitwise.Nexus.world;

import java.lang.foreign.AddressLayout;
import java.lang.foreign.Arena;
import java.lang.foreign.FunctionDescriptor;
import java.lang.foreign.Linker;
import java.lang.foreign.MemorySegment;
import java.lang.foreign.SymbolLookup;
import java.lang.foreign.ValueLayout;
import java.lang.invoke.MethodHandle;
import java.util.ArrayDeque;
import java.util.Arrays;
import java.util.Comparator;
import java.util.HashMap;
import java.util.Iterator;
import java.util.Locale;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.atomic.AtomicLong;
import java.util.concurrent.atomic.AtomicReferenceArray;
import java.util.concurrent.locks.LockSupport;

import bitwise.Nexus.MengerSite;

public final class GpuTracer {
	private static volatile GpuTracer inst;
	private static volatile boolean building, failed;
	static volatile int biomeGen; // bump when biome noise inputs change (world reload)
	static volatile long memReserved, memLive, memBudget, memTotal;
	static final AtomicLong genGpu = new AtomicLong();
	public static final AtomicLong genCpu = new AtomicLong();
	private final MemorySegment genQueue;
	private final Object genLock = new Object();
	private volatile boolean genReady;
	private MemorySegment genDensK;
	private MemorySegment genCaveK;
	private MemorySegment gLift;
	private MemorySegment gDens;
	private MemorySegment gCaveA;
	private MemorySegment gCaveB;
	private MemorySegment hLift;
	private MemorySegment hDens;
	private MemorySegment hCaveA;
	private MemorySegment hCaveB;
	private MemorySegment gGws;
	//static final int THREADS = Math.max(1, Runtime.getRuntime().availableProcessors());
	private Arena genArena;
	private long genBytes, lastCompact;
    private static final long TRIM_MS = 30000L;
	static final boolean GPU_BLOCK_LIGHT = true;
	private static final int LC_MAX_CLUSTERS = 1 << 18, LC_CELL_CAP = 24;
	private record ChunkLights(long kx, long ky, long kz, float[] c, int n) { } // c: lx,ly,lz,r,g,b per cluster (chunk-local centroid)
	private ChunkLights[] lcache = new ChunkLights[0];
	private MemorySegment bLtab, bLtabI, bLcl;
	private long ltabCap, lclCap;
	private int ltabMask = -1;
	private boolean lightDirty = true;
	private volatile boolean lightOk;
	private long lastLightBuild;
	private static final ExecutorService lightPool = Executors.newFixedThreadPool(Math.clamp(THREADS / 4, 2, 3),
			Thread.ofPlatform().name("nexus-gpu-light-", 0).daemon().priority(Thread.NORM_PRIORITY - 1).factory());
	private record LightReq(int slot, int id, Future<ChunkLights> f) { }
	private final ArrayDeque<LightReq> lightReqs = new ArrayDeque<>();
	private int[] lReq = new int[0];
	private int reqCounter;
	private record LightTable(int M, int total, long[] key, int[] tabI, float[] cl) { }
	private Future<LightTable> lightJob;
	private volatile boolean closed;

	static volatile short memFaultDist;
	private long syncBytes;
	private static final long SYNC_MAX_BYTES = 8L << 20;
	static final class GpuMemoryExhausted extends IllegalStateException {
		GpuMemoryExhausted(Throwable c) { super("GPU memory exhausted", c); }
	}

	private static final Linker LINKER = Linker.nativeLinker();
	private static SymbolLookup lib;
	private static final AddressLayout P = ValueLayout.ADDRESS;
	private static final ValueLayout.OfInt I = ValueLayout.JAVA_INT;
	private static final ValueLayout.OfLong J = ValueLayout.JAVA_LONG;
	private static MethodHandle getPlatformIDs, getDeviceIDs, getDeviceInfo, getPlatformInfo,
			createContext, createQueue, createProgram, buildProgram, getBuildInfo, createKernel,
			createBuffer, writeBuffer, readBuffer, setArg, enqueue, releaseMem,
			releaseKernel, releaseProgram, releaseQueue, releaseContext, finish;

	private static MethodHandle fn(String name, FunctionDescriptor d) {
		return LINKER.downcallHandle(lib.find(name).orElseThrow(() -> new IllegalStateException("missing " + name)), d);
	}

	private static void bind() {
		for (String n : new String[] { "OpenCL.dll", "libOpenCL.so.1", "libOpenCL.so", "/System/Library/Frameworks/OpenCL.framework/OpenCL" })
			try { lib = SymbolLookup.libraryLookup(n, Arena.global()); break; } catch (IllegalArgumentException _) { }
		if (lib == null) throw new IllegalStateException("no OpenCL runtime installed");
		getPlatformIDs  = fn("clGetPlatformIDs", FunctionDescriptor.of(I, I, P, P));
		getDeviceIDs    = fn("clGetDeviceIDs", FunctionDescriptor.of(I, P, J, I, P, P));
		getDeviceInfo   = fn("clGetDeviceInfo", FunctionDescriptor.of(I, P, I, J, P, P));
		getPlatformInfo = fn("clGetPlatformInfo", FunctionDescriptor.of(I, P, I, J, P, P));
		createContext   = fn("clCreateContext", FunctionDescriptor.of(P, P, I, P, P, P, P));
		createQueue     = fn("clCreateCommandQueue", FunctionDescriptor.of(P, P, P, J, P));
		createProgram   = fn("clCreateProgramWithSource", FunctionDescriptor.of(P, P, I, P, P, P));
		buildProgram    = fn("clBuildProgram", FunctionDescriptor.of(I, P, I, P, P, P, P));
		getBuildInfo    = fn("clGetProgramBuildInfo", FunctionDescriptor.of(I, P, P, I, J, P, P));
		createKernel    = fn("clCreateKernel", FunctionDescriptor.of(P, P, P, P));
		createBuffer    = fn("clCreateBuffer", FunctionDescriptor.of(P, P, J, J, P, P));
		writeBuffer     = fn("clEnqueueWriteBuffer", FunctionDescriptor.of(I, P, P, I, J, J, P, I, P, P));
		readBuffer      = fn("clEnqueueReadBuffer", FunctionDescriptor.of(I, P, P, I, J, J, P, I, P, P));
		setArg          = fn("clSetKernelArg", FunctionDescriptor.of(I, P, I, J, P));
		enqueue         = fn("clEnqueueNDRangeKernel", FunctionDescriptor.of(I, P, P, I, P, P, P, I, P, P));
		releaseMem      = fn("clReleaseMemObject", FunctionDescriptor.of(I, P));
		releaseKernel   = fn("clReleaseKernel", FunctionDescriptor.of(I, P));
		releaseProgram  = fn("clReleaseProgram", FunctionDescriptor.of(I, P));
		releaseQueue    = fn("clReleaseCommandQueue", FunctionDescriptor.of(I, P));
		releaseContext  = fn("clReleaseContext", FunctionDescriptor.of(I, P));
		finish          = fn("clFinish", FunctionDescriptor.of(I, P));
	}

	private static void ok(int err, String what) { if (err != 0) throw new IllegalStateException(what + " failed (" + err + ")"); }

	private static volatile long retryAt;      // time (ms) when a runtime fault may be retried; 0 = no retry pending
	private static volatile int retryCount;    // auto-retries used since the last manual F12 retry
	public static short dist = 768;

	static int frame() {
		if (failed && memFaultDist != 0 && dist < memFaultDist) { failed = false; memFaultDist = 0; }
		partLitN = 0;
		if (failed && gpuEnabled && retryAt != 0 && retryCount < 3 && System.currentTimeMillis() >= retryAt) {
			retryCount++;
			retryAt = 0;
			failed = false;
		}
		if (!gpuEnabled || failed) { releaseIdle(); return 0; }
		final GpuTracer t = inst;
		if (t == null) {
			if (!building) {
				building = true;
				say("Compiling GPU kernel...");
				Thread.ofPlatform().name("nexus-gpu-init").daemon().start(() -> {
					final long t0 = System.nanoTime();
					try {
						inst = new GpuTracer();
						System.out.println("GPU kernel ready in " + (System.nanoTime() - t0) / 1_000_000 + " ms");
					} catch (Throwable e) {
						System.err.println("GPU renderer disabled: " + e);
						failed = true; // init failures are not retried (retryAt stays 0)
						say("GPU renderer unavailable - using CPU");
					} finally { building = false; }
				});
			}
			return 0; // CPU renders until the GPU is ready
		}
		try {
			return t.run(fullEligible());
		} catch (Throwable e) {
			System.err.println("GPU renderer disabled: " + e);
			failed = true;
			inst = null;
			t.close();
			if (e instanceof GpuMemoryExhausted) { memFaultDist = dist; retryAt = 0; say("GPU out of memory - using CPU"); }
			else { retryAt = System.currentTimeMillis() + 10_000L; say("GPU renderer unavailable - using CPU"); }
			return 0;
		}
	}

	static void retry() { failed = false; retryCount = 0; retryAt = 0; memFaultDist = 0; }

	private static int glowCursor;
	private static boolean glowAny, glowAcc;

	private static boolean glowLoaded() {
		final World wd = world;
		final int S = wd.present.length;
		if (glowCursor >= S) { glowAny = glowAcc; glowAcc = false; glowCursor = 0; }
		final int end = Math.min(S, glowCursor + 32768);
		for (int s = glowCursor; s < end; s++) {
			final Octree o = wd.data[s];
			if (wd.present[s] && o != null && o.mayGlow()) { glowAcc = glowAny = true; glowCursor = S; return true; }
		}
		glowCursor = end;
		return glowAny;
	}

	private static boolean fullEligible() {
		if (Render.cls || !(blockLightingEnabled && lightQ >= 1)) return true;
		final GpuTracer t = inst;
		return (GPU_BLOCK_LIGHT && t != null && t.lightReady()) || !glowLoaded();
	}

	// ---------- instance ----------
	private static final long STAGE_BYTES = 24L << 20;
	private final Arena own = Arena.ofShared();
	private Arena stageArena = Arena.ofShared();
	private MemorySegment stage = stageArena.allocate(STAGE_BYTES, 8);
	private long stageCursor;
	private final MemorySegment ctx;
	private final MemorySegment queue;
	private final MemorySegment kernel;
	private MemorySegment bKey, bInfo, bAtlas, bCrack, bOut, bOpq, bGlow, bGrid, bIp, bLp, bFp, bCave;
	private long caveCap;
	private CaveFog.Field caveSeen;
	private final MemorySegment gws, lws, gof;
	private boolean integrated;
	private final int bandMax;
	static volatile double gpuMs; static volatile int gpuBands;
	private final int[] ip = new int[384];
	private final long[] lp = new long[6];
	private final float[] fp = new float[48];
	private int slots = -1, ringW = -1, atlasSeen = -1, outPixels = -1, frameNo = 1;
	private int[] nOff, nCap, cOff, cCap, info, lVer;
	private long[] keys;
	private Octree[] lData;
	private boolean[] lPresent;
	private boolean argsDirty = true;
	private final MemorySegment progMain;
    private MemorySegment progGen, pkernel, bPin, bPout, genBiomeK, progBiome, gPerlin, pws;
	private int[] pIn = new int[0];
	private int pCap;
	private boolean particleFault;
	static int[] partLit = new int[0];
	static volatile int partLitN;

	private void argInt(MemorySegment k, int i, int v, Arena t) throws Throwable {
		final MemorySegment h = t.allocate(I);
		h.set(I, 0, v);
		ok((int) setArg.invoke(k, i, 4L, h), "clSetKernelArg");
	}

	/** Builds a program; prints the log and returns null on failure. */
	private MemorySegment buildMain(Arena a, MemorySegment dev, MemorySegment d1, String srcText) throws Throwable {
		final MemorySegment err = a.allocate(I), src = a.allocateFrom(srcText), ptrs = a.allocate(P);
		ptrs.set(P, 0, src);
		final MemorySegment prog = (MemorySegment) createProgram.invoke(ctx, 1, ptrs, MemorySegment.NULL, err);
		ok(err.get(I, 0), "clCreateProgramWithSource");
		if ((int) buildProgram.invoke(prog, 1, d1, a.allocateFrom("-cl-mad-enable"), MemorySegment.NULL, MemorySegment.NULL) == 0) return prog;
		final MemorySegment sz = a.allocate(J);
		getBuildInfo.invoke(prog, dev, 0x1183, 0L, MemorySegment.NULL, sz);
		final MemorySegment log = a.allocate(Math.max(1, sz.get(J, 0)));
		getBuildInfo.invoke(prog, dev, 0x1183, sz.get(J, 0), log, MemorySegment.NULL);
		System.err.println("OpenCL build failed:\n" + log.getString(0));
		releaseProgram.invoke(prog);
		return null;
	}

	private boolean biomeOnGpu(long gcx, long gcz, int R, int N) throws Throwable {
		if (!genReady || genBiomeK == null || gPerlin == null || closed || genRange(gcx * 16, 0, gcz * 16)) return false;
		try (Arena t = Arena.ofConfined()) {
			argBuf(genBiomeK, 0, gPerlin, t); argBuf(genBiomeK, 1, bGrid, t);
			argLong(genBiomeK, 2, gcx, t); argLong(genBiomeK, 3, gcz, t);
			argInt(genBiomeK, 4, R, t); argInt(genBiomeK, 5, N, t); argInt(genBiomeK, 6, Nexus.terrain3D ? 1 : 0, t);
			pws.set(J, 0, (long) N * N);
			ok((int) enqueue.invoke(queue, genBiomeK, 1, MemorySegment.NULL, pws, MemorySegment.NULL, 0, MemorySegment.NULL, MemorySegment.NULL), "biome enqueue");
		}
		return true;   // same in-order queue as the trace kernel, so no wait is needed
	}
	final static byte BLOCK_COUNT = 53, AXIS_X = 0, AXIS_Y = 1, AXIS_Z = 2, CROSS = 28, perlinRes = 127;
	static final double[] PERLIN = new double[perlinRes + 1];

	private void initBiome(Arena a, MemorySegment dev, MemorySegment d1, String flags) {
		try {
			final MemorySegment err = a.allocate(I), src = a.allocateFrom(GEN_KERNEL + BIOME_KERNEL), ptrs = a.allocate(P);
			ptrs.set(P, 0, src);
			progBiome = (MemorySegment) createProgram.invoke(ctx, 1, ptrs, MemorySegment.NULL, err);
			ok(err.get(I, 0), "clCreateProgramWithSource(biome)");
			if ((int) buildProgram.invoke(progBiome, 1, d1, a.allocateFrom(flags), MemorySegment.NULL, MemorySegment.NULL) != 0) {
				final MemorySegment sz = a.allocate(J);
				getBuildInfo.invoke(progBiome, dev, 0x1183, 0L, MemorySegment.NULL, sz);
				final MemorySegment log = a.allocate(Math.max(1, sz.get(J, 0)));
				getBuildInfo.invoke(progBiome, dev, 0x1183, sz.get(J, 0), log, MemorySegment.NULL);
				System.err.println("GPU biome kernel build failed (CPU lattice stays):\n" + log.getString(0));
				return;
			}
			genBiomeK = (MemorySegment) createKernel.invoke(progBiome, a.allocateFrom("biomeK"), err);
			ok(err.get(I, 0), "clCreateKernel(biomeK)");
			gPerlin = buf(4L, 128 * 8L);
			final MemorySegment hp = genArena.allocate(128 * 8L, 8);
			MemorySegment.copy(PERLIN, 0, hp, ValueLayout.JAVA_DOUBLE, 0L, PERLIN.length);
			ok((int) writeBuffer.invoke(genQueue, gPerlin, 1, 0L, 128 * 8L, hp, 0, MemorySegment.NULL, MemorySegment.NULL), "biome perlin upload");
			System.out.println("GPU biome lattice ready");
		} catch (Throwable e) {
			genBiomeK = null;
			System.err.println("GPU biome lattice unavailable: " + e);
		}
	}

	/** One work-item per particle. Returns false if the CPU must light them (never throws). */
	private boolean lightParticles(long pbx, long pby, long pbz) {
		final int n = Particles.count;
		if (pkernel == null || particleFault || n == 0) return false;
		try {
			if (pIn.length < n * 5) pIn = new int[Math.max(n * 5, 20480)];
			final long ox = Particles.oX - pbx, oy = Particles.oY - pby, oz = Particles.oZ - pbz;
			final double[] X = Particles.pX, Y = Particles.pY, Z = Particles.pZ;
			for (int i = 0; i < n; i++) {
				final long vx = ox + (long) Math.floor(X[i]), vy = oy + (long) Math.floor(Y[i]), vz = oz + (long) Math.floor(Z[i]);
				if (!fits(vx) || !fits(vy) || !fits(vz)) return false;
				final double rx = ox + X[i] - Render.rpx, ry = oy + Y[i] - Render.rpy, rz = oz + Z[i] - Render.rpz;
				final int o = i * 5;
				pIn[o] = (int) vx; pIn[o + 1] = (int) vy; pIn[o + 2] = (int) vz; pIn[o + 3] = Particles.color[i];
				pIn[o + 4] = Float.floatToRawIntBits((float) Math.sqrt(rx * rx + ry * ry + rz * rz));
			}
			if (n > pCap) { free(bPin); free(bPout); pCap = Math.max(n, 4096); bPin = buf(4L, pCap * 20L); bPout = buf(4L, pCap * 4L); }
			up(bPin, 0, pIn, 0, n * 5, I);
			try (Arena t = Arena.ofConfined()) {
				argBuf(pkernel, 31, bPin, t); argBuf(pkernel, 32, bPout, t); argInt(pkernel, 33, n, t);
				pws.set(J, 0, n);
				ok((int) enqueue.invoke(queue, pkernel, 1, MemorySegment.NULL, pws, MemorySegment.NULL, 0, MemorySegment.NULL, MemorySegment.NULL), "particle enqueue");
			}
			ok((int) readBuffer.invoke(queue, bPout, 1, 0L, n * 4L, stage, 0, MemorySegment.NULL, MemorySegment.NULL), "particle read");
			if (partLit.length < n) partLit = new int[n + (n >> 1)];
			MemorySegment.copy(stage, I, 0L, partLit, 0, n);
			return true;
		} catch (Throwable e) {
			particleFault = true;
			System.err.println("GPU particle lighting disabled: " + e);
			return false;
		}
	}

	// biome lattice (16-block spacing): toroidal cache of noise samples + the camera-relative copy sent to the GPU
	private long[] tagX = new long[0], tagZ = new long[0];
	private float[] cacheV = new float[0], rel = new float[0];
	private int cacheN, gridCap, seenGen = -1, lastR = -1;
	private long lastGcx = Long.MIN_VALUE, lastGcz;

	private GpuTracer() throws Throwable {
		if (lib == null) bind();
		try (Arena a = Arena.ofConfined()) {
			final MemorySegment err = a.allocate(I), cnt = a.allocate(I);
			ok((int) getPlatformIDs.invoke(0, MemorySegment.NULL, cnt), "clGetPlatformIDs");
			final int np = cnt.get(I, 0);
			if (np == 0) throw new IllegalStateException("no OpenCL platform");
			final MemorySegment plats = a.allocate(P, np);
			ok((int) getPlatformIDs.invoke(np, plats, MemorySegment.NULL), "clGetPlatformIDs");
			long bestAlloc = 0, bestGlobal = 0;
			MemorySegment dev = null; int bestUnits = Integer.MIN_VALUE; String name = "";
			for (int i = 0; i < np; i++) {
				final MemorySegment plat = plats.getAtIndex(P, i);
				final MemorySegment pn = a.allocate(256);
				getPlatformInfo.invoke(plat, 0x0902, 256L, pn, MemorySegment.NULL);
				final boolean rusticl = pn.getString(0).toLowerCase(Locale.ROOT).contains("rusticl");
				if ((int) getDeviceIDs.invoke(plat, 4L, 0, MemorySegment.NULL, cnt) != 0 || cnt.get(I, 0) == 0) continue; // 4 = GPU only
				final int nd = cnt.get(I, 0);
				final MemorySegment devs = a.allocate(P, nd);
				ok((int) getDeviceIDs.invoke(plat, 4L, nd, devs, MemorySegment.NULL), "clGetDeviceIDs");
				for (int d = 0; d < nd; d++) {
					final MemorySegment dd = devs.getAtIndex(P, d);
					final MemorySegment u = a.allocate(I), nm = a.allocate(256);
					getDeviceInfo.invoke(dd, 0x1002, 4L, u, MemorySegment.NULL);
					final int score = u.get(I, 0) - (rusticl ? 100000 : 0);
					if (score > bestUnits) {
						bestUnits = score; dev = dd;
						final MemorySegment hu = a.allocate(I);
						getDeviceInfo.invoke(dd, 0x1035, 4L, hu, MemorySegment.NULL); // HOST_UNIFIED_MEMORY
						integrated = hu.get(I, 0) != 0;
						getDeviceInfo.invoke(dd, 0x102B, 256L, nm, MemorySegment.NULL); // NAME
						name = nm.getString(0);
						final MemorySegment ma = a.allocate(J), gm = a.allocate(J);
						getDeviceInfo.invoke(dd, 0x1010, 8L, ma, MemorySegment.NULL); // MAX_MEM_ALLOC_SIZE
						getDeviceInfo.invoke(dd, 0x101F, 8L, gm, MemorySegment.NULL); // GLOBAL_MEM_SIZE
						bestAlloc = ma.get(J, 0); bestGlobal = gm.get(J, 0);
					}
				}
			}
			if (dev == null) throw new IllegalStateException("no OpenCL GPU device");
			if (bestAlloc > 0) maxAlloc = bestAlloc;
			if (bestGlobal > 0) globalMem = bestGlobal;
			budget = (long) (globalMem * 0.75);
			bandMax = integrated ? 256 : 1024;
			final MemorySegment d1 = a.allocate(P);
			d1.set(P, 0, dev);
			ctx = (MemorySegment) createContext.invoke(MemorySegment.NULL, 1, d1, MemorySegment.NULL, MemorySegment.NULL, err);
			ok(err.get(I, 0), "clCreateContext");
			queue = (MemorySegment) createQueue.invoke(ctx, dev, 0L, err);
			ok(err.get(I, 0), "clCreateCommandQueue");
			genQueue = (MemorySegment) createQueue.invoke(ctx, dev, 0L, err);
			ok(err.get(I, 0), "clCreateCommandQueue(gen)");
			MemorySegment prog = buildMain(a, dev, d1, KERNEL + PARTICLE_KERNEL);
			final boolean withParticles = prog != null;
			if (!withParticles) { System.err.println("Particle kernel failed to build: particles will be lit on the CPU"); prog = buildMain(a, dev, d1, KERNEL); }
			if (prog == null) throw new IllegalStateException("OpenCL build failed");
			progMain = prog;
			kernel = (MemorySegment) createKernel.invoke(prog, a.allocateFrom("trace"), err);
			ok(err.get(I, 0), "clCreateKernel");
			if (withParticles) { pkernel = (MemorySegment) createKernel.invoke(prog, a.allocateFrom("particleK"), err); ok(err.get(I, 0), "clCreateKernel(particleK)"); }
			say("GPU renderer: " + name);
			initGen(a, dev, d1);
		}
		dummy = buf(4L, 64);
		bAtlas = buf(4L, (long) BLOCK_COUNT * 768 * 4); bCrack = buf(4L, BREAK_STAGES * 256L);
		bOpq = buf(4L, 256); bGlow = buf(4L, 256 * 4L);
		bIp = buf(4L, 384 * 4L); bLp = buf(4L, 6 * 8L); bFp = buf(4L, 48 * 4L);
		bLtab = buf(4L, 24); bLtabI = buf(4L, 8); bLcl = buf(4L, 24);
		bCave = buf(4L, 64);
		gws = own.allocate(16, 8); pws = own.allocate(8, 8); lws = own.allocate(16, 8); gof = own.allocate(16, 8);
		lws.setAtIndex(J, 0, 8); lws.setAtIndex(J, 1, 8);
		final byte[] k = new byte[BREAK_STAGES * 256];
		for (int s = 0; s < BREAK_STAGES; s++)
			for (int i = 0; i < 256; i++) k[s * 256 + i] = (byte) (CRACK[s][i] ? 4 : RING[s][i] ? 6 : 10);
		up(bCrack, 0, k, 0, k.length, ValueLayout.JAVA_BYTE);
		final float[] g = new float[256];
		System.arraycopy(GLOW, 0, g, 0, GLOW.length);
		up(bGlow, 0, g, 0, 256, ValueLayout.JAVA_FLOAT);
		ok((int) finish.invoke(queue), "clFinish");
		publishMemory();
	}

	private static final double BAND_TARGET_MS = 4;
	private static final long BAND_START_PX = 8192, BAND_SLOW_MS = 60;
	private long bandCarry = BAND_START_PX;
	private int slowStreak;
	private double msPerPx; // worst recent cost per pixel, decays slowly
	private boolean lightBusy;

	private void dispatch(int W, int H) throws Throwable {
		final long gw = ((W + 7) / 8) * 8L, gh = ((H + 7) / 8) * 8L;
		final long maxPx = (integrated ? (1L << 15) : (1L << 17)) >> (lightBusy ? 1 : 0);
		final long t00 = System.nanoTime();
		long cur = Math.clamp(bandCarry, 64L, maxPx); // start where last frame ended, not from scratch
		if (msPerPx > 0) cur = Math.clamp(Math.min(cur, (long) (BAND_TARGET_MS / msPerPx)), 64L, maxPx);
		int bands = 0;
		long y0 = 0, x0 = 0;
		while (y0 < gh) {
			final long rows, cols;
			if (x0 > 0 || cur < gw * 8) {
				rows = 8;
				cols = Math.clamp(cur / 64 * 8, 8L, gw - x0);
			} else {
				rows = Math.clamp(cur / gw / 8 * 8, 8L, Math.min(bandMax, gh - y0));
				cols = gw;
			}
			gws.setAtIndex(J, 0, cols); gws.setAtIndex(J, 1, rows);
			gof.setAtIndex(J, 0, x0);   gof.setAtIndex(J, 1, y0);
			final long t0 = System.nanoTime();
			ok((int) enqueue.invoke(queue, kernel, 2, gof, gws, lws, 0, MemorySegment.NULL, MemorySegment.NULL), "clEnqueueNDRangeKernel");
			ok((int) finish.invoke(queue), "clFinish");
			final double ms = (System.nanoTime() - t0) / 1e6;
			final long px = cols * rows;
			if (ms > 3000 && px <= 256) { if (++slowStreak >= 3) throw new IllegalStateException("GPU too slow on this device (" + (int) ms + " ms for " + px + " px)"); }
			else if (ms > 2000) { if (++slowStreak >= 6) throw new IllegalStateException("GPU stalled repeatedly (" + (int) ms + " ms)"); }
			else slowStreak = 0;
			msPerPx = Math.max(ms / px, msPerPx * 0.97);
			cur = Math.clamp(Math.min((long) (BAND_TARGET_MS / msPerPx), cur + cur / 2), 64L, maxPx);
			if (ms > BAND_SLOW_MS) { cur = Math.max(64L, cur / 2); if (ms > 250) LockSupport.parkNanos(1_000_000L); }
			bands++;
			x0 += cols;
			if (x0 >= gw) { x0 = 0; y0 += rows; }
		}
		bandCarry = Math.clamp(cur, BAND_START_PX, maxPx);
		gpuMs = (System.nanoTime() - t00) / 1e6; gpuBands = bands;
	}

	// ---------- paged device storage ----------
	private static final int MAX_PAGES = 8;
	private long maxAlloc = 256L << 20, globalMem = 2L << 30;
	private final long budget;
	private MemorySegment dummy;
	private boolean needFull = true;
	private int syncCursor, syncEpoch = -1;
	private static final long SYNC_BUDGET_NS = 6_000_000L;
	private int[] nPg, cPg;
	private final Pool nodePool = new Pool(4), cellPool = new Pool(8);

	private static final class OutOfGpuMemory extends RuntimeException {
		OutOfGpuMemory() { super(null, null, false, false); }
	}

	/** Size classes with 12.5% steps: freed regions are reusable and waste stays small. */
	private static int classOf(int n) {
		if (n <= 256) return (n + 31) & ~31;
		final int sh = 31 - Integer.numberOfLeadingZeros(n - 1) - 3;
		return (((n - 1) >> sh) + 1) << sh;
	}

	private final class Pool {
		final int elBytes;
		final MemorySegment[] bufs = new MemorySegment[MAX_PAGES];
		final long[] cap = new long[MAX_PAGES], emptyAt = new long[MAX_PAGES];
		final int[] top = new int[MAX_PAGES], live = new int[MAX_PAGES];
		long liveEl;
		int pages, bump = -1;
		final HashMap<Integer, ArrayDeque<Long>> free = new HashMap<>();
		Pool(int elBytes) { this.elBytes = elBytes; }

		long pageBytes() {
			int used = 0;
			for (int i = 0; i < MAX_PAGES; i++) if (bufs[i] != null) used++;
			return Math.min(Math.min(maxAlloc, 256L << 20), (32L << 20) << Math.min(used, 3));
		}
		long reserved() { long b = 0; for (int i = 0; i < pages; i++) if (bufs[i] != null) b += cap[i] * elBytes; return b; }
		long liveBytes() { return liveEl * elBytes; }

		/** Keeps the buffers, forgets every region. */
		void reset() {
			Arrays.fill(top, 0); Arrays.fill(live, 0); liveEl = 0; bump = -1; free.clear();
			Arrays.fill(emptyAt, System.currentTimeMillis());
		}

		/** Returns every page to the driver. */
		void releaseAll() throws Throwable {
			for (int i = 0; i < MAX_PAGES; i++) if (bufs[i] != null) { GpuTracer.this.free(bufs[i]); bufs[i] = null; }
			Arrays.fill(cap, 0); Arrays.fill(top, 0); Arrays.fill(live, 0);
			liveEl = 0; pages = 0; bump = -1; free.clear(); argsDirty = true;
		}

		/** Frees pages that have been completely unused for a while. */
		void trim(long now) throws Throwable {
			for (int i = 0; i < pages; i++)
				if (bufs[i] != null && live[i] == 0 && now - emptyAt[i] > TRIM_MS) {
					GpuTracer.this.free(bufs[i]);
					bufs[i] = null; cap[i] = 0; top[i] = 0;
					if (bump == i) bump = -1;
					argsDirty = true;
				}
			while (pages > 0 && bufs[pages - 1] == null) pages--;
		}

		private void take(int p, int n) { live[p]++; liveEl += n; }

		private int newPage(int n) throws Throwable {
			int slot = -1;
			for (int i = 0; i < MAX_PAGES; i++) if (bufs[i] == null) { slot = i; break; }
			if (slot < 0) return -1;
			final long room = budget - (nodePool.reserved() + cellPool.reserved());
			final long bytes = Math.min(pageBytes(), room);
			if (bytes / elBytes < n) return -1;
			bufs[slot] = GpuTracer.this.buf(4L, bytes);
			cap[slot] = bytes / elBytes; top[slot] = 0; live[slot] = 0;
			if (slot >= pages) pages = slot + 1;
			argsDirty = true;
			return slot;
		}

		/** (page << 32) | offset, or -1 when the device budget is exhausted. */
		long alloc(int n) throws Throwable {
			final ArrayDeque<Long> q = free.get(n);
			if (q != null && !q.isEmpty()) { final long r = q.pop(); take((int) (r >>> 32), n); return r; }
			int p = bump;
			if (p < 0 || bufs[p] == null || top[p] + (long) n > cap[p]) {
				p = -1;
				for (int i = 0; i < pages; i++)
					if (bufs[i] != null && top[i] + (long) n <= cap[i]) { p = i; break; }
				if (p < 0) p = newPage(n);
				if (p < 0) return -1;
				bump = p;
			}
			final int off = top[p];
			top[p] += n;
			take(p, n);
			return ((long) p << 32) | off;
		}

		void release(int page, int off, int n) {
			live[page]--; liveEl -= n;
			if (live[page] > 0) { free.computeIfAbsent(n, _ -> new ArrayDeque<>()).push(((long) page << 32) | off); return; }
			for (ArrayDeque<Long> d : free.values()) d.removeIf(v -> (int) (v >>> 32) == page); // page is empty: start it over
			top[page] = 0;
			emptyAt[page] = System.currentTimeMillis();
		}
	}

	private void drop(Pool pl, int[] pg, int[] off, int[] cap, int s) {
		if (cap[s] > 0) { pl.release(pg[s], off[s], cap[s]); cap[s] = 0; }
	}

	/** Makes sure slots owns a region big enough for `used` elements (with headroom). */
	private void ensure(Pool pl, int[] pg, int[] off, int[] cap, int s, int used) throws Throwable {
		if (used <= 0) { drop(pl, pg, off, cap, s); return; }
		if (used <= cap[s] && cap[s] <= 3L * used + 256) return;
		drop(pl, pg, off, cap, s);
		final int want = classOf(used + (used >> 2) + 32);
		final long r = pl.alloc(want);
		if (r < 0) throw new OutOfGpuMemory();
		pg[s] = (int) (r >>> 32); off[s] = (int) r; cap[s] = want;
	}

	private final ArrayDeque<Integer> lightTodo = new ArrayDeque<>();
	private boolean[] lightQueued = new boolean[0];
	private long lightGap = 100;

	private void resetSlots(int s, int w) throws Throwable {
		if (lightJob != null) { lightJob.cancel(true); lightJob = null; }
		for (LightReq r : lightReqs) r.f().cancel(true);
		lightReqs.clear();
		lReq = new int[s];
		lightTodo.clear(); lightQueued = new boolean[s];
		slots = s; ringW = w; needFull = true; syncCursor = 0;
		nodePool.reset(); cellPool.reset();
		nOff = new int[s]; nCap = new int[s]; nPg = new int[s];
		cOff = new int[s]; cCap = new int[s]; cPg = new int[s];
		lVer = new int[s]; info = new int[4 * s]; keys = new long[3 * s];
		lData = new Octree[s]; lPresent = new boolean[s];
		lcache = new ChunkLights[s]; lightDirty = true; lightOk = false; ltabMask = -1;
		free(bKey); free(bInfo);
		bKey = buf(4L, 24L * s); bInfo = buf(4L, 16L * s);
		argsDirty = true;
	}

	/** 0 = unchanged, 1 = changed (key/info must be uploaded). Throws OutOfGpuMemory. */
	private int syncSlot(int s) throws Throwable {
		final World wd = world;
		final boolean p = wd.present[s];
		final Octree o = wd.data[s];
		if (p == lPresent[s]) {
			if (!p) return 0;
			if (o == lData[s] && (o == null || o.ver == lVer[s])
					&& keys[3 * s] == wd.kx[s] && keys[3 * s + 1] == wd.ky[s] && keys[3 * s + 2] == wd.kz[s]) return 0;
		}
		lPresent[s] = p; lData[s] = o;
		updateLight(s, p, o);
		if (!p) {
			drop(nodePool, nPg, nOff, nCap, s); drop(cellPool, cPg, cOff, cCap, s);
			info[4 * s] = 0;
			return 1;
		}
		keys[3 * s] = wd.kx[s]; keys[3 * s + 1] = wd.ky[s]; keys[3 * s + 2] = wd.kz[s];
		if (o == null) {
			drop(nodePool, nPg, nOff, nCap, s); drop(cellPool, cPg, cOff, cCap, s);
			info[4 * s + 1] = Octree.LEAF; lVer[s] = 0;
		} else {
			lVer[s] = o.ver; info[4 * s + 1] = o.root;
			final int nUse = o.shared ? 0 : o.top, cUse = o.shared ? 0 : o.ctop;
			ensure(nodePool, nPg, nOff, nCap, s, nUse);
			ensure(cellPool, cPg, cOff, cCap, s, cUse);
			syncBytes += nUse * 4L + cUse * 8L;
			if (nUse > 0) up(nodePool.bufs[nPg[s]], nOff[s], o.n, 0, nUse, I);
			if (cUse > 0) up(cellPool.bufs[cPg[s]], cOff[s], o.cells, 0, cUse, J);
		}
		info[4 * s] = 1 | (nPg[s] << 8) | (cPg[s] << 16);
		info[4 * s + 2] = nOff[s]; info[4 * s + 3] = cOff[s];
		return 1;
	}

	private boolean syncWorldOnce() throws Throwable {
		syncBytes = 0;
		final World wd = world;
		final int S = wd.present.length;
		if (S != slots || wd.w != ringW) resetSlots(S, wd.w);
		if (wd.epoch != syncEpoch) { syncEpoch = wd.epoch; syncCursor = 0; needFull = true; } // world was cleared: start over
		final boolean full = needFull || wd.fullDirty;
		if (!full && wd.changedN == 0) return true;
		if (full) {
			final long end = System.nanoTime() + SYNC_BUDGET_NS;
			int runLo = -1, runHi = -1, s = syncCursor;
			for (; s < S; s++) {
				if (s > syncCursor && (System.nanoTime() >= end || syncBytes >= SYNC_MAX_BYTES)) break;
				if (syncSlot(s) == 0) continue;
				if (runLo >= 0 && s - runHi <= 32) runHi = s;
				else { flushRun(runLo, runHi); runLo = runHi = s; }
			}
			flushRun(runLo, runHi);
			syncCursor = s;
			if (s < S) return false;
			syncCursor = 0; wd.fullDirty = false; needFull = false;
			return true; // the changed list is intentionally kept: the next pass re-checks slots edited during the upload
		}
		Arrays.sort(wd.changedList, 0, wd.changedN);
		final long end = System.nanoTime() + SYNC_BUDGET_NS;
		int runLo = -1, runHi = -1, i = 0;
		for (; i < wd.changedN; i++) {
			if (i > 0 && (syncBytes >= SYNC_MAX_BYTES || System.nanoTime() >= end)) break; // spread huge edits over several frames
			final int s = wd.changedList[i];
			final int r = syncSlot(s);
			wd.changed[s] = false;
			if (r == 0) continue;
			if (runLo >= 0 && s - runHi <= 32) runHi = s;
			else { flushRun(runLo, runHi); runLo = runHi = s; }
		}
		flushRun(runLo, runHi);
		final int left = wd.changedN - i;
		System.arraycopy(wd.changedList, i, wd.changedList, 0, left);
		wd.changedN = left;
		if (left > 0) Render.warmIncomplete = true; // some chunks not uploaded yet: force another render next frame
		return true;
	}

	private boolean syncWorld() throws Throwable {
		try {
			if (!syncWorldOnce()) return false;
			final long now = System.currentTimeMillis();
			nodePool.trim(now); cellPool.trim(now);
			if (shouldCompact(now)) { lastCompact = now; compact(); return syncWorldOnce(); }
			return true;
		} catch (OutOfGpuMemory _) {
			compact();
			try { return syncWorldOnce(); }
			catch (OutOfGpuMemory e) { throw new GpuMemoryExhausted(e); }
		}
	}

	private void updateLight(int s, boolean p, Octree o) {
		if (!GPU_BLOCK_LIGHT) return;
		lReq[s] = ++reqCounter;
		if (!p || o == null) {
			if (lcache[s] != null) { lcache[s] = null; lightDirty = true; }
			return;
		}
		if (!lightQueued[s]) { lightQueued[s] = true; lightTodo.add(s); }
	}

	private static final AtomicReferenceArray<float[]> SHARED_LIGHT = new AtomicReferenceArray<>(256);

	private static ChunkLights buildLights(long kx, long ky, long kz, Octree o) {
		float[] c;
		if (o.shared) { // uniform chunk: the local cluster list only depends on the block id
			final int id = o.root & 0xFF;
			c = SHARED_LIGHT.get(id);
			if (c == null) SHARED_LIGHT.set(id, c = lightClusters(o));
		} else c = lightClusters(o);
		return new ChunkLights(kx, ky, kz, c, c.length / 6);
	}

	private static int cellGroup(float[] c, int i) {
		return (c[i * 6] >= 32f ? 1 : 0) | (c[i * 6 + 1] >= 32f ? 2 : 0) | (c[i * 6 + 2] >= 32f ? 4 : 0);
	}

	private static float[] capClusters(float[] c) {
		final int n = c.length / 6;
		final int[] cnt = new int[8];
		for (int i = 0; i < n; i++) cnt[cellGroup(c, i)]++;
		boolean over = false;
		for (int g = 0; g < 8; g++) if (cnt[g] > GpuTracer.LC_CELL_CAP) { over = true; break; }
		if (!over) return c;
		final float[] out = new float[n * 6];
		int m = 0;
		for (int i = 0; i < n; i++)
			if (cnt[cellGroup(c, i)] <= GpuTracer.LC_CELL_CAP) { System.arraycopy(c, i * 6, out, m, 6); m += 6; }
		for (int g = 0; g < 8; g++) {
			if (cnt[g] <= GpuTracer.LC_CELL_CAP) continue;
			final int gx = (g & 1) * 32, gy = ((g >> 1) & 1) * 32, gz = ((g >> 2) & 1) * 32;
			for (byte bits = 3; bits <= 4; bits++) { // 8-block buckets (<= 64), then 16-block (<= 8)
				final int per = 32 >> bits;
				final double[][] b = new double[per * per * per][];
				int used = 0;
				for (int i = 0; i < n; i++) {
					if (cellGroup(c, i) != g) continue;
					final int k = Math.clamp(((int) (c[i * 6] - gx)) >> bits, 0, per - 1)
							+ per * (Math.clamp(((int) (c[i * 6 + 1] - gy)) >> bits, 0, per - 1)
							+ per * Math.clamp(((int) (c[i * 6 + 2] - gz)) >> bits, 0, per - 1));
					double[] a = b[k];
					if (a == null) { a = b[k] = new double[7]; used++; }
					final double w = (double) c[i * 6 + 3] + c[i * 6 + 4] + c[i * 6 + 5] + 1e-9;
					a[0] += w; a[1] += w * c[i * 6]; a[2] += w * c[i * 6 + 1]; a[3] += w * c[i * 6 + 2];
					a[4] += c[i * 6 + 3]; a[5] += c[i * 6 + 4]; a[6] += c[i * 6 + 5];
				}
				if (used > GpuTracer.LC_CELL_CAP && bits < 4) continue;
				for (double[] a : b) {
					if (a == null) continue;
					out[m] = (float) (a[1] / a[0]); out[m + 1] = (float) (a[2] / a[0]); out[m + 2] = (float) (a[3] / a[0]);
					out[m + 3] = (float) a[4]; out[m + 4] = (float) a[5]; out[m + 5] = (float) a[6];
					m += 6;
				}
				break;
			}
		}
		return Arrays.copyOf(out, m);
	}

	private static float[] lightClusters(Octree o) {
		final HashMap<Integer, double[]> acc = new HashMap<>();
		o.forEachGlow(0, 0, 0, 0, 0, 0, SIZE - 1, SIZE - 1, SIZE - 1, (id, wx0, wy0, wz0, wx1, wy1, wz1) -> {
			final int ax = (int) wx0, ay = (int) wy0, az = (int) wz0, ex = (int) wx1, ey = (int) wy1, ez = (int) wz1;
			final long vol = (long) (ex - ax + 1) * (ey - ay + 1) * (ez - az + 1);
			final int k = vol > 512 ? 3 : 2, m = (1 << k) - 1;
			final double unit = GLOW[id] * Render.BLOCK_LIGHT_GAIN;
			final double[] tint = Render.GLOW_TINT[id];
			for (int cz = az >> k; cz <= ez >> k; cz++) {
				final int z0 = Math.max(az, cz << k), z1 = Math.min(ez, (cz << k) + m);
				for (int cy = ay >> k; cy <= ey >> k; cy++) {
					final int y0 = Math.max(ay, cy << k), y1 = Math.min(ey, (cy << k) + m);
					for (int cx = ax >> k; cx <= ex >> k; cx++) {
						final int x0 = Math.max(ax, cx << k), x1 = Math.min(ex, (cx << k) + m);
						final double w = (double) (x1 - x0 + 1) * (y1 - y0 + 1) * (z1 - z0 + 1) * unit;
						final double[] a = acc.computeIfAbsent((((cz << 6 | cy) << 6 | cx) << 2) | k, _ -> new double[7]);
						a[0] += w; a[1] += w * (x0 + x1 + 1) * 0.5; a[2] += w * (y0 + y1 + 1) * 0.5; a[3] += w * (z0 + z1 + 1) * 0.5;
						a[4] += w * tint[0]; a[5] += w * tint[1]; a[6] += w * tint[2];
					}
				}
			}
		});
		final float[] c = new float[acc.size() * 6];
		int i = 0;
		for (double[] a : acc.values()) {
			final double inv = 1.0 / a[0];
			c[i] = (float) (a[1] * inv); c[i + 1] = (float) (a[2] * inv); c[i + 2] = (float) (a[3] * inv);
			c[i + 3] = (float) a[4]; c[i + 4] = (float) a[5]; c[i + 5] = (float) a[6];
			i += 6;
		}
		return capClusters(c);
	}

	/** Must match hashSlot in the kernel exactly. */
	private static int lightSlot(long[] key, int[] cnt, int mask, ChunkLights c, int i) {
		final float[] d = c.c();
		final long kx = (c.kx() << 1) + (d[i * 6] >= 32f ? 1 : 0), ky = (c.ky() << 1) + (d[i * 6 + 1] >= 32f ? 1 : 0), kz = (c.kz() << 1) + (d[i * 6 + 2] >= 32f ? 1 : 0);
		long h = kx * 0x9E3779B97F4A7C15L; h ^= h >>> 31;
		h += ky * 0xC2B2AE3D27D4EB4FL; h ^= h >>> 31;
		h += kz * 0x165667B19E3779F9L; h ^= h >>> 31;
		int s = (int) h & mask;
		for (;;) {
			if (cnt[s] == 0) { key[3 * s] = kx; key[3 * s + 1] = ky; key[3 * s + 2] = kz; cnt[s] = 1; return s; }
			if (key[3 * s] == kx && key[3 * s + 1] == ky && key[3 * s + 2] == kz) { cnt[s]++; return s; }
			s = (s + 1) & mask;
		}
	}

	private void pumpLights(long now) throws Throwable {
		final World wd = world;
		final long budgetEnd = System.nanoTime() + 1_500_000L;
		while (System.nanoTime() < budgetEnd) {
			final Integer q = lightTodo.poll();
			if (q == null) break;
			final int s = q;
			if (s >= lightQueued.length) continue;
			lightQueued[s] = false;
			final int id = lReq[s] = ++reqCounter;
			final Octree o = wd.present[s] ? wd.data[s] : null;
			if (o == null || !o.mayGlow()) {
				if (lcache[s] != null) { lcache[s] = null; lightDirty = true; }
				continue;
			}
			final long kx = wd.kx[s], ky = wd.ky[s], kz = wd.kz[s];
			final Octree snap = o.snapshot();
			lightReqs.add(new LightReq(s, id, lightPool.submit(() -> buildLights(kx, ky, kz, snap))));
		}
		for (Iterator<LightReq> it = lightReqs.iterator(); it.hasNext();) {
			final LightReq r = it.next();
			if (!r.f().isDone()) continue;
			it.remove();
			if (r.slot() >= lReq.length || lReq[r.slot()] != r.id()) continue;
			try {
				final ChunkLights nl = r.f().get();
				lcache[r.slot()] = nl.n() == 0 ? null : nl;
				lightDirty = true;
			} catch (Exception _) { }
		}
		if (lightJob != null && lightJob.isDone()) {
			final Future<LightTable> f = lightJob;
			lightJob = null;
			try { applyLights(f.get()); }
			catch (Exception e) { lightDirty = true; lastLightBuild = now; }
		}
		if (lightJob == null && lightDirty && lightTodo.isEmpty() && now - lastLightBuild >= (lightOk ? lightGap : 16)) {
			lightDirty = false;
			lastLightBuild = now;
			final ChunkLights[] snap = lcache.clone();
			final long ccx = Nexus.chunkOf(Nexus.viewX), ccy = Nexus.chunkOf(Nexus.viewY), ccz = Nexus.chunkOf(Nexus.viewZ);
			lightJob = lightPool.submit(() -> computeLights(snap, ccx, ccy, ccz));
		}
	}

	/** True while a GPU light table exists or is on its way, so the frame stays on the GPU instead of falling back to CPU lighting. */
	boolean lightReady() { return lightOk || lightJob != null || !lightReqs.isEmpty() || !lightTodo.isEmpty(); }

	private static LightTable computeLights(ChunkLights[] snap, long ccx, long ccy, long ccz) {
		int total = 0, chunks = 0;
		for (ChunkLights c : snap) if (c != null) { total += c.n(); chunks++; }
		if (total > LC_MAX_CLUSTERS) { // keep the emitters nearest the camera instead of dropping all light
			final double[] d2 = new double[snap.length];
			final Integer[] order = new Integer[chunks];
			int k = 0;
			for (int i = 0; i < snap.length; i++) {
				if (snap[i] == null) continue;
				final double dx = snap[i].kx() - ccx, dy = snap[i].ky() - ccy, dz = snap[i].kz() - ccz;
				d2[i] = dx * dx + dy * dy + dz * dz;
				order[k++] = i;
			}
			Arrays.sort(order, Comparator.comparingDouble(idx -> d2[idx]));
			final ChunkLights[] kept = new ChunkLights[snap.length];
			total = 0; chunks = 0;
			for (int i : order) {
				if (total + snap[i].n() > LC_MAX_CLUSTERS) break;
				kept[i] = snap[i]; total += snap[i].n(); chunks++;
			}
			snap = kept;
		}
		if (total == 0) return new LightTable(0, 0, null, null, null);
		int M = 16;
		while (M < chunks * 16) M <<= 1;
		final long[] key = new long[3 * M];
		final int[] cnt = new int[M], start = new int[M], cur = new int[M], at = new int[total];
		int ci = 0;
		for (ChunkLights c : snap) if (c != null) for (int i = 0; i < c.n(); i++) at[ci++] = lightSlot(key, cnt, M - 1, c, i);
		int run = 0;
		for (int i = 0; i < M; i++) { start[i] = cnt[i] == 0 ? -1 : run; run += cnt[i]; }
		final float[] cl = new float[total * 6];
		ci = 0;
		for (ChunkLights c : snap) {
			if (c == null) continue;
			final float[] d = c.c();
			for (int i = 0; i < c.n(); i++) {
				final int sl = at[ci++], dst = (start[sl] + cur[sl]++) * 6, o = i * 6;
				for (int k = 0; k < 3; k++) cl[dst + k] = d[o + k] >= 32f ? d[o + k] - 32f : d[o + k];
				cl[dst + 3] = d[o + 3]; cl[dst + 4] = d[o + 4]; cl[dst + 5] = d[o + 5];
			}
		}
		final int[] tabI = new int[2 * M];
		for (int i = 0; i < M; i++) { tabI[2 * i] = start[i]; tabI[2 * i + 1] = cnt[i]; }
		return new LightTable(M, total, key, tabI, cl);
	}

	/** Render thread. */
	private void applyLights(LightTable t) throws Throwable {
		if (t == null) return;
		if (t.total() == 0) { ltabMask = -1; lightOk = true; return; }
		final int M = t.M(), total = t.total();
		lightGap = Math.clamp(total / 800L, 100L, 1000L); // bigger table = rebuild less often
		if (ltabCap < M || ltabCap > 8L * M) { free(bLtab); free(bLtabI); bLtab = buf(4L, 24L * M); bLtabI = buf(4L, 8L * M); ltabCap = M; argsDirty = true; }
		if (lclCap < total || lclCap > 8L * total) { free(bLcl); bLcl = buf(4L, 24L * total); lclCap = total; argsDirty = true; }
		up(bLtab, 0, t.key(), 0, 3 * M, J);
		up(bLtabI, 0, t.tabI(), 0, 2 * M, I);
		up(bLcl, 0, t.cl(), 0, 6 * total, ValueLayout.JAVA_FLOAT);
		ltabMask = M - 1;
		lightOk = true;
	}

	private static volatile boolean trimRequested;

	/** Safe from any thread: the render thread does the work at the start of its next GPU frame. */
	static void trimHost() { trimRequested = true; }

	/** Render thread only. Frees host-side caches and an oversized staging buffer. */
	private void trimHostNow() {
		tagX = new long[0]; tagZ = new long[0]; cacheV = new float[0]; rel = new float[0];
		cacheN = 0; lastGcx = Long.MIN_VALUE; lastR = -1;
		if (stage.byteSize() > STAGE_BYTES) {
			stageArena.close();
			stageArena = Arena.ofShared();
			stage = stageArena.allocate(STAGE_BYTES, 8);
			stageCursor = 0;
		}
	}

	private boolean shouldCompact(long now) {
		final long res = nodePool.reserved() + cellPool.reserved(), liv = nodePool.liveBytes() + cellPool.liveBytes();
		return res >= (1024L << 20) && liv * 6 < res && now - lastCompact >= 600_000L;
	}

	private void compact() throws Throwable {
		nodePool.releaseAll(); cellPool.releaseAll();
		if (slots < 0) return;
		final ChunkLights[] keep = lcache;
		final boolean ok = lightOk;
		final int mask = ltabMask;
		resetSlots(slots, ringW);
		lcache = keep; lightOk = ok; ltabMask = mask;
	}

	static void releaseIdle() {
		final GpuTracer t = inst;
		if (t != null) {
			inst = null;
			t.genReady = false;
			try { t.close(); } catch (Throwable e) { System.err.println("GPU release failed: " + e); }
			for (Octree o : world.data) if (o != null && !o.shared) o.dropCaches();
			Render.releaseCaches();
			glowCursor = 0; glowAny = glowAcc = false;
			Nexus.requestHeapTrim();
		}
		memReserved = memLive = 0;
	}

	private long fixedBytes() {
		long b = genBytes + (long) BLOCK_COUNT * 768 * 4 + BREAK_STAGES * 256L + 256 + 1024 + 384 * 4 + 24 + 192;
		if (slots > 0) b += 40L * slots;
		if (outPixels > 0) b += outPixels * 28L + 64 + ltabCap * 32 + lclCap * 24;
		b += gridCap * 4L;
		b += caveCap * 16L;
		b += pCap * 24L;
		return b;
	}

	private void publishMemory() {
		final long fixed = fixedBytes();
		memReserved = nodePool.reserved() + cellPool.reserved() + fixed;
		memLive = nodePool.liveBytes() + cellPool.liveBytes() + fixed;
		memBudget = budget; memTotal = globalMem;
	}

	private void releaseDeviceMemory() throws Throwable {
		synchronized (genLock) {
			try { finish.invoke(queue); finish.invoke(genQueue); } catch (Throwable _) { }
			genReady = false;
			nodePool.releaseAll(); cellPool.releaseAll();
			free(bKey); free(bInfo); free(bAtlas); free(bCrack); free(bOut); free(bOpq); free(bGlow); free(bGrid);
			free(bIp); free(bLp); free(bFp); free(dummy); free(gLift); free(gDens); free(gCaveA); free(gCaveB);
			free(bLtab); free(bLtabI); free(bLcl); free(bCave); free(bPin); free(bPout); free(gPerlin);
			bKey = bInfo = bAtlas = bCrack = bOut = bOpq = bGlow = bGrid = bIp = bLp = bFp = dummy = gLift = gDens = gCaveA = gCaveB = bLtab = bLtabI = bLcl = null;
			bCave = null; caveCap = 0; caveSeen = null; bPin = bPout = gPerlin = null; pCap = 0;
			ltabCap = lclCap = 0; ltabMask = -1; lightOk = false;
			slots = -1; outPixels = -1; gridCap = 0; genBytes = 0;
			memReserved = memLive = 0;
		}
	}

	private void bindArgs() throws Throwable {
		final MemorySegment[] a = new MemorySegment[31];
		for (byte i = 0; i < 8; i++) {
			a[i] = i < nodePool.pages && nodePool.bufs[i] != null ? nodePool.bufs[i] : dummy;
			a[8 + i] = i < cellPool.pages && cellPool.bufs[i] != null ? cellPool.bufs[i] : dummy;
		}
		a[16] = bKey; a[17] = bInfo; a[18] = bAtlas; a[19] = bCrack; a[20] = bIp; a[21] = bLp;
		a[22] = bFp; a[23] = bOut; a[24] = bOpq; a[25] = bGlow;
		a[26] = bGrid; a[27] = bLtab; a[28] = bLtabI; a[29] = bLcl; a[30] = bCave;
		try (Arena t = Arena.ofConfined()) {
			final MemorySegment h = t.allocate(P);
			for (int i = 0; i < a.length; i++) {
				h.set(P, 0, a[i]);
				ok((int) setArg.invoke(kernel, i, 8L, h), "clSetKernelArg");
				if (pkernel != null) ok((int) setArg.invoke(pkernel, i, 8L, h), "clSetKernelArg");
			}
		}
		argsDirty = false;
	}

	void close() {
		closed = true;
		if (lightJob != null) { lightJob.cancel(true); lightJob = null; }
		for (LightReq r : lightReqs) r.f().cancel(true);
		lightReqs.clear();
		try { releaseDeviceMemory(); } catch (Throwable _) { }
		try { stageArena.close(); } catch (RuntimeException _) { }
		try { own.close(); } catch (RuntimeException _) { }
		try { if (genArena != null) genArena.close(); } catch (RuntimeException _) { }
		releaseCl();
	}

	private void releaseCl() {
		for (MemorySegment k : new MemorySegment[] { kernel, pkernel, genDensK, genCaveK, genBiomeK }) try { if (k != null) releaseKernel.invoke(k); } catch (Throwable _) { }
		for (MemorySegment p : new MemorySegment[] { progMain, progGen, progBiome }) try { if (p != null) releaseProgram.invoke(p); } catch (Throwable _) { }
		for (MemorySegment q : new MemorySegment[] { queue, genQueue }) try { if (q != null) releaseQueue.invoke(q); } catch (Throwable _) { }
		try { releaseContext.invoke(ctx); } catch (Throwable _) { }
	}

	// ---------- buffers and staging ----------
	private MemorySegment buf(long flags, long bytes) throws Throwable {
		try (Arena a = Arena.ofConfined()) {
			final MemorySegment err = a.allocate(I);
			final MemorySegment m = (MemorySegment) createBuffer.invoke(ctx, flags, Math.max(16L, bytes), MemorySegment.NULL, err);
			ok(err.get(I, 0), "clCreateBuffer(" + bytes + ")");
			return m;
		}
	}

	private void free(MemorySegment m) throws Throwable { if (m != null) releaseMem.invoke(m); }

	/** Only call at the start of a frame (nothing queued): reallocating while writes are in flight would be unsafe. */
	private void ensureStage(long bytes) {
		if (stage.byteSize() >= bytes) return;
		stageArena.close();
		stageArena = Arena.ofShared();
		stage = stageArena.allocate((bytes + 4095) & ~4095L, 8);
	}

	/** A fresh region of the staging buffer. Writes are non-blocking, so regions must not be reused until the queue drained. */
	private MemorySegment stageFor(long bytes) throws Throwable {
		long at = (stageCursor + 7) & ~7L;
		if (at + bytes > stage.byteSize()) { // full: drain the queue (in-order => all pending writes are done), then start over
			ok((int) finish.invoke(queue), "clFinish");
			at = 0;
		}
		stageCursor = at + bytes;
		return stage.asSlice(at, bytes);
	}

	private void write(MemorySegment b, long byteOff, MemorySegment src, long bytes) throws Throwable {
		ok((int) writeBuffer.invoke(queue, b, 0, byteOff, bytes, src, 0, MemorySegment.NULL, MemorySegment.NULL), "clEnqueueWriteBuffer");
	}

	private void up(MemorySegment b, long elemOff, Object arr, int srcOff, int len, ValueLayout lay) throws Throwable {
		if (len <= 0) return;
		final long es = lay.byteSize();
		final int piece = Math.clamp(stage.byteSize() / (2 * es), 1, len);
		for (int done = 0; done < len; done += piece) {
			final int n = Math.min(piece, len - done);
			final MemorySegment s = stageFor(n * es);
			MemorySegment.copy(arr, srcOff + done, s, lay, 0L, n);
			write(b, (elemOff + done) * es, s, n * es);
		}
	}

	private void flushRun(int lo, int hi) throws Throwable {
		if (lo < 0) return;
		final int cnt = hi - lo + 1;
		up(bKey, 3L * lo, keys, 3 * lo, 3 * cnt, J);
		up(bInfo, 4L * lo, info, 4 * lo, 4 * cnt, I);
	}

	private void syncAtlas() throws Throwable {
		if (atlasSeen == atlasVer) return;
		atlasSeen = atlasVer;
		up(bAtlas, 0, atlas, 0, atlas.length, I);
		final byte[] o = new byte[256];
		for (int i = 0; i < 256; i++) o[i] = (byte) (OPAQUE[i] ? 1 : 0);
		up(bOpq, 0, o, 0, 256, ValueLayout.JAVA_BYTE);
	}

	private void syncGrid(long pbx, long pbz, int R, int N) throws Throwable {
		final long gcx = Math.floorDiv(pbx, 16L), gcz = Math.floorDiv(pbz, 16L);
		if (gcx == lastGcx && gcz == lastGcz && R == lastR && seenGen == biomeGen) return;
		if (N * N > gridCap) { free(bGrid); bGrid = buf(4L, (long) N * N * 4); gridCap = N * N; argsDirty = true; }
		if (biomeOnGpu(gcx, gcz, R, N)) { lastGcx = gcx; lastGcz = gcz; lastR = R; seenGen = biomeGen; return; }
		if (cacheN != N || seenGen != biomeGen) {
			cacheN = N;
			tagX = new long[N * N]; tagZ = new long[N * N]; cacheV = new float[N * N];
			Arrays.fill(tagX, Long.MIN_VALUE);
			rel = new float[N * N];
		}
		for (int rz = 0; rz < N; rz++) {
			final long gz = gcz + rz - R;
			final int row = Math.floorMod(gz, N);
			for (int rx = 0; rx < N; rx++) {
				final long gx = gcx + rx - R;
				final int idx = row * N + Math.floorMod(gx, N);
				if (tagX[idx] != gx || tagZ[idx] != gz) {
					cacheV[idx] = (float) biomeVal(gx * 16.0, gz * 16.0);
					tagX[idx] = gx; tagZ[idx] = gz;
				}
				rel[rz * N + rx] = cacheV[idx];
			}
		}
		up(bGrid, 0, rel, 0, N * N, ValueLayout.JAVA_FLOAT);
		lastGcx = gcx; lastGcz = gcz; lastR = R; seenGen = biomeGen;
	}

	private static boolean fits(long d) { return d > -(1L << 30) && d < (1L << 30); }

	private void syncCave(CaveFog.Field cf) throws Throwable {
		if (cf == caveSeen || cf == null) return;
		caveSeen = cf;
		final long cells = (long) cf.n * cf.n * cf.n;
		if (caveCap < cells || caveCap > 4 * cells) { free(bCave); bCave = buf(4L, cells * 16); caveCap = cells; argsDirty = true; }
		up(bCave, 0, cf.v, 0, cf.v.length, ValueLayout.JAVA_FLOAT);
	}

	// ---------- one frame ----------
	private int run(boolean full) throws Throwable {
		if (trimRequested) { trimRequested = false; trimHostNow(); }
		final int W = Render.w, H = Render.h, px = W * H;
		if (px <= 0) return 0;
		final boolean wantDepth = full && Particles.count != 0; // depth is only needed for particles
		final long hovBase = full ? px : 7L * px;               // full: [colour px][hover 16][depth px]; hybrid: [records][hover]
		ensureStage(Math.max(STAGE_BYTES, (hovBase + 16 + (full ? px : 0)) * 4));
		stageCursor = 0;
		if (!syncWorld()) {
			ok((int) finish.invoke(queue), "clFinish");
			publishMemory();
			return 0;
		}
		syncAtlas();
		final long nowMs = System.currentTimeMillis();
		if (GPU_BLOCK_LIGHT) pumpLights(nowMs);

		final World wd = world;
		final long pbx = Render.pbx, pby = Render.pby, pbz = Render.pbz;
		final int R = (int) Math.ceil(Render.marchDist / 16.0) + 3, N = 2 * R + 2;
		if (full) syncGrid(pbx, pbz, R, N);
		if (px != outPixels) { free(bOut); bOut = buf(1L, px * 28L + 64); outPixels = px; argsDirty = true; }
		if (bGrid == null) { bGrid = buf(4L, 16); argsDirty = true; }
		if (full) syncCave(CaveFog.field);
		if (argsDirty) bindArgs();

		ip[0] = wd.w; ip[1] = W; ip[2] = H;
		ip[3] = (int) Math.floorMod(pbx >> SHIFT, (long) wd.w); ip[4] = (int) Math.floorMod(pby >> SHIFT, (long) wd.w); ip[5] = (int) Math.floorMod(pbz >> SHIFT, (long) wd.w);
		ip[6] = (int) (pbx & MASK); ip[7] = (int) (pby & MASK); ip[8] = (int) (pbz & MASK);
		ip[9] = integrated ? 4096 : 16384; // max ray steps
		final long sx = Render.hvX - pbx, sy = Render.hvY - pby, sz = Render.hvZ - pbz;
		final boolean sel = Render.hl && !hideEverything && Render.hvY != NO_POS && fits(sx) && fits(sy) && fits(sz);
		ip[11] = sel ? 1 : 0; ip[12] = (int) sx; ip[13] = (int) sy; ip[14] = (int) sz;
		final int bs = breakStage;
		final long kx = breakX - pbx, ky = breakY - pby, kz = breakZ - pbz;
		final boolean brk = bs >= 0 && breakY != NO_POS && fits(kx) && fits(ky) && fits(kz);
		ip[15] = bs; ip[16] = (int) kx; ip[17] = (int) ky; ip[18] = (int) kz; ip[19] = brk ? 1 : 0;
		ip[20] = SHADOW_GRID;
		ip[21] = ((!Render.cls && Render.cave <= 0.5) ? 1 : 0) | ((AO_STRENGTH > 0 && lightQ >= 1) ? 2 : 0); // hybrid-mode flags
		ip[22] = (H / 2) * W + W / 2;
		ip[23] = full ? 1 : 0;
		ip[24] = Render.cls ? 1 : 0;
		ip[25] = lightQ >= 1 ? 1 : 0;
		ip[26] = N; ip[27] = R; ip[28] = (int) (pbx & 15); ip[29] = (int) (pbz & 15);
		ip[30] = 0;
		ip[31] = ++frameNo;
		final boolean lightOn = GPU_BLOCK_LIGHT && lightOk && ltabMask >= 0 && blockLightingEnabled && lightQ >= 1 && !Render.cls;
		lightBusy = lightOn;
		ip[32] = (int) (pbx & 31); ip[33] = (int) (pby & 31); ip[34] = (int) (pbz & 31);
		ip[35] = lightOn ? 1 : 0; ip[36] = Nexus.blockLightDensity; ip[37] = ltabMask;
		final CaveFog.Field cf = caveSeen;
		final boolean caveOn = full && cf != null && Render.cave > 0.002 && fits(cf.x0 - pbx) && fits(cf.y0 - pby) && fits(cf.z0 - pbz);
		ip[39] = caveOn ? cf.n : 0;
		ip[40] = caveOn ? (int) (cf.x0 - pbx) : 0;
		ip[41] = caveOn ? (int) (cf.y0 - pby) : 0;
		ip[42] = caveOn ? (int) (cf.z0 - pbz) : 0;
		ip[43] = lightQ >= 2 ? 1 : 0;
		ip[44] = Render.specClip ? 1 : 0;
		//ip[45] = spectator ? 1 : 0;
		lp[0] = pbx >> SHIFT; lp[1] = pby >> SHIFT; lp[2] = pbz >> SHIFT;
		lp[3] = pbx >> 5; lp[4] = pby >> 5; lp[5] = pbz >> 5;
		fp[0] = (float) Render.rpx; fp[1] = (float) Render.rpy; fp[2] = (float) Render.rpz;
		fp[3] = (float) Render.marchDist; fp[4] = (float) (Render.ceilY - Render.pby); fp[5] = reach;
		fp[6] = (float) sinPitch; fp[7] = (float) cosPitch; fp[8] = (float) sinYaw; fp[9] = (float) cosYaw;
		fp[10] = (float) Render.xScale; fp[11] = (float) Render.yScale;
		fp[12] = (float) Render.slx; fp[13] = (float) Render.sly; fp[14] = (float) Render.slz;
		fp[15] = (float) Render.shadowDist; fp[16] = (float) Render.maxDist; fp[17] = (float) SHADOW_LOD;
		fp[18] = (float) AO_STRENGTH; fp[19] = (float) Render.cave;
		fp[20] = (float) Render.sunR; fp[21] = (float) Render.sunG; fp[22] = (float) Render.sunB;
		fp[23] = (float) Render.ambR; fp[24] = (float) Render.ambG; fp[25] = (float) Render.ambB;
		fp[26] = (float) Render.skyR; fp[27] = (float) Render.skyG; fp[28] = (float) Render.skyB;
		fp[29] = (float) Render.fogCamR; fp[30] = (float) Render.fogCamG; fp[31] = (float) Render.fogCamB;
		fp[32] = (float) Render.lx; fp[33] = (float) Render.ly; fp[34] = (float) Render.lz;
		fp[35] = (float) Render.fLR; fp[36] = (float) Render.fLG; fp[37] = (float) Render.fLB;
		fp[38] = (float) red; fp[39] = (float) green; fp[40] = (float) blue;
		up(bIp, 0, ip, 0, 48, I);
		up(bLp, 0, lp, 0, 6, J);
		up(bFp, 0, fp, 0, 48, ValueLayout.JAVA_FLOAT);
		dispatch(W, H);
		if (wantDepth && lightParticles(pbx, pby, pbz)) partLitN = Particles.count;
		final long bytes = (hovBase + 16 + (wantDepth ? px : 0)) * 4;
		ok((int) readBuffer.invoke(queue, bOut, 1, 0L, bytes, stage, 0, MemorySegment.NULL, MemorySegment.NULL), "clEnqueueReadBuffer");
		if (full) {
			MemorySegment.copy(stage, I, 0L, Render.out, 0, px);
			if (wantDepth) MemorySegment.copy(stage, ValueLayout.JAVA_FLOAT, (px + 16L) * 4, Render.depth, 0, px);
		} else {
			if (Render.gpuHit.length < px * 7) Render.gpuHit = new int[px * 7];
			MemorySegment.copy(stage, I, 0L, Render.gpuHit, 0, px * 7);
		}
		final int[] hv = new int[9];
		for (int i = 0; i < 9; i++) hv[i] = stage.get(I, (hovBase + i) * 4);
		if (hv[8] == ip[31]) Render.shadowProvisional = true; // a shadow ray crossed an unloaded chunk
		if (hv[0] != 0) {
			newHoverX = pbx + hv[1]; newHoverY = pby + hv[2]; newHoverZ = pbz + hv[3];
			hoveredType = getType((byte) hv[6]);
			newDirX = hv[4] == 0 ? -hv[5] : 0; newDirY = hv[4] == 1 ? -hv[5] : 0; newDirZ = hv[4] == 2 ? -hv[5] : 0;
		}
		publishMemory();
		return full ? 2 : 1;
	}

	private static boolean genRange(long x, long y, long z) {
		final long L = 1L << 29;
		return Math.abs(x) >= L || Math.abs(y) >= L || Math.abs(z) >= L;
	}

	private static void genFault(GpuTracer t, Throwable e) {
		t.genReady = false;
		System.err.println("GPU generation disabled: " + e);
		say("GPU generation failed - using CPU");
	}

	/** Called from generator threads. Returns false if the CPU must do it. */
	public static boolean densityGrid(float[] g, double[] lift, long bx, long by, long bz) {
		final GpuTracer t = inst;
		if (t == null || !t.genReady || !gpuEnabled || failed || genRange(bx, by, bz)) return false;
		try {
			if (!t.densityOnGpu(g, lift, bx, by, bz)) return false;
			genGpu.incrementAndGet();
			return true;
		} catch (Throwable e) { genFault(t, e); return false; }
	}

	public static boolean caveGrids(float[] ga, float[] gb, long bx, long by, long bz) {
		final GpuTracer t = inst;
		if (t == null || !t.genReady || !gpuEnabled || failed || genRange(bx, by, bz)) return false;
		try { return t.caveOnGpu(ga, gb, bx, by, bz); }
		catch (Throwable e) { genFault(t, e); return false; }
	}

	private void argBuf(MemorySegment k, int i, MemorySegment b, Arena t) throws Throwable {
		final MemorySegment h = t.allocate(P);
		h.set(P, 0, b);
		ok((int) setArg.invoke(k, i, 8L, h), "clSetKernelArg");
	}

	private void argLong(MemorySegment k, int i, long v, Arena t) throws Throwable {
		final MemorySegment h = t.allocate(J);
		h.set(J, 0, v);
		ok((int) setArg.invoke(k, i, 8L, h), "clSetKernelArg");
	}

	private void argDouble(MemorySegment k, int i, double v, Arena t) throws Throwable {
		final MemorySegment h = t.allocate(ValueLayout.JAVA_DOUBLE);
		h.set(ValueLayout.JAVA_DOUBLE, 0, v);
		ok((int) setArg.invoke(k, i, 8L, h), "clSetKernelArg");
	}

	private void runGen(MemorySegment k, long items) throws Throwable {
		gGws.set(J, 0, items);
		ok((int) enqueue.invoke(genQueue, k, 1, MemorySegment.NULL, gGws, MemorySegment.NULL, 0, MemorySegment.NULL, MemorySegment.NULL), "gen enqueue");
	}

	private void readGen(MemorySegment b, MemorySegment host, long bytes) throws Throwable {
		ok((int) readBuffer.invoke(genQueue, b, 1, 0L, bytes, host, 0, MemorySegment.NULL, MemorySegment.NULL), "gen read");
	}

	private boolean densityOnGpu(float[] g, double[] lift, long bx, long by, long bz) throws Throwable {
		final int n = CAVE_N, total = n * (n + 2) * n;
		synchronized (genLock) {
			if (closed) return false;
			MemorySegment.copy(lift, 0, hLift, ValueLayout.JAVA_DOUBLE, 0L, n * n);
			ok((int) writeBuffer.invoke(genQueue, gLift, 1, 0L, (long) n * n * 8, hLift, 0, MemorySegment.NULL, MemorySegment.NULL), "gen write");
			try (Arena t = Arena.ofConfined()) {
				argBuf(genDensK, 0, gLift, t); argBuf(genDensK, 1, gDens, t);
				argLong(genDensK, 2, bx, t); argLong(genDensK, 3, by, t); argLong(genDensK, 4, bz, t);
				argDouble(genDensK, 5, TK * amp, t);
				runGen(genDensK, total);
				readGen(gDens, hDens, total * 4L);
			}
			MemorySegment.copy(hDens, ValueLayout.JAVA_FLOAT, 0L, g, 0, total);
			return true;
		}
	}

	private boolean caveOnGpu(float[] ga, float[] gb, long bx, long by, long bz) throws Throwable {
		final int total = CAVE_N * CAVE_N * CAVE_N;
		synchronized (genLock) {
			if (closed) return false;
			try (Arena t = Arena.ofConfined()) {
				argBuf(genCaveK, 0, gCaveA, t); argBuf(genCaveK, 1, gCaveB, t);
				argLong(genCaveK, 2, bx, t); argLong(genCaveK, 3, by, t); argLong(genCaveK, 4, bz, t);
				argDouble(genCaveK, 5, CAVE_XZ, t); argDouble(genCaveK, 6, CAVE_Y, t);
				runGen(genCaveK, total);
				readGen(gCaveA, hCaveA, total * 4L);
				readGen(gCaveB, hCaveB, total * 4L);
			}
			MemorySegment.copy(hCaveA, ValueLayout.JAVA_FLOAT, 0L, ga, 0, total);
			MemorySegment.copy(hCaveB, ValueLayout.JAVA_FLOAT, 0L, gb, 0, total);
			genGpu.incrementAndGet();
			return true;
		}
	}

	/** Builds the generation kernels; never throws (the renderer must survive without it). */
	private void initGen(Arena a, MemorySegment dev, MemorySegment d1) {
		try {
			final MemorySegment ext = a.allocate(16384);
			getDeviceInfo.invoke(dev, 0x1030, 16384L, ext, MemorySegment.NULL); // CL_DEVICE_EXTENSIONS
			if (!ext.getString(0).contains("cl_khr_fp64")) { System.out.println("GPU generation off: no fp64 on this device"); return; }
			final int n = CAVE_N, total = n * (n + 2) * n, cn = n * n * n;
			genArena = Arena.ofShared();
			hLift = genArena.allocate(n * n * 8L, 8); hDens = genArena.allocate(total * 4L, 8);
			hCaveA = genArena.allocate(cn * 4L, 8); hCaveB = genArena.allocate(cn * 4L, 8);
			gGws = genArena.allocate(8, 8);
			gLift = buf(4L, n * n * 8L); gDens = buf(2L, total * 4L);
			gCaveA = buf(2L, cn * 4L); gCaveB = buf(2L, cn * 4L);
			genBytes = n * n * 8L + total * 4L + 2L * cn * 4L;
			for (String flags : new String[] { "", "-cl-opt-disable" }) { // second try: forbids any fused multiply-add
				if (!buildGen(a, dev, d1, flags)) continue;
				if (genSelfTest()) { genReady = true; System.out.println("GPU terrain generation ready (" + (flags.isEmpty() ? "default" : flags) + ")"); initBiome(a, dev, d1, flags); return; }
			}
			System.out.println("GPU generation off: results were not bit-identical to the CPU");
		} catch (Throwable e) {
			System.err.println("GPU generation unavailable: " + e);
		}
	}

	private boolean buildGen(Arena a, MemorySegment dev, MemorySegment d1, String flags) throws Throwable {
		final MemorySegment err = a.allocate(I), src = a.allocateFrom(GEN_KERNEL), ptrs = a.allocate(P);
		ptrs.set(P, 0, src);
		if (genDensK != null) { releaseKernel.invoke(genDensK); genDensK = null; }
		if (genCaveK != null) { releaseKernel.invoke(genCaveK); genCaveK = null; }
		if (progGen != null) { releaseProgram.invoke(progGen); progGen = null; }
		MemorySegment genProg = progGen = (MemorySegment) createProgram.invoke(ctx, 1, ptrs, MemorySegment.NULL, err);
		ok(err.get(I, 0), "clCreateProgramWithSource(gen)");
		if ((int) buildProgram.invoke(genProg, 1, d1, a.allocateFrom(flags), MemorySegment.NULL, MemorySegment.NULL) != 0) {
			final MemorySegment sz = a.allocate(J);
			getBuildInfo.invoke(genProg, dev, 0x1183, 0L, MemorySegment.NULL, sz);
			final MemorySegment log = a.allocate(Math.max(1, sz.get(J, 0)));
			getBuildInfo.invoke(genProg, dev, 0x1183, sz.get(J, 0), log, MemorySegment.NULL);
			System.err.println("GPU gen build failed:\n" + log.getString(0));
			return false;
		}
		genDensK = (MemorySegment) createKernel.invoke(genProg, a.allocateFrom("densityK"), err);
		ok(err.get(I, 0), "clCreateKernel(densityK)");
		genCaveK = (MemorySegment) createKernel.invoke(genProg, a.allocateFrom("caveK"), err);
		ok(err.get(I, 0), "clCreateKernel(caveK)");
		return true;
	}

	/** Exact float-for-float comparison against the CPU on a few spread-out chunks. */
	private boolean genSelfTest() throws Throwable {
		final int n = CAVE_N, total = n * (n + 2) * n, cn = n * n * n;
		final long[][] sites = { { 0, 0, 0 }, { -320, 128, 576 }, { 7040, 128, -22016 }, { 123456 * 64L / 64 * 64, 640, 98752 }, { -31040, 3008, 4032 }, { 4096, 256, 4096 } };
		final double[] lift = new double[n * n];
		final float[] a = new float[total], b = new float[total], ca = new float[cn], cb = new float[cn], ra = new float[cn], rb = new float[cn];
		for (long[] s : sites) {
			for (int i = 0; i < lift.length; i++) lift[i] = (s[0] != 0 && (i & 3) != 0) ? (i * 7.31) % 480.0 : 0.0;
			densityOnGpu(a, lift, s[0], s[1], s[2]);
			densityGridCpu(b, lift, s[0], s[1], s[2]);
			if (!Arrays.equals(a, b)) return false;
			caveOnGpu(ca, cb, s[0], s[1], s[2]);
			caveGridsCpu(ra, rb, s[0], s[1], s[2]);
			if (!Arrays.equals(ca, ra) || !Arrays.equals(cb, rb)) return false;
		}
		genGpu.set(0);
		return true;
	}

	private static final String PARTICLE_KERNEL = """
	__kernel void particleK(__global const int* n0, __global const int* n1, __global const int* n2, __global const int* n3,
		                    __global const int* n4, __global const int* n5, __global const int* n6, __global const int* n7,
		                    __global const ulong* c0, __global const ulong* c1, __global const ulong* c2, __global const ulong* c3,
		                    __global const ulong* c4, __global const ulong* c5, __global const ulong* c6, __global const ulong* c7,
		                    __global const long* skey, __global const int* sinfo, __global const int* atlas, __global const uchar* crack,
		                    __global const int* ip, __global const long* lp, __global const float* fp, __global int* out,
		                    __global const uchar* opq, __global const float* glow, __global const float* grid,
		                    __global const long* ltab, __global const int* ltabI, __global const float* lcl, __global const float4* cg,
		                    __global const int* pin, __global int* pout, const int count) {
	  Pg pgs;
	  pgs.n0 = n0; pgs.n1 = n1; pgs.n2 = n2; pgs.n3 = n3; pgs.n4 = n4; pgs.n5 = n5; pgs.n6 = n6; pgs.n7 = n7;
	  pgs.c0 = c0; pgs.c1 = c1; pgs.c2 = c2; pgs.c3 = c3; pgs.c4 = c4; pgs.c5 = c5; pgs.c6 = c6; pgs.c7 = c7;
	  const Pg* pg = &pgs;
	  const int i = get_global_id(0);
	  if (i >= count) return;
	  const int rgb = pin[5 * i + 3];
	  const float dist = as_float(pin[5 * i + 4]);
	  const float px = pin[5 * i] + 0.5f, py = pin[5 * i + 1] + 0.5f, pz = pin[5 * i + 2] + 0.5f;
	  const float3 base = (float3)(((rgb >> 16) & 255) / 255.0f, ((rgb >> 8) & 255) / 255.0f, (rgb & 255) / 255.0f);
	  const float4 fv = fogAt(px, py, pz, ip, fp, grid, cg);
	  const float ft = fmin(1.0f, dist * fv.w / fp[16]);
	  float3 lit = (float3)(0.78f);
	  if (!ip[24]) {
	    const float cv = fp[19];
	    float open = 1.0f;
	    if (cv > 0.5f) open = 0.0f;
	    else if (ip[43] != 0 && dist < 64.0f) {
	      PC pc; pc.cx = pc.cy = pc.cz = 0x7fffffff; pc.slot = -1; pc.nd = n0; pc.cl = c0;
	      open = shadowRay(px, py, pz, 0.0f, -1.0f, 0.0f, 256.0f, fp[4], atlas, opq, &pc, PA) == 1 ? 0.0f : 1.0f;
	    }
	    const float sky = 0.78f + (0.035f - 0.78f) * cv;
	    const float baseA = 0.18f + (0.045f - 0.18f) * cv;
	    const float amb = baseA + (1.0f - baseA) * fmax(sky, 1.0f - cv);
	    lit = (float3)(fp[23], fp[24], fp[25]) * amb + (float3)(fp[20], fp[21], fp[22]) * (0.45f * open);
	    if (ip[35] != 0) lit += lightSum(px, py, pz, ip, lp, ltab, ltabI, lcl);
	  }
	  pout[i] = pack3(base * lit * (1.0f - ft) + fv.xyz * ft);
	}
	""";

	private static final String GEN_KERNEL = """
		#pragma OPENCL EXTENSION cl_khr_fp64 : enable
		#pragma OPENCL FP_CONTRACT OFF
		double h3(int x, int y, int z, int seed) {
		  uint h = (uint)x * 374761393u + (uint)y * 668265263u + (uint)z * 1274126177u + (uint)seed * 362437u;
		  h = (h ^ (h >> 13)) * 1274126177u;
		  h ^= h >> 16;
		  return (double)(h & 0xFFFFFFu) * (1.0 / 16777216.0);
		}
		double n3(double x, double y, double z, int seed) {
		  const int xi = (int)(long)floor(x), yi = (int)(long)floor(y), zi = (int)(long)floor(z);
		  double xf = x - (double)xi, yf = y - (double)yi, zf = z - (double)zi;
		  xf = xf * xf * (3.0 - 2.0 * xf);
		  yf = yf * yf * (3.0 - 2.0 * yf);
		  zf = zf * zf * (3.0 - 2.0 * zf);
		  const double c000 = h3(xi, yi, zi, seed), c100 = h3(xi + 1, yi, zi, seed);
		  const double c010 = h3(xi, yi + 1, zi, seed), c110 = h3(xi + 1, yi + 1, zi, seed);
		  const double c001 = h3(xi, yi, zi + 1, seed), c101 = h3(xi + 1, yi, zi + 1, seed);
		  const double c011 = h3(xi, yi + 1, zi + 1, seed), c111 = h3(xi + 1, yi + 1, zi + 1, seed);
		  const double x00 = c000 + xf * (c100 - c000), x10 = c010 + xf * (c110 - c010);
		  const double x01 = c001 + xf * (c101 - c001), x11 = c011 + xf * (c111 - c011);
		  const double y0 = x00 + yf * (x10 - x00), y1 = x01 + yf * (x11 - x01);
		  return y0 + zf * (y1 - y0);
		}
		double sstep(double e0, double e1, double x) {
		  double t = (x - e0) / (e1 - e0);
		  t = t < 0.0 ? 0.0 : (t > 1.0 ? 1.0 : t);
		  return t * t * (3.0 - 2.0 * t);
		}
		__kernel void densityK(__global const double* lift, __global float* out, long bx, long by, long bz, double tkamp) {
		  const int n = 17, ny = 19, nyn = ny * n;
		  const int gid = get_global_id(0);
		  if (gid >= n * nyn) return;
		  const int gz = gid / nyn, r = gid - gz * nyn, gy = r / n, gx = r - gy * n;
		  const double wx = (double)(bx + gx * 4), wz = (double)(bz + gz * 4), wy = (double)(by - 8 + gy * 4);
		  const double plains = sstep(0.58, 0.82, n3(wx / 800.0, 0.0, wz / 800.0, 0x71));
		  const double l = lift[gz * n + gx];
		  double rough = 0.0, flat = 0.0;
		  if (plains < 1.0)
		    rough = 0.50 * n3(wx / 180.0, wy / 150.0, wz / 180.0, 0x11)
		          + 0.30 * n3(wx / 64.0, wy / 56.0, wz / 64.0, 0x22)
		          + 0.20 * n3(wx / 24.0, wy / 28.0, wz / 24.0, 0x33);
		  if (plains > 0.0)
		    flat = 0.5 + 0.055 * n3(wx / 300.0, wy / 240.0, wz / 300.0, 0x91);
		  const double tn = rough * (1.0 - plains) + flat * plains;
		  out[gid] = (float)((wy - 160.0) / 24.0 + tkamp * (tn - 0.5) + l / 24.0);
		}
		__kernel void caveK(__global float* ga, __global float* gb, long bx, long by, long bz, double cxz, double cy) {
		  const int n = 17, nn = 289;
		  const int gid = get_global_id(0);
		  if (gid >= n * nn) return;
		  const int gz = gid / nn, r = gid - gz * nn, gy = r / n, gx = r - gy * n;
		  const double wx = (double)(bx + gx * 4) * cxz, wy = (double)(by + gy * 4) * cy, wz = (double)(bz + gz * 4) * cxz;
		  ga[gid] = (float)(n3(wx, wy, wz, 0x2A) * 2.0 - 1.0);
		  gb[gid] = (float)(n3(wx, wy, wz, 0x6B) * 2.0 - 1.0);
		}
		""";

	private static final String BIOME_KERNEL = """
	double pn(__global const double* P, double x, double y) {
	  long xi = (long)floor(x), yi = (long)floor(y);
	  double xd = x - (double)xi, yd = y - (double)yi, r = 0.0;
	  for (int i = 0; i < 2; i++) {
	    const int of = (int)((((xi + (yi << 4)) % 127L) + 127L) % 127L);
	    const double rx = (1.0 - cos(xd * M_PI)) * 0.5, ry = (1.0 - cos(yd * M_PI)) * 0.5;
	    double n1 = P[of];
	    n1 += rx * (P[(of + 1) % 127] - n1);
	    double n2 = P[(of + 16) % 127];
	    n2 += rx * (P[(of + 17) % 127] - n2);
	    r += n1 + ry * (n2 - n1);
	    xi <<= 1; xd *= 2.0; yi <<= 1; yd *= 2.0;
	    if (xd >= 1.0) { xi++; xd -= 1.0; }
	    if (yd >= 1.0) { yi++; yd -= 1.0; }
	  }
	  return r;
	}
	__kernel void biomeK(__global const double* perlin, __global float* out, long gcx, long gcz, int R, int N, int t3) {
	  const int gid = get_global_id(0);
	  if (gid >= N * N) return;
	  const int rz = gid / N, rx = gid - rz * N;
	  const double wx = (double)(gcx + rx - R) * 16.0, wz = (double)(gcz + rz - R) * 16.0;
	  double v = pn(perlin, wx / 512.0, wz / 512.0);
	  if (t3) {
	    const double m = sstep(0.7, 0.8, n3(wx / 2048.0, 0.0, wz / 2048.0, 0x6D));
	    if (m > 0.0) v = v + (1.6 - v) * m;
	  }
	  out[gid] = (float)v;
	}
	""";

	private static final String KERNEL = """
		#define PBIT 0x40000000
		#define PMASK 0x3FFFFFFF
		typedef struct { __global const int *n0,*n1,*n2,*n3,*n4,*n5,*n6,*n7; __global const ulong *c0,*c1,*c2,*c3,*c4,*c5,*c6,*c7; } Pg;
		#define PD __global const long* skey, __global const int* sinfo, const Pg* pg, __global const int* ip, __global const long* lp
		#define PA skey, sinfo, pg, ip, lp
		typedef struct { int cx, cy, cz, slot; __global const int* nd; __global const ulong* cl; } PC;
		__global const int* selN(const Pg* pg, int i) {
		  switch (i) { case 1: return pg->n1; case 2: return pg->n2; case 3: return pg->n3; case 4: return pg->n4;
			           case 5: return pg->n5; case 6: return pg->n6; case 7: return pg->n7; default: return pg->n0; }
		}
		__global const ulong* selC(const Pg* pg, int i) {
		  switch (i) { case 1: return pg->c1; case 2: return pg->c2; case 3: return pg->c3; case 4: return pg->c4;
		         	   case 5: return pg->c5; case 6: return pg->c6; case 7: return pg->c7; default: return pg->c0; }
		}
		typedef struct { int bx, by, bz; float tmx, tmy, tmz; int stx, sty, stz; float tdx, tdy, tdz; } Ray;
		typedef struct { int bx, by, bz, id, axis, step, color; float t, hx, hy, hz; } Hit;

		int probe(int bx, int by, int bz, PC* pc, PD) {
		  const int ax = ip[6] + bx, ay = ip[7] + by, az = ip[8] + bz;
		  const int cx = ax >> 6, cy = ay >> 6, cz = az >> 6;
		  if (cx != pc->cx || cy != pc->cy || cz != pc->cz) {
		 	pc->cx = cx; pc->cy = cy; pc->cz = cz;
		  	const int w = ip[0];
			int ix = (ip[3] + cx) % w; if (ix < 0) ix += w;
			int iy = (ip[4] + cy) % w; if (iy < 0) iy += w;
			int iz = (ip[5] + cz) % w; if (iz < 0) iz += w;
			const int s = (ix * w + iy) * w + iz;
			const int meta = sinfo[4*s];
			if (meta != 0 && skey[3*s] == lp[0] + cx && skey[3*s+1] == lp[1] + cy && skey[3*s+2] == lp[2] + cz) {
			    pc->slot = s;
			    pc->nd = selN(pg, (meta >> 8) & 255);
			    pc->cl = selC(pg, (meta >> 16) & 255);
			  } else pc->slot = -1;
			}
			const int s = pc->slot;
			if (s < 0) return -1;
			const int nOff = sinfo[4*s+2], cOff = sinfo[4*s+3];
			const int lx = ax & 63, ly = ay & 63, lz = az & 63;
			int v = sinfo[4*s+1], lg = 6;
			while (v >= 0) {
			  lg--;
			  v = pc->nd[nOff + v + (((lx >> lg) & 1) | (((ly >> lg) & 1) << 1) | (((lz >> lg) & 1) << 2))];
			}
			if (v & PBIT) {
			  const ulong p = pc->cl[cOff + (v & PMASK)];
			  return (int)((p >> ((((lx & 1) | ((ly & 1) << 1) | ((lz & 1) << 2)) << 3))) & 0xFF);
			}
			return (lg << 8) | (v & 0xFF);
		}

		int crossedF(float tm, float td, float te, int cap) {
		  if (tm >= te) return 0;
		  int k = (int)floor((te - tm) / td) + 1;
		  while (k > 0 && tm + (k - 1) * td >= te) k--;
		  while (tm + k * td < te) k++;
		  return min(k, cap);
		}

		void initRay(Ray* r, float ox, float oy, float oz, float dx, float dy, float dz) {
		  r->bx = (int)floor(ox); r->by = (int)floor(oy); r->bz = (int)floor(oz);
		  r->stx = dx > 0.0f ? 1 : (dx < 0.0f ? -1 : 0);
		  r->sty = dy > 0.0f ? 1 : (dy < 0.0f ? -1 : 0);
		  r->stz = dz > 0.0f ? 1 : (dz < 0.0f ? -1 : 0);
		  r->tdx = r->stx == 0 ? INFINITY : 1.0f / fabs(dx);
		  r->tdy = r->sty == 0 ? INFINITY : 1.0f / fabs(dy);
		  r->tdz = r->stz == 0 ? INFINITY : 1.0f / fabs(dz);
		  r->tmx = r->stx == 0 ? INFINITY : (r->stx > 0 ? (float)(r->bx + 1) - ox : ox - (float)r->bx) * r->tdx;
		  r->tmy = r->sty == 0 ? INFINITY : (r->sty > 0 ? (float)(r->by + 1) - oy : oy - (float)r->by) * r->tdy;
		  r->tmz = r->stz == 0 ? INFINITY : (r->stz > 0 ? (float)(r->bz + 1) - oz : oz - (float)r->bz) * r->tdz;
		}

		int nextAxis(const Ray* r, float* t) {
		  if (r->tmx < r->tmy) { if (r->tmx < r->tmz) { *t = r->tmx; return 0; } *t = r->tmz; return 2; }
		  if (r->tmy < r->tmz) { *t = r->tmy; return 1; }
		  *t = r->tmz; return 2;
		}

		void advance(Ray* r, int axis) {
		  if (axis == 0) { r->bx += r->stx; r->tmx += r->tdx; }
		  else if (axis == 1) { r->by += r->sty; r->tmy += r->tdy; }
		  else { r->bz += r->stz; r->tmz += r->tdz; }
		}

		/* Jump over a uniform cube of side 2^lg. Returns 1 if the ray ends inside it. */
		int skipCube(int lg, Ray* r, float maxT, int* axis, float* t, __global const int* ip) {
		  const int S = 1 << lg, m = S - 1;
		  const int ax = ip[6] + r->bx, ay = ip[7] + r->by, az = ip[8] + r->bz;
		  const int nx = r->stx > 0 ? S - (ax & m) : (r->stx < 0 ? (ax & m) + 1 : 0);
		  const int ny = r->sty > 0 ? S - (ay & m) : (r->sty < 0 ? (ay & m) + 1 : 0);
		  const int nz = r->stz > 0 ? S - (az & m) : (r->stz < 0 ? (az & m) + 1 : 0);
		  const float ex = r->stx == 0 ? INFINITY : r->tmx + (nx - 1) * r->tdx;
		  const float ey = r->sty == 0 ? INFINITY : r->tmy + (ny - 1) * r->tdy;
		  const float ez = r->stz == 0 ? INFINITY : r->tmz + (nz - 1) * r->tdz;
		  int ea; float te;
		  if (ex <= ey && ex <= ez) { ea = 0; te = ex; } else if (ey <= ez) { ea = 1; te = ey; } else { ea = 2; te = ez; }
		  if (te >= maxT) return 1;
		  const int kx = ea == 0 ? nx : (r->stx == 0 ? 0 : crossedF(r->tmx, r->tdx, te, nx - 1));
		  const int ky = ea == 1 ? ny : (r->sty == 0 ? 0 : crossedF(r->tmy, r->tdy, te, ny - 1));
		  const int kz = ea == 2 ? nz : (r->stz == 0 ? 0 : crossedF(r->tmz, r->tdz, te, nz - 1));
		  if (kx != 0) { r->bx += r->stx * kx; r->tmx += kx * r->tdx; }
		  if (ky != 0) { r->by += r->sty * ky; r->tmy += ky * r->tdy; }
		  if (kz != 0) { r->bz += r->stz * kz; r->tmz += kz * r->tdz; }
		  *axis = ea; *t = te;
		  return 0;
		}

		int glassBehind(const Ray* r, int axis, PC* pc, PD) {
		  const int p = probe(r->bx - (axis == 0 ? r->stx : 0), r->by - (axis == 1 ? r->sty : 0), r->bz - (axis == 2 ? r->stz : 0), pc, PA);
		  return p >= 0 && (p & 255) == 7;
		}

		/* Primary ray. Fills h and returns 1 on a hit. Also records the crosshair block. */
		int primary(Hit* h, float ox, float oy, float oz, float dx, float dy, float dz, float maxT, int centre, PC* pc,
		            __global const int* atlas, __global const uchar* crack, __global const float* opq, __global const float* fp, __global int* hov, PD) {
		  Ray r; initRay(&r, ox, oy, oz, dx, dy, dz);
		  int hoverPending = centre;
		  int prevSolid = ip[44] != 0 ? 1 : 0;
		  for (int steps = min((int)(3.0f * maxT) + 16, ip[9]); steps-- > 0;) {
		    float t; int axis = nextAxis(&r, &t);
		    if (t >= maxT) return 0;
		    advance(&r, axis);
		    int info;
		    for (;;) {
		      info = probe(r.bx, r.by, r.bz, pc, PA);
		      if (info < 0) return 0;
		      const int lg = info >> 8, cid = info & 255;
		      if (cid == 0 || !opq[cid]) prevSolid = 0;
		      const int skip = cid == 0 || (cid == 7 && glassBehind(&r, axis, pc, PA));
		      if (!skip || lg == 0) break;
		      if (skipCube(lg, &r, maxT, &axis, &t, ip)) return 0;
		    }
		    const int id = info & 255;
		    if (id == 0 || (id == 7 && glassBehind(&r, axis, pc, PA))) continue;
		    if (ip[44] != 0 && opq[id]) {
			          if (prevSolid) continue;
			          prevSolid = 1;
			        } else {
			          prevSolid = 0;
			        }
		    const float hx = ox + dx * t, hy = oy + dy * t, hz = oz + dz * t;
		    int texX, texY;
		    if (axis == 1) { texX = ((int)floor(hx * 16.0f)) & 15; texY = ((int)floor(hz * 16.0f)) & 15; if (dy < 0.0f) texY += 32; }
		    else           { texX = ((int)floor((hx + hz) * 16.0f)) & 15; texY = (((int)floor(hy * 16.0f)) & 15) + 16; }
		    const int step = axis == 0 ? r.stx : (axis == 1 ? r.sty : r.stz);
		    if (hoverPending) {
		      hoverPending = 0;
		      if (t < fp[5]) { hov[0] = 1; hov[1] = r.bx; hov[2] = r.by; hov[3] = r.bz; hov[4] = axis; hov[5] = step; hov[6] = id; hov[7] = as_int(t); }
		    }
		    const int raw = atlas[texX + texY * 16 + id * 768];
		    const int blockEdge = texX == 0 || (texY & 15) == 0 || texX == 15 || (texY & 15) == 15;
		    const int selEdge = ip[11] != 0 && r.bx == ip[12] && r.by == ip[13] && r.bz == ip[14] && blockEdge;
		    if ((raw & 0xFFFFFF) == 0 && !selEdge) continue;
		    int c = selEdge ? 0xFFFFFF : raw;
		    if (ip[19] != 0 && !selEdge && r.bx == ip[16] && r.by == ip[17] && r.bz == ip[18]) {
		      const int k = crack[ip[15] * 256 + (texY & 15) * 16 + texX];
		      if (k != 10) c = (((c >> 16) & 255) * k / 10) << 16 | (((c >> 8) & 255) * k / 10) << 8 | ((c & 255) * k / 10);
		    }
		    h->bx = r.bx; h->by = r.by; h->bz = r.bz; h->id = id; h->axis = axis; h->step = step; h->color = c & 0xFFFFFF;
		    h->t = t; h->hx = hx; h->hy = hy; h->hz = hz;
		    return 1;
		  }
		  return 0;
		}

		/* Sun-shadow ray. bit0 = occluded, bit1 = crossed an unloaded chunk. */
		int shadowRay(float ox, float oy, float oz, float dx, float dy, float dz, float maxT, float top,
		              __global const int* atlas, __global const uchar* opq, PC* pc, PD) {
		  if (dy < 0.0f && oy >= top) { const float tUp = (oy - top) / -dy; if (tUp < maxT) maxT = tUp + 1e-6f; }
		  Ray r; initRay(&r, ox, oy, oz, dx, dy, dz);
		  for (int steps = (int)(3.0f * maxT) + 16; steps-- > 0;) {
		    float t; int axis = nextAxis(&r, &t);
		    if (t >= maxT) return 0;
		    advance(&r, axis);
		    int info;
		    for (;;) {
		      info = probe(r.bx, r.by, r.bz, pc, PA);
		      if (info < 0) return 2;
		      const int lg = info >> 8, cid = info & 255;
		      if ((cid != 0 && cid != 7) || lg == 0) break;
		      if (skipCube(lg, &r, maxT, &axis, &t, ip)) return 0;
		    }
		    const int id = info & 255;
		    if (id == 0 || id == 7) continue;
		    if (opq[id]) return 1;
		    const float hx = ox + dx * t, hy = oy + dy * t, hz = oz + dz * t;
		    int texX, texY;
		    if (axis == 1) { texX = ((int)floor(hx * 16.0f)) & 15; texY = ((int)floor(hz * 16.0f)) & 15; if (dy < 0.0f) texY += 32; }
		    else           { texX = ((int)floor((hx + hz) * 16.0f)) & 15; texY = (((int)floor(hy * 16.0f)) & 15) + 16; }
		    if ((atlas[texX + texY * 16 + id * 768] & 0xFFFFFF) != 0) return 1;
		  }
		  return 0;
		}

		int shadowFor(const Hit* h, int sg, PC* pc, __global const int* atlas, __global const uchar* opq, __global const float* fp, PD) {
		  int G = ip[20];
		  float px = h->hx, py = h->hy, pz = h->hz;
		  if (G > 0) {
		    const float f = h->t * fmax(fp[10], fp[11]);
		    while (G > 4 && G * f * fp[17] > 1.0f) G >>= 1;
		    if (h->axis != 0) px = (floor(px * G) + 0.5f) / G;
		    if (h->axis != 1) py = (floor(py * G) + 0.5f) / G;
		    if (h->axis != 2) pz = (floor(pz * G) + 0.5f) / G;
		  }
		  const float eps = 1e-3f + h->t * 1.5e-7f;
		  if (h->axis == 0) px += sg * eps; else if (h->axis == 1) py += sg * eps; else pz += sg * eps;
		  return shadowRay(px, py, pz, fp[12], fp[13], fp[14], fp[15], fp[4], atlas, opq, pc, PA);
		}

		int sol(int x, int y, int z, __global const uchar* opq, PC* pc, PD) {
		  const int p = probe(x, y, z, pc, PA);
		  return (p >= 0 && opq[p & 255]) ? 1 : 0;
		}

		float aoAt(int x, int y, int z, int a, float fu, float fv, __global const uchar* opq, PC* pc, PD) {
			int m = 0;
			for (int k = 0; k < 8; k++) {
			  const int du = ((34904 >> (2 * k)) & 3) - 1, dv = ((41093 >> (2 * k)) & 3) - 1;
			  int s;
			  if (a == 0) s = sol(x, y + du, z + dv, opq, pc, PA);
			  else if (a == 1) s = sol(x + du, y, z + dv, opq, pc, PA);
			  else s = sol(x + du, y + dv, z, opq, pc, PA);
			  m |= s << k;
			}
			const int um = m & 1, up = (m >> 1) & 1, vm = (m >> 2) & 1, vp = (m >> 3) & 1;
			const int a00 = (um && vm) ? 0 : 3 - (um + vm + ((m >> 4) & 1));
			const int a10 = (up && vm) ? 0 : 3 - (up + vm + ((m >> 5) & 1));
			const int a01 = (um && vp) ? 0 : 3 - (um + vp + ((m >> 6) & 1));
			const int a11 = (up && vp) ? 0 : 3 - (up + vp + ((m >> 7) & 1));
			const float lo = a00 + (a10 - a00) * fu, hi = a01 + (a11 - a01) * fu;
			return (lo + (hi - lo) * fv) / 3.0f;
		}

		float aoFor(const Hit* h, int sg, PC* pc, __global const uchar* opq, PD) {
		  const float u = h->axis == 0 ? h->hy : h->hx, v = h->axis == 2 ? h->hy : h->hz;
		  return aoAt(h->bx + (h->axis == 0 ? sg : 0), h->by + (h->axis == 1 ? sg : 0), h->bz + (h->axis == 2 ? sg : 0),
		              h->axis, u - floor(u), v - floor(v), opq, pc, PA);
		}

		float sst(float a, float b, float x) { const float t = clamp((x - a) / (b - a), 0.0f, 1.0f); return t * t * (3.0f - 2.0f * t); }

		float4 caveAt(float hx, float hy, float hz, __global const int* ip, __global const float4* cg) {
			const int N = ip[39];
			const float lim = (float)(N - 1) - 1e-3f;
			const float tx = clamp((hx - (float)ip[40] - 0.5f) * 0.0625f, 0.0f, lim);
		 	const float ty = clamp((hy - (float)ip[41] - 0.5f) * 0.0625f, 0.0f, lim);
			const float tz = clamp((hz - (float)ip[42] - 0.5f) * 0.0625f, 0.0f, lim);
			const int ix = (int)tx, iy = (int)ty, iz = (int)tz;
			const float fx = tx - ix, fy = ty - iy, fz = tz - iz;
			const int b = (iz * N + iy) * N + ix, sy = N, sz = N * N;
			const float4 c00 = mix(cg[b], cg[b + 1], fx), c10 = mix(cg[b + sy], cg[b + sy + 1], fx);
			const float4 c01 = mix(cg[b + sz], cg[b + sz + 1], fx), c11 = mix(cg[b + sz + sy], cg[b + sz + sy + 1], fx);
			return mix(mix(c00, c10, fy), mix(c01, c11, fy), fz);
		}

		/* Biome fog (rgb + density) from the camera-relative lattice; mirrors Fog.surface(). */
		float4 fogAt(float hx, float hy, float hz, __global const int* ip, __global const float* fp, __global const float* grid, __global const float4* cg) {
		  const int N = ip[26], R = ip[27];
		  const float fxw = floor(hx), fzw = floor(hz);
		  const int ix = ip[28] + (int)fxw, iz = ip[29] + (int)fzw;
		  const int gx = clamp((ix >> 4) + R, 0, N - 2), gz = clamp((iz >> 4) + R, 0, N - 2);
		  float fx = ((ix & 15) + (hx - fxw)) * 0.0625f, fz = ((iz & 15) + (hz - fzw)) * 0.0625f;
		  fx = fx * fx * (3.0f - 2.0f * fx); fz = fz * fz * (3.0f - 2.0f * fz);
		  const float a = grid[gz * N + gx], b = grid[gz * N + gx + 1], c = grid[(gz + 1) * N + gx], d = grid[(gz + 1) * N + gx + 1];
		  const float top = a + (b - a) * fx, bot = c + (d - c) * fx, v = top + (bot - top) * fz;
		  const float dry = 1.0f - sst(0.55f, 0.75f, v), ice = sst(1.75f, 1.95f, v), snow = sst(1.3f, 1.5f, v) * (1.0f - ice);
		  const float plain = fmax(0.0f, 1.0f - dry - snow - ice);
		  float4 res = (float4)((dry * 0.85f + plain * fp[38] + snow * 0.82f + ice * 0.55f) * fp[35],
			                    (dry * 0.72f + plain * fp[39] + snow * 0.90f + ice * 0.82f) * fp[36],
			                    (dry * 0.48f + plain * fp[40] + snow * 0.97f + ice * 1.00f) * fp[37],
			                    dry + plain + snow * 1.3f + ice * 1.7f);
		  const float cv = fp[19];
		  if (cv > 0.002f) {
		  	const float4 k = ip[39] > 0 ? caveAt(hx, hy, hz, ip, cg) : (float4)(0.03f, 0.04f, 0.06f, 2.4f);
			res += (k - res) * cv;
		  }
		  return res;
		}

		int pack3(float3 c) {
		  const int r = clamp((int)(c.x * 255.0f), 0, 255), g = clamp((int)(c.y * 255.0f), 0, 255), b = clamp((int)(c.z * 255.0f), 0, 255);
		  return (r << 16) | (g << 8) | b;
		}

		#define LC_R 15.0f
		float3 lightSum(float px, float py, float pz, __global const int* ip, __global const long* lp,
			            __global const long* ltab, __global const int* ltabI, __global const float* lcl) {
            const int mask = ip[37], ox = ip[32], oy = ip[33], oz = ip[34];
			const int x0 = ((int)floor(px - LC_R) + ox) >> 5, x1 = ((int)floor(px + LC_R) + ox) >> 5;
			const int y0 = ((int)floor(py - LC_R) + oy) >> 5, y1 = ((int)floor(py + LC_R) + oy) >> 5;
			const int z0 = ((int)floor(pz - LC_R) + oz) >> 5, z1 = ((int)floor(pz + LC_R) + oz) >> 5;
			float3 s = (float3)(0.0f);
		    for (int cz = z0; cz <= z1; cz++) for (int cy = y0; cy <= y1; cy++) for (int cx = x0; cx <= x1; cx++) {
			    const float bx = (float)(cx * 32 - ox), by = (float)(cy * 32 - oy), bz = (float)(cz * 32 - oz);
			 	const float ddx = fmax(fmax(bx - px, px - (bx + 32.0f)), 0.0f);
			 	const float ddy = fmax(fmax(by - py, py - (by + 32.0f)), 0.0f);
			 	const float ddz = fmax(fmax(bz - pz, pz - (bz + 32.0f)), 0.0f);
			 	if (ddx * ddx + ddy * ddy + ddz * ddz >= LC_R * LC_R) continue; // the cell cannot reach us
			 	const long kx = lp[3] + cx, ky = lp[4] + cy, kz = lp[5] + cz;
			 	ulong h = (ulong)kx * 0x9E3779B97F4A7C15UL; h ^= h >> 31;
			 	h += (ulong)ky * 0xC2B2AE3D27D4EB4FUL; h ^= h >> 31;
			 	h += (ulong)kz * 0x165667B19E3779F9UL; h ^= h >> 31;
			 	int i = (int)(h & (ulong)mask);
			 	for (int n = 0; n <= mask; n++) {
			 	    const int cnt = ltabI[2 * i + 1];
			 		if (cnt == 0) break;
			 		if (ltab[3 * i] == kx && ltab[3 * i + 1] == ky && ltab[3 * i + 2] == kz) {
			 			const int st = ltabI[2 * i];
			 			for (int j = 0; j < cnt; j++) {
			 				__global const float* c = lcl + (st + j) * 6;
			 				const float dx = bx + c[0] - px, dy = by + c[1] - py, dz = bz + c[2] - pz;
			 				const float q = dx * dx + dy * dy + dz * dz;
			 				if (q >= LC_R * LC_R) continue;
			 				const float u = 1.0f - sqrt(q) * (1.0f / LC_R);
			 				s += (u * u) * (float3)(c[3], c[4], c[5]);
			 			}
			 			break;
			 		}
			 		i = (i + 1) & mask;
			 	}
			}
			const float peak = fmax(s.x, fmax(s.y, s.z));
			if (peak > 1.0f) s *= 1.0f / peak;
		    return s;
		}

		float3 blockLightAt(const Hit* h, int sg, __global const int* ip, __global const float* fp, __global const long* lp,
			                __global const long* ltab, __global const int* ltabI, __global const float* lcl, const int em) {
			const int bottom = h->axis == 1 && sg > 0 && !em;
			float px, py, pz;
			if (h->t >= 64.0f) {
			  const int sh = h->t < 128.0f ? 1 : 2, hs = 1 << (sh - 1);
			  const int fx = h->bx + (h->axis == 0 ? sg : 0), fy = h->by + (h->axis == 1 && !bottom ? sg : 0), fz = h->bz + (h->axis == 2 ? sg : 0);
			  px = (float)((((fx + ip[32]) >> sh) << sh) - ip[32] + hs);
			  py = (float)((((fy + ip[33]) >> sh) << sh) - ip[33] + hs);
			  pz = (float)((((fz + ip[34]) >> sh) << sh) - ip[34] + hs);
			} else {
			  int G = ip[36];
			  const float f = h->t * fmax(fp[10], fp[11]);
			  while (G > 1 && G * f > 1.0f) G >>= 1;
			  const float off = sg * (1.0f / 32.0f);
			  px = h->axis == 0 ? (float)(sg < 0 ? h->bx : h->bx + 1) + off : (floor(h->hx * G) + 0.5f) / G;
			  py = h->axis == 1 ? (bottom ? (float)h->by + 0.5f : (float)h->by + off) : (floor(h->hy * G) + 0.5f) / G;
			  pz = h->axis == 2 ? (float)(sg < 0 ? h->bz : h->bz + 1) + off : (floor(h->hz * G) + 0.5f) / G;
			}
		    return lightSum(px, py, pz, ip, lp, ltab, ltabI, lcl);
		    //return 15.0f;
		}

		int packLight(float3 c) {
			const int r = clamp((int)(c.x * 1023.0f + 0.5f), 0, 1023), g = clamp((int)(c.y * 1023.0f + 0.5f), 0, 1023), b = clamp((int)(c.z * 1023.0f + 0.5f), 0, 1023);
			return r | (g << 10) | (b << 20);
		}

		__kernel void trace(__global const int* n0, __global const int* n1, __global const int* n2, __global const int* n3,
			                  	  __global const int* n4, __global const int* n5, __global const int* n6, __global const int* n7,
			                      __global const ulong* c0, __global const ulong* c1, __global const ulong* c2, __global const ulong* c3,
			                      __global const ulong* c4, __global const ulong* c5, __global const ulong* c6, __global const ulong* c7,
			                      __global const long* skey, __global const int* sinfo, __global const int* atlas, __global const uchar* crack,
			                      __global const int* ip, __global const long* lp, __global const float* fp, __global int* out,
			                      __global const uchar* opq, __global const float* glow, __global const float* grid,
			                      __global const long* ltab, __global const int* ltabI, __global const float* lcl, __global const float4* cg) {
			    Pg pgs;
			    pgs.n0 = n0; pgs.n1 = n1; pgs.n2 = n2; pgs.n3 = n3; pgs.n4 = n4; pgs.n5 = n5; pgs.n6 = n6; pgs.n7 = n7;
			    pgs.c0 = c0; pgs.c1 = c1; pgs.c2 = c2; pgs.c3 = c3; pgs.c4 = c4; pgs.c5 = c5; pgs.c6 = c6; pgs.c7 = c7;
			    const Pg* pg = &pgs;
			    const int W = ip[1], H = ip[2], col = get_global_id(0), row = get_global_id(1);
			    if (col >= W || row >= H) return;
			    const int gid = row * W + col, full = ip[23], cls = ip[24];
			    __global int* hov = out + (full ? W * H : 7 * W * H);
			    __global float* dep = (__global float*)(out + W * H + 16);
			    const int centre = gid == ip[22];
			    if (centre) hov[0] = 0;
			    const float fx = (col - W * 0.5f) * fp[10], fy = (row - H * 0.5f) * fp[11];
			    const float inv = rsqrt(fx * fx + fy * fy + 1.0f);
			    const float sinP = fp[6], cosP = fp[7], sinY = fp[8], cosY = fp[9];
			    const float temp = cosP + fy * sinP, dyb = fy * cosP - sinP;
			    const float dx = (fx * cosY + temp * sinY) * inv, dy = dyb * inv, dz = (temp * cosY - fx * sinY) * inv;
			    float maxT = fp[3];
			    if (dy < 0.0f && fp[1] >= fp[4]) { const float tUp = (fp[1] - fp[4]) / -dy; if (tUp < maxT) maxT = tUp + 1e-6f; }
			    PC pc; pc.cx = pc.cy = pc.cz = 0x7fffffff; pc.slot = -1; pc.nd = n0; pc.cl = c0;
			    Hit h;
			    const int got = primary(&h, fp[0], fp[1], fp[2], dx, dy, dz, maxT, centre, &pc, atlas, crack, opq, fp, hov, PA);
			    const float3 sunC = (float3)(fp[20], fp[21], fp[22]), ambC = (float3)(fp[23], fp[24], fp[25]);
			    const float3 skyC = (float3)(fp[26], fp[27], fp[28]), fogCam = (float3)(fp[29], fp[30], fp[31]);
			    if (!got) {
			      if (!full) { out[gid * 7 + 3] = 0; return; }
			      float3 res;
			      if (cls) res = fogCam;
			      else if (dx * fp[32] + dy * fp[33] + dz * fp[34] > 0.99f) res = sunC;
			      else { const float k = fmax(fp[19], 0.85f * fmax(0.0f, 1.0f - fabs(dy) * 3.0f)); res = skyC + (fogCam - skyC) * k; }
			      out[gid] = pack3(res);
			      dep[gid] = FLT_MAX;
			      return;
			    }
			    const int sg = -h.step;
			    const float d2 = h.hx * h.hx + h.hy * h.hy + h.hz * h.hz;
			    const float sunDot = sg * (h.axis == 0 ? fp[32] : (h.axis == 1 ? fp[33] : fp[34]));
			    const int emit = glow[h.id] > 0.0f;
			    const float sunDotEff = emit ? fmax(0.0f, -fp[33]) : sunDot;
			    float4 fv = (float4)(0.0f);
			    float ft = 0.0f;
			    int nearF = 0;
			    if (full) {
			      fv = fogAt(h.hx, h.hy, h.hz, ip, fp, grid, cg);
			      ft = fmin(1.0f, h.t * fv.w / fp[16]);
			      nearF = ft < 0.97f;
			    }
			    ft = 0.0f;
			    int wantSh, wantAo;
			    if (!full) {
			      wantSh = (ip[21] & 1) && !emit && sunDot > 0.02f;
			      wantAo = (ip[21] & 2) && !emit && opq[h.id] && d2 <= 262144.0f;
			    } else {
			      wantSh = !cls && nearF && !emit && sunDot > 0.02f && fp[19] <= 0.5f;
			      wantAo = nearF && ip[25] && fp[18] > 0.0f && !emit && opq[h.id] && d2 <= 262144.0f;
			    }
			    int r = 0; float ao = 1.0f;
			    if (wantSh) { r = shadowFor(&h, sg, &pc, atlas, opq, fp, PA); if (r & 2) hov[8] = ip[31]; }
			    if (wantAo) ao = clamp(aoFor(&h, sg, &pc, opq, PA), 0.0f, 1.0f);
			    const int blOn = ip[35] != 0 && !cls && h.t < min(0.92f * fp[16], 256.0f);
			    if (!full) {
			      int meta = h.id | (h.axis << 8) | ((h.step + 1) << 10) | (1 << 12);
			      if (ip[21] & 1) meta |= (1 << 24) | ((wantSh ? (r & 1) : 0) << 13) | (((r >> 1) & 1) << 14);
			      if (wantAo) meta |= (1 << 15) | (((int)(ao * 255.0f + 0.5f)) << 16);
			      const int oo = gid * 7;
			      if (blOn) { meta |= (1 << 25); out[oo + 6] = packLight(blockLightAt(&h, sg, ip, fp, lp, ltab, ltabI, lcl, emit)); }
			      out[oo] = h.bx; out[oo + 1] = h.by; out[oo + 2] = h.bz;
			      out[oo + 3] = meta; out[oo + 4] = as_int(h.t); out[oo + 5] = h.color;
			      return;
			    }
			    const float3 base = (float3)(((h.color >> 16) & 255) / 255.0f, ((h.color >> 8) & 255) / 255.0f, (h.color & 255) / 255.0f);
			    const float3 fc = fv.xyz;
			    const float gl = glow[h.id];
			    const float strength = cls ? fp[18] * 0.5f : fp[18];
			    const float aoS = wantAo ? fmax(0.02f, pow(fmax(ao, 0.02f), strength)) : 1.0f;
			    float3 bl = (float3)(0.0f);
			    if (blOn && nearF && ft < 0.92f) bl = blockLightAt(&h, sg, ip, fp, lp, ltab, ltabI, lcl, emit);
			    float3 res;
			    if (cls) {
			      res = base * ((255 - ((h.axis + 2) % 3) * 50) / 255.0f * (1.0f - ft) * aoS) + fc * ft;
			    } else if (!nearF) {
			      res = base * (ambC * 0.55f + gl) * (1.0f - ft) + fc * ft;
			    } else {
			      const float cv = fp[19];
			      const float sunV = (cv > 0.5f || (wantSh && (r & 1))) ? 0.0f : fmax(0.0f, sunDotEff);
			      const float skyO = cv > 0.5f ? 0.0f : 1.0f;
			      const float shade = fmax(cv, 0.35f * (1.0f - sst(0.0f, 0.85f, skyO)));
			      const float skyL = fmax(0.78f + (0.035f - 0.78f) * shade, skyO);
			      const float baseA = 0.18f + (0.045f - 0.18f) * shade;
			      const float softAO = 1.0f - (1.0f - aoS) * 0.55f;
			      const float amb = (baseA + (1.0f - baseA) * skyL) * softAO;
			      const float k = sunV * 0.55f * (0.78f + 0.22f * softAO);
			      res = base * (ambC * amb + sunC * k + bl + gl) * (1.0f - ft) + fc * ft;
			    }
			    //res = base * (1.0f - ft) + fc * ft;
			    out[gid] = pack3(res);
			    dep[gid] = h.t;
			  }
		""";
}
