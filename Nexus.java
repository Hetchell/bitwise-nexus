package bitwise;

import java.awt.*;
import java.awt.datatransfer.*;
import java.awt.event.*;
import java.awt.image.*;
import java.io.*;
import java.lang.foreign.*;
import java.lang.invoke.MethodHandle;
import java.math.BigDecimal;
import java.nio.file.*;
import java.text.*;
import java.util.*;
import java.util.List;
import java.util.concurrent.*;
import java.util.concurrent.atomic.*;
import java.util.concurrent.locks.LockSupport;
import java.util.random.*;
import java.util.zip.*;

import javax.sound.sampled.*;
import javax.imageio.ImageIO;
import javax.swing.*;
import javax.swing.filechooser.FileNameExtensionFilter;

import static bitwise.Nexus.*;

public class Nexus extends JPanel implements KeyListener, MouseListener, MouseMotionListener, FocusListener, MouseWheelListener {
	static final SplitDecimal x = new SplitDecimal(), y = new SplitDecimal(), z = new SplitDecimal();
	static final SplitDecimal prevX = new SplitDecimal(), prevY = new SplitDecimal(), prevZ = new SplitDecimal();
	static final SplitDecimal viewX = new SplitDecimal(), viewY = new SplitDecimal(), viewZ = new SplitDecimal();
	static final SplitDecimal TMP = new SplitDecimal();
	static final SplitDecimal worldSpawnX = new SplitDecimal(), worldSpawnY = new SplitDecimal(), worldSpawnZ = new SplitDecimal();
	static volatile SplitDecimal[] hudPos = { new SplitDecimal(), new SplitDecimal(), new SplitDecimal() }; // EDT-safe snapshot
	static double velX, velY, velZ, yaw = 0.5, pitch = -0.2, fov = 90, focal = 160, sinYaw, sinPitch, cosYaw, cosPitch, amp = 1, flight = 0.1, sensitivity = Math.PI / 1800;
	static volatile boolean vSync = true, caves = true, terrain3D = true, degrees, lock, focus, inside, update = true, sprint, fly, fill, display = true, classic = true, xor, sprintRequest, freezeTime = false, mouseLookArmed = false, worldLoading = false;
	static volatile int mouseButtonsDown = 0;
	static final DoubleAdder lookDx = new DoubleAdder(), lookDy = new DoubleAdder();
	static long worldLoadReadyAt = 0L;
	public static byte scale = 1, detail = 1, option, heldBlock, reach = 5;
	final static int SIZE = 64, SHIFT = 6, MASK = 63, VOL = SIZE * SIZE * SIZE;
	public static short dist = 768, radius = 12;
	static int width = 1280, height = 960, resX = 1, resY = 1;
	final static int THREADS = Math.max(1, Runtime.getRuntime().availableProcessors());
	final static int RENDER_THREADS = Math.clamp(THREADS - 2, 1, 8);
	final static int GEN_THREADS = Math.clamp(THREADS / 2, 2, 4);
	static final long NO_POS = Long.MIN_VALUE;
	volatile static long focusTime, hoveredX = NO_POS, hoveredY = NO_POS, hoveredZ = NO_POS, newHoverX = NO_POS, newHoverY = NO_POS, newHoverZ = NO_POS;
	volatile static int dirX, dirY, dirZ, newDirX, newDirY, newDirZ;
	static long activity = System.currentTimeMillis(), time, fps, frames, x0 = NO_POS, y0 = NO_POS, z0 = NO_POS, x1 = NO_POS, y1 = NO_POS, z1 = NO_POS, fpsTime = System.currentTimeMillis();
	final static byte BLOCK_COUNT = 53, AXIS_X = 0, AXIS_Y = 1, AXIS_Z = 2, CROSS = 28, perlinRes = 127;
	final static int MAGIC = 0x4E585342;     // NXSB
	final static int MAGIC_V10 = 0x4E585341; // NXSA
	final static int MAGIC_V9 = 0x4E585339; // NXS9
	final static int MAGIC_V8 = 0x4E585338; // NXS8
	static final int SPWN_TAG = 0x5350574E, TELE_TAG = 0x54454C50;
	static Pos3 homeKey;
	static final LinkedHashMap<Pos3, Cold> chunkCache = new LinkedHashMap<>();
	static final Map<Pos3, Cold> savedChunks = new HashMap<>();
	static final HashSet<Pos3> jobKeys = new HashSet<>();
	static final Map<Pos3, LongList> pendingWrites = new LinkedHashMap<>();
	static final long[] EMPTY_LONGS = new long[0];
	static final ArrayDeque<GenJob> jobs = new ArrayDeque<>();
	record GenJob(long cx, long cy, long cz, Pos3 key, Future<Octree> future, boolean features, boolean cached, int epoch) {}
	static final double[] PERLIN = new double[perlinRes + 1];
	static volatile byte[] hotbar = new byte[]{};
	public static String VERSION = "2.6.1";
	volatile static String hoveredType;
	static final double[] light = new double[3], sunColor = new double[3], ambColor = new double[3], skyColor = new double[3];
	static final double[] SUN_LOW = { 1, 0.5, 0 }, SUN_DAY = { 1, 1, 1 }, SUN_NIGHT = { 0.3, 0.3, 0.5 };
	static final double[] AMB_LOW = { 0.6, 0.5, 0.5 }, AMB_DAY = { 0.5, 0.5, 0.5 }, AMB_NIGHT = { 0.3, 0.3, 0.5 };
	static final double[] SKY_LOW = rgb(0x463C53), SKY_DAY = rgb(0x51BAF7), SKY_NIGHT = { 0, 0, 0 };
	static JFrame frame;
	static boolean fullscreen;
	static volatile boolean paused = false, dialogOpen = false, modifyUi = false;
	static String[] modifyValues = new String[4];
	static int modifyFocus = 0, modifyCaret = 0, modifyAnchor = 0;
	static volatile boolean settingsMenu = false, quitConfirm = false;
	// Front-end screens: 0 main, 1 worlds, 2 create world, 3 general settings.
	static volatile boolean mainMenu = true;
	static volatile int frontScreen = 0, worldSelection = 0, worldScroll = 0;
	static volatile int lastFrontClickIndex = -1;
	static volatile long lastFrontClickTime = 0;
	static volatile String createWorldName = "";
	static volatile int createNameCaret = 0, createNameAnchor = 0;
	static volatile String ampEdit = "1";
	static volatile int ampCaret = 1, ampAnchor = 1;
	static volatile boolean ampEditFocused = false;
	static volatile String frontMessage = "";
	static volatile long lastMenuFrameNs = 0;
	static final String SHARED_WORLDS_DIR = "worlds";
	static volatile int settingsPage = 0; // 0 = General, 1 = Player / Render, 2 = World
	static volatile boolean hideEverything = false, guiEnabled = false, controlsUIEnabled = false;
	static volatile boolean musicEnabled = true;
	static volatile double soundVolume = 1.0, musicVolume = 0.7;
	static volatile boolean menuSliderDragging = false;
	static volatile int menuSliderTarget = -1; // 0 flight, 1 render distance, 2 sensitivity, 3 sound volume, 4 music volume
	static volatile String rgbEdit = "";
	static volatile int rgbEditChannel = -1;
	static int windowedWidth = width, windowedHeight = height;
	static Point windowedLocation;
	static final BitSet input = new BitSet();
	static final long[] cool = new long[1024];
	static final Queue<Runnable> tasks = new ConcurrentLinkedQueue<>();
	static Cursor hidden;
	static Robot robot;
	final static BufferedImage crosshair = new BufferedImage(CROSS, CROSS, 2);
	static volatile BufferedImage screen = new BufferedImage(1, 1, 1);
	static BufferedImage backImg = new BufferedImage(1, 1, 1);
	static int[] buffer = dataOf(backImg);
	static BufferedImage atlasImg = new BufferedImage(16, BLOCK_COUNT * 48, 2);
	static int[] atlas = ((DataBufferInt) atlasImg.getRaster().getDataBuffer()).getData();
	static final long TICK_NS = 10_000_000L;
	static final double TELEPORT = 1.0;
	static double renderAlpha;
	static World world = new World(radius);
	static final List<Render> workers = new ArrayList<>();
	static long lcx = Long.MIN_VALUE, lcy, lcz;
	static volatile boolean chunkDirty = true, needGround = true;
	static final DecimalFormat FMT3 = new DecimalFormat("0.###"), FMT1 = new DecimalFormat("0.#°");
	static Font guiFont;
	static int guiFontScale = -1;
	/** Unloaded chunks the player never edited are kept here and evicted oldest-first. 0 = no limit on that axis. */
	static int CACHE_MAX_CHUNKS = 4096;
	static long CACHE_MAX_BYTES = 64L << 20;
	/** A teleport longer than this many render radii drops and reloads every chunk. 0 = reload on every teleport. */
	static double TELEPORT_RELOAD_RADII = 1.0;
	/** Shadow sub-cells per block (16 = one per texel). 0 = exact per-pixel shadow rays, no cache. */
	static int SHADOW_GRID = 16;
	/** Sun direction used for shadow rays is refreshed this often (ticks, 100/s). 0 = every frame (exact, but no cross-frame reuse). */
	static int SHADOW_REFRESH_TICKS = 10;
	/** Shadow cells coarsen with distance until they are about this fraction of a rendered pixel. 0 = off. Higher = coarser/faster. */
	static double SHADOW_LOD = 0.75;
	/** Faces fogged beyond this fraction skip AO/shadow/skylight. 1.0 = never skip. */
	static double FOG_SKIP = 0.97;
	/** Bumped whenever blocks or loaded chunks change; render caches clear themselves when it moves. */
	static volatile int worldVer;
	/** Shared ambient-occlusion strength for Classic and Modern; zero bypasses AO sampling. */
	static volatile double AO_STRENGTH = 0.5;
	static volatile int lightVer; // bumped when an emitting block is added/removed or everything is reloaded
	/** Block-light samples per block-face axis: 1, 2, 4, 8, or 16. */
	static volatile int blockLightDensity = 16;
	static boolean emits(byte b) { int i = b & 0xFF; return i < GLOW.length && GLOW[i] > 0; }
	static int pendingCount;
	static volatile long cacheBytes;
	static boolean generating;
	static volatile boolean[] OPAQUE = new boolean[256];
	static final ExecutorService genPool = Executors.newFixedThreadPool(GEN_THREADS, Thread.ofPlatform().name("nexus-gen-", 0).daemon().priority(3).factory());
	static final AtomicBoolean saveInProgress = new AtomicBoolean(false);
	static volatile boolean saveRequested;
	static volatile File requestedSaveFile;
	static final Object SAVE_LOCK = new Object();
	static volatile boolean shutdownSaveStarted;
	static final ArrayDeque<long[]> featureQueue = new ArrayDeque<>();
	static int featureEpoch;
	static final long FEATURE_BUDGET_NS = 4_000_000L; // max feature-pass time per frame
	static final int AUTO_GUI_SCALE_WIDTH = 2000;
	static final double AUTO_FOCAL_MIN = 5;
	static final double AUTO_FOCAL_MAX = 1000;
	static final int AUTO_FOV_BASE_WIDTH = 856;
	static final int AUTO_FOV_REFERENCE_WIDTH = 2880;
	static final double AUTO_FOCAL_BASE = 90;
	static final double AUTO_FOCAL_REFERENCE = 250;
	static final double FOV_MIN = 1, FOV_MAX = 179;
	static int fovWidth = -1, page;
	static volatile boolean userFov, userScale;
	static long lastChunkCleanup;
	static double red = 0.3, green = 0.4, blue = 0.5;
	static volatile boolean toggleFullscreenRequested, titleIdle;
	static final String[] NAMES = new String[BLOCK_COUNT];
	static final Color HOTBAR_BG = new Color(0x33, 0x33, 0x33, 0x7F).darker(), HOTBAR_BORDER = Color.gray.darker();
	static final int MAX_LOAD_PER_PASS = 96, MAX_IN_FLIGHT = GEN_THREADS * 12;
	static final long INSTALL_BUDGET_NS = 3_000_000L; // max time per frame spent installing finished chunks
	final static byte AIR = 0, GRASS = 1, DIRT = 2, STONE = 3, BRICKS = 4, OAK_LOG = 5, LEAVES = 6, GLASS = 7,
			SLATE = 8, DYNAMITE = 9, SNOW = 10, MAGMA = 11, SAND = 12, ICE = 13, TOPAZ = 14, EMERALD = 15,
			RUBY = 16, SAPPHIRE = 17, AMETHYST = 18, COPPER = 19, IRON_ORE = 20, COPPER_ORE = 21, COAL_ORE = 22,
			OBSIDIAN = 23, CLAY = 24, GRAVEL = 25, OAK_PLANKS = 26, IRON = 27, COAL = 28, ASH = 29, CHECKERBOARD = 30,
			MOSS = 31, TANZANITE = 32, RHODONITE = 33, BASALT = 34, MARBLE = 35, BIRCH_LOG = 36, BIRCH_PLANKS = 37,
			RED_LEAVES = 38, ORANGE_LEAVES = 39, YELLOW_LEAVES = 40, AUTUMN_GRASS = 41, TILE = 42,
			GOLD = 43, GOLD_ORE = 44, DIAMOND = 45, QUARTZ = 46, ACTIVATOR = 47,
			HEART_CRYSTAL = 48, REGEN_CRYSTAL = 49, HASTE_CRYSTAL = 50, MINOR_REGEN_CRYSTAL = 51, NUKE = 52;
	static volatile int lightQ = 2;   // 0 basic, 1 AO + glow, 2 AO + skylight
	static volatile boolean blockLightingEnabled = true;
	static double caveMix;            // 0 = outside, 1 = deep underground (smoothed)
	static final float[] GLOW = glow();
	/** When enabled, every chunk is retained in the active .nexus save and restored before regeneration. */
	static volatile boolean persistentStorage = false;
	static volatile File activeSaveFile;
	static long lastPersistentSave;
	private static final ThreadLocal<byte[]> GEN_DENSE = ThreadLocal.withInitial(() -> new byte[VOL]);
	private static int[] loadOrder;
	private static int loadOrderR = -1;
	static volatile int streamVer;                      // chunk load/unload/generation changes (throttled cache clear)
	static volatile long userTopY = Long.MAX_VALUE;     // highest (smallest y) block the player may have placed
	static final Semaphore finished = new Semaphore(0);
	private final Object paintLock = new Object();
	static volatile boolean minimized;
	private static final ThreadLocal<byte[]> SAVE_DENSE = ThreadLocal.withInitial(() -> new byte[VOL]);
	private static final ThreadLocal<byte[]> SAVE_ENC = ThreadLocal.withInitial(() -> new byte[VOL * 2 + 16]);
	static final byte[][] PAGES = {
			{ GRASS, DIRT, STONE, BRICKS, OAK_LOG, LEAVES, GLASS, SLATE, OAK_PLANKS },
			{ DYNAMITE, TOPAZ, EMERALD, ICE, TANZANITE, RHODONITE, SNOW, SAND, ASH },
			{ BIRCH_LOG, BIRCH_PLANKS, RED_LEAVES, ORANGE_LEAVES, YELLOW_LEAVES, AUTUMN_GRASS, GOLD_ORE, GOLD, TILE },
			{ COAL_ORE, COPPER_ORE, IRON_ORE, COAL, COPPER, IRON, MAGMA, OBSIDIAN, MOSS },
			{ RUBY, SAPPHIRE, AMETHYST, DIAMOND, QUARTZ, CLAY, GRAVEL, BASALT, MARBLE },
			{ CHECKERBOARD, ACTIVATOR, HEART_CRYSTAL, REGEN_CRYSTAL, HASTE_CRYSTAL, MINOR_REGEN_CRYSTAL, NUKE, AIR, AIR }, };
	static final byte[] XOR_PAGE = { BRICKS, DIRT, GRASS, OAK_LOG, STONE, LEAVES, GLASS, SLATE, AIR };

	//  							RUBY      SAPPH     AMETH     COPPER    IRON ORE  COP_ORE   COAL ORE  OBSIDIAN
	static final int[] X_BASE   = { 0xD4123A, 0x1F4FE0, 0x9B3CD8, 0xDE774B, 0x7F7F7F, 0x7F7F7F, 0x7F7F7F, 0x1E1A2D,
			//  							CLAY      GRAVEL    PLANKS    IRON      COAL      ASH       TILE      MOSS
			0xB4704F, 0x8C8C96, 0xCBA976, 0xEBCBAE, 0x303030, 0x5A5A5A, 0xFFFFFF, 0x5A8F3C,
			//                              TANZA     RHODO     BASALT    MARBLE    GOLD      G. ORE    DIAMOND   QUARTZ
			0x403060, 0x803850, 0x343943, 0xE8E5DD, 0xFCC91C, 0x7F7F7F, 0x43CFE0, 0xE8E8EE };
	//								RUBY      SAPPH     AMETH     COPPER    IRON ORE  COP_ORE   COAL ORE  OBSIDIAN
	static final int[] X_ACCENT = { 0xFF9AB0, 0x9CC4FF, 0xE0B0FF, 0xF7A986, 0xE0B890, 0xC87850, 0x202020, 0x5A3C8C,
			//								CLAY      GRAVEL    PLANKS    IRON      COAL      ASH       TILE      MOSS
			0xC88B6A, 0x5A5A64, 0xC29759, 0xF5E7DA, 0x505050, 0x5A5A5A, 0x2A2A2A, 0x8CC858,
			//	                           TANZA     RHODO     BASALT    MARBLE    GOLD      G. ORE    DIAMOND   QUARTZ
			0xA080E0, 0xE080A0, 0x626A78, 0xFFFFFF, 0xFFA600, 0xFCC91C, 0xD8FFFF, 0xFFFFFF };
	static final int[] X_STYLE  = { 4, 4, 4, 3, 1, 1, 1, 1, 0, 1, 2, 3, 1, 0, 5, 1, 4, 4, 2, 1, 3, 1, 4, 4 };

	static {
		Random r = new Random(0);
		for (byte i = 0; i < perlinRes; i++) {
			PERLIN[i] = r.nextDouble();
		}
		for (byte cx = 0; cx < CROSS; cx++) {
			for (byte cy = 0; cy < CROSS; cy++) {
				int ax = Math.abs(cx - CROSS / 2) + 2, ay = Math.abs(cy - CROSS / 2) + 2;
				if (ax * ay < Math.sqrt(CROSS * CROSS / 2) && ax + ay < CROSS * 0.4375 && ax + ay > CROSS * 0.296875)
					crosshair.setRGB(cx, cy, 0xFFFFFFFF);
			}
		}
		for (int i = 0; i < RENDER_THREADS; i++)
			workers.add(new Render());
		NAMES[AIR] = "Air";       NAMES[GRASS] = "Grass";   NAMES[DIRT] = "Dirt";
		NAMES[STONE] = "Stone";   NAMES[BRICKS] = "Bricks"; NAMES[OAK_LOG] = "Oak Log";
		NAMES[LEAVES] = "Leaves"; NAMES[GLASS] = "Glass";   NAMES[SLATE] = "Slate";
		NAMES[DYNAMITE] = "Dynamite"; NAMES[SNOW] = "Snow"; NAMES[MAGMA] = "Magma";
		NAMES[SAND] = "Sand";     NAMES[ICE] = "Ice";       NAMES[TOPAZ] = "Topaz";
		NAMES[EMERALD] = "Emerald"; NAMES[RUBY] = "Ruby"; NAMES[SAPPHIRE] = "Sapphire"; NAMES[AMETHYST] = "Amethyst"; NAMES[COPPER] = "Copper";
		NAMES[IRON_ORE] = "Iron Ore"; NAMES[COPPER_ORE] = "Copper Ore"; NAMES[COAL_ORE] = "Coal Ore"; NAMES[OBSIDIAN] = "Obsidian";
		NAMES[CLAY] = "Clay"; NAMES[GRAVEL] = "Gravel"; NAMES[OAK_PLANKS] = "Oak Planks"; NAMES[IRON] = "Iron";
		NAMES[COAL] = "Coal"; NAMES[ASH] = "Ash"; NAMES[CHECKERBOARD] = "Checkerboard"; NAMES[MOSS] = "Moss";
		NAMES[TANZANITE] = "Tanzanite"; NAMES[RHODONITE] = "Rhodonite";
		NAMES[BASALT] = "Basalt"; NAMES[MARBLE] = "Marble"; NAMES[BIRCH_LOG] = "Birch Log"; NAMES[BIRCH_PLANKS] = "Birch Planks";
		NAMES[RED_LEAVES] = "Red Leaves"; NAMES[ORANGE_LEAVES] = "Orange Leaves"; NAMES[YELLOW_LEAVES] = "Yellow Leaves";
		NAMES[AUTUMN_GRASS] = "Autumn Grass"; NAMES[TILE] = "Tile"; NAMES[GOLD] = "Gold";
		NAMES[GOLD_ORE] = "Gold Ore"; NAMES[DIAMOND] = "Diamond"; NAMES[QUARTZ] = "Quartz"; NAMES[NUKE] = "Nuke";
		Activator.registerNames();
	}
	// ======================= SURVIVAL =======================
	static volatile boolean survival = false, createSurvival = false, dead = false, deathConfirm = false, leftDown = false;
	static final int MAX_HEALTH = 5, INV_PAGES = 4, INV_SLOTS = 9, STACK_MAX = 99999;
	static final long DAMAGE_COOLDOWN_MS = 500;
	static final double FALL_SAFE_VEL = 0.25, FALL_EXTRA_VEL = 0.1, TOPAZ_JUMP = -0.2;
	/** Safe impact speed shared by X and Z (walls). Walking is ~0.04, sprinting ~0.06, sprinting on ice ~0.10. */
	static final double WALL_SAFE_VEL = 0.30;
	static volatile int health = MAX_HEALTH;
	static long lastDamageMs, lastRegenMs;
	static volatile int countFontSize = 12;
	static BasicStroke hotbarStroke = new BasicStroke(3);
	static final byte[][] invId = new byte[INV_PAGES][INV_SLOTS];
	static final int[][] invCount = new int[INV_PAGES][INV_SLOTS];

	// ---- block breaking ----
	static final int CAT_NATURE = 0, CAT_STONE = 1, CAT_SLATE = 2, CAT_METAL = 3, CAT_MAGMA = 4,
			CAT_OBSIDIAN = 5, CAT_DUSTY = 6, CAT_DIRTY = 7, CAT_GEM = 8;
	/** Seconds to break, indexed by CAT_*. Edit these to tune. Uncategorised blocks use the stone value. */
	static final double[] BREAK_SECONDS = { 0.30, 1.00, 1.40, 1.80, 2.00, 3.50, 0.25, 0.40, 1.60 };
	static volatile double breakSpeed = 1.0;                    // global multiplier (2 = twice as fast)
	static final int BREAK_STAGES = 5;
	static final byte[] BREAK_CAT = buildBreakCats();
	static final double[] CRACK_FRAC = { 0.10, 0.28, 0.50, 0.75, 1.0 };   // share of the crack pixels shown per stage
	static final boolean[][] CRACK = buildCracks();
	static final double[] RING_REACH = { 2.5, 5.0, 7.5, 10.0, 14.0 };   // how far (px from centre) the rings have spread per stage
	static final double RING_SPACING = 3.0, RING_WIDTH = 1.0;          // ring period / thickness in texels
	static final boolean[][] RING = buildRings();
	static volatile long breakX = NO_POS, breakY = NO_POS, breakZ = NO_POS;
	static volatile int breakStage = -1;
	static double breakProgress;
	static long lastBreakSoundMs;

	static byte[] buildBreakCats() {
		byte[] c = new byte[256];
		Arrays.fill(c, (byte) CAT_STONE);                       // default = stone speed
		for (byte b : new byte[] { GRASS, AUTUMN_GRASS, LEAVES, RED_LEAVES, ORANGE_LEAVES, YELLOW_LEAVES, MOSS }) c[b] = CAT_NATURE;
		for (byte b : new byte[] { STONE, COAL_ORE, COPPER_ORE, IRON_ORE, GOLD_ORE }) c[b] = CAT_STONE;
		c[SLATE] = CAT_SLATE;
		for (byte b : new byte[] { IRON, COPPER, GOLD }) c[b] = CAT_METAL;
		c[MAGMA] = CAT_MAGMA;
		c[OBSIDIAN] = CAT_OBSIDIAN;
		for (byte b : new byte[] { SAND, SNOW, ASH, GRAVEL }) c[b] = CAT_DUSTY;
		for (byte b : new byte[] { DIRT, CLAY }) c[b] = CAT_DIRTY;
		for (byte b = 1; b < BLOCK_COUNT; b++) if (kind(b) == 4) c[b] = CAT_GEM; // everything with the gem sound
		return c;
	}

	private static double cdist(int i) { double dx = i % 16 - 7.5, dy = i / 16 - 7.5; return dx * dx + dy * dy; }

	/** 8 arms radiate from the centre, 8 forks branch off them; pixels are then sorted centre-first so each stage grows outward. */
	static boolean[][] buildCracks() {
		Random r = new Random(100);
		boolean[] seen = new boolean[256];
		int[] order = new int[256];
		int n = 0;
		for (byte arm = 0; arm < 16; arm++) {
			double px = 7.5, py = 7.5, ang;
			int steps;
			if (arm < 8) { ang = arm * Math.PI / 4 + (r.nextDouble() - 0.5) * 0.6; steps = 16; }
			else {
				int k = r.nextInt(n);  // fork from an existing crack pixel
				px = order[k] & 15; py = order[k] / 16;
				ang = Math.atan2(py - 7.5, px - 7.5) + (r.nextBoolean() ? 1 : -1) * (0.5 + r.nextDouble() * 0.6);
				steps = 6 + r.nextInt(6);
			}
			for (int s = 0; s < steps; s++) {
				int ix = (int) Math.round(px), iy = (int) Math.round(py);
				if (ix < 0 || ix > 15 || iy < 0 || iy > 15) break;
				int i = iy * 16 + ix;
				if (!seen[i]) { seen[i] = true; order[n++] = i; }
				ang += (r.nextDouble() - 0.5) * 0.7;
				px += Math.cos(ang) * 0.7; py += Math.sin(ang) * 0.7;
			}
		}
		for (int a = 1; a < n; a++) { // insertion sort, nearest to centre first
			int v = order[a], b = a - 1;
			double dv = cdist(v);
			while (b >= 0 && cdist(order[b]) > dv) { order[b + 1] = order[b]; b--; }
			order[b + 1] = v;
		}
		boolean[][] m = new boolean[BREAK_STAGES][256];
		for (int st = 0; st < BREAK_STAGES; st++)
			for (int k = 0, upto = Math.max(1, (int) (n * CRACK_FRAC[st])); k < upto && k < n; k++) m[st][order[k]] = true;
		return m;
	}

	/** Ragged concentric rings around the face centre: distance is wobbled by an angular wave plus per-pixel jitter so the rings look chipped. */
	static boolean[][] buildRings() {
		Random r = new Random(200);
		double phase = r.nextDouble() * Math.PI * 2;
		boolean[][] m = new boolean[BREAK_STAGES][256];
		for (int i = 0; i < 256; i++) {
			double dx = i % 16 - 7.5, dy = i / 16 - 7.5;
			double jitter = (r.nextDouble() - 0.5) * 1.2;
			double d = Math.sqrt(dx * dx + dy * dy) + 0.9 * Math.sin(3 * Math.atan2(dy, dx) + phase) + jitter;
			if (d < 1.5 || ((d % RING_SPACING) + RING_SPACING) % RING_SPACING >= RING_WIDTH) continue;
			for (int st = 0; st < BREAK_STAGES; st++)
				if (d <= RING_REACH[st]) m[st][i] = true;
		}
		return m;
	}

	static int crackOverlay(int c, int u, int v, int stage) {
		int i = v * 16 + u;
		int k = CRACK[stage][i] ? 4 : RING[stage][i] ? 6 : 10;
		if (k == 10) return c;
		return (c & 0xFF000000) | ((c >> 16 & 0xFF) * k / 10) << 16 | ((c >> 8 & 0xFF) * k / 10) << 8 | ((c & 0xFF) * k / 10);
	}

	static double breakSeconds(byte id) {
		return Activator.adjustBreakSeconds(BREAK_SECONDS[BREAK_CAT[id & 0xFF]] / Math.max(0.01, breakSpeed * Activator.hasteMultiplier()));
	}

	static void resetBreak() {
		breakStage = -1; breakProgress = 0;
		breakX = breakY = breakZ = NO_POS; lastBreakSoundMs = 0;
	}

	/** Main thread, once per 10 ms tick: hold-to-break. Letting go (or looking away) resets to the normal stage. */
	static void survivalBreakTick() {
		final long hx = hoveredX, hy = hoveredY, hz = hoveredZ;
		if (!survival || dead || !leftDown || fill || paused || dialogOpen || mainMenu || hy == NO_POS) { if (breakStage >= 0 || breakProgress != 0) resetBreak(); return; }
		if (hx != breakX || hy != breakY || hz != breakZ) { resetBreak(); breakX = hx; breakY = hy; breakZ = hz; lastBreakSoundMs = System.currentTimeMillis(); }
		final byte id = getBlock(hx, hy, hz);
		if (id == AIR) { resetBreak(); return; }
		long now = System.currentTimeMillis();
		if (now - lastBreakSoundMs >= 333) { block(id, 2, hx, hy, hz); lastBreakSoundMs = now; }
		breakProgress += (TICK_NS / 1e9) / breakSeconds(id);
		if (breakProgress >= 1.0) { finishBreak(hx, hy, hz, id); resetBreak(); return; }
		breakStage = Math.min(BREAK_STAGES - 1, (int) (breakProgress * BREAK_STAGES));
	}

	private static void finishBreak(long bx, long by, long bz, byte id) {
		block(id, 0, bx, by, bz);
		Particles.burst(bx, by, bz, id);
		setBlock(bx, by, bz, AIR);
		if (giveBlock(id, 1) > 0) say("Inventory full");
	}

	// ---- health ----
	static volatile int flashFrom, flashTo;
	static volatile long flashUntil;

	static void damage(int pts) {
		if (!survival || dead || pts <= 0) return;
		long now = System.currentTimeMillis();
		if (now - lastDamageMs < DAMAGE_COOLDOWN_MS) return;
		lastDamageMs = now;
		int old = health;
		health = Math.max(0, old - pts);
		flashTo = now < flashUntil ? Math.max(flashTo, old) : old; // merge with a flash that is still showing
		flashFrom = health;
		flashUntil = now + 333;
		if (sound && hurt != null) play(hurt, 1.0);
		if (health == 0) die();
	}

	static void die() {
		dead = true; deathConfirm = false; leftDown = false;
		synchronized (input) { input.clear(); }
		velX = velY = velZ = 0; sprint = false;
		resetBreak();
		lock = false; mouseLookArmed = false;
		SwingUtilities.invokeLater(() -> frame.setCursor(Cursor.getDefaultCursor()));
	}

	private static void checkDamage(byte below, double hitX, double hitY, double hitZ) {
		if (!survival) return;
		survivalBreakTick();
		if (dead) return;
		if (!fly) {
			int dmg = 0;
			if (hitY >= FALL_SAFE_VEL) dmg = 1 + (int) ((hitY - FALL_SAFE_VEL) / FALL_EXTRA_VEL);
			final double hh = Math.max(hitX, hitZ);
			if (hh >= WALL_SAFE_VEL) dmg = Math.max(dmg, 1 + (int) ((hh - WALL_SAFE_VEL) / FALL_EXTRA_VEL));
			if (dmg > 0) damage(dmg);
		}
		if (below == MAGMA) damage(1);
		long now = System.currentTimeMillis();
		if (!dead && health < Activator.maxHealth() && now - Math.max(lastDamageMs, lastRegenMs) >= 30_000L) {
			health++;
			lastRegenMs = now;
		}
	}

	static void resetSurvivalState() {
		Activator.setUpgrades(0, 0);
		flashUntil = 0;
		for (int p = 0; p < INV_PAGES; p++) { Arrays.fill(invId[p], AIR); Arrays.fill(invCount[p], 0); }
		health = Activator.maxHealth(); dead = false; deathConfirm = false; page = 0; heldBlock = 0;
		lastDamageMs = System.currentTimeMillis(); leftDown = false;
		resetBreak();
	}

	/** Applies the survival block of a loaded save. */
	private static void applySurvivalState(boolean s, double flightSpeed, int hp, byte[][] ids, int[][] cnt) {
		flashUntil = 0;
		survival = s;
		if (flightSpeed > 0 && Double.isFinite(flightSpeed)) flight = flightSpeed;
		for (int p = 0; p < INV_PAGES; p++) { System.arraycopy(ids[p], 0, invId[p], 0, INV_SLOTS); System.arraycopy(cnt[p], 0, invCount[p], 0, INV_SLOTS); }
		health = Math.clamp(hp, 0, Activator.maxHealth());
		dead = s && hp <= 0; deathConfirm = false; page = 0; heldBlock = 0;
		lastDamageMs = System.currentTimeMillis(); leftDown = false;
		resetBreak();
		if (s) fly = false;
	}

	/** Respawn: world spawn -> nearby spot -> random spot (repairSavedSpawnIfBlocked also saves the new spawn). */
	static void respawn() {
		flashUntil = 0;
		flushDirty();
		repairSavedSpawnIfBlocked();
		health = Activator.maxHealth(); dead = false; deathConfirm = false; lastDamageMs = System.currentTimeMillis(); fly = false;
		resetBreak();
		moveTo(copyOf(worldSpawnX), copyOf(worldSpawnY), copyOf(worldSpawnZ), true);
		lock = true; mouseLookArmed = false;
		frame.setCursor(hidden);
		center();
	}

	// ---- inventory ----
	static int pageCount() { return survival ? INV_PAGES : PAGES.length; }
	static byte[][] copyIds() { byte[][] c = new byte[Nexus.invId.length][]; for (int i = 0; i < Nexus.invId.length; i++) c[i] = Nexus.invId[i].clone(); return c; }
	static int[][] copyCounts() { int[][] c = new int[Nexus.invCount.length][]; for (int i = 0; i < Nexus.invCount.length; i++) c[i] = Nexus.invCount[i].clone(); return c; }

	/** Adds n blocks to the given inventory (existing stacks first, then empty slots, current hotbar first). Returns how many did NOT fit. */
	static int giveTo(byte[][] ids, int[][] cnt, byte id, int n) {
		if (id == AIR || n <= 0) return 0;
		final int pages = ids.length;
		for (int k = 0; k < pages && n > 0; k++) {
			int p = (page + k) % pages;
			for (int i = 0; i < INV_SLOTS && n > 0; i++)
				if (ids[p][i] == id && cnt[p][i] < STACK_MAX) { int add = Math.min(n, STACK_MAX - cnt[p][i]); cnt[p][i] += add; n -= add; }
		}
		for (int k = 0; k < pages && n > 0; k++) {
			int p = (page + k) % pages;
			for (int i = 0; i < INV_SLOTS && n > 0; i++)
				if (ids[p][i] == AIR) { int add = Math.min(n, STACK_MAX); ids[p][i] = id; cnt[p][i] = add; n -= add; }
		}
		return n;
	}

	/** Removes n blocks. Returns how many could NOT be removed. */
	static int takeFrom(byte[][] ids, int[][] cnt, byte id, int n) {
		for (int p = 0; p < ids.length && n > 0; p++)
			for (int i = 0; i < INV_SLOTS && n > 0; i++)
				if (ids[p][i] == id) { int t = Math.min(n, cnt[p][i]); cnt[p][i] -= t; n -= t; if (cnt[p][i] == 0) ids[p][i] = AIR; }
		return n;
	}

	static int giveBlock(byte id, int n) { return giveTo(invId, invCount, id, n); }

	static void consumeHeld() {
		int p = page % INV_PAGES;
		if (--invCount[p][heldBlock] <= 0) { invCount[p][heldBlock] = 0; invId[p][heldBlock] = AIR; }
	}

	/**
	 * All-or-nothing inventory transaction for fill/copy: removes need[id], adds repl[id].
	 * Works on clones first, so on failure nothing changes.
	 */
	static boolean commitInventory(long[] need, long[] repl) {
		byte[][] ids = copyIds(); int[][] cnt = copyCounts();
		for (int id = 1; id < 256; id++)
			if (need[id] > 0 && takeFrom(ids, cnt, (byte) id, (int) Math.min(Integer.MAX_VALUE, need[id])) > 0) {
				say("Not enough " + getType((byte) id) + " (" + need[id] + " needed)");
				return true;
			}
		for (int id = 1; id < 256; id++)
			if (repl[id] > 0 && giveTo(ids, cnt, (byte) id, (int) Math.min(Integer.MAX_VALUE, repl[id])) > 0) {
				say("Inventory full - nothing changed");
				return true;
			}
		for (int p = 0; p < INV_PAGES; p++) { System.arraycopy(ids[p], 0, invId[p], 0, INV_SLOTS); System.arraycopy(cnt[p], 0, invCount[p], 0, INV_SLOTS); }
		return false;
	}

	private static boolean isLoaded(long x, long y, long z) {
		return world.chunk(x >> SHIFT, y >> SHIFT, z >> SHIFT) == World.UNLOADED;
	}

	private static void fillFromInventory(byte block, long ax, long ay, long az, long bx, long by, long bz, boolean replaceOnly) {
		final long[] need = new long[256], repl = new long[256];
		forEachVoxel(ax, ay, az, bx, by, bz, (px, py, pz) -> {
			if (isLoaded(px, py, pz)) return;
			final byte cur = getBlock(px, py, pz);
			if (cur == block || (replaceOnly && cur == AIR)) return;
			if (block != AIR) need[block & 0xFF]++;
			if (cur != AIR) repl[cur & 0xFF]++;
		});
		if (commitInventory(need, repl)) return;
		fillBox(block, ax, ay, az, bx, by, bz, replaceOnly);
		chunkDirty = true;
	}

	static final int DEEP_NEAR = 12, DEEP_NEAR2 = DEEP_NEAR * DEEP_NEAR; // chunks: full-depth loading inside this horizontal radius
	static final double DEEP_CULL_MIX = 0.5;       // caveMix below this = player is on the surface, so cull deep far chunks
	static final int UNDERGROUND_RADIUS_CAP = 24;  // chunks; underground fog hides anything farther
	static final int INSTANT_MAX = 8192;           // empty sky chunks installed per pass without a worker job
	static final int PENDING_MAX = 250_000;        // was 1_000_000 (boxed Longs in LinkedHashSets are heavy)

	/** Lowest y (largest, +y is down) that a surface can reach, plus margin. Chunks deeper than this are invisible from afar. */
	static long surfaceBottom() {
		if (terrain3D) return (long) Math.ceil(TBASE + 0.5 * TK * Math.abs(amp) * TDIV) + 96 + (long) VALLEY_MAX_DEPTH;
		return (long) Math.ceil(Math.max(127 * amp, (127 + 100 * amp) * amp)) + 96;
	}

	/** Exact 3x64-bit position. Used for chunk keys and block positions. */
	record Pos3(long x, long y, long z) {
		@Override public int hashCode() {
			long h = x * 0x9E3779B97F4A7C15L;
			h = (h ^ (h >>> 32)) + y * 0xC2B2AE3D27D4EB4FL;
			h = (h ^ (h >>> 32)) + z * 0x165667B19E3779F9L;
			h ^= h >>> 29;
			return Long.hashCode(h);
		}
	}

	sealed interface Cold permits Octree, Raw {}

	record Raw(byte[] bytes) implements Cold {
		static final Raw EMPTY = new Raw(new byte[0]);
	}

	static final class LongList {
		private long[] a = new long[8];
		private int n;
		void add(long v) { if (n == a.length) a = Arrays.copyOf(a, n << 1); a[n++] = v; }
		int size() { return n; }
		long get(int i) { return a[i]; }
	}

	static void main() {
		deleteStaleTmp();
		deleteOrphanBackups();
		loadSettings();
		Runtime.getRuntime().addShutdownHook(new Thread(Nexus::saveOnShutdown, "nexus-shutdown-save"));
		frame = new JFrame("Bitwise Nexus " + VERSION);
		Nexus nexus = new Nexus();
		frame.setSize(width, height);
		frame.setDefaultCloseOperation(WindowConstants.DO_NOTHING_ON_CLOSE);
		frame.addWindowListener(new WindowAdapter() { @Override public void windowClosing(WindowEvent e) { if (persistentStorage && activeSaveFile != null) { saveRequested = true; requestedSaveFile = activeSaveFile; } Nexus.saveOnShutdown(); frame.dispose(); System.exit(0); } });
		frame.addWindowStateListener(e -> minimized = (e.getNewState() & Frame.ICONIFIED) != 0);
		frame.setLocationRelativeTo(null);
		hidden = frame.getToolkit().createCustomCursor(new BufferedImage(1, 1, 2), new Point(), null);
		frame.setCursor(Cursor.getDefaultCursor());
		lock = false;
		frame.addKeyListener(nexus);
		frame.addMouseListener(nexus);
		frame.addMouseMotionListener(nexus);
		frame.addFocusListener(nexus);
		frame.addMouseWheelListener(nexus);
		frame.addComponentListener(new ComponentAdapter() {
			@Override
			public void componentResized(ComponentEvent e) {
				width = Math.max(8, frame.getContentPane().getWidth());
				height = Math.max(8, frame.getContentPane().getHeight());
				update = true; // handled on the main loop thread (no more races / thread leaks)
			}
		});
		frame.getContentPane().add(nexus);
		frame.setVisible(true);
		nexus.run();
	}

	static boolean isLeaves(byte b) {
		return switch (b) { case LEAVES, RED_LEAVES, ORANGE_LEAVES, YELLOW_LEAVES -> true; default -> false; };
	}

	private static int leafTint(int type, int x, int y, double pNoise) {
		int light, dark;
		dark = switch (type) {
			case RED_LEAVES -> {
				light = 0xE03020;
				yield 0xA82016;
			}
			case ORANGE_LEAVES -> {
				light = 0xFF8A1A;
				yield 0xCC6A10;
			}
			case YELLOW_LEAVES -> {
				light = 0xF2D21C;
				yield 0xC4A810;
			}
			default -> {
				light = 0x00FF00;
				yield 0x00CC00;
			}
		};
		double dx = Math.abs((x & 3) - 2) * 2;
		double dy = (y & 7) - 4;
		if ((y / 8 & 1) == 1)
			dx = Math.abs((x + 2 & 3) - 2) * 2;
		dx += pNoise;
		double d = dx + Math.abs(dy);
		if (dy < 0)
			d = Math.sqrt(dx * dx + dy * dy);
		return d < 3.5 ? light : d < 4 ? dark : 0;
	}

	/** Light a block emits on its own (added on top of normal lighting). */
	static float[] glow() {
		float[] a = new float[BLOCK_COUNT];
		a[MAGMA] = 0.9f; a[RUBY] = 0.3f; a[AMETHYST] = 0.3f; a[SAPPHIRE] = 0.25f;
		a[TOPAZ] = 0.25f; a[DIAMOND] = 0.25f; a[EMERALD] = 0.2f;
		a[TANZANITE] = 0.2f; a[RHODONITE] = 0.2f; a[QUARTZ] = 0.15f;
		return a;
	}

	private static long caveCheckX = Long.MIN_VALUE, caveCheckY, caveCheckZ;
	static volatile boolean caveSnap;
	private static double caveTarget;
	static int lastLoadRadius = -1;
	static long[] CAND = new long[0];

	/** True once every chunk in the column between loadTop and the player is loaded. */
	private static boolean caveColumnLoaded(long bx, long by, long bz, long loadTop) {
		long cx = bx >> SHIFT, cz = bz >> SHIFT;
		for (long cy = loadTop >> SHIFT; cy <= by >> SHIFT; cy++)
			if (world.chunk(cx, cy, cz) == World.UNLOADED)
				return false;
		return true;
	}

	static int effectiveRadius() {
		if (caveMix <= 0.95) return radius;
		int fogR = (int) Math.ceil(dist / (1.5 * SIZE));
		return Math.clamp(fogR, 1, Math.min(radius, UNDERGROUND_RADIUS_CAP));
	}

	/** Keeps the lattice centred on the camera while in a cave, or about to enter one, so it is already built when the fog fades in. */
	private static void updateCaveFog() {
		if (caveMix <= 0.002 && caveTarget < 0.5) return;
		CaveFog.request(floorOf(viewX), floorOf(viewY), floorOf(viewZ), CaveFog.radiusFor(dist));
	}

	static void updateCaveMix() {
		long bx = floorOf(viewX), by = floorOf(viewY), bz = floorOf(viewZ);
		long top = topBound();
		long scanTop = Math.max(top, (chunkOf(viewY) - radius) * SIZE); // whole vertical render range
		if (by <= scanTop) {
			if (caveSnap) { caveMix = caveTarget; caveSnap = false; }
			else caveMix += (caveTarget - caveMix) * 0.04;
			return;
		}
		if (bx != caveCheckX || by != caveCheckY || bz != caveCheckZ) {
			// Underground the loader only keeps effectiveRadius() chunks loaded, so only require those.
			long loadTop = Math.max(scanTop, (chunkOf(viewY) - effectiveRadius()) * SIZE);
			if (!caveColumnLoaded(bx, by, bz, loadTop)) {
				caveCheckX = Long.MIN_VALUE;
				caveMix += (caveTarget - caveMix) * 0.04;
				return;
			}
			caveCheckX = bx; caveCheckY = by; caveCheckZ = bz;
			int roofBlocks = columnRoof(bx, by, bz, scanTop);
			int coveredNeighbours = 0;
			for (int dx = -1; dx <= 1; dx++)
				for (int dz = -1; dz <= 1; dz++) {
					if (dx == 0 && dz == 0) continue;
					if (columnRoof(bx + dx, by, bz + dz, scanTop) >= CAVE_NEIGH_ROOF)
						coveredNeighbours++;
				}
			if (caveTarget < 0.5)
				caveTarget = roofBlocks >= CAVE_ROOF_ENTER && coveredNeighbours >= 5 ? 1 : 0;
			else
				caveTarget = roofBlocks >= CAVE_ROOF_STAY && coveredNeighbours >= 2 ? 1 : 0;
			if (caveSnap) { caveMix = caveTarget; caveSnap = false; }
		}
		caveMix += (caveTarget - caveMix) * 0.04;
	}

	static final int CAVE_ROOF_ENTER = 64, CAVE_ROOF_STAY = 40, CAVE_NEIGH_ROOF = 48, CAVE_ROOF_CAP = 128;

	/** Counts solid blocks above (bx, by, bz) all the way up to scanTop (the top of the vertical render range), capped. */
	private static int columnRoof(long bx, long by, long bz, long scanTop) {
		int roof = 0;
		long yy = by - 1;
		while (yy >= scanTop) {
			Octree c = world.chunk(bx >> SHIFT, yy >> SHIFT, bz >> SHIFT);
			long lo = Math.max(scanTop, (yy >> SHIFT) << SHIFT);
			if (c != null && c != World.UNLOADED) {
				for (; yy >= lo; yy--) {
					byte b = c.get((byte) (bx & MASK), (byte) (yy & MASK), (byte) (bz & MASK));
					if (b == AIR || isLeaves(b) || b == GLASS) continue;
					if (++roof >= CAVE_ROOF_CAP) return roof;
				}
			} else
				yy = lo - 1; // empty or unloaded chunk: jump to the next one
		}
		return roof;
	}

	/** Wrappers so Fog (a separate class) can reach the private noise helpers. */
	static double biomeVal(double wx, double wz) { return biomeAt(wx, wz); }
	static double zone(int biome, long x, long y, long z) { return zoneAt(biome, x, y, z); }

	private static int[] dataOf(BufferedImage img) {
		return ((DataBufferInt) img.getRaster().getDataBuffer()).getData();
	}

	private static void allocateBuffers(int w, int h) {
		screen = new BufferedImage(w, h, 1);
		backImg = new BufferedImage(w, h, 1);
		buffer = dataOf(backImg);
	}

	/** Show the finished frame and start drawing the next one into the other image. */
	private static void swapBuffers() {
		BufferedImage done = backImg;
		backImg = screen;
		screen = done;
		buffer = dataOf(backImg);
	}

	/** Runs the fixed 10 ms ticks that are due and records how far we are into the next one. */
	private static long runTicks(long clock) {
		long now = System.nanoTime();
		if (now - clock > 25 * TICK_NS) // don't spiral after a stall
			clock = now - 25 * TICK_NS;
		long ms = System.currentTimeMillis();
		while (now - clock > TICK_NS) {
			clock += TICK_NS;
			savePrev();
			tick(ms);
		}
		renderAlpha = Math.clamp((now - clock) / (double) TICK_NS, 0, 1);
		return clock;
	}

	private static void blend(SplitDecimal from, SplitDecimal to, SplitDecimal out) {
		double d = diff(to, from);            // small, so exact even at 2^60
		if (Math.abs(d) > TELEPORT) {         // respawn, load, dialog: don't slide across the map
			out.set(to);
			return;
		}
		TMP.setValue(d * renderAlpha);
		from.add(TMP, out);
	}

	private static void updateView() {
		blend(prevX, x, viewX);
		blend(prevY, y, viewY);
		blend(prevZ, z, viewZ);
		if (guiEnabled) updateHudSnapshot();
	}

	private static void savePrev() {
		prevX.set(x);
		prevY.set(y);
		prevZ.set(z);
	}

	private static volatile int cachedRate = 60;
	private static volatile long rateStamp;
	private static final AtomicBoolean rateBusy = new AtomicBoolean();

	private static int getRefreshRate() {
		final long n = System.currentTimeMillis();
		if (n - rateStamp > 300000 && rateBusy.compareAndSet(false, true)) {
			rateStamp = n;
			Thread.ofPlatform().name("nexus-refresh-rate").daemon().start(() -> {
				try {
					int rate = GraphicsEnvironment.getLocalGraphicsEnvironment().getDefaultScreenDevice().getDisplayMode().getRefreshRate();
					cachedRate = rate > 0 && rate < 1000 ? rate : 60;
				} catch (Throwable _) {
				} finally { rateBusy.set(false); }
			});
		}
		return cachedRate;
	}

	private static void limitFrame(long frameStartNs) {
		if (!vSync) return;
		final long deadline = frameStartNs + 1_000_000_000L / getRefreshRate();
		for (long remaining; (remaining = deadline - System.nanoTime()) > 0;) {
			if (remaining > 2_000_000L) LockSupport.parkNanos(remaining - 1_000_000L);
			else Thread.onSpinWait();
		}
	}

	static String getType(byte block) {
		if (block < 0 || block >= BLOCK_COUNT) return "Unknown";
		String n = NAMES[block];
		return n != null ? n : "Block " + block;
	}

	private static long sizeOf(Cold c) {
		return (switch (c) {
			case Octree o -> o.memoryBytes();
			case Raw r -> r.bytes().length + 16L;
		}) + 64;
	}

	static void clearSaved() {
		userTopY = Long.MAX_VALUE;
		savedChunks.clear(); chunkCache.clear(); cacheBytes = 0;
		pendingWrites.clear(); pendingCount = 0;
		Activator.clearTeleporters();
		forgetDeferCache();
	}

	/** Evict the oldest regenerable chunks until both limits are satisfied. */
	static void evictCache() {
		final int maxN = CACHE_MAX_CHUNKS;
		final long maxB = CACHE_MAX_BYTES;
		if (maxN <= 0 && maxB <= 0) return;
		while (!chunkCache.isEmpty() && ((maxN > 0 && chunkCache.size() > maxN) || (maxB > 0 && cacheBytes > maxB)))
			cacheBytes -= sizeOf(chunkCache.pollFirstEntry().getValue());
	}

	/** permanent = the chunk holds player edits: it goes to savedChunks (never evicted, never cleared by cache eviction). */
	static void stash(Pos3 key, Octree data, boolean permanent) {
		final Cold v;
		if (data == null) v = Raw.EMPTY;
		else { data.compact(); v = data; }
		if (data != null) data.dropCaches();
		final Cold old = chunkCache.remove(key);
		if (old != null) cacheBytes -= sizeOf(old);
		if (permanent || savedChunks.containsKey(key)) { // player-edited: permanent
			dropPending(key);
			userTopY = Math.min(userTopY, key.y() * SIZE);
			savedChunks.put(key, v);
			return;
		}
		chunkCache.put(key, v);
		cacheBytes += sizeOf(v);
		evictCache();
	}

	static void unloadSlot(int s) {
		if (!world.present[s]) return;
		if (world.user[s]) stash(world.keyAt(s), world.data[s], true); // player-made changes are kept permanently
		world.vacate(s);
	}

	static void flushDirty() {
		for (int s = 0; s < world.present.length; s++)
			if (world.present[s] && world.dirty[s] && world.user[s]) {
				stash(world.keyAt(s), world.data[s], true);
				world.dirty[s] = false;
			}
	}

	static Octree restore(Cold saved) {
		return switch (saved) {
			case Octree o -> o;
			case Raw r -> r.bytes().length == 0 ? null : Octree.build(decodeInto(r.bytes(), GEN_DENSE.get()));
		};
	}

	static byte[] blobOf(Cold c) {
		return switch (c) {
			case Raw r -> r.bytes();
			case Octree o -> {
				byte[] b = o.blob;
				if (b == null) { final byte[] dense = SAVE_DENSE.get(); o.toDense(dense); b = encode(dense); o.blob = b; }
				yield b;
			}
		};
	}

	static final int CUBE_LOAD_DIST = 384;
	static boolean cubeLoad() { return dist <= CUBE_LOAD_DIST; }

	/** True if the offset is OUTSIDE the loaded region: a cube at small render distances, a sphere otherwise. */
	static boolean within(long dx, long dy, long dz, long r) {
		if (dx > r || dx < -r || dy > r || dy < -r || dz > r || dz < -r) return true;
		return !cubeLoad() && dx * dx + dy * dy + dz * dz > r * r;
	}

	private static boolean loadOrderCube;

	/** Chunk offsets nearest first, packed as three biased bytes. cube = all of [-r, r]^3 instead of the sphere. */
	private static int[] loadOrder(int r, boolean cube) {
		if (r == loadOrderR && cube == loadOrderCube)
			return loadOrder;
		int side = 2 * r + 1;
		long[] tmp = new long[side * side * side];
		int c = 0;
		for (int dx = -r; dx <= r; dx++)
			for (int dy = -r; dy <= r; dy++)
				for (int dz = -r; dz <= r; dz++) {
					int d2 = dx * dx + dy * dy + dz * dz;
					if (!cube && d2 > r * r)
						continue;
					tmp[c++] = (long) d2 << 24 | ((dx + 128) | (dy + 128) << 8 | (dz + 128) << 16);
				}
		Arrays.sort(tmp, 0, c);
		int[] o = new int[c];
		for (int i = 0; i < c; i++)
			o[i] = (int) (tmp[i] & 0xFFFFFF);
		loadOrderR = r; loadOrderCube = cube;
		return loadOrder = o;
	}

	static boolean wantedAt(long nx, long ny, long nz, long pcx, long pcy, long pcz, int er, boolean cull, long bottom) {
		final long dx = nx - pcx, dy = ny - pcy, dz = nz - pcz;
		if (within(dx, dy, dz, er)) return true;
		if (!cull || dx * dx + dz * dz <= DEEP_NEAR2) return false;
		return ny * SIZE > bottom;
	}

	private static int cleanCursor;

	static void cleanupOldChunks(boolean force) {
		final long now = System.currentTimeMillis();
		final int total = world.present.length;
		final int span = force ? total : Math.min(total, 32768); // a slice per frame; a full pass takes about a second
		final long cx = chunkOf(x), cy = chunkOf(y), cz = chunkOf(z);
		final long cutoff = force ? Long.MAX_VALUE : now - 10000;
		final boolean cull = caveMix < DEEP_CULL_MIX;
		final long bottom = surfaceBottom();
		int s = cleanCursor < total ? cleanCursor : 0;
		for (int i = 0; i < span; i++) {
			if (world.present[s] && world.seen[s] < cutoff
					&& wantedAt(world.kx[s], world.ky[s], world.kz[s], cx, cy, cz, radius, cull, bottom))
				unloadSlot(s);
			if (++s == total) s = 0;
		}
		cleanCursor = s;
		if (force || now - lastChunkCleanup >= 1000L) {
			lastChunkCleanup = now;
			prunePending(cx, cy, cz, force);
			evictCache();
		}
		if (force) releaseCpuMemory(false);
	}

	static long lastPrune;
	private static void prunePending(long cx, long cy, long cz, boolean force) {
		final long now = System.currentTimeMillis();
		if (!force && now - lastPrune < 5000L) return;
		lastPrune = now;
		final long lim = radius + 2;
		for (var it = pendingWrites.entrySet().iterator(); it.hasNext();) {
			var e = it.next();
			final Pos3 k = e.getKey();
			if (within(k.x() - cx, k.y() - cy, k.z() - cz, lim)) { pendingCount -= e.getValue().size(); it.remove(); forgetDeferCache(); }
		}
	}

	private static void drainFinished() {
		if (jobs.isEmpty()) return;
		if (featureEpoch != world.epoch) { featureQueue.clear(); featureEpoch = world.epoch; }
		final long end = System.nanoTime() + INSTALL_BUDGET_NS;
		final long pcx = chunkOf(x), pcy = chunkOf(y), pcz = chunkOf(z);
		boolean any = false;
		for (Iterator<GenJob> it = jobs.iterator(); it.hasNext();) {
			final GenJob j = it.next();
			if (j.epoch() != world.epoch) { j.future().cancel(true); it.remove(); jobKeys.remove(j.key()); continue; }
			final boolean far = within(j.cx() - pcx, j.cy() - pcy, j.cz() - pcz, radius);
			if (!j.future().isDone()) {
				if (far) { j.future().cancel(false); it.remove(); jobKeys.remove(j.key()); }
				continue;
			}
			if (System.nanoTime() >= end) break;
			it.remove(); jobKeys.remove(j.key());
			any = true;
			if (far) continue;
			Octree d = null;
			switch (j.future().state()) {
				case SUCCESS -> d = j.future().resultNow();
				case FAILED -> j.future().exceptionNow().printStackTrace();
				default -> { }
			}
			final int slot = world.slot(j.cx(), j.cy(), j.cz());
			unloadSlot(slot);
			world.put(j.cx(), j.cy(), j.cz(), d);
			if (d != null) userTopY = Math.min(userTopY, j.cy() * SIZE);
			if (j.cached()) world.dirty[slot] = true;
			if (j.features()) {
				applyPending(j.cx(), j.cy(), j.cz());
				featureQueue.add(new long[] { j.cx(), j.cy(), j.cz() });
			}
		}
		if (any) chunkDirty = true;
	}

	static byte[] decodeInto(byte[] data, byte[] out) {
		Arrays.fill(out, (byte) 0);
		int n = 0, i = 0;
		while (i < data.length && n < VOL) {
			byte v = data[i++];
			int run = 0;
			for (int shift = 0; i < data.length; shift += 7) {
				int b = data[i++] & 0xFF;
				run |= (b & 0x7F) << shift;
				if (b < 0x80 || shift >= 21)
					break;
			}
			int end = Math.min(VOL, n + run);
			if (v != 0 && end > n)
				Arrays.fill(out, n, end, v);
			n = end;
		}
		return out;
	}

	static int autoGuiScale(int windowWidth) {
		return windowWidth > AUTO_GUI_SCALE_WIDTH ? 2 : 1;
	}

	static double autoFov(int windowWidth) {
		double t = (windowWidth - AUTO_FOV_BASE_WIDTH) / (double) (AUTO_FOV_REFERENCE_WIDTH - AUTO_FOV_BASE_WIDTH);
		double value = AUTO_FOCAL_BASE + (AUTO_FOCAL_REFERENCE - AUTO_FOCAL_BASE) * t;
		value = Math.round(value / 5.0) * 5.0;
		value = Math.clamp(value, AUTO_FOCAL_MIN, AUTO_FOCAL_MAX);
		return Math.toDegrees(2 * Math.atan(windowWidth / (8.0 * value)));
	}

	static void setFov(double degrees) {
		fov = Math.clamp(degrees, FOV_MIN, FOV_MAX);
		focal = Math.max(8, width) / (8.0 * Math.tan(Math.toRadians(fov) / 2));
	}

	// ------------------------------------------------------------------ helpers

	/** Toggle fullscreen while preserving the windowed size and position. */
	static void toggleFullscreen() {
		GraphicsDevice device = GraphicsEnvironment.getLocalGraphicsEnvironment().getDefaultScreenDevice();
		if (!fullscreen) {
			windowedWidth = Math.max(8, frame.getWidth());
			windowedHeight = Math.max(8, frame.getHeight());
			windowedLocation = frame.getLocation();
			fullscreen = true;
			frame.dispose();
			frame.setUndecorated(true);
			frame.setResizable(false);
			device.setFullScreenWindow(frame);
			frame.setVisible(true);
		} else {
			fullscreen = false;
			device.setFullScreenWindow(null);
			frame.dispose();
			frame.setUndecorated(false);
			frame.setResizable(true);
			frame.setSize(windowedWidth, windowedHeight);
			if (windowedLocation != null)
				frame.setLocation(windowedLocation);
			else
				frame.setLocationRelativeTo(null);
			frame.setVisible(true);
		}
		width = Math.max(8, frame.getContentPane().getWidth());
		height = Math.max(8, frame.getContentPane().getHeight());
		update = true;
		frame.toFront();
		frame.requestFocus();
		frame.requestFocusInWindow();
		center();
	}

	static boolean key(int c) {
		synchronized (input) {
			return input.get(c);
		}
	}

	/** True once per `gap` ms while the key is held. */
	static boolean fire(int code, long gap) {
		long n = System.currentTimeMillis();
		if (key(code) && n - cool[code] >= gap) {
			cool[code] = n;
			return true;
		}
		return false;
	}

	private static int b2i(boolean b) {
		return b ? 1 : 0;
	}

	/** Render distance changes resize the chunk ring, so they must run on the main loop thread. */
	static void requestDist(int d) {
		tasks.add(() -> setDist(d));
	}

	/** Flips XOR mode and rebuilds the atlas on the main thread, between frames. */
	void toggleXor() {
		tasks.add(() -> {
			xor = !xor;
			textures();
			repaint();
		});
	}

	static void setDist(int d) {
		dist = (short) Math.clamp(d, DIST_MIN, DIST_MAX);
		short r = (short) ((dist + SIZE - 1) / SIZE);
		if (r != radius) {
			flushDirty();
			final boolean shrink = r < radius;
			radius = r;
			world.resize(r);
			releaseCpuMemory(shrink);
		}
		chunkDirty = true;
	}

	static volatile boolean sound = true;
	static final int RATE = 22050, KINDS = 8, VAR = 3;
	// kind: tone Hz, tone mix, noise lowpass, decay/s
	static final double[][] KIND = {
			{  80, .75, .30, 26 },  // 0 most stone types
			{  80, .55, .12, 22 },  // 1 dirt/clay/gravel/snow
			{  50, .50, .95, 20 },  // 2 grass/leaves/moss
			{ 100, .90, .28, 34 },  // 3 wood
			{1000, .75, .90, 14 },  // 4 glass/ice/gems
			{   0,   0, .75, 16 },  // 5 sand/ash
			{ 220, .90, .45, 10 },  // 6 metal
			{  55, .50, .08, 12 } };// 7 magma/glass/obsidian
	static final double[] LEN = { .22, .14, .09 }, VOLUME = { 1, .8, .35 }, PITCH = { 1, 1.25, .8 }; // break, place, step
	static final float[][] bank = new float[KINDS * 3 * VAR][];
	static final List<Voice> voices = new ArrayList<>();
	static final Random RND = new Random();
	static float[] boom;
	static volatile MusicVoice musicVoice;
	static double walked;

	static final class Voice {
		final float[] s; final float v; int p;
		Voice(float[] s, float v) { this.s = s; this.v = v; }
	}

	static byte kind(byte b) {
		return switch (b) {
			case DIRT, CLAY, GRAVEL, SNOW -> 1;
			case GRASS, LEAVES, MOSS, RED_LEAVES, ORANGE_LEAVES, YELLOW_LEAVES, AUTUMN_GRASS -> 2;
			case OAK_LOG, OAK_PLANKS, BIRCH_LOG, BIRCH_PLANKS -> 3;
			case ICE, TOPAZ, EMERALD, RUBY, SAPPHIRE, AMETHYST, TANZANITE, RHODONITE, DIAMOND, QUARTZ -> 4;
			case SAND, ASH -> 5;
			case IRON, COPPER, GOLD -> 6;
			case MAGMA, GLASS, OBSIDIAN -> 7;
			default -> 0;
		};
	}

	static float[] make(double[] k, double len, double pitch, long seed) {
		int n = (int) (RATE * len);
		float[] s = new float[n];
		Random r = new Random(seed);
		double lp = k[2], gain = Math.sqrt((2 - lp) / lp) * 0.5, f = k[0] * pitch, lo = 0;
		for (int i = 0; i < n; i++) {
			double t = i / (double) RATE, env = Math.exp(-t * k[3]) * (1 - i / (double) n) * Math.min(1, i / 40.0);
			lo += lp * (r.nextDouble() * 2 - 1 - lo);
			double tone = f > 0 ? Math.sin(6.2832 * f * t) + 0.4 * Math.sin(6.2832 * f * 2.76 * t) : 0;
			s[i] = (float) ((lo * gain * (1 - k[1]) + tone * k[1] * 0.6) * env);
		}
		return s;
	}

	static void init() {
		for (int k = 0; k < KINDS; k++)
			for (int a = 0; a < 3; a++)
				for (int v = 0; v < VAR; v++)
					bank[(k * 3 + a) * VAR + v] = make(KIND[k], LEN[a] * (k == 4 || k == 6 ? 1.8 : 1), PITCH[a] * (0.88 + 0.12 * v), k * 100 + a * 10 + v);
		boom = make(new double[] { 45, .45, .06, 3.5 }, 1.2, 1, 0);
		hurt = makeHurt();
		Thread t = new Thread(Nexus::mixer, "nexus-audio");
		t.setDaemon(true);
		t.start();
		Thread music = new Thread(Nexus::musicLoop, "nexus-bytebeat");
		music.setDaemon(true);
		music.setPriority(1);
		music.start();
	}

	static final int BB_MAX_SECONDS = 180; // Let each bytebeat track develop for three minutes before fading out.
	static final int BB_FADE_IN_SECONDS = 5;

	static final String FIRST_TRACK = "arpeggiator fun";
	static final double RARE_CHANCE = 0.1; // chance a pick comes from the rare tracks

	static final String[][] BYTEBEAT = { // name, author, rate, rare("1")
			{ "Useless1", "Decent-Manager-6169", "35280", "0" },
			{ "e", "absolute197", "46000", "0" },
			{ "qai", "lhphr", "44100", "0" },
			{ "ÐiskΩtroÑ", "lhphr", "9930", "0" },
			{ "Steady On Tim, It's Only A Budget Game", "Gasman", "44100", "0" },
			{ "Crystal Cave", "kOLbOSa_exe", "8000", "0" },
			{ "Phantasie für drei Blockflöten, Op. 256", "Algorias", "44100", "1" },
			{ "arpeggiator fun", "SArpnt", "44100", "0" },
			{ "Chase in the Forest", "SthephanShi", "44100", "0" },
			{ "echo_testing", "BaenHoHoHo", "32000", "1" },
			{ "Random Bytebeat Loop Song", "HypernovaHeathen", "48000", "1" }
	};

	static final int MUSIC_RATE_MIN = 1000, MUSIC_RATE_MAX = 100000, MUSIC_LEN_MIN = 10, MUSIC_LEN_MAX = 600;
	static final int MUSIC_MAX_SAMPLES = 24_000_000;
	static final Object MUSIC_LOCK = new Object();
	static final int[] musicRates = new int[BYTEBEAT.length]; // 0 = use the track's built-in rate
	static volatile String musicDefaultName = FIRST_TRACK, musicState = "Idle", musicNote = "";
	static volatile int musicSeconds = BB_MAX_SECONDS, musicSelected, musicRequest = -1, musicSeq;
	static volatile boolean musicPaused, musicStopped, musicUi;
	static String[] musicFields = { "", "" };
	static int musicFocus, musicCaret, musicAnchor, musicFieldsFor = -1;
	static final int MUSIC_W = 520, MUSIC_H = 300;

	static final class MusicVoice {
		final short[] samples;
		final int rate, loopSamples, fadeIn, fadeOut, extraLoop;
		long position; // output-rate frames
		MusicVoice(short[] samples, int loopSamples, int rate) {
			this.samples = samples; this.loopSamples = loopSamples; this.rate = rate;
			this.fadeIn = rate * BB_FADE_IN_SECONDS;
			this.extraLoop = 0; // Do not restart the track at its beginning just to fade it out.
			this.fadeOut = rate * 8; // Smooth eight-second fade at the end.
		}
		boolean finished() { return position * (long) rate / RATE >= (long) loopSamples + extraLoop; }
	}

	static float[] hurt;

	/** Short low "oof": falling sawtooth + a puff of low-passed noise, fast decay. */
	static float[] makeHurt() {
		int n = (int) (RATE * 0.30);
		float[] s = new float[n];
		Random r = new Random(77);
		double phase = 0, lo = 0;
		for (int i = 0; i < n; i++) {
			double t = i / (double) RATE;
			double f = Math.max(90, 260 - 480 * t);
			phase += f / RATE;
			double saw = (phase % 1.0) * 2 - 1;
			lo += 0.35 * (r.nextDouble() * 2 - 1 - lo);
			double env = Math.exp(-t * 9) * Math.min(1, i / 60.0);
			s[i] = (float) ((saw * 0.40 + lo * 0.45) * env);
		}
		return s;
	}

	static final ArrayList<Integer> bagRegular = new ArrayList<>(), bagRare = new ArrayList<>();
	static int lastTrack = -1;

	/** Shuffle bag: every track plays once before any repeats, and never twice in a row. */
	static void refill(ArrayList<Integer> bag, boolean rare, int exclude) {
		for (int i = 0; i < BYTEBEAT.length; i++)
			if ("1".equals(BYTEBEAT[i][3]) == rare && i != exclude) bag.add(i);
		Collections.shuffle(bag, RND);
		int n = bag.size();
		if (n > 1 && bag.getLast() == lastTrack) Collections.swap(bag, n - 1, 0);
	}

	static int draw(ArrayList<Integer> bag, boolean rare) {
		if (bag.isEmpty()) refill(bag, rare, -1);
		return bag.isEmpty() ? -1 : bag.removeLast();
	}

	static int trackNamed(String n) {
		for (int i = 0; i < BYTEBEAT.length; i++) if (BYTEBEAT[i][0].equals(n)) return i;
		return -1;
	}

	static int trackIndex() { final int i = trackNamed(musicDefaultName); return Math.max(i, 0); }
	static int clampRate(int r) { return Math.clamp(r, MUSIC_RATE_MIN, MUSIC_RATE_MAX); }
	static int musicRate(int i) { return musicRates[i] > 0 ? musicRates[i] : Integer.parseInt(BYTEBEAT[i][2]); }
	static int musicSampleCount(int rate) { return (int) Math.min((long) rate * musicSeconds, MUSIC_MAX_SAMPLES); }
	static String mmss(long s) { return (s / 60) + ":" + String.format(Locale.ROOT, "%02d", s % 60); }

	/** Shuffle bag, never the same track twice in a row (also after a manual pick). */
	static int nextTrack() {
		int pick = -1;
		if (lastTrack < 0) { pick = trackIndex(); refill(bagRegular, false, pick); }
		else if (RND.nextDouble() < RARE_CHANCE) pick = draw(bagRare, true);
		for (int tries = 0; (pick < 0 || pick == lastTrack) && tries < 4; tries++) pick = draw(bagRegular, false);
		return lastTrack = pick;
	}

	/** Start track idx now (cancels whatever is rendering or playing). */
	static void musicPlay(int idx) {
		synchronized (MUSIC_LOCK) {
			musicSelected = musicRequest = Math.floorMod(idx, BYTEBEAT.length);
			musicSeq++;
			musicStopped = false; musicPaused = false;
			musicVoice = null;
		}
	}

	static void musicStop() {
		synchronized (MUSIC_LOCK) { musicRequest = -1; musicSeq++; musicStopped = true; musicPaused = false; musicVoice = null; }
		musicState = "Stopped";
	}

	static void musicTogglePause() {
		if (musicStopped) { musicPlay(musicSelected); return; }
		if (musicVoice != null) musicPaused = !musicPaused;
	}

	static void musicStep(int d) { musicPlay(musicSelected + d); }

	static void musicLoop() {
		long nextStart = System.currentTimeMillis() + 60_000L;
		while (true) {
			try {
				if (!musicEnabled) { musicVoice = null; musicState = "Music is disabled"; Thread.sleep(500); continue; }
				final int seq, req; final boolean stopped;
				synchronized (MUSIC_LOCK) { seq = musicSeq; req = musicRequest; musicRequest = -1; stopped = musicStopped; }
				final boolean manual = req >= 0;
				if (!manual && stopped) { musicState = "Stopped"; Thread.sleep(100); continue; }
				final int idx;
				if (manual) { idx = req; lastTrack = idx; } else idx = nextTrack();
				musicSelected = idx;
				final String[] track = BYTEBEAT[idx];
				final int rate = musicRate(idx);
				musicState = manual ? "Rendering..." : "Preparing next track...";
				final short[] samples = renderBytebeat(track, musicSampleCount(rate), seq, !manual);
				if (samples == null) continue;                       // cancelled by a newer request
				if (!manual) {                                       // natural advance keeps the quiet gap
					musicState = "Next track starts soon";
					long wait;
					while ((wait = nextStart - System.currentTimeMillis()) > 0 && musicEnabled && seq == musicSeq)
						Thread.sleep(Math.min(wait, 250));
					if (!musicEnabled || seq != musicSeq) continue;
				}
				final MusicVoice mv = new MusicVoice(samples, samples.length, rate);
				synchronized (MUSIC_LOCK) { if (seq != musicSeq) continue; musicVoice = mv; musicPaused = false; }
				say("Now playing: " + track[0] + " by " + track[1]);
				musicState = "Playing";
				while (musicVoice == mv && !mv.finished() && musicEnabled && seq == musicSeq) Thread.sleep(100);
				if (musicVoice == mv) musicVoice = null;
				if (seq == musicSeq && musicEnabled) nextStart = System.currentTimeMillis() + 60_000L;
			} catch (InterruptedException _) {
				Thread.currentThread().interrupt(); return;
			} catch (Throwable e) {
				System.err.println("Bytebeat player error: " + e);
				musicVoice = null;
				try { Thread.sleep(5000); } catch (InterruptedException _) { Thread.currentThread().interrupt(); return; }
			}
		}
	}

	static short[] renderBytebeat(String[] track, int count, int seq, boolean throttle) {
		bbMark = 0;
		return renderBytebeatJava(track[0], count, seq, throttle);
	}

	private static long bbMark;

	static void bbThrottle(int factor) {
		final long now = System.nanoTime();
		if (bbMark != 0) LockSupport.parkNanos(Math.min((now - bbMark) * factor, 50_000_000L));
		bbMark = System.nanoTime();
	}

	static short[] renderBytebeatJava(String name, int count, int seq, boolean throttle) {
		short[] out = new short[count];
		final boolean needsDelay = "qai".equals(name), needsRev = "Useless1".equals(name);
		final double[] rev = needsRev ? new double[12288] : null;
		final double[] delay = needsDelay ? new double[120000] : null;
		int rp = 0;
		double[] echo = "echo_testing".equals(name) ? new double[12287] : null;
		double lg = .5;
		for (int i = 0; i < count; i++) {
			double v = 128;
			if ("e".equals(name)) {
				long ti = (long) (double) i;
				double x0 = eWave(ti);
				double x1 = eWave(ti - (((ti >> 9) & 255)));
				double x2 = eWave(ti - 12288L);
				double x3 = eWave(ti - 24888L);
				double noise = RND.nextDouble() * ((-ti >> 7) & 63);
				v = (x0 / 4.0 + x1 / 4.0 + x2 / 8.0 + x3 / 8.0 + noise + 32.0 * Math.sin(3.0 * Math.sqrt(ti % 16384L))) / 3.0 + 64.0;
			} else if ("Useless1".equals(name)) {
                String melody="12132210", scale="34567777";
				int ni=((int) (double) i >> 13) & 31;
				double pitch = (double) i * 3.5 * Math.pow(2.0, USELESS_NOTES[ni] / 12.0);
				int mi = ((int)(pitch / 32.0)) & 7;
				int si = (((int) (double) i >> 10) & 7);
				double r = (melody.charAt(mi) - '0') / (double)(scale.charAt(si) - '0');
				r += rev[rp];
				rev[rp] = r / 2.0;
				rp = (rp + 1) % rev.length;
				v = r * 96.0;
			} else if ("qai".equals(name)) {
				double q= (double) i /5000.0,k=(q/4)%1; int qi=(int)q; double c=(1+ ("7798".charAt((qi/16)&3)-'0'))/8.0;
				int ix=((int) (double) i)%30000; double w1=Math.sin(Math.PI*Math.sin((double) i /2.7/(qi%4+(qi/4&3)+1)*c));
				double w2=Math.sin(Math.PI*Math.sin((double) i /2.7/(16.0/("11022122".charAt(qi&7)-'0'))*c));
				double ss=22*w1+28*Math.asin(Math.clamp(w2, -1, 1))+delay[ix]; delay[ix]=ss/3+delay[(ix+15000)%delay.length]/4+delay[(ix+7500)%delay.length]/3;
				v=k*ss+28*Math.sin(20*Math.pow(Math.max(0,1000*k),.4)-1000*Math.pow(Math.max(0,1-k),(((int)(8*q))&32)))+128;
			} else if ("ÐiskΩtroÑ".equals(name)) {
				int ti=(int) (double) i, digit="0032".charAt((ti>>10)&3)-'0';
				int cond=((ti>>10)-((ti>>14)&1)+((((~ti>>12)&1)^((ti>>13)&1))==0?1:0))&1;
				int shift=(cond!=0)?14:10;
				int inner=(ti & (digit*ti)) | (ti>>5) | ((ti*6)&(ti>>shift)) | ((ti&20)!=0?1:(5+((3*ti>>9)&31)));
				int raw=(inner-(ti>>5))&255;
				double cs=Math.cos(99*(3+(ti>>10&4))/Math.pow((ti%4096)+1,.1));
				v=raw/2.0+64+32*cs*cs+(((~ti>>(7-(((ti>>12)&3)==0?1:0)))&12)*Math.pow(Math.cos((double) i * (double) i * (double) i),2));
			} else if ("Steady On Tim, It's Only A Budget Game".equals(name)) {
				double T= (double) i /5000.0; v=steady(T, i)/3+steady(T-3, i)/5;
				if (((int)T>>7)!=0) v += (((int)((double) i *Math.pow(2,(((int)T&4)!=0?((int)T&7)-1:0)/6.0-4))&63)*(197>>(int)T%8&1))+Math.random()*32*(1-(T+4)%8/8);
			} else if ("Crystal Cave".equals(name)) {
				v=(crystal(i)/1.5+crystal((double) i -3000)/2+crystal((double) i -6000)/3)+100;
			} else if (name.startsWith("Phantasie")) {
				double i2 = (double) i / 32768.0 - 2;
				v = phR(1, 0, i, i2) + phR(2, 0, i, i2) + phR(2, 1, i, i2);
			} else if ("echo_testing".equals(name)) {
				int ti = (int) (double) i;
				if (ti == 0) Arrays.fill(echo, 64);
				double q = ti * 8.0 / (4 + ((ti >> 15) & 3)) * (1 + ((ti >> 13) & 3));
				int c = (ti32(q) >> ((((ti >> 12) & 3) == 0) ? 1 : 0)) & 128;
				double x = (c * Math.pow(1.00009, (-ti) % 16384)) % 256 / 4.0;
				int k = ti % 12287;
				double cc = x % 256 + echo[k];
				echo[k] = cc * .8;
				v = cc * 2;
			} else if ("Random Bytebeat Loop Song".equals(name)) {
				int ti = (int) (double) i;
				double p = (double) i * Math.pow(1.125, RB_P.charAt((ti >> 15) & 15) - '0') / 8.0;
				double s = (double) i * Math.pow(1.25, RB_S.charAt((ti >> 14) & 63) - '0') * (RB_G.charAt((ti >> 11) & 63) - '0') / 32.0;
				v = (ti32(p) & 16) + (ti32(1.02 * p) & 16) + (ti32(1.51 * p) & 16) + (ti32(1.53 * p) & 16)
						+ (16 * Math.sin(p / 3) + 16 * Math.cos(p / 4))
						+ s % 16 + (1.5 * s) % 16 + (s / 2) % 16 + (s / 2 * 1.5) % 16
						+ RND.nextDouble() * ((((-ti) >> 6) & 31) + 1) * (((-ti) >> 11) & 1)
						+ RND.nextDouble() * ((((-ti) >> 8) & 31) + 1) * (((-ti) >> 13) & 1) + 32;
			} else if ("arpeggiator fun".equals(name)) {
				double b = (double) i / 441e3 * 16, q = b % .5;
				int s = (int) (b * 2) % 32, a = Math.abs(8 - (int) (b * 8) % 16);
				lg = 3.65 * lg * (1 - lg);
				int lead = (s == 6 && (int) ((b * 6) % 6) == 1) ? 85 : (s == 14 && q < .25) ? 78 : ARP_LEAD.charAt(s);
				v = Math.sin(q / (q / 100 + 3e-4)) * 40 * (((54878 & (1 << (s % 16))) == 0) ? 1 : 0)
						+ (lg - .5) * 70 * Math.max(0, 1 - ((b + 1) % 2) * .77)
						+ arpW(i, b, lead, s == 5 ? 1 : 0)
						+ arpW(i, b, ARP_BASS.charAt(s), 0)
						+ arpH(i, ARP_ARP.charAt(a % 4 + (s / 8) * 4) + 12 * -(a / 4)) * 27 + 99;
			} else if ("Chase in the Forest".equals(name)) {
				double T = (double) i / 5E3; int b = ti32(T) >> 7, k = ((b + 2) & 4) != 0 ? 4 : 8;
				double ch = chaseS(i, T, 2, 0, 0) + chaseS(i, T, 2, 0, 3) / 2;
				if (b != 0) ch += chaseS(i, T, 0, -2, 0);
				if (b > 1) ch += chaseS(i, T, 1, k / 4.0, 0) * (1 - T % 16 / 20);
				if (b > 2) ch += .4 * chaseN(T, 1E6) * (1 - (T + k / 2.0) % k / k);
				if (b > 3) {
					ch += ti32(64 / (T % k)) & 64;
					if ((ti32(T) & k) != 0) ch += .6 * chaseN(T, 330) * (1 - T % k / k);
				}
				v = ch;
			}
			if ((i & 0x7FFF) == 0x7FFF) { if (seq != musicSeq || !musicEnabled) return null; bbThrottle(throttle ? 2 : 1); }
			out[i]=(short)Math.round(normalizeBytebeat(v)*32767f);
		}
		return out;
	}

	static final double[] E_PITCH = { Math.pow(1.0596, 17), 1,
			Math.pow(1.0596, 12), Math.pow(1.0596, 10), Math.pow(1.0596, 17),
			1.0596, Math.pow(1.0596, 13), Math.pow(1.0596, 12) };

	static double eWave(long t) {
		int row = (int)(1L & (t >> 17));
		int col = (int)(3L & (t >> 13));
		int pitchIndex = row * 4 + col;
		int gate = ((int)(1.22 * t * E_PITCH[pitchIndex])) & 128;
		int envelope = (int)((-t >> 8) & 31);
		return gate * envelope / 16.0;
	}

	private static final int[] STEADY_NOTES = { -1, 4, 7 };
	static final int[] USELESS_NOTES = {-8,-5,2,4,7,14,7,4,2,-5,-8,-5,2,4,7,14,-10,-6,1,2,6,13,6,2,1,-6,-10,-6,1,2,6,13};

	static double steady(double T, double t) {
		int ti = (int) T; double b = Math.abs((ti & 31) - 16);
		double K = 1 + ((1 - ((ti >> 5) & 3)) % 2 - 1) / 6.0;
		int n = Math.floorMod((int) (T * 4 % 3), 3);
		double first = (int) (t * Math.pow(2, STEADY_NOTES[n] / 12.0 + K)) & 128;
		first *= ((ti >> 8) != 0 ? 12 - T % 12 : 0) / 12.0;
		int divisor = ((ti >> 9) != 0 ? 4 : 5);
		int table = (5514 >> ((int) (b % divisor) * 4)) & 15;
		double second = (int) (t * Math.pow(2, K + (int) (b / 5) - table / 12.0)) & 128;
		return first + second;
	}

	static double crystal(double t) {
		int ti=(int)t; double den=(((ti>>10&3)^(ti>>13&6)|(ti>>12&7))+2);
		return Math.cbrt(Math.cos(t/den))*(32-(ti>>6)&31)+32;
	}

	static int ti32(double x) { return (int) (long) x; } // JS ToInt32 (NaN -> 0)
	static double bbTri(double x) { return Math.abs(x % 2 - 1); }

	// --- Phantasie für drei Blockflöten ---
	static final String PH_NOTES = "66DAD0035655ACD";
	static double phS(int A, int B, int C, double i) {
		int idx = (A + 6 * (i > 58 - C ? 1 : 0)) * ((int) i | B) % 15;
		return idx < 0 ? Double.NaN : Character.digit(PH_NOTES.charAt(idx), 16); // JS: undefined -> NaN
	}
	static double phR(int A, int B, double t, double i) {
		int C = A + B;
		double d = phS(A, B, C, i + 1), V = bbTri(i * 4);
		double r1 = bbTri(t / 50 / C * Math.pow(1.06, d)) * 30 * C;
		double r2 = bbTri(t / 50 / C * Math.pow(1.06, d + .1)) * 30 * C;
		double gate = i / 9 > 6 - 3 * A + B ? 1 : 0;
		double same = d == phS(A, B, C, i) ? 1 : 0, same2 = d == phS(A, B, C, i + 2) ? 1 : 0;
		double m = Math.min(Math.max(Math.max(i % 1, same), .7 - bbTri(i * 8)), 8 - i % 1 * 8 + same2);
		return (r1 * V + r2 * (1 - V)) * gate * m;
	}

	// --- Random Bytebeat Loop Song ---
	static final String RB_P = "5533224412321423";
	static final String RB_S = "4323432343234323432343234323432365456545654565456545654565456545";
	static final String RB_G = "1010110010101100101011001010110010001010100010101000101010001010";

	// --- arpeggiator fun ---
	static final String ARP_LEAD = "SSSSSSSQOOONNOLJLLLLLNLJIIIGGGGG", ARP_BASS = "@@@@@@BCEEECCBCCEEEEECEEBBB@@@@@", ARP_ARP = "pnkgrnkipmigpnkg";
	static double arpH(double t, double x) { return (t / 2210.0 * Math.pow(2, (x - 36) / 12.0)) % 1; }
	static double arpW(double t, double b, double x, double y) { return (arpH(t, x) - Math.sin(y * 2 + b * Math.PI) / 8 > .5 ? 1 : 0) * 30; }

	// --- Chase in the Forest ---
	static double chaseS(double t, double T, int s, double p, double d) {
		int idx = (int) ((T - d) / s % 3); // s == 0 gives NaN -> 0, like JS |0
		if (idx < 0) return 0;               // JS: undefined -> NaN -> &128 == 0
		int dig = "023".charAt(idx) - '0';
		double e = p + dig / 12.0 + ((1 - ((ti32(T) >> 5) & 3)) % 2 + 1) / 4.0;
		return (ti32(t * Math.pow(2, e)) & 128) / 3.0;
	}
	static int chaseN(double T, double p) { return ti32(1E5 * Math.sin(ti32(T * p))) & 64; }

	static float normalizeBytebeat(double value) {
		if (Double.isNaN(value) || Double.isInfinite(value)) value = 128;
		value %= 256; if (value < 0) value += 256;
		return (float) ((value - 128) / 128.0);
	}

	private static void mixer() {
		try {
			AudioFormat fmt = new AudioFormat(RATE, 16, 1, true, false);
			SourceDataLine line = AudioSystem.getSourceDataLine(fmt);
			line.open(fmt, 2048);
			line.start();
			byte[] out = new byte[1024];
			float[] mix = new float[512];
			while (true) {
				Arrays.fill(mix, 0);
				synchronized (voices) {
					for (Iterator<Voice> it = voices.iterator(); it.hasNext();) {
						Voice v = it.next();
						int n = Math.min(512, v.s.length - v.p);
						for (int i = 0; i < n; i++)
							mix[i] += v.s[v.p + i] * v.v;
						if ((v.p += n) >= v.s.length)
							it.remove();
					}
				}
				MusicVoice mv = musicVoice;
				if (mv != null && musicEnabled && !musicPaused) {
					for (int i = 0; i < 512; i++) {
						long p = mv.position;
						double sourcePos = p * (double) mv.rate / RATE;
						long phase = (long) Math.floor(sourcePos);
						long local = phase < mv.loopSamples ? phase : phase % mv.loopSamples;
						int at = (int) Math.min(mv.loopSamples - 1L, local);
						int next = at + 1 < mv.loopSamples ? at + 1 : 0;
						double frac = sourcePos - Math.floor(sourcePos);
						float sample = (float) ((mv.samples[at] * (1 - frac) + mv.samples[next] * frac) / 32768.0);
						long end = (long) mv.loopSamples + mv.extraLoop;
						double musicPos = p * (double) mv.rate / RATE;
						double fin = Math.min(1, musicPos / mv.fadeIn);
						double gain = fin * fin * (3 - 2 * fin); // smoothstep
						if (musicPos >= end - mv.fadeOut) gain *= Math.max(0, (end - musicPos) / (double) mv.fadeOut);
						mix[i] += sample * (float) (gain * 0.40 * musicVolume);
						mv.position++;
						if (mv.finished()) { musicVoice = null; break; }
					}
				}
				for (int i = 0; i < 512; i++) {
					int s = (int) (Math.clamp(mix[i], -1, 1) * 32000);
					out[2 * i] = (byte) s;
					out[2 * i + 1] = (byte) (s >> 8);
				}
				line.write(out, 0, out.length); // blocks, which paces the loop
			}
		} catch (Exception e) {
			System.err.println("Nexus audio mixer could not open/play audio: " + e);
			e.printStackTrace();
			sound = false;
			musicEnabled = false;
		}
	}

	static void play(float[] s, double vol) {
		if (vol * soundVolume < 0.01)
			return;
		synchronized (voices) {
			if (voices.size() < 24)
				voices.add(new Voice(s, (float) (vol * soundVolume)));
		}
	}

	private static double dist(long bx, long by, long bz) {
		double dx = (bx - x.getIntegerPart()) + (0.5 - x.getFractionalPart());
		double dy = (by - y.getIntegerPart()) + (0.5 - y.getFractionalPart());
		double dz = (bz - z.getIntegerPart()) + (0.5 - z.getFractionalPart());
		return Math.sqrt(dx * dx + dy * dy + dz * dz);
	}

	/** action: 0 break, 1 place, 2 step */
	static void block(byte id, int action, long bx, long by, long bz) {
		if (id == AIR || !sound)
			return;
		play(bank[(kind(id) * 3 + action) * VAR + RND.nextInt(VAR)], soundGain(id) * 2 * VOLUME[action] * 0.5 / (1 + dist(bx, by, bz) * 0.1));
	}

	static void boom(long bx, long by, long bz) {
		play(boom, 2 / (1 + dist(bx, by, bz) * 0.05));
	}

	static void step(byte below, double moved) {
		if (below == AIR)
			return;
		walked += moved;
		if (walked > 1.8) {
			walked = 0;
			block(below, 2, floorOf(x), floorOf(y) + 1, floorOf(z));
		}
	}

	/** Per-material loudness multiplier. */
	static double soundGain(byte id) {
		return kind(id) == 3 ? 2.0 : 1.0; // wood is louder
	}

	// ------------------------------------------------------------------ main loop

	private void run() {
		try {
			initMenuView();
			center();
			textures();
			init();
			startWorkers();
			long start = System.nanoTime();

			while (true) {
				long frameStart = System.nanoTime();
				if (toggleFullscreenRequested) {
					toggleFullscreenRequested = false;
					try {
						SwingUtilities.invokeAndWait(Nexus::toggleFullscreen);
					} catch (Exception e) {
						e.printStackTrace();
					}
				}
				boolean idle = computeIdle();
				if (idle != titleIdle) {
					titleIdle = idle;
					final String t = idle ? "Bitwise Nexus " + VERSION + " - Inactive!" : "Bitwise Nexus " + VERSION;
					SwingUtilities.invokeLater(() -> frame.setTitle(t));
				}
				if (idle) {
					try { Thread.sleep(200); } catch (InterruptedException _) { Thread.currentThread().interrupt(); }
				}
				drainTasks();

				long autosaveNow = System.currentTimeMillis();
				// The title-screen preview reuses the renderer/camera, but it is not a playable
				// world. Never let its forced preview coordinates overwrite a saved world.
				if (!mainMenu && persistentStorage && activeSaveFile != null && autosaveDue(autosaveNow)) {
					requestedSaveFile = activeSaveFile;
					saveRequested = true;
					lastPersistentSave = autosaveNow;
				}
				if (saveRequested && !saveInProgress.get()) {
					File requested = requestedSaveFile != null ? requestedSaveFile : activeSaveFile;
					if (requested != null) {
						saveRequested = false;
						doSave(requested);
					}
				}

				if (paused || dialogOpen) {
					sigValid = false;
					start = System.nanoTime();
					if (musicUi) repaint();
					try { Thread.sleep(80); } catch (InterruptedException _) { Thread.currentThread().interrupt(); }
					continue;
				}

				if (mainMenu) {
					// Render the title-screen preview at 60 FPS.
					long nowNs = System.nanoTime();
					if (nowNs - lastMenuFrameNs < 16_666_667L) {
						try {
							Thread.sleep(16);
						} catch (InterruptedException _) {
							Thread.currentThread().interrupt();
						}
						continue;
					}

					long elapsedNs = lastMenuFrameNs == 0L ? 0L : nowNs - lastMenuFrameNs;
					lastMenuFrameNs = nowNs;
					mainMenuPosition(false, false);
					double deltaSeconds = Math.min(elapsedNs / 1E9, 0.1);
					yaw += 0.1 * deltaSeconds;
				}

				if (lock && focus && System.currentTimeMillis() - focusTime >= 200)
					lock = false;

				ensureChunks();
				cleanupOldChunks();
				if (worldLoading) {
					if (world.chunk(chunkOf(x), chunkOf(y), chunkOf(z)) != World.UNLOADED) {
						if (worldLoadReadyAt == 0L) worldLoadReadyAt = System.currentTimeMillis() + 300L;
						if (System.currentTimeMillis() >= worldLoadReadyAt) {
							worldLoading = false;
							worldLoadReadyAt = 0L;
							prevX.set(x); prevY.set(y); prevZ.set(z);
						}
					} else worldLoadReadyAt = 0L;
				}
				if (needGround) {
					needGround = false;
					if (!mainMenu) {
						groundY(floorOf(x), floorOf(z));
						velX = velY = velZ = 0;
					}
				}
				if (update) {
					update = false;
					update();
				}
				updateHotbar();
				handleKeys();
				yaw += lookDx.sumThenReset() * sensitivity;
				pitch -= lookDy.sumThenReset() * sensitivity;

				if (pitch <= -Math.PI / 2)
					pitch = -Math.PI / 2;
				if (pitch >= Math.PI / 2)
					pitch = Math.PI / 2;

				sinYaw = Math.sin(yaw);
				cosYaw = Math.cos(yaw);
				sinPitch = Math.sin(pitch);
				cosPitch = Math.cos(pitch);
				updateSky();
				start = runTicks(start);
				updateView();
				updateCaveMix();
				updateCaveFog();

				final boolean reuse = sceneUnchanged();
				if (!reuse) {
					newHoverY = NO_POS;
					Render.prepare();
					renderFrame();
					Particles.render();
					hoveredX = newHoverX;
					hoveredY = newHoverY;
					hoveredZ = newHoverZ;
					dirX = newDirX;
					dirY = newDirY;
					dirZ = newDirZ;
					swapBuffers();
				}
				repaint();
				frames++;
				long frameTime = System.currentTimeMillis();
				if (frameTime - fpsTime >= 1000) {
					fps = frames;
					frames = 0;
					fpsTime = frameTime;
				}
				limitFrame(frameStart);
			}
		} catch (HeadlessException e) {
			e.printStackTrace();
		}
	}

	static double[] rgb(int c) { return new double[] { (c >> 16 & 0xFF) / 255.0, (c >> 8 & 0xFF) / 255.0, (c & 0xFF) / 255.0 }; }

	static void lerp(double[] a, double[] b, double t, double[] out) {
		for (int i = 0; i < 3; i++) out[i] = a[i] + (b[i] - a[i]) * t;
	}

	private static void updateSky() {
		light[1] = Math.sin(-time / 6000.0);
		light[2] = Math.cos(-time / 6000.0);
		if (light[1] < 0) {
			lerp(SUN_LOW, SUN_DAY, -light[1], sunColor);
			lerp(AMB_LOW, AMB_DAY, -light[1], ambColor);
			lerp(SKY_LOW, SKY_DAY, -light[1], skyColor);
		} else {
			lerp(SUN_LOW, SUN_NIGHT, light[1], sunColor);
			lerp(AMB_LOW, AMB_NIGHT, light[1], ambColor);
			lerp(SKY_LOW, SKY_NIGHT, light[1], skyColor);
		}
	}

	private static void drainTasks() {
		Runnable t;
		while ((t = tasks.poll()) != null) {
			try { t.run(); } catch (Throwable e) { e.printStackTrace(); }
		}
	}

	record Background(String name, SplitDecimal x, SplitDecimal y, SplitDecimal z, double yaw, double pitch, int dist, double amp) { }
	static volatile List<Background> backgrounds = defaultBackgrounds();
	static volatile int backgroundIndex = 0;
	static final String SETTINGS_FILE = "settings.txt";

	static List<Background> defaultBackgrounds() { // y is the internal value (+y is down)
		return List.of(
				new Background("Default", new SplitDecimal(-500), new SplitDecimal(-30), new SplitDecimal(-22000), 0.5, -0.2, 768, 1),
				new Background("Old", new SplitDecimal(15493), new SplitDecimal(96), new SplitDecimal(17236), 1.2, -2.0 / 3.0, 368, 1),
				new Background("Mountains", new SplitDecimal(-180), new SplitDecimal(-130), new SplitDecimal(-50), 2.0, 0.0, 1024, 1));
	}

	static Background currentBackground() {
		final List<Background> l = backgrounds;
		return l.get(Math.floorMod(backgroundIndex, l.size()));
	}

	private static Path settingsFile() { return sharedWorldsPath().resolve(SETTINGS_FILE); }

	/** name|x|y|z|yaw|pitch|renderDistance|amplitude */
	private static Background parseBackground(String v) {
		try {
			final String[] p = v.split("\\|", -1);
			if (p.length != 8) return null;
			final String name = p[0].strip();
			if (name.isEmpty()) return null;
			final SplitDecimal bx = parseCoord(p[1]), bz = parseCoord(p[3]), by = new SplitDecimal();
			parseCoord(p[2]).negate(by);
			final double yw = Double.parseDouble(p[4].strip()), pt = Double.parseDouble(p[5].strip());
			if (!Double.isFinite(yw) || !Double.isFinite(pt)) return null;
			final double amp = Double.parseDouble(p[7].strip());
			return new Background(name, bx, by, bz, yw, pt, Integer.parseInt(p[6].strip()), amp);
		} catch (RuntimeException _) { return null; }
	}

	private static String formatBackground(Background b) {
		return b.name().replace('|', '/') + "|" + coordStr(b.x(), false) + "|" + coordStr(b.y(), true) + "|" + coordStr(b.z(), false)
				+ "|" + b.yaw() + "|" + b.pitch() + "|" + b.dist() + "|" + b.amp();
	}

	static void loadSettings() {
		List<Background> list = new ArrayList<>();
		String selected = null;
		final Path f = settingsFile();
		final boolean existed = Files.isRegularFile(f);
		if (existed) {
			try {
				for (String raw : Files.readAllLines(f)) {
					final String line = raw.strip();
					if (line.isEmpty() || line.startsWith("#")) continue;
					final int eq = line.indexOf('=');
					if (eq < 0) continue;
					final String k = line.substring(0, eq).strip().toLowerCase(Locale.ROOT), v = line.substring(eq + 1).strip();
					switch (k) {
						case "selected" -> selected = v;
						case "bg" -> { final Background b = parseBackground(v); if (b != null) list.add(b); }
						case "default_track" -> musicDefaultName = v;
						case "track_length" -> { try { musicSeconds = Math.clamp(Integer.parseInt(v), MUSIC_LEN_MIN, MUSIC_LEN_MAX); } catch (NumberFormatException _) { } }
						case "rate" -> {
							final int bar = v.lastIndexOf('|'), ti = bar > 0 ? trackNamed(v.substring(0, bar).strip()) : -1;
							if (ti >= 0) try { musicRates[ti] = clampRate(Integer.parseInt(v.substring(bar + 1).strip())); } catch (NumberFormatException _) { }
						}
						default -> { }
					}
				}
			} catch (IOException e) { System.err.println("Could not read settings.txt: " + e); }
		}
		if (list.isEmpty()) list = new ArrayList<>(defaultBackgrounds());
		int idx = 0;
		for (int i = 0; i < list.size(); i++) if (list.get(i).name().equalsIgnoreCase(selected)) idx = i;
		backgrounds = List.copyOf(list);
		backgroundIndex = idx;
		if (trackNamed(musicDefaultName) < 0) musicDefaultName = FIRST_TRACK;
		musicSelected = trackIndex();
		if (!existed) saveSettings();
	}

	static void saveSettings() {
		try {
			Files.createDirectories(sharedWorldsPath());
			final StringBuilder sb = new StringBuilder();
			sb.append("# Bitwise Nexus background settings\n");
			sb.append("# bg=<name>|<x>|<y>|<z>|<yaw>|<pitch>|<render distance>|<amplitude>\n");
			sb.append("selected=").append(currentBackground().name()).append('\n');
			for (Background b : backgrounds) sb.append("bg=").append(formatBackground(b)).append('\n');
			sb.append("# Bytebeat player: default track, track length in seconds, per-track sample rate overrides\n");
			sb.append("default_track=").append(musicDefaultName).append('\n');
			sb.append("track_length=").append(musicSeconds).append('\n');
			for (int i = 0; i < BYTEBEAT.length; i++)
				if (musicRates[i] > 0) sb.append("rate=").append(BYTEBEAT[i][0].replace('|', '/')).append('|').append(musicRates[i]).append('\n');
			Files.writeString(settingsFile(), sb);
		} catch (IOException e) { say("Could not save settings.txt: " + e.getMessage()); }
	}

	/** Next background: saved immediately, and the title-screen camera jumps there at once. In-game it only saves. */
	static void cycleBackground() {
		backgroundIndex = (backgroundIndex + 1) % backgrounds.size();
		saveSettings();
		if (mainMenu) tasks.add(Nexus::applyBackgroundNow);
	}

	private static void applyBackgroundNow() {
		mainMenuPosition(true, true);
		prevX.set(x); prevY.set(y); prevZ.set(z);
		reloadChunks(false);
	}

	private static synchronized void mainMenuPosition(boolean resetYaw, boolean resetDist) {
		if (!mainMenu) return;
		final Background b = currentBackground();
		fly = true;
		velX = velY = velZ = 0;
		x.set(b.x()); y.set(b.y()); z.set(b.z());
		pitch = b.pitch();
		amp = b.amp();
		if (resetYaw) yaw = b.yaw();
		if (resetDist) setDist(b.dist());
	}

	static boolean computeIdle() {
		long now = System.currentTimeMillis();
		if (mouseButtonsDown > 0) activity = now;
		synchronized (input) { if (!input.isEmpty()) activity = now; }
		if (mainMenu) { activity = now; return minimized; }
		return minimized || now - activity > 15000;
	}

	private void takeScreenshot() {
		try {
			Path dir = Path.of("screenshots"); Files.createDirectories(dir);
			String stamp = new SimpleDateFormat("yyyyMMdd-HHmmss").format(new Date());
			Path file = dir.resolve("Nexus-" + stamp + ".png");
			BufferedImage shot = new BufferedImage(width, height, 1);
			Graphics2D sg = shot.createGraphics(); paint(sg); sg.dispose();
			ImageIO.write(shot, "png", file.toFile()); say("Screenshot saved: " + file);
		} catch (Exception ex) { say("Screenshot failed: " + ex.getMessage()); }
	}

	private static void updateHotbar() {
		if (survival && reach != 5) reach = 5; // block reach is not adjustable in survival
		byte[] want = survival ? invId[page % INV_PAGES] : (xor ? XOR_PAGE : PAGES[page]);
		if (hotbar != want)
			hotbar = want;
		if (heldBlock >= want.length || heldBlock < 0)
			heldBlock = 0;
	}

	private static void toggleDebugHud() {
		if (controlsUIEnabled) { controlsUIEnabled = false; option = 0; guiEnabled = true; } // F4 screen -> F3 goes straight to the debug HUD
		else guiEnabled = !guiEnabled;
	}

	private static void handleKeys() {
		if (fire(KeyEvent.VK_F1, 200)) hideEverything = !hideEverything;
		if (fire(KeyEvent.VK_F3, 200)) toggleDebugHud();
		if (fire(KeyEvent.VK_F4, 200)) { controlsUIEnabled = !controlsUIEnabled; option = (byte)(controlsUIEnabled ? 2 : 0); }
		if (key(KeyEvent.VK_T))
			yaw = pitch = 0;
		if ((survival || !xor) && fire(KeyEvent.VK_E, 200)) page = (page + 1) % pageCount();
		if ((survival || !xor) && fire(KeyEvent.VK_Q, 200)) page = (page + pageCount() - 1) % pageCount();

		byte[] hb = hotbar;
		for (byte i = 0; i < hb.length; i++) {
			if (key(KeyEvent.VK_1 + i)) { heldBlock = i; break; }
		}

		if (fire(KeyEvent.VK_F6, 200)) vSync = !vSync;
		if (fire(KeyEvent.VK_F7, 500)) fill = true;
		if (fill && fire(KeyEvent.VK_C, 250)) { copyMode = !copyMode; if (copyMode) replaceMode = false; }
		if (fill && fire(KeyEvent.VK_R, 250)) { replaceMode = !replaceMode; if (replaceMode) copyMode = false; }
		if (fire(KeyEvent.VK_F8, 500)) executeFill();
		if (key(KeyEvent.VK_F9) && fire(KeyEvent.VK_0, 250)) toggleGamemode();
		if (fire(KeyEvent.VK_F12, 300)) { gpuEnabled = !gpuEnabled; if (gpuEnabled) GpuTracer.retry(); say("GPU renderer " + (gpuEnabled ? "enabled" : "disabled")); }
		if (!survival && fire(KeyEvent.VK_F, 200)) fly = !fly;
		if (key(KeyEvent.VK_G)) outline();
		if (!survival && fire(KeyEvent.VK_N, 250)) {
			locTarget = (locTarget + 1) % LOC_NAMES.length;
			say("Locate: " + LOC_NAMES[locTarget] + " (B to teleport)");
		}
		if (!survival && fire(KeyEvent.VK_B, 500)) locate(locTarget);
	}

	/** Flips creative <-> survival in place (inventory and upgrades are kept). */
	static void toggleGamemode() {
		dead = false; deathConfirm = false; leftDown = false; page = 0; heldBlock = 0;
		resetBreak();
		if (survival) { survival = false; say("Gamemode set to Creative"); }
		else {
			survival = true; fly = false;
			health = Activator.maxHealth(); lastDamageMs = System.currentTimeMillis();
			say("Gamemode set to Survival");
		}
	}

	// ---- persistent render threads (no per-frame futures) ----
	static void startWorkers() {
		for (final Render w : workers) {
			final Semaphore s = new Semaphore(0);
			w.go = s;
			Thread t = new Thread(() -> {
				while (true) {
					s.acquireUninterruptibly();
					try { w.call(); } catch (Throwable e) { e.printStackTrace(); }
					finally { finished.release(); }
				}
			}, "nexus-render-" + workers.indexOf(w));
			t.setDaemon(true);
			// Slightly favour the main loop and Swing EDT over background pixel work.
			t.setPriority(Thread.NORM_PRIORITY - 1);
			t.start();
		}
	}

	static final Render mainRender = new Render(); // renders on the main thread while the workers run

	static void renderFrame() {
		final int mode = GpuTracer.frame();
		Render.gpuActive = mode == 1;
		if (mode == 2) return; // GPU wrote final pixels and depth: no CPU shading pass at all
		final int active = Math.clamp(Render.tilesTotal, 1, workers.size());
		for (int i = 0; i < active; i++) workers.get(i).go.release();
		try { mainRender.call(); } catch (Throwable e) { e.printStackTrace(); }
		finished.acquireUninterruptibly(active);
	}

	// ---- skip rendering when nothing visible changed ----
	private static long lastSig, lastSigTime;
	private static boolean sigValid;
	static boolean shadowRetry;
	private static int shadowRetryStream = -1;

	private static long sigMix(long h, long v) { h = (h ^ v) * 0x9E3779B97F4A7C15L; return h ^ (h >>> 31); }

	private static boolean sceneUnchanged() {
		if (Render.warmIncomplete || Particles.count != 0) { sigValid = false; return false; }
		if (Render.shadowProvisional) {
			Render.shadowProvisional = false;
			shadowRetry = true;
		}
		if (shadowRetry && jobs.isEmpty() && featureQueue.isEmpty() && streamVer != shadowRetryStream) {
			shadowRetry = false;
			shadowRetryStream = streamVer;
			worldVer++;
			sigValid = false;
			return false;
		}
		// Catch-up: the render caches only learn about streaming changes inside prepare(), throttled to 500 ms.
		if (Render.effStream != streamVer && System.currentTimeMillis() - Render.lastStreamTick >= 500) {
			sigValid = false;
			return false;
		}
		long h = 7;
		h = sigMix(h, viewX.hashCode()); h = sigMix(h, viewY.hashCode()); h = sigMix(h, viewZ.hashCode());
		h = sigMix(h, Double.doubleToLongBits(yaw)); h = sigMix(h, Double.doubleToLongBits(pitch));
		h = sigMix(h, Double.doubleToLongBits(focal));
		h = sigMix(h, width * 65536L + height); h = sigMix(h, detail); h = sigMix(h, dist); h = sigMix(h, reach);
		h = sigMix(h, ((long) worldVer << 32) ^ streamVer);
		h = sigMix(h, ((long) lightVer << 8) ^ blockLightDensity);
		h = sigMix(h, lightQ | (classic ? 4 : 0) | (xor ? 8 : 0) | (display ? 32 : 0) | (hideEverything ? 64 : 0) | (caves ? 128 : 0) | (terrain3D ? 256 : 0) | (blockLightingEnabled ? 512 : 0) | (gpuEnabled ? 1024 : 0));
		h = sigMix(h, Double.doubleToLongBits(AO_STRENGTH));
		h = sigMix(h, Double.doubleToLongBits(red)); h = sigMix(h, Double.doubleToLongBits(green)); h = sigMix(h, Double.doubleToLongBits(blue));
		h = sigMix(h, Math.round(caveMix * 1000));
		h = sigMix(h, breakStage + 1L); h = sigMix(h, breakX ^ (breakY * 31) ^ (breakZ * 131));
		boolean same = sigValid && h == lastSig && Math.abs(time - lastSigTime) < 10;
		if (!same) { lastSig = h; lastSigTime = time; sigValid = true; }
		return same;
	}

	// ------------------------------------------------------------------ physics

	private static void tick(long now) {
		if (worldLoading) return; // hold everything (including a freshly loaded velocity) until the world is ready
		if (!freezeTime) time++;
		if (survival) fly = false;
		double tau = Math.PI * 2;
		yaw = (yaw % tau + tau) % tau;
		if (sprintRequest) {
			sprintRequest = false;
			if (key(KeyEvent.VK_W))
				sprint = true;
		}
		if (!key(KeyEvent.VK_W))
			sprint = false;
		double speed = fly ? flight : (sprint ? 0.03 : 0.02);
		double inputX = (b2i(key(KeyEvent.VK_D)) - b2i(key(KeyEvent.VK_A))) * speed;
		double inputZ = (b2i(key(KeyEvent.VK_W)) - b2i(key(KeyEvent.VK_S))) * speed;
		if (inputX != 0 || inputZ != 0 || key(KeyEvent.VK_W) || key(KeyEvent.VK_S) || key(KeyEvent.VK_A) || key(KeyEvent.VK_D))
			activity = now;
		if (key(KeyEvent.VK_UP))
			pitch += 0.02;
		if (key(KeyEvent.VK_DOWN))
			pitch -= 0.02;
		if (key(KeyEvent.VK_LEFT))
			yaw -= 0.02;
		if (key(KeyEvent.VK_RIGHT))
			yaw += 0.02;
		if (pitch <= -Math.PI / 2)
			pitch = -Math.PI / 2;
		if (pitch >= Math.PI / 2)
			pitch = Math.PI / 2;

		if (world.chunk(chunkOf(x), chunkOf(y), chunkOf(z)) == World.UNLOADED) {
			velX = velY = velZ = 0; // wait for the chunk under to arrive
			return;
		}
		velX *= 0.5; velZ *= 0.5;
		velX += sinYaw * inputZ + cosYaw * inputX;
		velZ += cosYaw * inputZ - sinYaw * inputX;
		velX += kbX; velZ += kbZ;
		if (!fly) {
			velY += 0.003;
		} else {
			velY = 0;
			velY += kbY;
			if (key(KeyEvent.VK_SHIFT))
				velY += flight;
			if (key(KeyEvent.VK_SPACE))
				velY -= flight;
		}

		long by = blockAt(y, 1.5);
		long centerX = blockAt(x, 0);
		long centerZ = blockAt(z, 0);
		byte below = getBlock(centerX, by, centerZ);
		if (below == AIR) {
			for (int dx = -1; dx <= 1 && below == AIR; dx++) {
				for (int dz = -1; dz <= 1 && below == AIR; dz++) {
					byte candidate = getBlock(blockAt(x, dx * 0.3), by, blockAt(z, dz * 0.3));
					if (candidate != AIR) below = candidate;
				}
			}
		}
		if (below == ICE) {
			velX *= 1.27;
			velZ *= 1.27;
		} else if (below == SAND) {
			velX *= 0.79;
			velZ *= 0.79;
		}

		double hitX = 0, hitY = 0, hitZ = 0;
		final boolean wasStuck = collides();
		if (wasStuck) {
			// Embedded by something external (teleport, generation...): carve free, don't move.
			for (byte collider = 0; collider < 12; collider++) {
				long mx = blockAt(x, (collider & 1) * 0.6 - 0.3);
				long my = blockAt(y, ((collider >> 2) - 1) * 0.8 + 0.65);
				long mz = blockAt(z, (collider >> 1 & 1) * 0.6 - 0.3);
				setBlock(mx, my, mz, AIR);
			}
		} else {
			for (byte axis = 0; axis < 3; axis++) {
				final double dX = velX * ((axis + AXIS_Y) % 3 / 2);
				final double dY = velY * ((axis + AXIS_X) % 3 / 2);
				final double dZ = velZ * ((axis + AXIS_Z) % 3 / 2);
				if (dX == 0 && dY == 0 && dZ == 0)
					continue;
				BACK_X.set(x); BACK_Y.set(y); BACK_Z.set(z);
				shift(x, dX);
				shift(y, dY);
				shift(z, dZ);
				if (collides()) { // tested at the real new position, so no rounding mismatch
					x.set(BACK_X); y.set(BACK_Y); z.set(BACK_Z);
					if (axis == 0) hitZ = Math.abs(velZ);       // axis 0 moves Z
					else if (axis == 1) hitX = Math.abs(velX);  // axis 1 moves X
					else hitY = Math.abs(velY);                 // axis 2 moves Y, up or down
					if (axis != AXIS_Z)
						continue;
					if (key(KeyEvent.VK_SPACE) && velY > 0) {
						// The block we just hit decides the jump, not whatever is within 0.05 of the player.
						velY = topazUnderFeet(1.45 + dY) ? TOPAZ_JUMP : -0.1;
						break;
					}
					velY = 0;
					break;
				}
			}
		}
		double dxMoved = diff(x, prevX), dzMoved = diff(z, prevZ);
		double moved = (dxMoved == 0.0 && dzMoved == 0.0) ? 0.0 : Math.hypot(dxMoved, dzMoved);
		if (kbX != 0 || kbY != 0 || kbZ != 0) {
			if (kbX != 0 && Math.abs(dxMoved) < Math.abs(velX) * 0.25) kbX = 0;
			if (kbZ != 0 && Math.abs(dzMoved) < Math.abs(velZ) * 0.25) kbZ = 0;
			kbX *= KB_DECAY; kbY *= KB_DECAY; kbZ *= KB_DECAY;
			if (Math.abs(kbX) < 1e-4) kbX = 0;
			if (Math.abs(kbY) < 1e-4) kbY = 0;
			if (Math.abs(kbZ) < 1e-4) kbZ = 0;
		}
		step(fly ? AIR : below, moved);
		Particles.sprintTrail(fly ? AIR : below, moved);
		Particles.update();
		checkDamage(below, hitX, hitY, hitZ);
	}

	private static final SplitDecimal BACK_X = new SplitDecimal(), BACK_Y = new SplitDecimal(), BACK_Z = new SplitDecimal(); // main thread only

	private static boolean intersectsPlayer(long bx, long by, long bz) {
		final boolean any = by == NO_POS;
		for (byte c = 0; c < 12; c++) {
			long mx = blockAt(x, (c & 1) * 0.6 - 0.3);
			long my = blockAt(y, ((c >> 2) - 1) * 0.8 + 0.65);
			long mz = blockAt(z, (c >> 1 & 1) * 0.6 - 0.3);
			if (any ? getBlock(mx, my, mz) != AIR : (mx == bx && my == by && mz == bz))
				return true;
		}
		return false;
	}

	private static boolean collides() {
		return intersectsPlayer(NO_POS, NO_POS, NO_POS);
	}

	private static boolean topazUnderFeet(double depth) {
		final long my = blockAt(y, depth);
		for (byte c = 8; c < 12; c++)
			if (getBlock(blockAt(x, (c & 1) * 0.6 - 0.3), my, blockAt(z, (c >> 1 & 1) * 0.6 - 0.3)) == TOPAZ) return true;
		return false;
	}

	static final double MTN_ICE_Y0 = 240, MTN_ICE_Y1 = 320;
	private static boolean mountainIce(long wx, long wy, long wz) {
		final double dispY = -(double) wy; // +y is down internally
		if (dispY <= MTN_ICE_Y0) return false;
		final double p = smoothstep(MTN_ICE_Y0, MTN_ICE_Y1, dispY);
		return p >= 1.0 || hash3((int) wx, (int) wy, (int) wz, 0x74) < p;
	}

	// ------------------------------------------------------------------ world generation

	private static Octree columnChunk(long cx, long cy, long cz) {
		final Octree w = world.chunk(cx, cy, cz);
		if (w != World.UNLOADED) return w;
		final Pos3 key = new Pos3(cx, cy, cz);
		Cold saved = savedChunks.get(key);
		if (saved == null) saved = chunkCache.get(key);
		return saved == null ? generate(cx, cy, cz) : restore(saved);
	}

	/** First y (top-down) where the density field is solid. Step grows with the range, so cost stays bounded at any amplitude. */
	static long solidTop3D(long bx, long bz) {
		final double half = 0.5 * TK * Math.abs(amp) * TDIV, lift = terrainLift(bx, bz), plains = plainsAt(bx, bz);
		final long lo = (long) Math.floor(TBASE - half - lift) - 1, hi = (long) Math.ceil(TBASE + half + Math.max(0, -lift)) + 1;
		final long step = Math.clamp((hi - lo) / 16384, 4L, 4096L);
		for (long yy = lo; yy <= hi; yy += step)
			if (density(bx, yy, bz, plains, lift) > 0) {
				for (long f = Math.max(lo, yy - step + 1); f < yy; f++)   // refine the bracket at 1-block resolution
					if (density(bx, f, bz, plains, lift) > 0) return f;
				return yy;
			}
		return hi;
	}

	/** A y at or just above the highest block this column can contain (terrain, mountains, pyramids). */
	private static long groundHint(long bx, long bz) {
		long h = terrain3D ? solidTop3D(bx, bz) : terrainHeight(bx, bz);
		final PyramidSite p = pyramidSite(Math.floorDiv(bx, (long) PYR_CELL), Math.floorDiv(bz, (long) PYR_CELL));
		if (p != null) {
			final long d = Math.max(Math.abs(bx - p.ax()), Math.abs(bz - p.az()));
			if (d <= PYR_H - 1) h = Math.min(h, p.baseY() - (PYR_H - 1 - d));
		}
		return h;
	}

	static void groundY(long bx, long bz) {
		final long cx = Math.floorDiv(bx, SIZE), cz = Math.floorDiv(bz, SIZE);
		final int lx = (int) (bx & MASK), lz = (int) (bz & MASK);
		final long hint = groundHint(bx, bz);
		final long first = Math.max(Math.floorDiv(topBound(), SIZE), Math.floorDiv(hint - 16, (long) SIZE));
		final long end = Math.min(Math.floorDiv(surfaceBottom() - 1, SIZE), first + 128);
		for (long cy = first; cy <= end; cy++) {
			final Octree c = columnChunk(cx, cy, cz);
			if (c == null) continue;
			final long base = cy * SIZE;
			int ly = 0;
			while (ly < SIZE) {
				final int f = c.find(lx, ly, lz);
				if (f < 0) {
					if (c.get((byte) lx, (byte) ly, (byte) lz) != AIR) { Nexus.y.setValues(base + ly, -1.54); return; }
					ly++;
				} else if ((f & 0xFF) != AIR) {
					Nexus.y.setValues(base + ly, -1.54);
					return;
				} else {
					ly = (ly | ((1 << (f >> 8)) - 1)) + 1;
				}
			}
		}
		Nexus.y.setValue(Math.min(hint, surfaceBottom() - 1) - 1.54);
	}

	static double estimateGround(long bx, long bz) {
		return (terrain3D ? solidTop3D(bx, bz) : terrainHeight(bx, bz)) - 1.54;
	}

	/** Puts the camera at the title-screen view before the first frame. No ground search, no spawn column generation. */
	private static void initMenuView() {
		fly = true;
		needGround = false;
		worldLoading = false;
		mainMenuPosition(true, true);
		prevX.set(x); prevY.set(y); prevZ.set(z);
		chunkDirty = true;
	}

	private static synchronized void spawn() {
		fly = false;
		Random rand = new Random();
		int spawnX = rand.nextInt(131072) - 65536;
		int spawnZ = rand.nextInt(131072) - 65536;
		x.setValue(spawnX + 0.5);
		z.setValue(spawnZ + 0.5);
		groundY(floorOf(x), floorOf(z)); // estimate; refined from real blocks once the chunks exist
		needGround = true;
		chunkDirty = true;
		worldSpawnX.set(x); worldSpawnY.set(y); worldSpawnZ.set(z);
	}

	static long terrainHeight(long wx, long wz) {
		return (long) ((Math.round(128 + noise(wx / 128.0, wz / 128.0) * amp * 50) - 1) * amp);
	}

	static long topBound() {
		if (terrain3D) {
			double half = 0.5 * TK * Math.abs(amp) * TDIV;
			return (long) Math.floor(TBASE - half - MTN_H) - 32;
		}
		double a = 127 * amp, b = (127 + 100 * amp) * amp;
		return (long) Math.floor(Math.min(a, b)) - 32;
	}

	private static double noise(double x, double y) {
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

	private static double texNoise(double x, double y) {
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

	private static boolean featureNeighboursReady(long cx, long cy, long cz, long pcx, long pcy, long pcz, int er, boolean cull, long bottom) {
		for (byte dx = -1; dx <= 1; dx++)
			for (byte dy = -1; dy <= 1; dy++)
				for (byte dz = -1; dz <= 1; dz++) {
					long nx = cx + dx, ny = cy + dy, nz = cz + dz;
					if (world.has(nx, ny, nz)) continue;
					if (wantedAt(nx, ny, nz, pcx, pcy, pcz, er, cull, bottom)) continue;
					return false;
				}
		return true;
	}

	private static void runFeatureQueue() {
		if (featureEpoch != world.epoch) {
			featureQueue.clear();
			featureEpoch = world.epoch;
			return;
		}
		final long pcx = chunkOf(x), pcy = chunkOf(y), pcz = chunkOf(z);
		final int er = effectiveRadius();
		final boolean cull = caveMix < DEEP_CULL_MIX;
		final long bottom = surfaceBottom();
		long end = System.nanoTime() + (featureQueue.size() > 32 ? FEATURE_BUDGET_NS * 2 : FEATURE_BUDGET_NS);
		int scan = Math.min(featureQueue.size(), 256); // entries that must keep waiting rotate to the back
		generating = true;
		try {
			while (scan-- > 0) {
				long[] m = featureQueue.poll();
				if (m == null) break;
				if (!world.has(m[0], m[1], m[2])) continue; // unloaded while waiting; a reload queues it again
				if (!featureNeighboursReady(m[0], m[1], m[2], pcx, pcy, pcz, er, cull, bottom)) { featureQueue.add(m); continue; }
				homeKey = new Pos3(m[0], m[1], m[2]);
				features(m[0], m[1], m[2]);
				autumnForestFeatures(m[0], m[1], m[2]);
				caveFeatures(m[0], m[1], m[2]);
				basinFeatures(m[0], m[1], m[2]);
				mengerSpongeFeatures(m[0], m[1], m[2]);
				glassSphereFeatures(m[0], m[1], m[2]);
				Octree hc = world.chunk(m[0], m[1], m[2]);
				if (hc != null && hc != World.UNLOADED && !hc.shared) hc.compact();
				// Replay cross-chunk feature writes immediately for already-loaded neighbors;
				// otherwise tree canopies and other features can be clipped at chunk borders.
				for (long dx = -1; dx <= 1; dx++) for (long dy = -1; dy <= 1; dy++) for (long dz = -1; dz <= 1; dz++) {
					long nx = m[0] + dx, ny = m[1] + dy, nz = m[2] + dz;
					if (world.has(nx, ny, nz)) applyPending(nx, ny, nz);
				}
				if (System.nanoTime() >= end) break;
			}
		} finally {
			generating = false;
			homeKey = null;
		}
	}

	private static void cleanupOldChunks() { cleanupOldChunks(false); }

	/** Moves the n smallest of a[0..m) to a[0..n), sorted ascending. */
	static void selectSmallest(long[] a, int m, int n) {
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

	static int loadResume, lastRing = -1, lastEpochSeen = -1;
	static boolean lastCull, lastCube;

	private static void ensureChunks() {
		runFeatureQueue();
		drainFinished();
		final int room = Math.min(MAX_LOAD_PER_PASS, MAX_IN_FLIGHT - jobs.size());
		if (room <= 0) return;

		final long cx = chunkOf(x), cy = chunkOf(y), cz = chunkOf(z);
		final int er = effectiveRadius();
		final boolean cube = cubeLoad(), cull = caveMix < DEEP_CULL_MIX;
		final boolean sameView = cx == lcx && cy == lcy && cz == lcz && er == lastLoadRadius && cull == lastCull
				&& world.w == lastRing && world.epoch == lastEpochSeen && cube == lastCube;
		if (!chunkDirty && sameView) return;
		chunkDirty = false;
		lcx = cx; lcy = cy; lcz = cz; lastLoadRadius = er; lastCube = cube; lastCull = cull; lastRing = world.w; lastEpochSeen = world.epoch;

		final int[] order = loadOrder(er, cube);
		if (CAND.length < order.length) CAND = new long[order.length];
		final long[] cand = CAND;
		final double fx = cosPitch * sinYaw, fy = -sinPitch, fz = cosPitch * cosYaw;
		final long bottom = surfaceBottom();
		final long airLimit = Math.min(topBound(), userTopY) - 320;
		int m = 0, instant = 0, firstOpen = -1;
		long bound16 = Long.MAX_VALUE;
		boolean cut = false;
		for (int i = sameView ? Math.min(loadResume, order.length) : 0; i < order.length; i++) {
			final int o = order[i];
			final int dx = (o & 255) - 128, dy = ((o >> 8) & 255) - 128, dz = ((o >> 16) & 255) - 128;
			final double d2 = dx * dx + dy * dy + dz * dz;
			if (m >= room && (long) (d2 * 16) > bound16) { cut = true; if (firstOpen < 0) firstOpen = i; break; }
			final long qx = cx + dx, qy = cy + dy, qz = cz + dz;
			if (cull && dx * dx + dz * dz > DEEP_NEAR2 && qy * SIZE > bottom) continue; // deep and far: invisible
			if (world.has(qx, qy, qz)) continue;
			if (!jobKeys.isEmpty() && jobKeys.contains(new Pos3(qx, qy, qz))) { if (firstOpen < 0) firstOpen = i; continue; }
			if (instant < INSTANT_MAX && qy * SIZE + SIZE - 1 < airLimit
					&& (savedChunks.isEmpty() || !savedChunks.containsKey(new Pos3(qx, qy, qz)))) {
				unloadSlot(world.slot(qx, qy, qz)); // empty sky: no worker job needed
				world.put(qx, qy, qz, null);
				instant++;
				continue;
			}
			if (firstOpen < 0) firstOpen = i;
			final double len = Math.sqrt(d2);
			final double facing = len == 0 ? 1 : (dx * fx + dy * fy + dz * fz) / len;
			cand[m++] = (long) ((d2 + 6.0 * (1 - facing)) * 16) << 24 | o;
			if (m == room) {
				long mx = 0;
				for (int k = 0; k < m; k++) mx = Math.max(mx, cand[k] >>> 24);
				bound16 = mx;
			}
		}
		loadResume = firstOpen >= 0 ? firstOpen : order.length;
		if (instant >= INSTANT_MAX) chunkDirty = true;
		final int n = Math.min(m, room);
		selectSmallest(cand, m, n);
		if (m > n || cut) chunkDirty = true;
		if (n == 0) return;

		final int epoch = world.epoch;
		for (int i = 0; i < n; i++) {
			final int o = (int) (cand[i] & 0xFFFFFF);
			final long qx = cx + (o & 255) - 128, qy = cy + ((o >> 8) & 255) - 128, qz = cz + ((o >> 16) & 255) - 128;
			final Pos3 key = new Pos3(qx, qy, qz);
			Cold saved = savedChunks.get(key);
			boolean cached = false;
			if (saved == null && (saved = chunkCache.remove(key)) != null) { cacheBytes -= sizeOf(saved); cached = true; }
			final Cold restoreValue = saved;
			final boolean features = restoreValue == null;
			final Future<Octree> f = features ? genPool.submit(() -> generate(qx, qy, qz)) : genPool.submit(() -> restore(restoreValue));
			jobs.add(new GenJob(qx, qy, qz, key, f, features, cached, epoch));
			jobKeys.add(key);
		}
	}

	static final double TBASE = 160, TDIV = 24, TK = 10;
	static final double MTN_H = 512, MTN_SCALE = 2048, MTN_LO = 0.7, MTN_HI = 0.8;

	private static double unit(double v) {
		return Double.isNaN(v) ? 0.0 : Math.clamp(v, 0.0, 1.0);
	}

	static double plainsAt(double wx, double wz) {
		return smoothstep(0.58, 0.82, noise3(wx / 800.0, 0, wz / 800.0, 0x71));
	}

	/** Raw mountain-region noise; 0.86+ only happens in a few spots (thousands of blocks wide). */
	static double mountainRaw(double wx, double wz) {
		return noise3(wx / MTN_SCALE, 0, wz / MTN_SCALE, 0x6D);
	}

	/** Cheap chunk-level test: the noise is so smooth that 0.06 of margin covers a whole chunk. */
	static boolean mountainNear(double wx, double wz) {
		return mountainRaw(wx, wz) >= MTN_LO - 0.06;
	}

	static double mountainLift(double wx, double wz) {
		double m = smoothstep(MTN_LO, MTN_HI, mountainRaw(wx, wz));
		if (m <= 0) return 0;
		double ridge = unit(1 - Math.abs(2 * noise3(wx / 450.0, 0, wz / 450.0, 0x6E) - 1)); // ridged peaks
		double detail = unit(noise3(wx / 90.0, 0, wz / 90.0, 0x6F));
		return MTN_H * m * (0.30 + 0.60 * ridge * ridge + 0.10 * detail);
	}

	// ---- Valleys: rare, long, steep-walled ravines (the opposite of a mountain) ----
	static final double VALLEY_MIN_DEPTH = 100, VALLEY_MAX_DEPTH = 300;   // blocks below the normal surface
	static final double VALLEY_FLOOR_HALF = 2, VALLEY_RIM_HALF = 37.5;    // half-widths: ~4 wide floor, ~75 wide opening
	static final double VALLEY_SCALE = 900;                               // bigger = longer, lazier bends
	static final double VALLEY_REGION = 5000;                             // size of the regions that can hold valleys
	static final double VALLEY_REGION_LO = 0.80, VALLEY_REGION_HI = 0.85; // raise both to make valleys rarer

	/** 0 outside valley regions, 1 inside. Never overlaps mountain regions. */
	static double valleyMask(double wx, double wz) {
		final double m = smoothstep(VALLEY_REGION_LO, VALLEY_REGION_HI, noise3(wx / VALLEY_REGION, 0, wz / VALLEY_REGION, 0x7B));
		if (m <= 0) return 0;
		return m * (1 - smoothstep(MTN_LO - 0.1, MTN_LO, mountainRaw(wx, wz)));
	}

	/** Cheap chunk-level test (the region noise is very smooth, 0.03 of margin covers a chunk). */
	static boolean valleyNear(double wx, double wz) {
		return noise3(wx / VALLEY_REGION, 0, wz / VALLEY_REGION, 0x7B) >= VALLEY_REGION_LO - 0.03;
	}

	static double valleyCut(double wx, double wz) {
		final double m = valleyMask(wx, wz);
		if (m <= 0) return 0;
		final double s = VALLEY_SCALE, h = 12;
		final double n = noise3(wx / s, 0, wz / s, 0x7C);
		final double gx = (noise3((wx + h) / s, 0, wz / s, 0x7C) - noise3((wx - h) / s, 0, wz / s, 0x7C)) / (2 * h);
		final double gz = (noise3(wx / s, 0, (wz + h) / s, 0x7C) - noise3(wx / s, 0, (wz - h) / s, 0x7C)) / (2 * h);
		// The valley follows the n = 0.5 contour line; dividing by the gradient turns "distance in noise" into blocks.
		final double d = Math.abs(n - 0.5) / Math.max(1e-7, Math.hypot(gx, gz));
		if (d >= VALLEY_RIM_HALF) return 0;
		final double profile = Math.clamp((VALLEY_RIM_HALF - d) / (VALLEY_RIM_HALF - VALLEY_FLOOR_HALF), 0.0, 1.0);
		final double depth = VALLEY_MIN_DEPTH + (VALLEY_MAX_DEPTH - VALLEY_MIN_DEPTH) * unit(noise3(wx / 700.0, 0, wz / 700.0, 0x7D));
		final double cut = depth * profile * m;
		return Double.isFinite(cut) ? Math.clamp(cut, 0.0, VALLEY_MAX_DEPTH) : 0;
	}

	static double terrainLift(double wx, double wz) { return mountainLift(wx, wz) - valleyCut(wx, wz); }

	/** Biome noise with mountain regions pulled into the snowy range (1.4..1.85). */
	static double biomeAt(double wx, double wz) {
		double v = noise(wx / 512.0, wz / 512.0);
		if (!terrain3D) return v;
		double m = smoothstep(MTN_LO, MTN_HI, mountainRaw(wx, wz));
		return m <= 0 ? v : v + (1.6 - v) * m;
	}

	static double density(double wx, double wy, double wz, double plains, double lift) {
		double rough = 0, flat = 0;
		if (plains < 1.0)
			rough = 0.50 * noise3(wx / 180.0, wy / 150.0, wz / 180.0, 0x11)
					+ 0.30 * noise3(wx / 64.0,  wy / 56.0,  wz / 64.0,  0x22)
					+ 0.20 * noise3(wx / 24.0,  wy / 28.0,  wz / 24.0,  0x33);
		if (plains > 0.0)
			flat = 0.5 + 0.055 * noise3(wx / 300.0, wy / 240.0, wz / 300.0, 0x91);
		double terrainNoise = rough * (1.0 - plains) + flat * plains;
		return (wy - TBASE) / TDIV + TK * amp * (terrainNoise - 0.5) + lift / TDIV;
	}

	static double smoothstep(double edge0, double edge1, double x) {
		double t = (x - edge0) / (edge1 - edge0);
		t = Math.clamp(t, 0.0, 1.0);
		return t * t * (3.0 - 2.0 * t);
	}

	private static Octree generate(long cx, long cy, long cz) {
		byte[] data = terrain3D ? generate3D(cx, cy, cz) : generate2D(cx, cy, cz);
		if (data != null) {
			if (caves) {
				carveCaves(data, cx, cy, cz);
				carveBasins(data, cx, cy, cz);
			}
			placeOres(data, cx, cy, cz);
		}
		final long cells = PYR_CELL / SIZE; // chunks per cell edge
		PyramidSite pyr = pyramidSite(Math.floorDiv(cx, cells), Math.floorDiv(cz, cells));
		if (pyr != null) data = stampPyramid(data, pyr, cx, cy, cz);
		return data == null ? null : Octree.build(data);
	}

	private static byte[] generate3D(long cx, long cy, long cz) {
		boolean layerSet;
		double b1 = 0, b2 = 0;
		long baseX = cx * SIZE, baseY = cy * SIZE, baseZ = cz * SIZE;
		double half = 0.5 * TK * Math.abs(amp) * TDIV;
		if (baseY + SIZE - 1 < TBASE - half - MTN_H)
			return null; // above even the tallest possible mountain
		final int n = CAVE_N, ny = n + 2, nyn = ny * n;
		float[] g = GEN_G.get();
		double[] lift = GEN_LIFT.get();
		double maxLift = 0;
		final boolean mtnNear = mountainNear(baseX + SIZE / 2.0, baseZ + SIZE / 2.0);
		final boolean valNear = valleyNear(baseX + SIZE / 2.0, baseZ + SIZE / 2.0);
		if (mtnNear || valNear) {
			for (int gz = 0; gz < n; gz++)
				for (int gx = 0; gx < n; gx++) {
					final double qx = baseX + gx * CAVE_STEP, qz = baseZ + gz * CAVE_STEP;
					final double l = (mtnNear ? mountainLift(qx, qz) : 0) - (valNear ? valleyCut(qx, qz) : 0);
					lift[gz * n + gx] = l;
					if (l > maxLift) maxLift = l;
				}
		} else Arrays.fill(lift, 0.0);
		final boolean nearMtn = maxLift > 0;
		if (baseY + SIZE - 1 < TBASE - half - maxLift)
			return null; // entirely above the highest terrain in this chunk
		if (baseY - 8 >= TBASE + half + (valNear ? VALLEY_MAX_DEPTH : 0)) {
			byte u = uniformLayer(baseY - TBASE, baseY + SIZE - 1 - TBASE);
			if (u != AIR) {
				byte[] solid = denseBuf();
				Arrays.fill(solid, u);
				return solid;
			}
			Arrays.fill(g, 1f);
		} else {
			fillDensityGrid(g, lift, baseX, baseY, baseZ);
			boolean anySolid = false; // no positive sample => every interpolated value is <= 0 => nothing to generate
			for (int i = 0, len = n * ny * n; i < len; i++)
				if (g[i] > 0) { anySolid = true; break; }
			if (!anySolid) return null;
		}
		byte[] data = null;
		float[] col = GEN_COL.get();
		for (byte lz = 0; lz < SIZE; lz++) {
			int kz = lz >> 2;
			float fz = (lz & 3) * 0.25f;
			long wz = baseZ + lz;
			for (byte lx = 0; lx < SIZE; lx++) {
				int kx = lx >> 2;
				float fx = (lx & 3) * 0.25f;
				final double colLift = lift[kz * n + kx];
				int base = kz * nyn + kx;
				boolean any = false, all = true;
				for (byte gy = 0; gy < ny; gy++) {
					int i = base + gy * n;
					float a = g[i] + fx * (g[i + 1] - g[i]);
					float b = g[i + nyn] + fx * (g[i + nyn + 1] - g[i + nyn]);
					col[gy] = a + fz * (b - a);
					if (col[gy] > 0) any = true; else all = false;
				}
				if (!any)
					continue;
				layerSet = false;
				if (all) { // solid from 8 voxels above the chunk to the bottom: every voxel is already below the surface skin
					b1 = layer1(baseX + lx, wz);
					b2 = layer2(baseX + lx, wz);
					if (data == null)
						data = denseBuf();
					for (int ly = 0; ly < SIZE; ly++) {
						byte blk = layerBlock(baseY + ly - TBASE, b1, b2, (int) (baseX + lx), (int) (baseY + ly), (int) wz);
						data[lx | (ly << SHIFT) | (lz << 2 * SHIFT)] = blk;
					}
					continue;
				}
				boolean biomeSet = false;
				byte top = GRASS, sub = DIRT;
				int run = 0;
				final double wob = colLift > 1 ? (noise3((baseX + lx) / 60.0, 0, wz / 60.0, 0x70) - 0.5) * 50 : 0;
				for (int ly = -8; ly < SIZE; ly++) {
					int t = ly + 8, cell = t >> 2;
					if ((t & 3) == 0 && col[cell] <= 0 && col[cell + 1] <= 0) { // whole 4-voxel cell is air
						run = 0;
						ly += 3;
						continue;
					}
					float d = col[cell] + (t & 3) * 0.25f * (col[cell + 1] - col[cell]);
					if (d <= 0) {
						run = 0;
						continue;
					}
					run++;
					if (ly < 0)
						continue;
					byte block;
					if (run <= 5) {
						if (!biomeSet) {
							biomeSet = true;
							double val = nearMtn ? biomeAt(baseX + lx, wz) : noise((baseX + lx) / 512.0, wz / 512.0);
							if (val < 0.65) top = sub = SAND;
							else if (val > 1.4 && val < 1.85) top = sub = SNOW;
							else if (val > 1.85) top = sub = ICE;
							else if (isAutumnForest(baseX + lx, wz, val)) top = AUTUMN_GRASS;
						}
						byte tp = top, sb = sub;
						if (colLift > 1) {
							double alt = TBASE - (baseY + ly) + wob;
							double snowP = smoothstep(0.38 * MTN_H, 0.52 * MTN_H, alt);
							double rockP = smoothstep(0.20 * MTN_H, 0.34 * MTN_H, alt);
							int hx = (int) (baseX + lx), hy = (int) (baseY + ly), hz = (int) wz;
							if (mountainIce(hx, hy, hz)) tp = sb = ICE;
							else if (hash3(hx, hy, hz, 0x72) < snowP) tp = sb = SNOW;
							else if (hash3(hx, hy, hz, 0x73) < rockP) tp = sb = STONE;
						}
						block = run == 1 ? tp : sb;
					} else {
						if (!layerSet) {
							layerSet = true;
							b1 = layer1(baseX + lx, wz);
							b2 = layer2(baseX + lx, wz);
						}
						block = layerBlock(baseY + ly - TBASE, b1, b2, (int) (baseX + lx), (int) (baseY + ly), (int) wz);
					}
					if (data == null) data = denseBuf();
					data[lx | (ly << SHIFT) | (lz << 2 * SHIFT)] = block;
				}
			}
		}
		return data;
	}

	private static byte[] generate2D(long cx, long cy, long cz) {
		byte[] data = null;
		long baseX = cx * SIZE, baseY = cy * SIZE, baseZ = cz * SIZE;
		for (int lz = 0; lz < SIZE; lz++) {
			long wz = baseZ + lz;
			for (int lx = 0; lx < SIZE; lx++) {
				long wx = baseX + lx;
				long terrainY;
				byte top, sub;
				double val = noise(wx / 512.0, wz / 512.0);
				terrainY = terrainHeight(wx, wz);
				if (val < 0.65) {
					top = sub = SAND;
				} else if (val > 1.4 && val < 1.85) {
					top = sub = SNOW;
				} else if (val > 1.85) {
					top = sub = ICE;
				} else if (isAutumnForest(wx, wz, val)) {
					top = AUTUMN_GRASS;
					sub = DIRT;
				} else {
					top = GRASS;
					sub = DIRT;
				}
				long first = Math.max(0, terrainY - baseY);
				if (first >= SIZE)
					continue;
				for (int ly = (int) first; ly < SIZE; ly++) {
					double b1 = layer1(wx, wz), b2 = layer2(wx, wz);
					long depth = baseY + ly - terrainY;
					byte block;
					if (depth == 0) block = top;
					else if (depth <= 4) block = sub;
					else block = layerBlock(depth, b1, b2, (int) wx, (int) (baseY + ly), (int) wz);
					if (data == null)
						data = denseBuf();
					data[lx | (ly << SHIFT) | (lz << 2 * SHIFT)] = block;
				}
			}
		}
		return data;
	}

	// ---- terrain noise fields: GPU first, CPU fallback (bit-identical, verified at startup) ----
	static void fillDensityGrid(float[] g, double[] lift, long baseX, long baseY, long baseZ) {
		if (GpuTracer.densityGrid(g, lift, baseX, baseY, baseZ)) return;
		GpuTracer.genCpu.incrementAndGet();
		densityGridCpu(g, lift, baseX, baseY, baseZ);
	}

	static void densityGridCpu(float[] g, double[] lift, long baseX, long baseY, long baseZ) {
		final int n = CAVE_N, ny = n + 2, nyn = ny * n;
		for (int gz = 0; gz < n; gz++)
			for (int gx = 0; gx < n; gx++) {
				double wx = baseX + gx * CAVE_STEP, wz = baseZ + gz * CAVE_STEP;
				double plains = plainsAt(wx, wz), l = lift[gz * n + gx];
				for (int gy = 0; gy < ny; gy++)
					g[gz * nyn + gy * n + gx] = (float) density(wx, baseY - 8 + gy * CAVE_STEP, wz, plains, l);
			}
	}

	static void fillCaveGrids(float[] ga, float[] gb, long baseX, long baseY, long baseZ) {
		if (GpuTracer.caveGrids(ga, gb, baseX, baseY, baseZ)) return;
		caveGridsCpu(ga, gb, baseX, baseY, baseZ);
	}

	static void caveGridsCpu(float[] ga, float[] gb, long baseX, long baseY, long baseZ) {
		final int n = CAVE_N, step = CAVE_STEP, nn = n * n;
		for (int gz = 0; gz < n; gz++)
			for (int gy = 0; gy < n; gy++)
				for (int gx = 0; gx < n; gx++) {
					double wx = (baseX + gx * step) * CAVE_XZ;
					double wy = (baseY + gy * step) * CAVE_Y;
					double wz = (baseZ + gz * step) * CAVE_XZ;
					int i = gz * nn + gy * n + gx;
					ga[i] = (float) (noise3(wx, wy, wz, 0x2A) * 2 - 1);
					gb[i] = (float) (noise3(wx, wy, wz, 0x6B) * 2 - 1);
				}
	}

	// ---- 3D value noise (hash based, works for any coordinate) ----

	private static double hash3(int x, int y, int z, int seed) {
		int h = x * 374761393 + y * 668265263 + z * 1274126177 + seed * 362437;
		h = (h ^ (h >>> 13)) * 1274126177;
		h ^= h >>> 16;
		return (h & 0xFFFFFF) * (1.0 / 0x1000000);
	}

	/** Smooth 3D value noise in [0, 1). */
	static double noise3(double x, double y, double z, int seed) {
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

	// Cave tuning
	static final int CAVE_STEP = 4, CAVE_N = SIZE / CAVE_STEP + 1;
	static final double CAVE_W = 0.195, CAVE_XZ = 1 / 40.0, CAVE_Y = 1 / 56.0;
	// Extra noise-field thickness for magma cave walls; ~20 blocks at the cave noise scale.
	private static final double MAGMA_WALL_THICKNESS = 0.5;
	private static final double CAVE_SURFACE_Y = 160;
	private static final double CAVE_FULL_DENSITY_Y = 1000;
	private static final double CAVE_SURFACE_WIDTH = 0.05;
	private static final ThreadLocal<float[]> GEN_G = ThreadLocal.withInitial(() -> new float[CAVE_N * (CAVE_N + 2) * CAVE_N]);
	private static final ThreadLocal<double[]> GEN_LIFT = ThreadLocal.withInitial(() -> new double[CAVE_N * CAVE_N]);
	private static final ThreadLocal<float[]> GEN_COL = ThreadLocal.withInitial(() -> new float[CAVE_N + 2]);
	private static final ThreadLocal<float[][]> CAVE_G = ThreadLocal.withInitial(() -> new float[2][CAVE_N * CAVE_N * CAVE_N]);
	private static final ThreadLocal<double[]> CAVE_L2 = ThreadLocal.withInitial(() -> new double[(SIZE / CAVE_STEP) * (SIZE / CAVE_STEP)]);
	private static final double MOSS_Y0 = 192, MOSS_Y1 = 256, MOSS_Y2 = 512, MOSS_Y3 = 768, MOSS_K = 2;
	private static final byte[] ORES        = { COAL_ORE, COPPER_ORE, IRON_ORE, GRAVEL, COAL, COPPER, IRON, RUBY, SAPPHIRE, AMETHYST, EMERALD, GOLD, GOLD_ORE, DIAMOND, TANZANITE, RHODONITE, QUARTZ, TOPAZ };
	private static final byte[] ORE_HOST    = { STONE, STONE, STONE, STONE, SLATE, SLATE, SLATE, MAGMA, MAGMA, MAGMA, MOSS, SLATE, STONE, MAGMA, MAGMA, MAGMA, MAGMA, MAGMA };
	private static final int[] ORE_PERCENT  = { 70, 45, 40, 25, 10, 6, 6, 2, 2, 2, 5, 5, 10, 4, 3, 3, 4, 3 };
	private static final double[] ORE_R_MIN = { 1.5, 1.5, 1.5, 2.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 0.8, 1.0, 1.0, 0.8, 1.0 };
	private static final double[] ORE_R_MAX = { 3.0, 2.5, 2.5, 2.5, 2.0, 1.8, 1.8, 1.6, 1.6, 1.6, 1.0, 1.8, 1.8, 1.4, 1.6, 1.6, 1.4, 1.6 };
	private static final double LAYER1 = 128, LAYER2 = 1024, LAYER_BLEND = 8;
	// layer1 / layer2 never leave these ranges (see layer1 and layer2)
	private static final double L1_MIN = LAYER1 - 60, L1_MAX = LAYER1 + 60, L2_MIN = LAYER2 - 250, L2_MAX = LAYER2 + 250;

	private static byte uniformLayer(double depTop, double depBot) {
		if (depBot <= L1_MIN - LAYER_BLEND) return STONE;
		if (depTop >= L1_MAX + LAYER_BLEND && depBot <= L2_MIN - LAYER_BLEND) return SLATE;
		if (depTop >= L2_MAX + LAYER_BLEND) return MAGMA;
		return AIR; // crosses a (ragged) boundary: do it voxel by voxel
	}

	static final int CB_NONE = 0, CB_MOSS = 1, CB_SNOW = 2, CB_OBSIDIAN = 3, CB_CRYSTAL = 4, CB_BASALT = 5;
	private static final int[] CB_ORDER = { CB_CRYSTAL, CB_OBSIDIAN, CB_BASALT, CB_SNOW, CB_MOSS }; // priority
	private static final byte[] CB_BLOCK = { AIR, MOSS, SNOW, OBSIDIAN, ASH, BASALT };
	static final double BASIN_MAX_Y = 800, CRYSTAL_MAX_Y = 5000, OBSIDIAN_MAX_Y = 10000, BASALT_MAX_Y = 20000;
	// Cave biome noise scale (blocks) and threshold. Zone size is proportional to the scale.
	// Raising a threshold makes that biome rarer; raising a scale makes it bigger.
	static final double OBS_SCALE = 550, OBS_THRESH = 0.78;
	static final double CRY_SCALE = 900, CRY_THRESH = 0.76, CRY_CORE_THRESH = 0.78;
	static final double BAS_SCALE = 700, BAS_THRESH = 0.84;

	private static double mossBand(double y) {
		return smoothstep(MOSS_Y0, MOSS_Y1, y) * (1 - smoothstep(MOSS_Y2, MOSS_Y3, y));
	}

	private static boolean inMagma(double wx, double y, double wz) {
		return !(y - TBASE > layer2(wx, wz) + LAYER_BLEND);
	}

	/** Hard on/off zone: no smoothstep, so edges are sharp. Magma layer only, and never deeper than maxY. */
	private static double hardZone(double wx, double cy, double wz, int seed, double scale, double threshold, double maxY) {
		if (cy > maxY || inMagma(wx, cy, wz))
			return 0;
		// Hard biome boundary: every sample is either fully inside or fully outside.
		double n = noise3(wx / scale, cy / (scale * 0.6), wz / scale, seed);
		return n >= threshold ? 1.0 : 0.0;
	}

	/** 0 = not in this biome, up to 1 = fully inside. wx/wz are cell origins, cy the cell centre. */
	private static double zoneWeight(int biome, double wx, double cy, double wz) {
		switch (biome) {
			case CB_MOSS: {
				double band = mossBand(cy);
				return band <= 0 ? 0 : band * smoothstep(0.6, 0.78, noise3(wx / 220.0, cy / 90.0, wz / 220.0, 0x4D));
			}
			case CB_SNOW: {
				double band = mossBand(cy); // same Y range as moss
				if (band <= 0) return 0;
				// Feather the snow-biome edge so fog does not pop at the 1.4 threshold.
				double snowRegion = smoothstep(1.36, 1.44, noise(wx / 512.0, wz / 512.0));
				return band * snowRegion * smoothstep(0.5, 0.7, noise3(wx / 160.0, cy / 90.0, wz / 160.0, 0x4E));
			}
			case CB_OBSIDIAN: return hardZone(wx, cy, wz, 0x4F, OBS_SCALE, OBS_THRESH, OBSIDIAN_MAX_Y);
			case CB_CRYSTAL:  return hardZone(wx, cy, wz, 0x50, CRY_SCALE, CRY_THRESH, CRYSTAL_MAX_Y);
			case CB_BASALT:   return hardZone(wx, cy, wz, 0x51, BAS_SCALE, BAS_THRESH, BASALT_MAX_Y);
		}
		return 0;
	}

	private static double hardNoise(double wx, double cy, double wz, int seed, double scale, double threshold) {
		return noise3(wx / scale, cy / (scale * 0.6), wz / scale, seed) >= threshold ? 1.0 : 0.0;
	}

	/** Same value as zoneWeight(), but the "is this cell in the magma layer" test is supplied (it only depends on the column). */
	private static double zoneWeightCell(int biome, double wx, double cy, double wz, boolean magmaLayer) {
        return switch (biome) {
			case CB_OBSIDIAN -> magmaLayer && cy <= OBSIDIAN_MAX_Y ? hardNoise(wx, cy, wz, 0x4F, OBS_SCALE, OBS_THRESH) : 0;
			case CB_CRYSTAL -> magmaLayer && cy <= CRYSTAL_MAX_Y ? hardNoise(wx, cy, wz, 0x50, CRY_SCALE, CRY_THRESH) : 0;
			case CB_BASALT -> magmaLayer && cy <= BASALT_MAX_Y ? hardNoise(wx, cy, wz, 0x51, BAS_SCALE, BAS_THRESH) : 0;
            default -> zoneWeight(biome, wx, cy, wz);
        };
	}

	/** Fog biome weight sampled at voxel centres, not the coarser cave-carving grid.
	 * Keeping the noise continuous here avoids visible 4x4x4 "sections" in fog.
	 */
	private static double zoneAt(int biome, long x, long y, long z) {
		return zoneWeight(biome, x + 0.5, y + 0.5, z + 0.5);
	}

	/** Crystal growth is restricted to the interior of a crystal region, away from its hard border. */
	private static boolean deepCrystalZone(long x, long y, long z) {
		double wx = x + 0.5, cy = y + 0.5, wz = z + 0.5;
		if (cy > CRYSTAL_MAX_Y || inMagma(wx, cy, wz))
			return false;
		return noise3(wx / CRY_SCALE, cy / (CRY_SCALE * 0.6), wz / CRY_SCALE, 0x50) >= CRY_CORE_THRESH;
	}

	private static boolean replaceable(int biome, byte cur) {
		if (biome >= CB_OBSIDIAN)
			return cur == MAGMA; // obsidian/crystal only ever replace magma
		return cur == STONE || cur == SLATE || cur == DIRT; // never the surface biome layer
	}

	/** Stone/slate boundary depth for this column. */
	private static double layer1(double wx, double wz) {
		return LAYER1 + (noise3(wx / 70.0, 0, wz / 70.0, 0x5A) - 0.5) * 96 + (noise3(wx / 20.0, 0, wz / 20.0, 0x5C) - 0.5) * 24;
	}

	/** Slate/magma boundary depth for this column. */
	private static double layer2(double wx, double wz) {
		return LAYER2 + (noise3(wx / 200.0, 0, wz / 200.0, 0x5B) - 0.5) * 500;
	}

	private static byte layerBlock(double dep, double b1, double b2, int wx, int wy, int wz) {
		double d1 = dep - b1;
		if (d1 <= -LAYER_BLEND)
			return STONE;
		if (d1 < LAYER_BLEND) // ragged stone/slate edge
			return hash3(wx, wy, wz, 0x71A) < (d1 + LAYER_BLEND) / (2 * LAYER_BLEND) ? SLATE : STONE;
		double d2 = dep - b2;
		if (d2 <= -LAYER_BLEND)
			return SLATE;
		if (d2 < LAYER_BLEND) // ragged slate/magma edge
			return hash3(wx, wy, wz, 0x71B) < (d2 + LAYER_BLEND) / (2 * LAYER_BLEND) ? MAGMA : SLATE;
		return MAGMA;
	}

	private static double tri(float[] g, int i, double fx, double fy, double fz) {
		int nn = 289;
		double c00 = g[i] + fx * (g[i + 1] - g[i]);
		double c10 = g[i + 17] + fx * (g[i + 17 + 1] - g[i + 17]);
		double c01 = g[i + nn] + fx * (g[i + nn + 1] - g[i + nn]);
		double c11 = g[i + nn + 17] + fx * (g[i + nn + 17 + 1] - g[i + nn + 17]);
		double c0 = c00 + fy * (c10 - c00), c1 = c01 + fy * (c11 - c01);
		return c0 + fz * (c1 - c0);
	}

	private static boolean isMossZone(long wx, long wy, long wz) {
		long step = CAVE_STEP;

		long cellX = Math.floorDiv(wx, step) * step;
		long cellY0 = Math.floorDiv(wy, step) * step;
		long cellZ = Math.floorDiv(wz, step) * step;

		double cellY = cellY0 + step / 2.0;

		double band = smoothstep(MOSS_Y0, MOSS_Y1, cellY) * (1.0 - smoothstep(MOSS_Y2, MOSS_Y3, cellY));

		if (band <= 0.0) {
			return false;
		}

		double cellMoss = band * smoothstep(0.6, 0.78, noise3(cellX / 220.0, cellY / 90.0, cellZ / 220.0, 0x4D));

		return cellMoss > 0.1 + 0.4 * hash3((int) wx, (int) wy, (int) wz, 0x4D);
	}

	private static void placeOres(byte[] data, long cx, long cy, long cz) {
		final long baseX = cx * SIZE, baseY = cy * SIZE, baseZ = cz * SIZE;
		// Skip ore families whose host block does not occur in this chunk.
		// This one linear scan can avoid all blob work in empty/upper chunks.
		boolean[] hostPresent = new boolean[BLOCK_COUNT];
		for (byte block : data) hostPresent[block & 0xFF] = true;
		final int CELL = 16, PAD = 4; // PAD must exceed the largest blob radius
		long gx0 = Math.floorDiv(baseX - PAD, (long) CELL), gx1 = Math.floorDiv(baseX + SIZE - 1 + PAD, (long) CELL);
		long gy0 = Math.floorDiv(baseY - PAD, (long) CELL), gy1 = Math.floorDiv(baseY + SIZE - 1 + PAD, (long) CELL);
		long gz0 = Math.floorDiv(baseZ - PAD, (long) CELL), gz1 = Math.floorDiv(baseZ + SIZE - 1 + PAD, (long) CELL);

		for (int t = 0; t < ORES.length; t++) {
			if (!hostPresent[ORE_HOST[t] & 0xFF]) continue;
			final int seed = 0x300 + t * 8;
			for (long gx = gx0; gx <= gx1; gx++)
				for (long gy = gy0; gy <= gy1; gy++)
					for (long gz = gz0; gz <= gz1; gz++) {
						int ix = (int) gx, iy = (int) gy, iz = (int) gz;
						if (hash3(ix, iy, iz, seed) * 100 >= ORE_PERCENT[t])
							continue;
						double ox = (gx + hash3(ix, iy, iz, seed + 1)) * CELL;
						double oy = (gy + hash3(ix, iy, iz, seed + 2)) * CELL;
						double oz = (gz + hash3(ix, iy, iz, seed + 3)) * CELL;
						double rad = ORE_R_MIN[t] + (ORE_R_MAX[t] - ORE_R_MIN[t]) * hash3(ix, iy, iz, seed + 4);
						double r2 = rad * rad;

						long x0 = Math.max(baseX, (long) Math.floor(ox - rad)), x1 = Math.min(baseX + SIZE - 1, (long) Math.ceil(ox + rad));
						long y0 = Math.max(baseY, (long) Math.floor(oy - rad)), y1 = Math.min(baseY + SIZE - 1, (long) Math.ceil(oy + rad));
						long z0 = Math.max(baseZ, (long) Math.floor(oz - rad)), z1 = Math.min(baseZ + SIZE - 1, (long) Math.ceil(oz + rad));

						for (long x = x0; x <= x1; x++)
							for (long y = y0; y <= y1; y++)
								for (long z = z0; z <= z1; z++) {
									double dx = x + 0.5 - ox, dy = y + 0.5 - oy, dz = z + 0.5 - oz;
									double d2 = dx * dx + dy * dy + dz * dz;
									if (d2 > r2)
										continue;
									if (d2 > r2 * 0.5 && hash3((int) x, (int) y, (int) z, seed + 5) < 0.4)
										continue; // ragged edges
									int idx = (int) (x - baseX) | ((int) (y - baseY) << SHIFT) | ((int) (z - baseZ) << (2 * SHIFT));
									if (data[idx] != ORE_HOST[t])
										continue;

									if (ORES[t] == GOLD_ORE) {
										double depth = y - TBASE;
										double boundary = layer1(x, z);
										if (depth < boundary - 64 || depth >= boundary - LAYER_BLEND)
											continue;
									}

									if (ORE_HOST[t] != MOSS && isMossZone(x, y, z))
										continue;

									data[idx] = ORES[t];
								}
					}
		}
	}

	private static void carveCaves(byte[] data, long cx, long cy, long cz) {
		long baseX = cx * SIZE, baseY = cy * SIZE, baseZ = cz * SIZE;

		final int n = CAVE_N;
		final int step = CAVE_STEP;
		final int nn = n * n;

		float[][] bufs = CAVE_G.get();
		float[] ga = bufs[0], gb = bufs[1];

		fillCaveGrids(ga, gb, baseX, baseY, baseZ);

		final int cells = SIZE / step;
		final double[] l2 = CAVE_L2.get(); // layer2 per (kx, kz) column, computed lazily
		Arrays.fill(l2, Double.NaN);

		int[] off = {
				0, 1, n, n + 1,
				nn, nn + 1, nn + n, nn + n + 1
		};

		for (int kz = 0; kz < cells; kz++)
			for (int ky = 0; ky < cells; ky++) {
				final double cellY = (baseY + ky * step) + step / 2.0;
				final double wTop = caveWidthAt(baseY + ky * step + step - 1); // widest the cave gets inside this row of cells
				final boolean mossY = cellY > MOSS_Y0 && cellY < MOSS_Y3;      // the only heights where moss/snow zones exist
				for (int kx = 0; kx < cells; kx++) {
					int i = kz * nn + ky * n + kx;

					float amin = Float.MAX_VALUE;
					float amax = -Float.MAX_VALUE;
					float bmin = Float.MAX_VALUE;
					float bmax = -Float.MAX_VALUE;

					for (int o : off) {
						float a = ga[i + o];
						float b = gb[i + o];

						if (a < amin) amin = a;
						if (a > amax) amax = a;
						if (b < bmin) bmin = b;
						if (b > bmax) bmax = b;
					}

					final long cwx = baseX + kx * step, cwz = baseZ + kz * step;
					final int col = kz * cells + kx;
					double l2v = l2[col];
					if (l2v != l2v) l2[col] = l2v = layer2(cwx, cwz);
					final boolean magmaLayer = cellY - TBASE > l2v + LAYER_BLEND;

					// cheap bound: no biome can make the shell wider than this, so nothing in the cell can change
					final double lim1 = magmaLayer ? wTop + MAGMA_WALL_THICKNESS : (mossY ? wTop * MOSS_K : wTop);
					if (amin > lim1 || amax < -lim1 || bmin > lim1 || bmax < -lim1)
						continue;

					int biome = CB_NONE;
					double cellMoss = 0; // "zone weight" for whichever biome won
					for (int b : CB_ORDER) {
						cellMoss = zoneWeightCell(b, cwx, cellY, cwz, magmaLayer);
						if (cellMoss > 0) { biome = b; break; }
					}
					boolean magmaCave = biome == CB_OBSIDIAN || biome == CB_CRYSTAL || biome == CB_BASALT;
					double shellMul = 1 + (MOSS_K - 1) * cellMoss;

					final double lim2 = magmaCave ? wTop + MAGMA_WALL_THICKNESS : wTop * shellMul; // exact widest shell of this cell
					if (amin > lim2 || amax < -lim2 || bmin > lim2 || bmax < -lim2)
						continue;

					for (int lz = 0; lz < step; lz++)
						for (int ly = 0; ly < step; ly++) {
							final int y = ky * step + ly;
							final int z = kz * step + lz;

							final double caveWidth = caveWidthAt(baseY + y); // same curve as before, depends on y only
							final double shell = magmaCave ? caveWidth + MAGMA_WALL_THICKNESS : caveWidth * shellMul;

							final double fy = ly / (double) step;
							final double fz = lz / (double) step;

							for (int lx = 0; lx < step; lx++) {
								int x = kx * step + lx;

								int idx = x | (y << SHIFT) | (z << (2 * SHIFT));

								if (data[idx] == AIR)
									continue;

								double fx = lx / (double) step;

								double a = tri(ga, i, fx, fy, fz);
								if (a > shell || a < -shell)
									continue;

								double b = tri(gb, i, fx, fy, fz);
								if (b > shell || b < -shell)
									continue;

								if (a <= caveWidth && a >= -caveWidth && b <= caveWidth && b >= -caveWidth) {
									data[idx] = AIR;
								} else if (biome == CB_OBSIDIAN || biome == CB_CRYSTAL || biome == CB_BASALT || cellMoss > 0.1 + 0.4 * hash3((int) (baseX + x), (int) (baseY + y), (int) (baseZ + z), 0x4D)) {
									if (replaceable(biome, data[idx]))
										data[idx] = CB_BLOCK[biome];
								}
							}
						}
				}
			}
	}

	private static final int[][] DIRS = { {1,0,0}, {-1,0,0}, {0,1,0}, {0,-1,0}, {0,0,1}, {0,0,-1} };
	private static final byte[] ICE_MAT = { ICE }, CRYSTAL_MAT = { RUBY, SAPPHIRE, AMETHYST, DIAMOND, QUARTZ };
	private static final int ICICLE_ODDS = 4; // 1 in N cells attempts an icicle (lower = denser)
	private static final int CRYSTAL_ICICLE_ODDS = 1; // 1 in N cells in crystal caves (1 = every cell tries)
	private static final int ICICLE_RETRIES = 8; // random re-rolls per cell when the spot is taken
	private static final int ICICLE_NONE = 0, ICICLE_BLOCKED = 1, ICICLE_GROWN = 2;

	private static boolean isIcicleBlock(byte b) {
		return b == ICE || b == RUBY || b == SAPPHIRE || b == AMETHYST || b == DIAMOND;
	}

	/** True if any of the 26 neighbours of this cell is already icicle material. */
	private static boolean icicleNearby(long wx, long wy, long wz) {
		for (byte dx = -1; dx <= 1; dx++)
			for (byte dy = -1; dy <= 1; dy++)
				for (byte dz = -1; dz <= 1; dz++)
					if (isIcicleBlock(getBlock(wx + dx, wy + dy, wz + dz)))
						return true;
		return false;
	}

	private static void caveFeatures(long cx, long cy, long cz) {
		if (!caves)
			return;
		long baseX = cx * SIZE, baseY = cy * SIZE, baseZ = cz * SIZE;
		boolean snowY = baseY + SIZE > MOSS_Y0 && baseY < MOSS_Y3;
		boolean magmaY = baseY + SIZE > TBASE + LAYER2 - 300;
		Octree d = world.chunk(cx, cy, cz);
		if ((!snowY && !magmaY) || d == null || d == World.UNLOADED)
			return;
		Random r = new Random(World.seed(cx, cy, cz) ^ 0x1C1C1EL);
		Random rg = new Random(World.seed(cx, cy, cz) ^ 0x6E57C0L);
		for (int lx = 0; lx < SIZE; lx += 4)
			for (int ly = 0; ly < SIZE; ly += 4)
				for (int lz = 0; lz < SIZE; lz += 4) {
					int odds = ICICLE_ODDS;
					boolean crystal = magmaY && deepCrystalZone(baseX + lx + 2, baseY + ly + 2, baseZ + lz + 2);
					if (crystal) {
						odds = CRYSTAL_ICICLE_ODDS;
						if (rg.nextInt(GEM_SPIKE_ODDS) == 0)
							gemSpike(baseX + lx + rg.nextInt(4), baseY + ly + rg.nextInt(4), baseZ + lz + rg.nextInt(4), rg);
					}
					if (r.nextInt(odds) != 0)
						continue;
					growIcicle(baseX + lx, baseY + ly, baseZ + lz, r);
				}
	}

	static final int GEM_SPIKE_ODDS = 4; // 1 in N crystal-cave cells
	static final int GEM_SPIKE_TRIES = 6;
	private static final long[][] GEM_PLUS = { {0,0,0}, {1,0,0}, {-1,0,0}, {0,0,1}, {0,0,-1} };
	private static final byte[] GEM_SPIKE_BLOCKS = { TANZANITE, RHODONITE, TOPAZ };

	private static void gemSpike(long cellX, long cellY, long cellZ, Random r) {
		for (int t = 0; t < GEM_SPIKE_TRIES; t++) {
			long x = cellX + r.nextInt(4), y = cellY + r.nextInt(4), z = cellZ + r.nextInt(4);
			int s = r.nextBoolean() ? 1 : -1;
			byte blk = GEM_SPIKE_BLOCKS[r.nextInt(GEM_SPIKE_BLOCKS.length)];
			if (getBlock(x, y + s, z) != ASH) continue;
			boolean ok = getBlock(x, y - s, z) == AIR;
			for (int i = 0; i < GEM_PLUS.length && ok; i++)
				ok = getBlock(x + GEM_PLUS[i][0], y, z + GEM_PLUS[i][2]) == AIR;
			if (!ok) continue;
			for (long[] o : GEM_PLUS) setBlock(x + o[0], y, z + o[2], blk);
			setBlock(x, y - s, z, blk);
			return;
		}
	}

	private static void growIcicle(long cellX, long cellY, long cellZ, Random r) {
		for (int attempt = 0; attempt < ICICLE_RETRIES; attempt++) {
			long x = cellX + r.nextInt(4), y = cellY + r.nextInt(4), z = cellZ + r.nextInt(4);
			if (icicle(x, y, z, DIRS[r.nextInt(6)], r, true) != ICICLE_BLOCKED)
				return; // grown, or not a valid spot at all (original behaviour)
		}
	}

	private static int icicle(long wx, long wy, long wz, int[] g, Random r, boolean needZone) {
		if (getBlock(wx, wy, wz) != AIR)
			return ICICLE_NONE;
		long sx = wx - g[0], sy = wy - g[1], sz = wz - g[2];
		byte base = getBlock(sx, sy, sz);
		int biome = base == SNOW ? CB_SNOW : base == ASH ? CB_CRYSTAL : CB_NONE;
		if (biome == CB_NONE || (needZone && (biome == CB_CRYSTAL
				? !deepCrystalZone(sx, sy, sz) : zoneAt(biome, sx, sy, sz) <= 0)))
			return ICICLE_NONE;
		if (icicleNearby(wx, wy, wz))
			return ICICLE_BLOCKED;
		byte[] mat = biome == CB_SNOW ? ICE_MAT : CRYSTAL_MAT;
		byte block = mat[r.nextInt(mat.length)];

		int ga = g[0] != 0 ? 0 : g[1] != 0 ? 1 : 2;
		double[] t = new double[3];
		if (r.nextInt(10) < 3) // diagonal tilt
			t[(ga + 1 + r.nextInt(2)) % 3] = (r.nextBoolean() ? 1 : -1) * (r.nextBoolean() ? 0.5 : 1.0);

		int len = 5 + r.nextInt(5);
		for (int i = 0; i < len; i++) {
			long x = wx + Math.round(g[0] * i + t[0] * i);
			long y = wy + Math.round(g[1] * i + t[1] * i);
			long z = wz + Math.round(g[2] * i + t[2] * i);
			if (getBlock(x, y, z) != AIR)
				break;
			setBlock(x, y, z, block);
			if (i > 1 && i < 4) {
				arm(x, y, z, (ga + 1) % 3, 1, block);  arm(x, y, z, (ga + 1) % 3, -1, block);
				arm(x, y, z, (ga + 2) % 3, 1, block);  arm(x, y, z, (ga + 2) % 3, -1, block);
			}
		}
		return ICICLE_GROWN;
	}

	private static void arm(long x, long y, long z, int axis, int s, byte block) {
		long[] c = { x, y, z };
		c[axis] += s;
		if (getBlock(c[0], c[1], c[2]) == AIR)
			setBlock(c[0], c[1], c[2], block);
	}

	/** First y in [baseY, baseY+SIZE) holding `a` or `b` with air directly above, or Long.MIN_VALUE. */
	private static long findSurface(long wx, long wz, long baseY, byte a, byte b) {
		for (long yy = baseY; yy < baseY + SIZE; yy++) {
			byte blk = getBlock(wx, yy, wz);
			if ((blk == a || blk == b) && getBlock(wx, yy - 1, wz) == AIR)
				return yy;
		}
		return Long.MIN_VALUE;
	}

	// Cave basins: big open chambers inside the slate layer
	static final int BASIN_CELL = 160, BASIN_PAD = 64, BASIN_PERCENT = 22; // % of cells that hold a basin
	static final int BASIN_TRIES = 160, BASIN_TREE_TRIES = 14;
	private static final int[] DOWN = { 0, 1, 0 }, UP = { 0, -1, 0 }; // +y is down in this world

	private record BasinEntry(long gx, long gz, double[] b) { }
	private static final ConcurrentHashMap<Long, BasinEntry> BASIN_CACHE = new ConcurrentHashMap<>();

	/** {ox, oy, oz, rx, ry, rz, biome} for the basin owned by this 2D cell, or null. Returned arrays are read-only. */
	private static double[] basinAt(long gx, long gz) {
		long k = gx * 0x9E3779B97F4A7C15L ^ Long.rotateLeft(gz * 0xC2B2AE3D27D4EB4FL, 31);
		BasinEntry e = BASIN_CACHE.get(k);
		if (e != null && e.gx == gx && e.gz == gz) return e.b;
		double[] b = computeBasin(gx, gz);
		if (BASIN_CACHE.size() > 8192) BASIN_CACHE.clear();
		BASIN_CACHE.put(k, new BasinEntry(gx, gz, b));
		return b;
	}

	/** {ox, oy, oz, rx, ry, rz, biome} for the basin owned by this 2D cell, or null. */
	private static double[] computeBasin(long gx, long gz) {
		int ix = (int) gx, iz = (int) gz;
		if (hash3(ix, 0, iz, 0xBA5) * 100 >= BASIN_PERCENT)
			return null;
		double ox = (gx + 0.2 + 0.6 * hash3(ix, 0, iz, 0xBA6)) * BASIN_CELL;
		double oz = (gz + 0.2 + 0.6 * hash3(ix, 0, iz, 0xBA7)) * BASIN_CELL;
		double rx = 22 + 18 * hash3(ix, 0, iz, 0xBA8), rz = 22 + 18 * hash3(ix, 0, iz, 0xBA9);
		double ry = 14 + 8 * hash3(ix, 0, iz, 0xBAA); // tall enough for trees
		double lo = layer1(ox, oz) + ry + 24;
		double hi = Math.min(layer2(ox, oz) - ry - 8, BASIN_MAX_Y - TBASE - ry); // oy = TBASE + (lo..hi)
		if (hi <= lo)
			return null;
		double oy = TBASE + lo + (hi - lo) * hash3(ix, 0, iz, 0xBAB);
		int biome = noise(ox / 512.0, oz / 512.0) > 1.4 ? CB_SNOW : CB_MOSS; // snow only under snowy biomes
		return new double[] { ox, oy, oz, rx, ry, rz, biome };
	}

	private static double basinRaw(double[] b, double x, double y, double z) {
		double dx = (x - b[0]) / b[3], dy = (y - b[1]) / b[4], dz = (z - b[2]) / b[5];
		return dx * dx + dy * dy + dz * dz;
	}

	/** Ellipsoid distance (<= 1 is inside) with a noisy, lumpy outline. */
	private static double basinShape(double[] b, double x, double y, double z) {
		double wob = 1 + 0.25 * (noise3(x / 18.0, y / 14.0, z / 18.0, 0xBAC) - 0.5);
		return basinRaw(b, x, y, z) / (wob * wob);
	}

	/** Flat-ish floor with gentle bumps. */
	private static double basinFloor(double[] b, double x, double z) {
		return b[1] + 0.4 * b[4] + (noise3(x / 12.0, 0, z / 12.0, 0xBAD) - 0.5) * 3;
	}

	private static byte basinBlock(double[] b, double fd) {
		boolean snow = (int) b[6] == CB_SNOW;
		if (fd > 0) // floor
			return snow ? SNOW : (fd <= 1 ? GRASS : DIRT); // grass floor so trees can grow
		return snow ? SNOW : MOSS;
	}

	private static void carveBasins(byte[] data, long cx, long cy, long cz) {
		if (cy * SIZE > BASIN_MAX_Y + 64)
			return;
		long baseX = cx * SIZE, baseY = cy * SIZE, baseZ = cz * SIZE;
		if (baseY + SIZE - 1 < TBASE + 40)
			return; // basins never get this shallow
		for (long gx = Math.floorDiv(baseX - BASIN_PAD, (long) BASIN_CELL); gx <= Math.floorDiv(baseX + SIZE - 1 + BASIN_PAD, (long) BASIN_CELL); gx++)
			for (long gz = Math.floorDiv(baseZ - BASIN_PAD, (long) BASIN_CELL); gz <= Math.floorDiv(baseZ + SIZE - 1 + BASIN_PAD, (long) BASIN_CELL); gz++) {
				double[] b = basinAt(gx, gz);
				if (b != null)
					shapeBasin(data, b, baseX, baseY, baseZ);
			}
	}

	/** Returns the nearest basin's cave-biome fog type near/inside a basin. */
	static int basinFogBiome(long wx, long wy, long wz) {
		if (wy > BASIN_MAX_Y + 64 || wy < TBASE + 40)
			return CB_NONE;
		long gx0 = Math.floorDiv(wx, (long) BASIN_CELL), gz0 = Math.floorDiv(wz, (long) BASIN_CELL);
		double best = Double.POSITIVE_INFINITY;
		int result = CB_NONE;
		for (long gx = gx0 - 1; gx <= gx0 + 1; gx++)
			for (long gz = gz0 - 1; gz <= gz0 + 1; gz++) {
				double[] basin = basinAt(gx, gz);
				if (basin == null) continue;
				double shape = basinShape(basin, wx + 0.5, wy + 0.5, wz + 0.5);
				// Expand the basin's biome influence into nearby cave space. The fog
				// renderer uses this as a hard override, so adjacent cave types cannot
				// create competing dark patches around a basin.
				if (shape < best && shape < 3.0) { best = shape; result = (int) basin[6]; }
			}
		return result;
	}

	/** Smooth influence around the basin edge; prevents abrupt fog patches in nearby caves. */
	static double basinFogWeight(long wx, long wy, long wz) {
		if (wy > BASIN_MAX_Y + 64 || wy < TBASE + 40) return 0;
		long gx0 = Math.floorDiv(wx, (long) BASIN_CELL), gz0 = Math.floorDiv(wz, (long) BASIN_CELL);
		double weight = 0;
		for (long gx = gx0 - 1; gx <= gx0 + 1; gx++)
			for (long gz = gz0 - 1; gz <= gz0 + 1; gz++) {
				double[] basin = basinAt(gx, gz);
				if (basin == null) continue;
				double shape = basinShape(basin, wx + 0.5, wy + 0.5, wz + 0.5);
				// Full basin tint in the chamber, feathered out over the irregular rim.
				weight = Math.max(weight, 1.0 - smoothstep(0.78, 1.65, shape));
			}
		return weight;
	}

	/** Locate a real cave-noise air point near the basin; candidates are deterministic. */
	private static double[] basinCaveTarget(double[] b) {
		double best = Double.POSITIVE_INFINITY;
		double[] target = null;
		int[] dirs = { 0, 1, 2, 3, 4, 5, 6, 7 };
		for (int d : dirs) {
			double angle = d * (Math.PI / 4.0);
			for (int dist = (int) Math.ceil(Math.max(b[3], b[5])) + 4; dist <= Math.max(b[3], b[5]) + 36; dist += 4)
				for (int yo = -16; yo <= 16; yo += 8) {
					double x = b[0] + Math.cos(angle) * dist;
					double y = b[1] + yo;
					double z = b[2] + Math.sin(angle) * dist;
					if (y < TBASE + 40 || y > BASIN_MAX_Y + 64 || basinShape(b, x, y, z) <= 1.15 || !caveAir(x, y, z))
						continue;
					double score = dist * dist + yo * yo;
					if (score < best) {
						best = score;
						target = new double[] { x, y, z };
					}
				}
		}
		return target;
	}

	private static void shapeBasin(byte[] data, double[] b, long baseX, long baseY, long baseZ) {
		long x0 = Math.max(baseX, (long) Math.floor(b[0] - b[3] * 1.5)), x1 = Math.min(baseX + SIZE - 1, (long) Math.ceil(b[0] + b[3] * 1.5));
		long y0 = Math.max(baseY, (long) Math.floor(b[1] - b[4] * 1.5)), y1 = Math.min(baseY + SIZE - 1, (long) Math.ceil(b[1] + b[4] * 1.2));
		long z0 = Math.max(baseZ, (long) Math.floor(b[2] - b[5] * 1.5)), z1 = Math.min(baseZ + SIZE - 1, (long) Math.ceil(b[2] + b[5] * 1.5));
		double floorCap = b[1] + 0.4 * b[4];
		for (long x = x0; x <= x1; x++)
			for (long y = y0; y <= y1; y++)
				for (long z = z0; z <= z1; z++) {
					double px = x + 0.5, py = y + 0.5, pz = z + 0.5;
					if (basinRaw(b, px, Math.min(py, floorCap), pz) > 1.7)
						continue; // cheap cull before any noise
					int idx = (int) (x - baseX) | ((int) (y - baseY) << SHIFT) | ((int) (z - baseZ) << (2 * SHIFT));
					if (data[idx] == AIR)
						continue;
					double fl = basinFloor(b, px, pz), s = basinShape(b, px, py, pz), fd = py - fl;
					if (fd <= 0 && s <= 1) {
						data[idx] = AIR;
						continue;
					}
					// coat the shell: ceiling/walls (fd <= 0) or the 3 blocks under the floor
					boolean shell = fd > 0 ? fd <= 3 && basinShape(b, px, floorCap, pz) <= 1.3 : s <= 1.3;
					byte cur = data[idx];
					if (shell && (cur == STONE || cur == SLATE))
						data[idx] = basinBlock(b, fd);
				}

		// Short connector: find an actual point in the generated cave noise just
		// outside the basin, then carve only the path needed to reach that cave.
		double[] target = basinCaveTarget(b);
		if (target != null) {
			double dx = target[0] - b[0], dy = target[1] - b[1], dz = target[2] - b[2];
			int steps = (int) Math.ceil(Math.sqrt(dx * dx + dy * dy + dz * dz) * 1.5);
			for (int i = 0; i <= steps; i++) {
				double t = i / (double) Math.max(1, steps);
				double px = b[0] + dx * t, py = b[1] + dy * t, pz = b[2] + dz * t;
				long ax = (long) Math.floor(px - 2.5), bx = (long) Math.ceil(px + 2.5);
				long ay = (long) Math.floor(py - 2.5), by = (long) Math.ceil(py + 2.5);
				long az = (long) Math.floor(pz - 2.5), bz = (long) Math.ceil(pz + 2.5);
				for (long x = Math.max(baseX, ax); x <= Math.min(baseX + SIZE - 1, bx); x++)
					for (long y = Math.max(baseY, ay); y <= Math.min(baseY + SIZE - 1, by); y++)
						for (long z = Math.max(baseZ, az); z <= Math.min(baseZ + SIZE - 1, bz); z++) {
							double qx = x + 0.5 - px, qy = y + 0.5 - py, qz = z + 0.5 - pz;
							if (qx*qx + qy*qy + qz*qz <= 6.25) {
								int idx = (int) (x - baseX) | ((int) (y - baseY) << SHIFT) | ((int) (z - baseZ) << (2 * SHIFT));
								data[idx] = AIR;
							}
						}
			}
		}
	}

	private static void basinFeatures(long cx, long cy, long cz) {
		if (cy * SIZE > BASIN_MAX_Y + 64)
			return;
		if (!caves)
			return;
		long baseX = cx * SIZE, baseY = cy * SIZE, baseZ = cz * SIZE;
		if (baseY + SIZE - 1 < TBASE + 40)
			return;
		for (long gx = Math.floorDiv(baseX - BASIN_PAD, (long) BASIN_CELL); gx <= Math.floorDiv(baseX + SIZE - 1 + BASIN_PAD, (long) BASIN_CELL); gx++)
			for (long gz = Math.floorDiv(baseZ - BASIN_PAD, (long) BASIN_CELL); gz <= Math.floorDiv(baseZ + SIZE - 1 + BASIN_PAD, (long) BASIN_CELL); gz++) {
				double[] b = basinAt(gx, gz);
				if (b == null)
					continue;
				Random r = new Random(World.seed(cx, cy, cz) ^ (gx * 31 + gz) ^ 0xBA51L);
				if ((int) b[6] == CB_SNOW)
					basinIcicles(b, r, baseX, baseY, baseZ);
				else
					basinTrees(b, r, baseX, baseY, baseZ);
			}
	}

	private static void basinIcicles(double[] b, Random r, long baseX, long baseY, long baseZ) {
		for (int i = 0; i < BASIN_TRIES; i++) {
			long x = baseX + r.nextInt(SIZE), y = baseY + r.nextInt(SIZE), z = baseZ + r.nextInt(SIZE);
			if (basinShape(b, x + 0.5, y + 0.5, z + 0.5) > 0.9)
				continue;
			int roll = r.nextInt(100);
			int[] g = roll < 55 ? DOWN : roll < 80 ? UP : DIRS[r.nextInt(6)]; // mostly hanging from the ceiling
			long[] s = seekSurface(x, y, z, g);
			if (s != null)
				icicle(s[0], s[1], s[2], g, r, false);
		}
	}

	private static void basinTrees(double[] b, Random r, long baseX, long baseY, long baseZ) {
		for (int i = 0; i < BASIN_TREE_TRIES; i++) {
			long x = baseX + r.nextInt(SIZE), z = baseZ + r.nextInt(SIZE);
			double dx = (x - b[0]) / b[3], dz = (z - b[2]) / b[5];
			if (dx * dx + dz * dz > 0.55)
				continue; // keep trees off the sloped edges
			long ty = findSurface(x, z, baseY, GRASS, GRASS);
			if (ty == Long.MIN_VALUE || Math.abs(ty - b[1]) > b[4] * 1.5)
				continue; // not this basin's floor
			int th = 4 + r.nextInt(2);
			boolean clear = true;
			for (long yy = ty - 1; yy >= ty - th - 2 && clear; yy--)
				clear = getBlock(x, yy, z) == AIR;
			if (clear)
				buildTree(x, ty, z, th, r);
		}
	}

	/** Walks from an air cell backwards along growth direction g to the wall; returns the last air cell. */
	private static long[] seekSurface(long x, long y, long z, int[] g) {
		if (getBlock(x, y, z) != AIR)
			return null;
		for (byte i = 0; i < 48; i++) {
			if (getBlock(x - g[0], y - g[1], z - g[2]) != AIR)
				return new long[] { x, y, z };
			x -= g[0]; y -= g[1]; z -= g[2];
		}
		return null;
	}

	static final int PYR_CELL = 256, PYR_H = 100, PYR_SKIRT = 12, PYR_MENGER_GAP = 1000; // PYR_CELL: multiple of 64, >= 2*PYR_H
	static final double PYR_CHANCE = 1.0 / 10000;

	record PyramidSite(long ax, long az, long baseY, byte block) { }
	private static final PyramidSite NO_PYRAMID = new PyramidSite(0, 0, 0, AIR);
	private static final ConcurrentHashMap<Long, PyramidSite> PYRAMIDS = new ConcurrentHashMap<>();

	static PyramidSite pyramidSite(long gx, long gz) {
		if (hash3((int) gx, 0, (int) gz, 0x9A7A) >= PYR_CHANCE) return null;
		final long key = (gx << 32) ^ (gz & 0xFFFFFFFFL);
		PyramidSite s = PYRAMIDS.get(key);
		if (s == null) {
			if (PYRAMIDS.size() > 4096) PYRAMIDS.clear();
			s = computePyramid(gx, gz);
			PYRAMIDS.put(key, s);
		}
		return s == NO_PYRAMID ? null : s;
	}

	private static PyramidSite computePyramid(long gx, long gz) {
		int ix = (int) gx, iz = (int) gz;
		// The centre is jittered so the whole footprint stays inside this cell.
		long ax = gx * PYR_CELL + PYR_H + (long) (hash3(ix, 0, iz, 0x9A7B) * (PYR_CELL - 2 * PYR_H));
		long az = gz * PYR_CELL + PYR_H + (long) (hash3(ix, 0, iz, 0x9A7C) * (PYR_CELL - 2 * PYR_H));
		if (valleyMask(ax, az) > 0) return NO_PYRAMID; // no pyramids in valley regions
		final double gap2 = (double) PYR_MENGER_GAP * PYR_MENGER_GAP;
		for (long mx = Math.floorDiv(ax - PYR_MENGER_GAP, (long) MENGER_CELL); mx <= Math.floorDiv(ax + PYR_MENGER_GAP, (long) MENGER_CELL); mx++)
			for (long mz = Math.floorDiv(az - PYR_MENGER_GAP, (long) MENGER_CELL); mz <= Math.floorDiv(az + PYR_MENGER_GAP, (long) MENGER_CELL); mz++) {
				MengerSite m = mengerSite(mx, mz);
				if (!m.valid) continue;
				double dx = m.ax - ax, dz = m.az - az;
				if (dx * dx + dz * dz < gap2) return NO_PYRAMID; // too close to a sponge
			}
		long base = Long.MIN_VALUE; // lowest ground (largest y, +y is down) under the footprint
		for (int i = -1; i <= 1; i++)
			for (int j = -1; j <= 1; j++)
				base = Math.max(base, mengerSurfaceY(ax + i * (PYR_H - 10), az + j * (PYR_H - 10)));
		byte block = new Random(World.seed(gx, 0, gz) ^ 0x7079L).nextBoolean() ? CHECKERBOARD : TILE;
		return new PyramidSite(ax, az, base, block);
	}

	/** Writes this chunk's slice of the pyramid into the dense array (allocating it if the chunk was empty). */
	private static byte[] stampPyramid(byte[] data, PyramidSite s, long cx, long cy, long cz) {
		final long bx = cx * SIZE, by = cy * SIZE, bz = cz * SIZE;
		final long yBot = s.baseY + PYR_SKIRT;
		if (by > yBot || by + SIZE - 1 < s.baseY - (PYR_H - 1)) return data;
		final long x0 = Math.max(bx, s.ax - (PYR_H - 1)), x1 = Math.min(bx + SIZE - 1, s.ax + (PYR_H - 1));
		final long z0 = Math.max(bz, s.az - (PYR_H - 1)), z1 = Math.min(bz + SIZE - 1, s.az + (PYR_H - 1));
		if (x0 > x1 || z0 > z1) return data;
		if (data == null) data = denseBuf();
		for (long z = z0; z <= z1; z++)
			for (long x = x0; x <= x1; x++) {
				long d = Math.max(Math.abs(x - s.ax), Math.abs(z - s.az));
				long ya = Math.max(by, s.baseY - (PYR_H - 1 - d)); // layer height shrinks by 1 per block from the centre
				long yb = Math.min(by + SIZE - 1, yBot);
				if (ya > yb) continue;
				int i = (int) (x - bx) | ((int) (ya - by) << SHIFT) | ((int) (z - bz) << (2 * SHIFT));
				for (long y = ya; y <= yb; y++, i += SIZE) data[i] = s.block;
			}
		return data;
	}

	// ---- Surface Menger sponges ----
	// Candidates are world-grid aligned, so each intersecting chunk independently generates its own slice.
	static final int MENGER_CELL = 768;
	private static final int MENGER_MAX_SIZE = 243;

	private static long mengerSurfaceY(long wx, long wz) {
		if (!terrain3D) return terrainHeight(wx, wz);
		double half = 0.5 * TK * Math.abs(amp) * TDIV;
		double lift = terrainLift(wx, wz), plains = plainsAt(wx, wz);
		long lo = (long) Math.floor(TBASE - half - lift) - 2;
		long hi = (long) Math.ceil(TBASE + half + Math.max(0, -lift)) + 2;
		for (int i = 0; i < 64 && hi - lo > 1; i++) {
			long mid = lo + (hi - lo) / 2;
			if (density(wx, mid, wz, plains, lift) > 0) hi = mid; else lo = mid;
		}
		return hi - 1;
	}

	static final class MengerSite {
		final long gx, gz, ax, az, surface; final int size; final byte block; final boolean valid;
		MengerSite(long gx, long gz) { this.gx = gx; this.gz = gz; ax = az = surface = 0; size = 0; block = AIR; valid = false; }
		MengerSite(long gx, long gz, long ax, long az, long surface, int size, byte block) {
			this.gx = gx; this.gz = gz; this.ax = ax; this.az = az; this.surface = surface; this.size = size; this.block = block; valid = true;
		}
	}
	private static final ConcurrentHashMap<Long, MengerSite> MENGER_SITES = new ConcurrentHashMap<>();

	static MengerSite mengerSite(long gx, long gz) {
		long k = gx * 0x9E3779B97F4A7C15L ^ Long.rotateLeft(gz * 0xC2B2AE3D27D4EB4FL, 31);
		MengerSite s = MENGER_SITES.get(k);
		if (s != null && s.gx == gx && s.gz == gz) return s;
		s = computeMengerSite(gx, gz);
		if (MENGER_SITES.size() > 4096) MENGER_SITES.clear();
		MENGER_SITES.put(k, s);
		return s;
	}

	private static MengerSite computeMengerSite(long gx, long gz) {
		int ix = (int) gx, iz = (int) gz;
		long ax = gx * MENGER_CELL + 32 + (long) (hash3(ix, 0, iz, 0x4D5351) * (MENGER_CELL - 64));
		long az = gz * MENGER_CELL + 32 + (long) (hash3(ix, 0, iz, 0x4D5352) * (MENGER_CELL - 64));
		if (valleyMask(ax, az) > 0) return new MengerSite(gx, gz);
		double plains = plainsAt(ax, az);
		double terrainRoll = hash3(ix, 0, iz, 0x4D5353);
		if (plains < 0.65 ? terrainRoll > 0.50 : terrainRoll > 0.72) return new MengerSite(gx, gz); // cheap reject first
		double slope = Math.max(
				Math.max(Math.abs(mengerSurfaceY(ax - 12, az) - mengerSurfaceY(ax + 12, az)),
						Math.abs(mengerSurfaceY(ax, az - 12) - mengerSurfaceY(ax, az + 12))),
				Math.max(Math.abs(mengerSurfaceY(ax - 12, az - 12) - mengerSurfaceY(ax + 12, az + 12)),
						Math.abs(mengerSurfaceY(ax - 12, az + 12) - mengerSurfaceY(ax + 12, az - 12))));
		if (plains < 0.65 ? slope > 32 : slope > 14) return new MengerSite(gx, gz);
		double iterRoll = hash3(ix, 0, iz, 0x4D5354);
		int size = iterRoll < 0.01 ? 243 : iterRoll < 0.60 ? 9 : iterRoll < 0.90 ? 27 : 81;
		byte block = new Random(World.seed(gx, 0, gz) ^ 0x4D454E474552L).nextBoolean() ? BRICKS : OAK_PLANKS;
		return new MengerSite(gx, gz, ax, az, mengerSurfaceY(ax, az), size, block);
	}

	private static void mengerSpongeFeatures(long cx, long cy, long cz) {
		long baseX = cx * SIZE, baseY = cy * SIZE, baseZ = cz * SIZE;
		long gx0 = Math.floorDiv(baseX - MENGER_CELL - MENGER_MAX_SIZE / 2, (long) MENGER_CELL);
		long gx1 = Math.floorDiv(baseX + SIZE + MENGER_MAX_SIZE / 2, (long) MENGER_CELL);
		long gz0 = Math.floorDiv(baseZ - MENGER_CELL - MENGER_MAX_SIZE / 2, (long) MENGER_CELL);
		long gz1 = Math.floorDiv(baseZ + SIZE + MENGER_MAX_SIZE / 2, (long) MENGER_CELL);
		for (long gx = gx0; gx <= gx1; gx++) for (long gz = gz0; gz <= gz1; gz++) {
			MengerSite s = mengerSite(gx, gz);
			if (!s.valid) continue;
			final int size = s.size; final long ax = s.ax, az = s.az, surface = s.surface; final byte block = s.block;
			long topY = surface - size + 1;
			if (baseY > surface || baseY + SIZE <= topY) continue;
			long x0 = Math.max(baseX, ax - size / 2), x1 = Math.min(baseX + SIZE - 1, ax - size / 2 + size - 1);
			long y0 = Math.max(baseY, topY), y1 = Math.min(baseY + SIZE - 1, surface);
			long z0 = Math.max(baseZ, az - size / 2), z1 = Math.min(baseZ + SIZE - 1, az - size / 2 + size - 1);
			if (x0 > x1 || y0 > y1 || z0 > z1) continue;
			for (long wx = x0; wx <= x1; wx++) for (long wy = y0; wy <= y1; wy++) for (long wz = z0; wz <= z1; wz++) {
				int lx = (int) (wx - (ax - size / 2)), ly = (int) (wy - topY), lz = (int) (wz - (az - size / 2));
				if (mengerSolid(lx, ly, lz)) setBlock(wx, wy, wz, block);
				else if (getBlock(wx, wy, wz) != AIR) setBlock(wx, wy, wz, AIR);
			}
		}
	}

	private static boolean mengerSolid(int x, int y, int z) {
		while (x > 0 || y > 0 || z > 0) {
			int middle = (x % 3 == 1 ? 1 : 0) + (y % 3 == 1 ? 1 : 0) + (z % 3 == 1 ? 1 : 0);
			if (middle >= 2) return false;
			x /= 3; y /= 3; z /= 3;
		}
		return true;
	}

	// ---- Autumn forest: rare, plains only, autumn grass + dense birch trees ----
	static final double AUTUMN_BIOME_MIN = 0.8, AUTUMN_BIOME_MAX = 1.3; // same "plains" band the locator uses
	static final double AUTUMN_SCALE = 300, AUTUMN_THRESHOLD = 0.85;
	static final byte AUTUMN_TREE_SPACING = 4, AUTUMN_TREE_PERCENT = 80; // grid step and % of cells that try a tree
	private static final byte[] AUTUMN_LEAVES = { RED_LEAVES, ORANGE_LEAVES, YELLOW_LEAVES };

	static boolean isAutumnForest(long wx, long wz) {
		return isAutumnForest(wx, wz, biomeAt(wx, wz));
	}

	/** biomeVal is the already computed noise(wx / 512, wz / 512). */
	static boolean isAutumnForest(long wx, long wz, double biomeVal) {
		if (biomeVal < AUTUMN_BIOME_MIN || biomeVal > AUTUMN_BIOME_MAX)
			return false;
		return noise3(wx / AUTUMN_SCALE, 0, wz / AUTUMN_SCALE, 0xAF7) > AUTUMN_THRESHOLD;
	}

	private static boolean autumnChunkPossible(long baseX, long baseZ) {
		long fx0 = (long) Math.floor((baseX - 2) / AUTUMN_SCALE), fx1 = (long) Math.floor((baseX + SIZE + 2) / AUTUMN_SCALE);
		long fz0 = (long) Math.floor((baseZ - 2) / AUTUMN_SCALE), fz1 = (long) Math.floor((baseZ + SIZE + 2) / AUTUMN_SCALE);
		for (long xi = fx0; xi <= fx1 + 1; xi++)
			for (long zi = fz0; zi <= fz1 + 1; zi++)
				if (hash3((int) xi, 0, (int) zi, 0xAF7) > AUTUMN_THRESHOLD) return true;
		return false;
	}

	private static void autumnForestFeatures(long cx, long cy, long cz) {
		long baseX = cx * SIZE, baseY = cy * SIZE, baseZ = cz * SIZE;
		Octree d = world.chunk(cx, cy, cz);
		if (d == null || d == World.UNLOADED || !autumnChunkPossible(baseX, baseZ))
			return;
		if (terrain3D) {
			double half = 0.5 * TK * Math.abs(amp) * TDIV;
			if (baseY + SIZE < TBASE - half - 32 || baseY > TBASE + half + VALLEY_MAX_DEPTH + 32)
				return;
		}

		Random r = new Random(World.seed(cx, cy, cz) ^ 0xA07F0E57L);

		// No chunk-border margin: attempt trees across the entire chunk.
		for (int lx = 0; lx < SIZE; lx += AUTUMN_TREE_SPACING) {
			for (int lz = 0; lz < SIZE; lz += AUTUMN_TREE_SPACING) {
				if (r.nextInt(100) >= AUTUMN_TREE_PERCENT)
					continue;

				long tx = baseX + lx + r.nextInt(3) - 1;
				long tz = baseZ + lz + r.nextInt(3) - 1;

				plantAutumnTree(tx, tz, baseY, r);
			}
		}
	}

	private static void plantAutumnTree(long tx, long tz, long baseY, Random r) {
		int th = 5 + r.nextInt(3);

		if (!isAutumnForest(tx, tz))
			return;

		long ty = findSurface(tx, tz, baseY, AUTUMN_GRASS, AUTUMN_GRASS);
		if (ty == Long.MIN_VALUE)
			return;

		for (long yy = ty - 1; yy >= ty - th - 2; yy--)
			if (getBlock(tx, yy, tz) != AIR)
				return;

		final boolean oak = hash3((int) tx, 0, (int) tz, 0xA07) < 0.5;
		buildAutumnTree(tx, ty, tz, th, r, oak);
	}

	private static void buildAutumnTree(long x, long terrainY, long z, int h, Random rand, boolean oak) {
		final byte log = oak ? OAK_LOG : BIRCH_LOG;
		for (long yy = terrainY - 1; yy >= terrainY - h; yy--) {
			setBlock(x, yy, z, log);
			byte under = getBlock(x, yy + 1, z);
			if (under == GRASS || under == AUTUMN_GRASS)
				setBlock(x, yy + 1, z, DIRT);
		}

		// Main canopy: independently scramble each leaf block's colour
		fillAutumnLeaves(x - 2, terrainY - h + 1, z - 2, x + 3, terrainY - h + 3, z + 3, rand);
		fillAutumnLeaves(x - 1, terrainY - h - 1, z - 1, x + 2, terrainY - h + 1, z + 2, rand);

		long[] fxL = { x - 2, x - 2, x + 2, x + 2 };
		long[] fzL = { z - 2, z + 2, z + 2, z - 2 };
		long[] cxL = { x - 1, x - 1, x + 1, x + 1 };
		long[] czL = { z - 1, z + 1, z + 1, z - 1 };

		for (int i = 0; i < 4; i++) {
			switch (rand.nextInt(10)) {
				case 0:
					setBlock(fxL[i], terrainY - h + 1, fzL[i], AIR);
					break;
				case 1:
					setBlock(fxL[i], terrainY - h + 2, fzL[i], AIR);
					break;
				case 2:
					setBlock(fxL[i], terrainY - h + 1, fzL[i], AIR);
					setBlock(fxL[i], terrainY - h + 2, fzL[i], AIR);
					break;
			}

			if (rand.nextInt(10) == 0) {
				setBlock(cxL[i], terrainY - h - 1, czL[i], AIR);
				setBlock(cxL[i], terrainY - h, czL[i], AIR);
			} else {
				setBlock(cxL[i], terrainY - h - 1, czL[i], AIR);
			}
		}
	}


	private static void fillAutumnLeaves(long x1, long y1, long z1, long x2, long y2, long z2, Random rand) {
		for (long x = x1; x < x2; x += 2) {
			for (long y = y1; y < y2; y += 2) {
				for (long z = z1; z < z2; z += 2) {
					byte leaf = AUTUMN_LEAVES[rand.nextInt(AUTUMN_LEAVES.length)];
					for (long dx = 0; dx < 2 && x + dx < x2; dx++) {
						for (long dy = 0; dy < 2 && y + dy < y2; dy++) {
							for (long dz = 0; dz < 2 && z + dz < z2; dz++) {
								// Preserve trunks: canopy generation must never overwrite birch logs.
								long bx = x + dx, by = y + dy, bz = z + dz;
								if (getBlock(bx, by, bz) == AIR)
									setBlock(bx, by, bz, leaf);
							}
						}
					}
				}
			}
		}
	}

	// ---- Desert glass spheres: rare, hollow 10x10x10 glass balls resting on desert sand ----
	static final int GLASS_CELL = 256;          // one candidate per 256x256 area
	static final int GLASS_PERCENT = 50;        // % of candidate cells that actually hold a sphere
	static final double GLASS_DESERT_MAX = 0.6; // biome noise must be below this (desert is < 0.65)
	static final int GLASS_SIZE = 10;
	static final double GLASS_OUTER2 = 25.0; // shell between radius 4 and 5

	/** Places a solid glass sphere with its bottom resting on the sand at (ax, az), if the spot is valid. */
	private static void buildGlassSphere(long ax, long az, long baseY) {
		long ty = findSurface(ax, az, baseY, SAND, SAND);
		if (ty == Long.MIN_VALUE)
			return;
		for (long yy = ty - 1; yy >= ty - GLASS_SIZE - 1; yy--) // open sky above the sand
			if (getBlock(ax, yy, az) != AIR)
				return;
		final double c = (GLASS_SIZE - 1) / 2.0; // 4.5: centre of a 10-wide box
		for (int i = 0; i < GLASS_SIZE; i++)
			for (int j = 0; j < GLASS_SIZE; j++)
				for (int k = 0; k < GLASS_SIZE; k++) {
					double dx = i - c, dy = j - c, dz = k - c;
					if (dx * dx + dy * dy + dz * dz > GLASS_OUTER2)
						continue;
					long wx = ax - GLASS_SIZE / 2 + i;
					long wy = ty - GLASS_SIZE + j;   // spans ty-10 .. ty-1 (+y is down)
					long wz = az - GLASS_SIZE / 2 + k;
					if (getBlock(wx, wy, wz) == AIR)
						setBlock(wx, wy, wz, GLASS);
				}
	}

	/** Each chunk generates the sphere only if the cell's anchor column lies inside it, so it is built exactly once. */
	private static void glassSphereFeatures(long cx, long cy, long cz) {
		Octree d = world.chunk(cx, cy, cz);
		if (d == null || d == World.UNLOADED)
			return;
		long baseX = cx * SIZE, baseY = cy * SIZE, baseZ = cz * SIZE;
		for (long gx = Math.floorDiv(baseX, (long) GLASS_CELL); gx <= Math.floorDiv(baseX + SIZE - 1, (long) GLASS_CELL); gx++)
			for (long gz = Math.floorDiv(baseZ, (long) GLASS_CELL); gz <= Math.floorDiv(baseZ + SIZE - 1, (long) GLASS_CELL); gz++) {
				int ix = (int) gx, iz = (int) gz;
				if (hash3(ix, 0, iz, 0x61A55) * 100 >= GLASS_PERCENT)
					continue;
				long ax = gx * GLASS_CELL + 16 + (long) (hash3(ix, 0, iz, 0x61A56) * (GLASS_CELL - 32));
				long az = gz * GLASS_CELL + 16 + (long) (hash3(ix, 0, iz, 0x61A57) * (GLASS_CELL - 32));
				if (ax < baseX || ax >= baseX + SIZE || az < baseZ || az >= baseZ + SIZE)
					continue;
				if (biomeAt(ax, az) >= GLASS_DESERT_MAX)
					continue; // desert only
				buildGlassSphere(ax, az, baseY);
			}
	}

	/** Exactly new Random(seed).nextInt(bound) for a non-power-of-two bound, without allocating. */
	private static int firstInt(long seed, int bound) {
		final long mask = (1L << 48) - 1;
		long s = (seed ^ 0x5DEECE66DL) & mask;
		for (;;) {
			s = (s * 0x5DEECE66DL + 0xBL) & mask;
			int u = (int) (s >>> 17), r = u % bound;
			if (u - r + (bound - 1) >= 0) return r;
		}
	}

	private static void features(long cx, long cy, long cz) {
		Octree d0 = world.chunk(cx, cy, cz);
		if (d0 == null || d0 == World.UNLOADED) return;
		if (cy * SIZE > surfaceBottom() || cy * SIZE + SIZE <= topBound()) return;
		long baseX = cx * SIZE, baseY = cy * SIZE, baseZ = cz * SIZE;
		long colKey = World.seed(cx, 0, cz);
		for (int lx = 3; lx < SIZE - 3; lx += 6) {
			for (int lz = 3; lz < SIZE - 3; lz += 6) {
				long wx = baseX + lx, wz = baseZ + lz;
				long cell = colKey * 31 + lx * 7 + lz;

				long iceSeed = cell ^ 0x51F1CEL;
				if (firstInt(iceSeed, 20) == 0 && noise(wx / 512.0, wz / 512.0) >= 1.45) {
					Random r = new Random(iceSeed);
					r.nextInt(20); // replay the draw firstInt() already did
					int h = 6 + r.nextInt(6);
					long ty = findSurface(wx, wz, baseY, SNOW, ICE);
					if (ty != Long.MIN_VALUE) {
						for (int yo = 0; yo < h; yo++) {
							setBlock(wx, ty - yo, wz, ICE);
							if (yo > 1 && yo < 4) {
								setBlock(wx + 1, ty - yo, wz, ICE);
								setBlock(wx - 1, ty - yo, wz, ICE);
								setBlock(wx, ty - yo, wz + 1, ICE);
								setBlock(wx, ty - yo, wz - 1, ICE);
							}
						}
					}
				}

				long treeSeed = cell ^ 0x7123L;
				if (firstInt(treeSeed, 6) != 0) continue;
				Random r = new Random(treeSeed);
				r.nextInt(6);
				long tx = wx + r.nextInt(32) - 16;
				long tz = wz + r.nextInt(32) - 16;
				int th = 4 + r.nextInt(2);
				double val = noise(tx / 512.0, tz / 512.0);
				if (val < 0.7 || val > 1.35) continue;
				long ty = findSurface(tx, tz, baseY, GRASS, GRASS);
				if (ty == Long.MIN_VALUE) continue;
				boolean clear = true;
				for (long yy = ty - 1; yy >= ty - th - 2; yy--)
					if (getBlock(tx, yy, tz) != AIR) { clear = false; break; }
				if (clear) buildTree(tx, ty, tz, th, r);
			}
		}
	}

	/** Trunk grows upward (decreasing y) from terrainY - 1. */
	private static void buildTree(long x, long terrainY, long z, int h, Random rand) {
		for (long yy = terrainY - 1; yy >= terrainY - h; yy--) {
			setBlock(x, yy, z, Nexus.OAK_LOG);
			byte under = getBlock(x, yy + 1, z);
			if (under == GRASS || under == AUTUMN_GRASS)
				setBlock(x, yy + 1, z, DIRT);
		}
		fill(Nexus.LEAVES, x - 2, terrainY - h + 1, z - 2, x + 3, terrainY - h + 3, z + 3, false);
		fill(Nexus.LEAVES, x - 1, terrainY - h - 1, z - 1, x + 2, terrainY - h + 1, z + 2, false);
		long[] fxL = { x - 2, x - 2, x + 2, x + 2 };
		long[] fzL = { z - 2, z + 2, z + 2, z - 2 };
		long[] cxL = { x - 1, x - 1, x + 1, x + 1 };
		long[] czL = { z - 1, z + 1, z + 1, z - 1 };
		for (int i = 0; i < 4; i++) {
			switch (rand.nextInt(10)) {
				case 0:
					setBlock(fxL[i], terrainY - h + 1, fzL[i], AIR);
					break;
				case 1:
					setBlock(fxL[i], terrainY - h + 2, fzL[i], AIR);
					break;
				case 2:
					setBlock(fxL[i], terrainY - h + 1, fzL[i], AIR);
					setBlock(fxL[i], terrainY - h + 2, fzL[i], AIR);
					break;
			}
			if (rand.nextInt(10) == 0) {
				setBlock(cxL[i], terrainY - h - 1, czL[i], AIR);
				setBlock(cxL[i], terrainY - h, czL[i], AIR);
			} else {
				setBlock(cxL[i], terrainY - h - 1, czL[i], AIR);
			}
		}
	}

	// ------------------------------------------------------------------ block access

	static byte getBlock(long x, long y, long z) {
		Octree c = world.chunk(x >> SHIFT, y >> SHIFT, z >> SHIFT);
		if (c == null || c == World.UNLOADED)
			return AIR;
		return c.get((byte) (x & MASK), (byte) (y & MASK), (byte) (z & MASK));
	}

	private static boolean isHome(long cx, long cy, long cz) {
		final Pos3 h = homeKey;
		return h != null && h.x() == cx && h.y() == cy && h.z() == cz;
	}

	static volatile int editVer;

	static void setBlock(long x, long y, long z, byte block) {
		if (y == NO_POS) return;
		final long cx = x >> SHIFT, cy = y >> SHIFT, cz = z >> SHIFT;
		if (generating && !isHome(cx, cy, cz)) { defer(cx, cy, cz, x, y, z, block); return; }
		final int s = world.slot(cx, cy, cz);
		if (!world.matches(s, cx, cy, cz)) return;
		Octree c = world.data[s];
		final byte prev = c == null ? AIR : c.get((byte) (x & MASK), (byte) (y & MASK), (byte) (z & MASK));
		if (prev == block) return;
		if (c == null) {
			c = world.data[s] = new Octree(64);
		} else if (c.shared) {
			if (c.root == (Octree.LEAF | (block & 0xFF))) return;
			c = world.data[s] = c.copy();
		}
		if (!c.set((int) (x & MASK), (int) (y & MASK), (int) (z & MASK), block)) return;
		world.mark(s);
		if (emits(prev) || emits(block)) lightVer++;
		world.dirty[s] = true;
		if (generating) streamVer++;
		else { worldVer++; editVer++; world.user[s] = true; }
		if (block != AIR && y < userTopY) userTopY = y;
		if (c.isEmpty()) world.data[s] = null;
	}

	private static void fill(byte block, long x0, long y0, long z0, long x1, long y1, long z1, boolean replace) {
		for (long x = x0; x < x1; x++)
			for (long y = y0; y < y1; y++)
				for (long z = z0; z < z1; z++) {
					if (!replace && getBlock(x, y, z) != AIR)
						continue;
					setBlock(x, y, z, block);
				}
	}

	static volatile boolean copyMode;
	static final long COPY_MAX_VOXELS = 1L << 25;

	private static boolean inPlayerBlocks(long[] pm, long dx, long dy, long dz) {
		for (byte k = 0; k < 36; k += 3)
			if (pm[k] == dx && pm[k + 1] == dy && pm[k + 2] == dz) return true;
		return false;
	}

	private static void copyRegion(long x0, long y0, long z0, long x1, long y1, long z1) {
		long sx = x1 - x0, sy = y1 - y0, sz = z1 - z0;
		if (sx * sy * sz > COPY_MAX_VOXELS) { say("Copy region too large"); return; }
		final long ox = floorOf(x), oz = floorOf(z), oy = blockAt(y, 1.45) - (sy - 1);
		final long[] pm = new long[36]; // the 12 blocks the player occupies: never paste into the player
		for (int c = 0; c < 12; c++) {
			pm[c * 3] = blockAt(x, (c & 1) * 0.6 - 0.3);
			pm[c * 3 + 1] = blockAt(y, ((c >> 2) - 1) * 0.8 + 0.65);
			pm[c * 3 + 2] = blockAt(z, (c >> 1 & 1) * 0.6 - 0.3);
		}
		byte[] buf = new byte[(int) (sx * sy * sz)]; // read everything first so overlapping copies are safe
		int n = 0;
		for (long a = x0; a < x1; a++)
			for (long b = y0; b < y1; b++)
				for (long c = z0; c < z1; c++)
					buf[n++] = getBlock(a, b, c);
		if (survival) {                                          // pass 1: price the paste, then pay all-or-nothing
			long[] need = new long[256], repl = new long[256];
			n = 0;
			for (long a = 0; a < sx; a++)
				for (long b = 0; b < sy; b++)
					for (long c = 0; c < sz; c++) {
						byte blk = buf[n++];
						long dx = ox + a, dy = oy + b, dz = oz + c;
						if (blk != AIR && inPlayerBlocks(pm, dx, dy, dz)) continue;
						if (isLoaded(dx, dy, dz)) continue;
						byte cur = getBlock(dx, dy, dz);
						if (cur == blk) continue;
						if (blk != AIR) need[blk & 0xFF]++;
						if (cur != AIR) repl[cur & 0xFF]++;
					}
			if (commitInventory(need, repl)) return;
		}
		n = 0;
		for (long a = 0; a < sx; a++)
			for (long b = 0; b < sy; b++)
				for (long c = 0; c < sz; c++) {
					byte blk = buf[n++];
					long dx = ox + a, dy = oy + b, dz = oz + c;
					if (blk != AIR && inPlayerBlocks(pm, dx, dy, dz)) continue;
					setBlock(dx, dy, dz, blk);
				}
		chunkDirty = true;
		say("Copied " + sx + "x" + sy + "x" + sz + " blocks (" + sx * sy * sz + " total blocks)");
	}

	static volatile boolean replaceMode;
	static final long FILL_MAX_VOXELS = 1L << 27;

	interface VoxelVisitor { void visit(long x, long y, long z); }

	/** Visits every voxel of an inclusive box. Cannot overflow, even at +-2^63. */
	private static void forEachVoxel(long ax, long ay, long az, long bx, long by, long bz, VoxelVisitor v) {
		for (long px = ax;; px++) {
			for (long py = ay;; py++) {
				for (long pz = az;; pz++) {
					v.visit(px, py, pz);
					if (pz == bz) break;
				}
				if (py == by) break;
			}
			if (px == bx) break;
		}
	}

	private static double boxVolume(long ax, long ay, long az, long bx, long by, long bz) {
		return ((double) bx - ax + 1) * ((double) by - ay + 1) * ((double) bz - az + 1);
	}

	/** Creative fill / replace over an inclusive box. replaceOnly leaves air alone. */
	private static void fillBox(byte block, long ax, long ay, long az, long bx, long by, long bz, boolean replaceOnly) {
		forEachVoxel(ax, ay, az, bx, by, bz, (px, py, pz) -> {
			if (replaceOnly) {
				final byte cur = getBlock(px, py, pz);
				if (cur == AIR || cur == block) return;
			}
			setBlock(px, py, pz, block);
		});
	}

	private static void executeFill() {
		fill = false;
		if (y0 != NO_POS && y1 != NO_POS) { // y is never NO_POS for a real block, x/z may legitimately be any long
			final long ax = Math.min(x0, x1), ay = Math.min(y0, y1), az = Math.min(z0, z1);
			final long bx = Math.max(x0, x1), by = Math.max(y0, y1), bz = Math.max(z0, z1); // inclusive
			final double vol = boxVolume(ax, ay, az, bx, by, bz);
			if (copyMode) {
				if (vol > COPY_MAX_VOXELS) say("Copy region too large");
				else if (bx == Long.MAX_VALUE || by == Long.MAX_VALUE || bz == Long.MAX_VALUE) say("Copy region is outside the supported range");
				else copyRegion(ax, ay, az, bx + 1, by + 1, bz + 1);
			} else if (vol > FILL_MAX_VOXELS) {
				say("Fill region too large (max " + FILL_MAX_VOXELS + " blocks)");
			} else if (survival) {
				fillFromInventory(hotbar[heldBlock], ax, ay, az, bx, by, bz, replaceMode);
			} else {
				fillBox(hotbar[heldBlock], ax, ay, az, bx, by, bz, replaceMode);
				chunkDirty = true;
			}
		}
		copyMode = false;
		replaceMode = false;
		x0 = y0 = z0 = x1 = y1 = z1 = NO_POS;
	}

	private static void outline() {
		if (survival) return;
		long cx = chunkOf(x), cy = chunkOf(y), cz = chunkOf(z);
		long ax = cx * SIZE, ay = cy * SIZE, az = cz * SIZE;
		long bx = ax + SIZE - 1, by = ay + SIZE - 1, bz = az + SIZE - 1;
		byte b = hotbar[heldBlock];
		long[] xs = { ax, bx }, ys = { ay, by }, zs = { az, bz };
		for (long yy : ys)
			for (long zz : zs)
				fill(b, ax, yy, zz, bx + 1, yy + 1, zz + 1, true);
		for (long xx : xs)
			for (long zz : zs)
				fill(b, xx, ay, zz, xx + 1, by + 1, zz + 1, true);
		for (long xx : xs)
			for (long yy : ys)
				fill(b, xx, yy, az, xx + 1, yy + 1, bz + 1, true);
	}

	/** Blast resistance in the same units as explosion power. */
	private static int explosionResistance(byte block) {
		if (block == AIR || block == GLASS || isLeaves(block)) return 0;
		if (block == MAGMA ||block == BASALT) return 2;
		if (block == OBSIDIAN) return 3;
		return 1;
	}

	/** Fixed blast radius (blocks). The slider and the `power` variable are gone. */
	static final int BLAST_RADIUS = 5, NUKE_BLAST_RADIUS = 25;
	static final double DMG_POINT_BLANK = 2.0, DMG_CLOSE = 5.0;
	static volatile boolean gpuEnabled = true;
	static volatile int atlasVer;

	/** Damage at the player from a blast centred on this block: 3/2/1 by distance, minus the blast resistance between the two. */
	private static int blastDamage(long cx, long cy, long cz) {
		final double dx = (x.getIntegerPart() - cx) + (x.getFractionalPart() - 0.5);
		final double dy = (y.getIntegerPart() - cy) + (y.getFractionalPart() + 0.65 - 0.5); // body centre, not the eyes
		final double dz = (z.getIntegerPart() - cz) + (z.getFractionalPart() - 0.5);
		final double d = Math.sqrt(dx * dx + dy * dy + dz * dz);
		if (d > 10) return 0;
		final int base = d <= DMG_POINT_BLANK ? 5 : d <= DMG_CLOSE ? 3 : 1;
		int shield = 0;
		long lx = 0, ly = 0, lz = 0; // last voxel visited, relative to the blast block (the blast block itself is skipped)
		final int steps = (int) Math.ceil(d * 4);
		for (int i = 1; i < steps; i++) {
			final double f = i / (double) steps;
			final long vx = (long) Math.floor(0.5 + dx * f), vy = (long) Math.floor(0.5 + dy * f), vz = (long) Math.floor(0.5 + dz * f);
			if (vx == lx && vy == ly && vz == lz) continue;
			lx = vx; ly = vy; lz = vz;
			shield += explosionResistance(getBlock(cx + vx, cy + vy, cz + vz)); // stone 1, magma/basalt 2, obsidian 3
		}
		return Math.max(0, base - shield);
	}

	static double kbX, kbY, kbZ;
	static final double KB_HORIZ = 0.10, KB_VERT = 0.12, KB_DECAY = 0.9, KB_MAX_HORIZ = 0.4, KB_MAX_VERT = 0.4;

	/** Adds the push a blast centred on this block gives the player into out[0..2] (x, y, z; +y is down). */
	private static void addKnockback(long cx, long cy, long cz, int power, double[] out) {
		final double dx = (x.getIntegerPart() - cx) + (x.getFractionalPart() - 0.5);
		final double dy = (y.getIntegerPart() - cy) + (y.getFractionalPart() + 0.65 - 0.5); // body centre
		final double dz = (z.getIntegerPart() - cz) + (z.getFractionalPart() - 0.5);
		final double d = Math.sqrt(dx * dx + dy * dy + dz * dz), reach = power * 2.0;
		if (d >= reach) return;
		final double f = 1.0 - d / reach, s = power / (double) BLAST_RADIUS * f;
		final double nx = d < 1e-6 ? 0 : dx / d, ny = d < 1e-6 ? -1 : dy / d, nz = d < 1e-6 ? 0 : dz / d;
		out[0] += nx * KB_HORIZ * s;
		out[2] += nz * KB_HORIZ * s;
		out[1] += (ny * 0.7 - 0.3) * KB_VERT * s; // always a little upward lift
	}

	private static void applyKnockback(double[] kb) {
		kbX += kb[0]; kbZ += kb[2];
		final double h = Math.hypot(kbX, kbZ);
		if (h > KB_MAX_HORIZ) { kbX *= KB_MAX_HORIZ / h; kbZ *= KB_MAX_HORIZ / h; }
		if (fly) kbY += kb[1];
		else velY = Math.max(-KB_MAX_VERT, velY + kb[1]);
	}

	private static void explode(long centerX, long centerY, long centerZ, boolean isNuke) {
		boom(centerX, centerY, centerZ);
		final int power = isNuke ? NUKE_BLAST_RADIUS : BLAST_RADIUS, r2 = power * power;
		final Deque<long[]> stack = new ArrayDeque<>();
		stack.push(new long[] { centerX, centerY, centerZ });
		final Set<Pos3> detonated = new HashSet<>();
		final long[] loot = survival ? new long[256] : null;
		int worst = 0;
		final double[] kb = new double[3];
		while (!stack.isEmpty()) {
			final long[] c = stack.pop();
			if (!detonated.add(new Pos3(c[0], c[1], c[2]))) continue;
			if (survival) worst = Math.max(worst, blastDamage(c[0], c[1], c[2]));
			addKnockback(c[0], c[1], c[2], power, kb);
			for (int dx = -power; dx <= power; dx++) {
				final int remX = r2 - dx * dx;
				for (int dy = -power; dy <= power; dy++) {
					final int remY = remX - dy * dy;
					if (remY < 0) continue;
					final long bx = c[0] + dx, by = c[1] + dy;
					final long zLo = c[2] - (int) Math.sqrt(remY), zHi = c[2] + (int) Math.sqrt(remY);
					for (long bz = zLo; bz <= zHi;) {
						final long segEnd = Math.min(zHi, bz | MASK);
						final Octree ch = world.chunk(bx >> SHIFT, by >> SHIFT, bz >> SHIFT);
						if (ch == null || ch == World.UNLOADED) { bz = segEnd + 1; continue; }
						for (; bz <= segEnd; bz++) {
							final int f = ch.find((int) (bx & MASK), (int) (by & MASK), (int) (bz & MASK));
							if (f >= 0 && (f & 0xFF) == AIR) { bz = Math.min(segEnd, bz | ((1L << (f >> 8)) - 1)); continue; }
							final byte block = f >= 0 ? (byte) f : ch.get((byte) (bx & MASK), (byte) (by & MASK), (byte) (bz & MASK));
							if (block == AIR) continue;
							final double energy = power - Math.sqrt(dx * dx + dy * dy + (bz - c[2]) * (double) (bz - c[2]));
							if (energy <= explosionResistance(block) && !isNuke) continue;
							setBlock(bx, by, bz, AIR);
							Particles.debris(bx, by, bz, block, c[0], c[1], c[2]);
							if (block == DYNAMITE || block == NUKE) stack.push(new long[] { bx, by, bz });
							else if (loot != null) loot[block & 0xFF]++;
						}
					}
				}
			}
		}
		if (worst > 0) damage(worst);
		applyKnockback(kb);
		if (loot != null) collectLoot(loot);
	}

	/** Gives the whole haul to the inventory at once; whatever does not fit is lost. */
	private static void collectLoot(long[] loot) {
		boolean full = false;
		for (int id = 1; id < 256; id++)
			if (loot[id] > 0 && giveBlock((byte) id, (int) Math.min(Integer.MAX_VALUE, loot[id])) > 0) full = true;
		if (full) say("Inventory full");
	}

	private static Pos3 deferPos;
	private static LongList deferList;

	/** Must be called whenever entries leave pendingWrites. */
	static void forgetDeferCache() { deferPos = null; deferList = null; }

	private static LongList pendingFor(long cx, long cy, long cz) {
		final Pos3 p = deferPos;
		if (p != null && p.x() == cx && p.y() == cy && p.z() == cz) return deferList;
		final Pos3 k = new Pos3(cx, cy, cz);
		final LongList l = pendingWrites.computeIfAbsent(k, _ -> new LongList());
		deferPos = k; deferList = l;
		return l;
	}

	private static void defer(long cx, long cy, long cz, long x, long y, long z, byte block) {
		if (pendingCount > PENDING_MAX) trimPending();
		final long idx = (x & MASK) | ((y & MASK) << SHIFT) | ((z & MASK) << 2 * SHIFT);
		final long mode = block == AIR ? 2 : 1;
		pendingFor(cx, cy, cz).add(idx | (mode << 18) | ((long) (block & 0xFF) << 20));
		pendingCount++;
	}

	static void applyPending(long cx, long cy, long cz) {
		final Pos3 key = new Pos3(cx, cy, cz);
		final LongList ops = pendingWrites.remove(key);
		forgetDeferCache();
		if (ops == null) return;
		pendingCount = Math.max(0, pendingCount - ops.size());
		final boolean g = generating;
		final Pos3 h = homeKey;
		generating = true;
		homeKey = key; // so these writes aren't recorded again
		try {
			for (int i = 0, n = ops.size(); i < n; i++) {
				final long e = ops.get(i);
				final int idx = (int) (e & 0x3FFFF), mode = (int) ((e >> 18) & 3);
				final byte blk = (byte) (e >> 20);
				final long x = cx * SIZE + (idx & MASK), y = cy * SIZE + ((idx >> SHIFT) & MASK), z = cz * SIZE + ((idx >> 2 * SHIFT) & MASK);
				final byte cur = getBlock(x, y, z);
				if (mode == 1 ? cur == AIR : isLeaves(cur)) setBlock(x, y, z, blk);
			}
		} finally {
			generating = g;
			homeKey = h;
			final Octree oc = world.chunk(cx, cy, cz);
			if (oc != null && oc != World.UNLOADED && !oc.shared) oc.compact();
		}
	}

	static void trimPending() {
		var it = pendingWrites.entrySet().iterator();
		forgetDeferCache();
		while (it.hasNext() && pendingCount > PENDING_MAX * 3 / 4) { pendingCount -= it.next().getValue().size(); it.remove(); }
	}

	static void dropPending(Pos3 key) {
		final LongList s = pendingWrites.remove(key);
		forgetDeferCache();
		if (s != null) pendingCount -= s.size();
	}

	private static void click(int button) {
		if (dead) return;
		if (button == 3 && !fill && Activator.useHeld()) return;
		final long hx = hoveredX, hy = hoveredY, hz = hoveredZ;
		final boolean has = hy != NO_POS;
		final boolean emptyHand = hotbar[heldBlock] == AIR; // captured first: placing your last block must not trigger the dynamite/emerald code below
		if (fill) {
			if (has) {
				if (button == 1) { x0 = hx; y0 = hy; z0 = hz; }
				else if (button == 3) { x1 = hx; y1 = hy; z1 = hz; }
			}
		} else if (has) {
			if (button == 1) {
				if (!survival) { // survival breaking is hold-to-break, see survivalBreakTick()
					block(getBlock(hx, hy, hz), 0, hx, hy, hz);
					Particles.burst(hx, hy, hz, getBlock(hx, hy, hz));
					setBlock(hx, hy, hz, AIR);
				}
			} else if (button == 3 && !(survival && emptyHand)) {
				long px = hx + dirX, py = hy + dirY, pz = hz + dirZ;
				byte placed = hotbar[heldBlock];
				if (placed != AIR && getBlock(px, py, pz) == AIR && !intersectsPlayer(px, py, pz)) {
					setBlock(px, py, pz, placed);
					block(placed, 1, px, py, pz);
					if (survival) consumeHeld();
					hoveredX = newHoverX = px;
					hoveredY = newHoverY = py;
					hoveredZ = newHoverZ = pz;
					dirX = newDirX = -dirX;
					dirY = newDirY = -dirY;
					dirZ = newDirZ = -dirZ;
					hoveredType = getType(placed);
					chunkDirty = true;
				}
			}
		}
		if (button == 3 && has && emptyHand) {
			if (Activator.onEmptyHandUse(hx, hy, hz)) return;
			byte b = getBlock(hx, hy, hz);
			if (b == DYNAMITE) explode(hx, hy, hz, false);
			else if (b == NUKE) explode(hx, hy, hz, true);
			else if (b == EMERALD && !survival) buildTree(hx, hy + 1, hz, 5, new Random());
		}
	}

	private static void pick() {
		if (hoveredY == NO_POS) return;
		byte id = getBlock(hoveredX, hoveredY, hoveredZ);
		if (id == AIR) return;
		if (survival) { // only selects something you already own
			for (int p = 0; p < INV_PAGES; p++)
				for (int i = 0; i < INV_SLOTS; i++)
					if (invId[p][i] == id) { page = p; heldBlock = (byte) i; return; }
			return;
		}
		if (xor) {
			for (byte i = 0; i < XOR_PAGE.length; i++)
				if (XOR_PAGE[i] == id) { heldBlock = i; return; }
			return;
		}
		for (byte p = 0; p < PAGES.length; p++)
			for (byte i = 0; i < PAGES[p].length; i++)
				if (PAGES[p][i] == id) { page = p; heldBlock = i; return; }
	}

	// ------------------------------------------------------------------ textures

	private static void textures() {
		Random rand = new Random(7817105610522912629L);
		for (byte type = 1; type < BLOCK_COUNT; type++) {
			if (type >= ACTIVATOR && type < NUKE) { Activator.paintTexture(type, atlas); continue; }
			int gsd_tempA = 0;
			for (byte y = 0; y < 48; y++) {
				for (byte x = 0; x < 16; x++) {
					int pattern, gsd_final, tint;
					if (xor) {
						if (type == GRASS || type == EMERALD) {
							pattern = (x ^ y) * 16 + 1;
							pattern = pattern << 8;
						} else if (type == DIRT || type == TOPAZ || type == SAND || type == YELLOW_LEAVES || type == MAGMA) {
							pattern = (x ^ y) * 16 + 1;
							pattern = pattern << 16 | pattern << 8;
						} else if (type == STONE || type == TANZANITE) {
							pattern = (x ^ y) * 16 + 1;
						} else if (type == BRICKS || type == DYNAMITE || type == RED_LEAVES) {
							pattern = (x ^ y) * 16 + 1;
							pattern = pattern << 16;
						} else if (type == OAK_LOG || type == ICE || type == OAK_PLANKS || type == DIAMOND) {
							pattern = (x ^ y) * 16 + 1;
							pattern |= pattern << 8;
						} else if (type == LEAVES || type == RHODONITE) {
							pattern = (x ^ y) * 16 + 1;
							pattern |= pattern << 16;
						} else if (type == MARBLE) {
							pattern = 0xE8E5DD;
						} else if (type == GLASS || type == SNOW || type == BIRCH_LOG || type == BIRCH_PLANKS || type == QUARTZ) {
							pattern = (x ^ y) * 16 + 1;
							pattern |= pattern << 16 | pattern << 8;
						} else if (type == SLATE || type == SAPPHIRE) {
							pattern = (x & y) * 16 + 1;
						} else if (type == AUTUMN_GRASS) {
							pattern = (x & y) * 16 + 1;
							pattern = pattern << 16 | pattern << 8;
						} else if (type == ORANGE_LEAVES || type == RUBY) {
							pattern = (x & y) * 16 + 1;
							pattern = pattern << 16;
						} else if (type == ASH || type == BASALT) {
							pattern = (x & y) * 16 + 1;
							pattern |= pattern << 16 | pattern << 8;
						} else if (type == AMETHYST || type == OBSIDIAN) {
							pattern = (x & y) * 16 + 1;
							pattern |= pattern << 16;
						} else if (type == MOSS) {
							pattern = (x & y) * 16 + 1;
							pattern = pattern << 8;
						} else {
							pattern = ((x & 15) * 16 << 16 | (y & 15) * 16 + (x & 15) * 16 | (y & 15) * 16 << 8) + 1;
						}
					} else {
						double pNoise = texNoise(x, y);
						if (type != STONE || rand.nextInt(2) == 1) gsd_tempA = 0xFF - rand.nextInt(0x60);
						tint = 0x966C4A;
						switch (type) {
							case STONE:
								tint = 0x7F7F7F;
								break;
							case GRASS: case AUTUMN_GRASS: {
								int edge = (((x * x * 3 + x * 81) / 2) & 3) + 18;
								if (y < edge)
									tint = type == AUTUMN_GRASS ? 0xFF8A1A : 0x7AFF40;
								else if (y < edge + 1)
									gsd_tempA = gsd_tempA / 3;
								break;
							}
							case OAK_LOG:
								tint = 0x776644;
								byte wood = 7;
								int dx = x - wood;
								int dy = (y & 15) - wood;
								if (dx < 0) dx = 1 - dx;
								if (dy < 0) dy = 1 - dy;
								if (dy > dx) dx = dy;
								double center = (Math.sqrt(dx * dx + dy * dy) * 0.25 + dx * 0.75);
								if (y < 16 || y > 32) {
									if (center < 8) {
										tint = 0xCCAA77;
										gsd_tempA = 196 - rand.nextInt(32) + dx % 3 * 32;
									} else if (dx > dy) {
										gsd_tempA = (int) (texNoise(y, x * 0.25) * 255 * (180 - Math.sin(x * Math.PI) * 50) / 100);
									} else {
										gsd_tempA = (int) (texNoise(x, y * 0.25) * 255 * (180 - Math.sin(x * Math.PI) * 50) / 100);
									}
								} else {
									gsd_tempA = (int) (texNoise(x, y * 0.25) * 255 * (180 - Math.sin(x * Math.PI) * 50) / 100);
								}
								break;
							case BRICKS:
								tint = 0xB53A15;
								if ((x + y / 4 * 4) % 8 == 0 || y % 4 == 0)
									tint = 0xBCAFA5;
								break;
							case SLATE:
								tint = 0x4F4F4F;
								double bDX = Math.abs(x % 8 - 4);
								double bDY = Math.abs((y % 4) - 2) * 2;
								if (y / 4 % 2 == 1)
									bDX = Math.abs((x + 4) % 8 - 4);
								double b = Math.sqrt(bDX * bDX + bDY * bDY) * 0.5 + Math.max(bDX, bDY) * 0.5;
								if (b > 4)
									tint = 0x7F7F7F;
								break;
							case DYNAMITE:
								tint = (x ^ y) * 16;
								tint = ~(tint << 8 | tint);
								break;
							case NUKE:
								tint = (x ^ y) * 16 + 4;
								tint = tint << 16 | tint << 8;
								break;
							case SNOW:
								tint = 0xFFFFFF;
								break;
							case MARBLE: {
								double broad = texNoise(x * 0.19 + 3.2, y * 0.19 - 7.1);
								double medium = texNoise(x * 0.57 - 13.0, y * 0.57 + 5.0);
								double grain = texNoise(x * 1.13 + 17.0, y * 1.13 - 9.0);
								double fine = texNoise(x * 2.35 - 4.0, y * 2.35 + 23.0);
								double fleck = hash3(x, y, MARBLE, 0x71A);
								double variation = 0.58 + broad * 0.34 + medium * 0.22 + grain * 0.16 + fine * 0.10;
								int q = shade(0xE9E6DF, variation);
								double veinField = Math.abs((x + y * 0.41 + (medium - 0.5) * 10.0 + (broad - 0.5) * 6.0) % 15.0);
								if (veinField < 1.1 + grain * 1.1) q = shade(q, 0.72 + medium * 0.16);
								else if (veinField < 2.4 && fine > 0.42) q = shade(q, 1.08 + fine * 0.08);
								if (fleck > 0.965) q = shade(q, 0.84);
								else if (fleck < 0.035) q = shade(q, 1.06);
								tint = q;
								gsd_tempA = 0xFF;
								break;
							}
							case MAGMA:
								tint = 0xFF9F00;
								bDX = Math.abs(x % 8 - 4);
								bDY = Math.abs((y % 4) - 2) * 2;
								if (y / 4 % 2 == 1)
									bDX = Math.abs((x + 4) % 8 - 4);
								b = Math.sqrt(bDX * bDX + bDY * bDY) * 0.5 + Math.max(bDX, bDY) * 0.5;
								if (b > 4)
									tint = 0xFF6F00;
								break;
							case SAND:
								tint = 0xFFFF9F;
								break;
							case ICE:
								tint = (x ^ y) * 16;
								tint = ~(tint << 16);
								break;
							case TOPAZ:
								tint = ~((x ^ y) * 16);
								break;
							case EMERALD:
								tint = (x ^ y) * 16;
								tint = ~(tint << 16 | tint);
								break;
							case TANZANITE:
								tint = (x ^ y) * 16;
								tint = ~(tint << 16 | tint << 8);
								break;
							case RHODONITE:
								tint = (x ^ y) * 16;
								tint = ~(tint << 8);
								break;
							case OAK_PLANKS: case BIRCH_PLANKS:
								tint = plankTint(type, x, y);
								gsd_tempA = softShade(gsd_tempA);
								break;
							case BIRCH_LOG:
								tint = birchTint(x, y);
								gsd_tempA = 0xFF;
								break;
							case TILE:
								tint = triangleTint(x, y);
								break;
							default:
								if ((type >= RUBY && type <= MARBLE) || type == GOLD || type == GOLD_ORE || type == DIAMOND || type == QUARTZ) {
									tint = extraTint(type, x, y);
									if (X_STYLE[xStyleIndex(type)] == 4)
										gsd_tempA = 0xFF;
								}
								break;
						}
						gsd_final = gsd_tempA;
						if (y >= 32)
							gsd_final /= 2;
						if (isLeaves(type))
							tint = leafTint(type, x, y, pNoise);
						if (type == GLASS) {
							byte sizeX = 16, sizeY = 16;
							double localX = x & 15;
							double localY = y & 15;
							boolean border = localX < 1 || localX > 14 || localY < 1 || localY > 14;
							double[][] lines = {{sizeX / 3 - 2, 2 * sizeY / 3 - 2, sizeX / 3 + 2, 2 * sizeY / 3 + 2}, {2 * sizeX / 3 - 2, sizeY / 4 - 2, 2 * sizeX / 3 + 2, sizeY / 4 + 2}};
							boolean diagonal = false;
							for (double[] line : lines) {
								double startX = line[0], startY = line[1], endX = line[2], endY = line[3];
								if (localX >= Math.min(startX, endX) && localX <= Math.max(startX, endX) && localY >= Math.min(startY, endY) && localY <= Math.max(startY, endY)) {
									double dx = endX - startX, dy = endY - startY;
									double t = ((localX - startX) * dx + (localY - startY) * dy) / (dx * dx + dy * dy);
									if (t >= 0 && t <= 1) {
										double closestX = startX + t * dx;
										double closestY = startY + t * dy;
										if (Math.hypot(localX - closestX, localY - closestY) < 0.5) {
											diagonal = true;
											break;
										}
									}
								}
							}
							tint = (border || diagonal) ? 0xFFFFFF : 0;
						}
						int col = ((tint & 0xFFFFFF) == 0 ? 0 : 0xFF) << 24 | (tint >> 16 & 0xFF) * gsd_final / 0xFF << 16 | (tint >> 8 & 0xFF) * gsd_final / 0xFF << 8 | (tint & 0xFF) * gsd_final / 0xFF;
						atlas[x + y * 16 + type * 768] = col;
						continue;
					}
					int r = (pattern >> 16) & 0xFF;
					int g = (pattern >> 8) & 0xFF;
					int b = pattern & 0xFF;
					int color = (0xFF << 24) | (r << 16) | (g << 8) | b;
					atlas[x + y * 16 + type * 768] = color;
				}
			}
		}
		computeOpaque();
	}

	/** A block is "opaque" if none of its 768 atlas texels is transparent: a shadow ray that enters it always stops. */
	static void computeOpaque() {
		boolean[] o = new boolean[256];
		for (byte id = 1; id < BLOCK_COUNT; id++) {
			boolean all = true;
			for (int i = 0; i < 768; i++)
				if ((atlas[id * 768 + i] & 0xFFFFFF) == 0) {
					all = false;
					break;
				}
			o[id] = all;
		}
		OPAQUE = o;
		atlasVer++;
	}

	private static int triangleTint(int x, int y) {
		double u = Math.abs((x & 15) - 7.5), v = Math.abs((y & 15) - 7.5);
		return u > v ? 0x141414 : 0xC81E1E;
	}

	/** Scales down the per-pixel brightness noise: strength 16 = original, 0 = flat. */
	private static int softShade(int noisy) {
		return 255 - (((255 - noisy) * 6) >> 4);
	}

	/** Planks (oak + birch): 4 boards per face, visible horizontal grain, dark seams, staggered joints. */
	private static int plankTint(int type, int x, int y) {
		boolean birch = type == BIRCH_PLANKS;
		int base  = birch ? 0xD9C48F : 0xCBA976;
		int seam  = birch ? 0xA89260 : 0xA08350;
		int joint = birch ? 0xC0AB76 : 0xB59660;
		int lx = x & 15, ly = y & 15, board = ly >> 2;
		if ((ly & 3) == 3)
			return seam;
		int jx = (board * 7 + 3) & 15;
		if (lx == jx)
			return joint;
		double tone = 0.93 + 0.12 * hash3(board, lx > jx ? 1 : 0, type, 0x9A1);
		// Long streaks along the board: stretched in x, sharp in y.
		double streak = texNoise(lx * 0.15 + board * 3.1, ly * 1.6 + 0.5);
		// A bit of per-pixel grit on top.
		double grit = hash3(lx, ly, type, 0x9A2);
		double f = tone * (0.84 + 0.22 * streak + 0.08 * grit);
		// Occasional dark grain line
		if (hash3(lx >> 2, ly, type, 0x9A3) < 0.12)
			f *= 0.9;
		return shade(base, f);
	}

	// ---- Birch side marks: edit the seed to reroll the whole layout ----
	static final double BIRCH_SPECKLE = 0.07;   // chance of a grey fleck on a bare pixel
	static final int BIRCH_MARKS_PER_BAND = 2;  // dashes per 4-row band
	static final byte[] BIRCH_MARKS = buildBirchMarks();

	/** 16x16 mask: 0 = bark, 1 = main dash, 2 = dash pixel above/below, 3 = grey speckle. */
	static byte[] buildBirchMarks() {
		Random rng = new Random(3);
		byte[] m = new byte[16 * 16];
		int slot = 16 / BIRCH_MARKS_PER_BAND;
		for (int band = 0; band < 4; band++)
			for (int k = 0; k < BIRCH_MARKS_PER_BAND; k++) {
				int start = (k * slot + (band & 1) * (slot / 2) + rng.nextInt(2)) & 15;
				int len = 2 + rng.nextInt(4);            // 2..5 px wide
				int r0 = 1 + rng.nextInt(2);             // row 1 or 2 of the band
				int above = rng.nextInt(len);            // column of the pixel above
				int bw = len >= 3 ? len - 2 : 1;         // shorter row below, centered
				int off = len >= 3 ? 1 : 0;
				int y = band * 4 + r0;
				for (int i = 0; i < len; i++)
					m[y * 16 + ((start + i) & 15)] = 1;
				m[(y - 1) * 16 + ((start + above) & 15)] = 2;
				for (int i = 0; i < bw; i++)
					m[(y + 1) * 16 + ((start + off + i) & 15)] = 2;
			}
		for (int i = 0; i < m.length; i++)
			if (m[i] == 0 && rng.nextDouble() < BIRCH_SPECKLE)
				m[i] = 3;
		return m;
	}

	/** Birch log: white bark with evenly spread dark dashes on the sides, oak-style ringed end grain on top/bottom. */
	private static int birchTint(int x, int y) {
		int lx = x & 15, ly = y & 15;
		if (y < 16 || y >= 32)
			return birchEnd(lx, ly);
		return birchSide(lx, ly);
	}

	/** Same geometry as the oak log's end grain: square-ish rings, bark outside, wood inside. */
	private static int birchEnd(int lx, int ly) {
		int dx = lx - 7, dy = ly - 7;
		if (dx < 0) dx = 1 - dx;
		if (dy < 0) dy = 1 - dy;
		int m = Math.max(dx, dy);
		double center = Math.sqrt(m * m + (double) Math.min(dx, dy) * Math.min(dx, dy)) * 0.25 + m * 0.75;
		if (center < 8) {
			int br = 196 - (int) (hash3(lx, ly, 0, 0xB20) * 32) + (m % 3) * 32;
			return shade(0xE6D4A4, Math.min(1.0, br / 255.0) * 1.05);
		}
		if (hash3(lx, ly, 1, 0xB21) < 0.08)
			return 0x4A4845;
		return shade(0xE9E6DC, 0.7 + 0.3 * texNoise(lx * 0.5, ly * 0.5) + 0.1 * hash3(lx, ly, 2, 0xB22));
	}

	private static int birchSide(int lx, int ly) {
		switch (BIRCH_MARKS[(ly & 15) * 16 + (lx & 15)]) {
			case 1: return 0x2E2C2A;
			case 2: return 0x3A3835;
			case 3: return 0xBDBAB0;
		}
		// Vertical streaks like the oak log's side grain (stretched in y, sharp in x)
		double streak = texNoise(lx * 1.5 + 3.7, ly * 0.25);
		double grit = hash3(lx, ly, 1, 0xB36);
		return shade(0xE9E6DC, 0.68 + 0.35 * streak + 0.08 * grit);
	}

	private static int xStyleIndex(byte type) {
		if (type == GOLD) return 20;
		if (type == GOLD_ORE) return 21;
		if (type == DIAMOND) return 22;
		if (type == QUARTZ) return 23;
		return type - RUBY;
	}

	private static int extraTint(byte type, byte x, byte y) {
		int lx = x & 15, ly = y & 15;
		int i = xStyleIndex(type), base = X_BASE[i], acc = X_ACCENT[i];
		switch (X_STYLE[i]) {
			case 1: {
				int h = lx * 374761393 + ly * 668265263 + type * 362437;
				h = (h ^ (h >>> 13)) * 1274126177;
				h ^= h >>> 16;
				return (h & 15) < 3 ? acc : base;
			}
			case 2: return (ly % 4 == 0 || (lx + (ly / 4 % 2) * 8) % 16 == 0) ? acc : base;
			case 3: return (lx % 8 == 0 || ly % 8 == 0) ? acc : base;
			case 4: return gemTint(base, acc, lx, ly);
			case 5: return (((lx >> 3) ^ (ly >> 3)) & 1) == 0 ? base : acc;
			default: return base;
		}
	}

	private static final double[] GEM_SECTOR = { 0.75, 1.10, 0.55, 1.28 }; // right, left, bottom, top facet (light from top-left)
	private static final double[] GEM_RING = { 1.15, 1.0, 0.85 };          // table, crown, rim

	private static int gemTint(int base, int acc, int lx, int ly) {
		double u = lx - 7.5, v = ly - 7.5;
		double au = Math.abs(u), av = Math.abs(v), m = Math.max(au, av);
		int ring = Math.min(2, (int) (m / 2.7));
		int sector = au > av ? (u > 0 ? 0 : 1) : (v > 0 ? 2 : 3);
		double frac = m - ring * 2.7;
		boolean edge = m > 6.9                            // outer outline
				|| (ring > 0 && frac < 0.7)               // ring borders
				|| (ring > 0 && Math.abs(au - av) < 0.7); // diagonal facet borders
		if (edge)
			return acc;
		if (m < 1.0)
			return shade(base, 1.75);
		return shade(base, GEM_SECTOR[sector] * GEM_RING[ring]);
	}

	/** f < 1 darkens, f > 1 pushes toward white. */
	private static int shade(int c, double f) {
		int r = c >> 16 & 0xFF, g = c >> 8 & 0xFF, b = c & 0xFF;
		if (f <= 1) {
			r *= f; g *= f; b *= f;
		} else {
			double k = f - 1;
			r += (255 - r) * k; g += (255 - g) * k; b += (255 - b) * k;
		}
		return Math.min(255, r) << 16 | Math.min(255, g) << 8 | Math.min(255, b);
	}

	// ------------------------------------------------------------------ GUI

	private int gy, lineH;

	private void ln(Graphics2D g, String s) {
		g.drawString(s, 3, gy);
		gy += lineH;
	}

	private static String format(double value, DecimalFormat f) {
		if (Math.abs(value) >= 1E10 || Double.isNaN(value))
			return String.valueOf(value);
		return f.format(value);
	}

	static String posStr(long a, long b, long c) {
		return b == NO_POS ? "unset" : "(" + a + ", " + -b + ", " + c + ")";
	}

	private static final Map<Long, Font> FONTS = new ConcurrentHashMap<>();
	private static final Font[][] FONT_CACHE = new Font[4][256];
	static Font pal(int style, int size) {
		if (style < 0 || style > 3 || size < 0 || size >= 256)
			return FONTS.computeIfAbsent(((long) style << 32) | size, _ -> new Font("Palatino Linotype", style, size));
		Font f = FONT_CACHE[style][size];
		if (f == null) FONT_CACHE[style][size] = f = new Font("Palatino Linotype", style, size);
		return f;
	}

	private static long ramStamp;
	private static String ramText = "";

	private static String ramText() {
		long n = System.currentTimeMillis();
		if (n - ramStamp > 100) {
			ramStamp = n;
			Runtime rt = Runtime.getRuntime();
			double used = rt.totalMemory() - rt.freeMemory();
			ramText = gpuEnabled
					? "RAM Used: " + fmtMem(used) + ", VRAM: " + fmtMem(GpuTracer.memLive)
					: "RAM Used: " + fmtMem(used);
		}
		return ramText;
	}

	private void drawHotbar(Graphics2D g2d, byte[] hb, int sc) {
		int slot = 40 * sc, padding = 2 * sc;
		int hotbarX = width / 2 - (slot * hb.length) / 2;
		int hotbarY = height - slot - 10;
		g2d.setColor(HOTBAR_BG);
		g2d.fillRect(hotbarX - 2 * sc, hotbarY - 2 * sc, slot * hb.length + 4 * sc, slot + 4 * sc);
		g2d.setColor(HOTBAR_BORDER);
		g2d.drawRect(hotbarX - 2 * sc, hotbarY - 2 * sc, slot * hb.length + 4 * sc, slot + 4 * sc);
		for (int i = 0; i < hb.length; i++) {
			g2d.drawImage(atlasImg,
					hotbarX + i * slot + padding, hotbarY + padding,
					hotbarX + i * slot + slot - padding, hotbarY + slot - padding,
					0, 16 * (hb[i] * 3 + 1), 16, 16 * (hb[i] * 3 + 2), null);
		}
		if (survival) drawSlotCounts(g2d, hotbarX, hotbarY, slot, padding, sc);
		g2d.setColor(Color.white);
		g2d.setStroke(hotbarStroke);
		g2d.drawRect(hotbarX + heldBlock * slot, hotbarY, slot, slot);
		if (survival) {
			int barH = slot / 4, barTop = hotbarY - 4 * sc - barH;
			drawHealth(g2d, hotbarX - 2 * sc, barTop, slot * hb.length + 4 * sc, barH, sc);
		}
	}

	/** Stack counts: right-aligned to the slot's icon and clipped to it, so big numbers grow leftwards and never touch neighbours. */
	private static void drawSlotCounts(Graphics2D g2d, int hotbarX, int hotbarY, int slot, int padding, int sc) {
		int[] cnt = invCount[page % INV_PAGES];
		g2d.setFont(pal(Font.BOLD, countFontSize * sc));
		FontMetrics fm = g2d.getFontMetrics();
		Shape oldClip = g2d.getClip();
		for (int i = 0; i < INV_SLOTS; i++) {
			if (cnt[i] <= 1) continue;
			String s = Integer.toString(cnt[i]);
			int sx = hotbarX + i * slot;
			int tx = sx + slot - padding - 2 * sc - fm.stringWidth(s), baseline = hotbarY + slot - padding - 2 * sc;
			g2d.setClip(sx + padding, hotbarY + padding, slot - 2 * padding, slot - 2 * padding);
			g2d.setColor(Color.BLACK); g2d.drawString(s, tx + sc, baseline + sc);
			g2d.setColor(Color.WHITE); g2d.drawString(s, tx, baseline);
		}
		g2d.setClip(oldClip);
	}

	private static final Color HP_FULL = new Color(200, 30, 40), HP_EMPTY = new Color(18, 18, 20);
	private static final Color HP_BG = new Color(30, 30, 30, 200), HP_CORNER_FULL = new Color(150, 150, 150, 90), HP_CORNER_EMPTY = new Color(150, 150, 150, 60);

	private static void drawHealth(Graphics2D g, int x, int y, int w, int h, int sc) {
		g.setColor(HP_BG); g.fillRect(x, y, w, h);
		final int maxHp = Activator.maxHealth(), hp = health, c = Math.max(2, h / 4);
		final long left = flashUntil - System.currentTimeMillis();
		final int fFrom = flashFrom, fTo = flashTo;
		Color fade = null;
		if (left > 0) { int v = 18 + (int) ((205 - 18) * Math.min(1f, left / 100f)); fade = new Color(v, v, v); }
		for (int i = 0; i < maxHp; i++) {
			int x0 = x + i * w / maxHp, x1 = x + (i + 1) * w / maxHp;
			boolean full = i < hp;
			g.setColor(full ? HP_FULL : (fade != null && i >= fFrom && i < fTo) ? fade : HP_EMPTY);
			g.fillRect(x0, y, x1 - x0, h);
			g.setColor(full ? HP_CORNER_FULL : HP_CORNER_EMPTY);
			g.fillRect(x0, y, c, c); g.fillRect(x1 - c, y, c, c);
			g.fillRect(x0, y + h - c, c, c); g.fillRect(x1 - c, y + h - c, c, c);
		}
		g.setColor(Color.GRAY);
		int lw = Math.max(1, sc);
		for (int i = 1; i < maxHp; i++) g.fillRect(x + i * w / maxHp - lw / 2, y, lw, h);
		g.setColor(HOTBAR_BORDER); g.drawRect(x, y, w, h);
	}

	private static void updateHudSnapshot() {
		SplitDecimal[] cur = hudPos;
		if (cur[0].equals(x) && cur[1].equals(y) && cur[2].equals(z)) return;
		hudPos = new SplitDecimal[] { copyOf(x), copyOf(y), copyOf(z) };
	}

	private void gui(Graphics2D g2d) {
		byte[] hb = hotbar;
		int sc = scale;
		if (guiFont == null || guiFontScale != sc) {
			guiFont = pal(1, 16 * sc);
			guiFontScale = sc;
			hotbarStroke = new BasicStroke(3 * sc);
		}
		lineH = 18 * sc;
		gy = 16 * sc;
		drawHotbar(g2d, hb, sc);
		g2d.setFont(guiFont);
		drawMessage(g2d, sc);
		if (option == 0 && guiEnabled) {
			g2d.setColor(Color.red);
			final String tag = titleIdle ? (vSync ? " (VSync, inactive)" : " (inactive)") : (vSync ? " (VSync)" : "");
			ln(g2d, fps + " FPS" + tag);
			SplitDecimal[] p = hudPos;
			g2d.setColor(Color.yellow);
			ln(g2d, "X: " + SplitDecimal.fmt3(p[0], false));
			ln(g2d, "Y: " + SplitDecimal.fmt3(p[1], true));
			ln(g2d, "Z: " + SplitDecimal.fmt3(p[2], false));
			long fx = floorOf(p[0]), fy = -floorOf(p[1]), fz = floorOf(p[2]);
			g2d.setColor(Color.green);
			ln(g2d, "Chunk: (" + (fx >> SHIFT) + ", " + (fy >> SHIFT) + ", " + (fz >> SHIFT) + ")");
			ln(g2d, "Index: (" + (fx & MASK) + ", " + (fy & MASK) + ", " + (fz & MASK) + ")");
			if (degrees)
				ln(g2d, "Rotation: (" + format(yaw * (180 / Math.PI), FMT1) + ", " + format(pitch * (180 / Math.PI), FMT1) + ")");
			else
				ln(g2d, "Rotation: (" + format(yaw, FMT3) + ", " + format(pitch, FMT3) + ")");
			g2d.setColor(Color.cyan);
			ln(g2d, "Time: " + time);
			ln(g2d, "Render Distance: " + dist + " (" + radius + ")");
			g2d.setColor(Color.magenta);
			ln(g2d, "Window Size: " + width + "x" + height + " (" + resX + "x" + resY + ", 1/" + (1 << 2 * (3 - detail)) + ")");
			String mode = classic && xor ? "Retro" : xor ? "Bitwise" : classic ? "Classic" : "Complex";
			ln(g2d, "Render Mode: " + mode);
			g2d.setColor(Color.white);
			ln(g2d, "Hotbar Page: " + (page + 1) + "/" + pageCount() + " (particles: " + Particles.count + ")");
			ln(g2d, ramText());
			if (fly)
				ln(g2d, "Flight enabled!");
			if (fill) {
				String status = copyMode ? "Fill mode active! (copy)" : replaceMode ? "Fill mode active! (replace)" : "Fill mode active!";
				ln(g2d, status);
				ln(g2d, "Block A: " + posStr(x0, y0, z0));
				ln(g2d, "Block B: " + posStr(x1, y1, z1));
			}
			if (hoveredY != NO_POS)
				ln(g2d, "Looking at " + posStr(hoveredX, hoveredY, hoveredZ) + " : " + hoveredType);
		} else if (option == 2 && controlsUIEnabled) {
			g2d.setColor(Color.white);
			ln(g2d, "Bitwise Nexus " + VERSION + ", made on December 8, 2026");
			g2d.setColor(Color.red);
			ln(g2d, "Interface controls: F1 to hide all, F3 toggles HUD, F4 toggles controls HUD");
			g2d.setColor(Color.yellow);
			ln(g2d, "Original code from TheSunCat's Minecraft4k-Reversed, mostly rewritten by hypernebulae!");
			g2d.setColor(Color.green);
			ln(g2d, "Move: WASD");
			ln(g2d, "Jump: Space - Sprint: Ctrl");
			ln(g2d, "Move Camera: Arrow Keys - Mouse");
			ln(g2d, "Break Block: Left Click - Place Block: Right Click");
			ln(g2d, "Pick Block: Middle Click");
			ln(g2d, "Change Held Block: [1-" + hb.length + "] or Scroll Wheel");
			g2d.setColor(Color.cyan);
			ln(g2d, "Enable Flight: F");
			ln(g2d, "Take Screenshot: F2");
			ln(g2d, "Switch Hotbar: Q/E");
			ln(g2d, "Change Pixel Scale: P+ / M-");
			ln(g2d, "Toggle VSync: F6");
			ln(g2d, "Toggle Fullscreen: F11");
			ln(g2d, "Reset Rotation: T");
			g2d.setColor(Color.magenta);
			ln(g2d, "Open Teleport Menu: F10");
			ln(g2d, "Open Bytebeat Player: K");
			ln(g2d, "Spawn Chunk Outline: G");
			ln(g2d, "Locate Feature: N to cycle target, B to teleport");
			ln(g2d, "Fill Mode: F7; Left/Right Click to set Block A/B; F8 to execute, places held block");
			ln(g2d, "Copy Mode: C to toggle while Fill Mode is on");
			ln(g2d, "Replace Mode: R to toggle while Fill Mode is on");
			ln(g2d, "Toggle GPU Renderer: F12");
		}
	}

	static String fmtMem(double b) {
		return b >= (1L << 30)
				? String.format(Locale.ROOT, "%.2fGB", b / 1073741824.0)
				: String.format(Locale.ROOT, "%.1fMB", b / 1048576.0);
	}

	/** say() text: white, centred horizontally, 100 (x GUI scale) above the hotbar, fades out over its last second. */
	private static void drawMessage(Graphics2D g, int sc) {
		final String s = locMsg;
		final long age = System.currentTimeMillis() - locMsgTime;
		if (s == null || s.isEmpty() || age >= 5000) return;
		final int alpha = age < 4500 ? 255 : (int) (255 * (5000 - age) / 500.0);
		g.setFont(guiFont);
		FontMetrics fm = g.getFontMetrics();
		int hotbarY = height - 40 * sc - 10;
		int x = (width - fm.stringWidth(s)) / 2, y = hotbarY - 100 * sc;
		g.setColor(new Color(0, 0, 0, alpha * 3 / 4));
		g.drawString(s, x + sc, y + sc);
		g.setColor(new Color(255, 255, 255, alpha));
		g.drawString(s, x, y);
	}

	private static Color pickFogColor(Color initial) {
		final int s = Math.max(1, scale);
		final int[] rgb = { initial.getRed(), initial.getGreen(), initial.getBlue() };
		final boolean[] ok = { false };
		final JDialog dlg = new JDialog(frame, "Fog RGB Color", true);
		final JTextField hex = new JTextField(7);
		hex.setFont(pal(Font.PLAIN, 14 * s));
		hex.setText(String.format(Locale.ROOT, "%02X%02X%02X", rgb[0], rgb[1], rgb[2]));

		final int rowH = 40 * s, trackX = 36 * s, rightPad = 64 * s;
		final Color[] chan = { new Color(255, 70, 70), new Color(70, 220, 90), new Color(80, 130, 255) };
		final String[] names = { "R", "G", "B" };

		final JPanel panel = new JPanel() {
			int active = -1;
			{
				setPreferredSize(new Dimension(420 * s, 3 * rowH + 80 * s));
				setBackground(new Color(40, 40, 44));
				MouseAdapter ma = new MouseAdapter() {
					@Override public void mousePressed(MouseEvent e) {
						int row = e.getY() / rowH;
						active = row >= 0 && row < 3 ? row : -1;
						drag(e);
					}
					@Override public void mouseDragged(MouseEvent e) { drag(e); }
					@Override public void mouseReleased(MouseEvent e) { active = -1; }
					void drag(MouseEvent e) {
						if (active < 0) return;
						double t = (e.getX() - trackX) / (double) (getWidth() - trackX - rightPad);
						rgb[active] = (int) Math.round(Math.clamp(t, 0, 1) * 255);
						hex.setText(String.format(Locale.ROOT, "%02X%02X%02X", rgb[0], rgb[1], rgb[2]));
						repaint();
					}
				};
				addMouseListener(ma);
				addMouseMotionListener(ma);
			}
			@Override protected void paintComponent(Graphics g0) {
				super.paintComponent(g0);
				Graphics2D g = (Graphics2D) g0;
				g.setRenderingHint(RenderingHints.KEY_ANTIALIASING, RenderingHints.VALUE_ANTIALIAS_ON);
				g.setFont(pal(Font.BOLD, 15 * s));
				FontMetrics fm = g.getFontMetrics();
				int trackW = getWidth() - trackX - rightPad, th = 8 * s;
				for (int i = 0; i < 3; i++) {
					int cy = i * rowH + rowH / 2;
					g.setColor(Color.WHITE);
					g.drawString(names[i], 12 * s, cy + (fm.getAscent() - fm.getDescent()) / 2);
					g.setPaint(new GradientPaint(trackX, 0, Color.BLACK, trackX + trackW, 0, chan[i]));
					g.fillRoundRect(trackX, cy - th / 2, trackW, th, th, th);
					g.setPaint(null);
					g.setColor(new Color(130, 130, 140));
					g.drawRoundRect(trackX, cy - th / 2, trackW, th, th, th);
					int px = trackX + (int) Math.round(rgb[i] / 255.0 * trackW), r = 8 * s;
					g.setColor(Color.WHITE);
					g.fillOval(px - r, cy - r, 2 * r, 2 * r);
					g.setColor(Color.WHITE);
					g.drawString(Integer.toString(rgb[i]), trackX + trackW + 14 * s, cy + (fm.getAscent() - fm.getDescent()) / 2);
				}
				int sy = 3 * rowH + 10 * s;
				g.setColor(new Color(rgb[0], rgb[1], rgb[2]));
				g.fillRoundRect(12 * s, sy, getWidth() - 24 * s, 50 * s, 10 * s, 10 * s);
				g.setColor(new Color(130, 130, 140));
				g.drawRoundRect(12 * s, sy, getWidth() - 24 * s, 50 * s, 10 * s, 10 * s);
			}
		};

		hex.addKeyListener(new KeyAdapter() {
			@Override public void keyReleased(KeyEvent e) {
				String t = hex.getText().trim().replace("#", "");
				if (t.length() == 3) t = "" + t.charAt(0) + t.charAt(0) + t.charAt(1) + t.charAt(1) + t.charAt(2) + t.charAt(2);
				if (t.length() != 6) return;
				try {
					int c = Integer.parseInt(t, 16);
					rgb[0] = c >> 16 & 255; rgb[1] = c >> 8 & 255; rgb[2] = c & 255;
					panel.repaint();
				} catch (NumberFormatException _) {}
			}
		});

		JButton okBtn = new JButton("OK"), cancelBtn = new JButton("Cancel");
		Font bf = pal(Font.BOLD, 14 * s);
		final int nudge = 3 * s; // how far the text is pushed down
		Insets btnMargin = new Insets(6 * s + nudge, 14 * s, Math.max(0, 6 * s - nudge), 14 * s);
		okBtn.setFont(bf); cancelBtn.setFont(bf);
		okBtn.setMargin(btnMargin); cancelBtn.setMargin(btnMargin);
		okBtn.addActionListener(_ -> { ok[0] = true; dlg.dispose(); });
		cancelBtn.addActionListener(_ -> dlg.dispose());

		hex.setBorder(BorderFactory.createCompoundBorder(
				BorderFactory.createLineBorder(new Color(130, 130, 140)),
				BorderFactory.createEmptyBorder(3 * s + nudge, 6 * s, Math.max(0, 3 * s - nudge), 6 * s)));

		JLabel hexLabel = new JLabel("Hex: #");
		hexLabel.setFont(pal(Font.PLAIN, 14 * s));
		hexLabel.setBorder(BorderFactory.createEmptyBorder(2 * nudge, 0, 0, 0));
		JPanel south = new JPanel(new FlowLayout(FlowLayout.CENTER, 10 * s, 8 * s));
		south.add(hexLabel); south.add(hex); south.add(okBtn); south.add(cancelBtn);

		dlg.getContentPane().add(panel, BorderLayout.CENTER);
		dlg.getContentPane().add(south, BorderLayout.SOUTH);
		dlg.getRootPane().setDefaultButton(okBtn);
		dlg.pack();
		dlg.setLocationRelativeTo(frame);
		dlg.setVisible(true); // modal: returns after OK / Cancel / close
		return ok[0] ? new Color(rgb[0], rgb[1], rgb[2]) : null;
	}

	/** Same geometry as the title-screen buttons. [0] = top, [1] = below it. */
	private static Rectangle[] deathRects() {
		int gui = frontGuiScale();
		int bw = Math.min(310 * gui, Math.min(560 * gui, width - 32) - 36), bh = 42 * gui, gap = 10 * gui, bx = (width - bw) / 2;
		int stack = 3 * bh + 2 * gap, by = Math.min(height - stack - 18 * gui, Math.max(130 * gui, height / 2 - stack / 2));
		return new Rectangle[] { new Rectangle(bx, by, bw, bh), new Rectangle(bx, by + bh + gap, bw, bh) };
	}

	private void drawDeath(Graphics2D g0) {
		Graphics2D g = (Graphics2D) g0.create();
		g.setRenderingHint(RenderingHints.KEY_ANTIALIASING, RenderingHints.VALUE_ANTIALIAS_ON);
		g.setColor(new Color(150, 0, 0, 130)); g.fillRect(0, 0, width, height);   // red overlay
		g.setFont(pal(Font.BOLD, Math.clamp(width / 24, 42, 63))); g.setColor(Color.WHITE);
		String title = deathConfirm ? "Return to Main Menu?" : "You Died!";
		FontMetrics fm = g.getFontMetrics();
		g.drawString(title, (width - fm.stringWidth(title)) / 2, Math.max(70, height / 5) + 3); // same absolute Y as the settings title
		Rectangle[] r = deathRects();
		drawFrontButton(g, r[0], deathConfirm ? "Yes" : "Respawn", true);
		drawFrontButton(g, r[1], deathConfirm ? "Cancel" : "Return to Main Menu", true);
		g.dispose();
	}

	private void deathClick(int mx, int my) {
		Rectangle[] r = deathRects();
		if (deathConfirm) {
			if (r[0].contains(mx, my)) tasks.add(this::returnToMainMenu);
			else if (r[1].contains(mx, my)) deathConfirm = false;
		} else {
			if (r[0].contains(mx, my)) tasks.add(Nexus::respawn);
			else if (r[1].contains(mx, my)) deathConfirm = true;
		}
		repaint();
	}

	@Override
	public void paint(Graphics g) {
		synchronized (paintLock) { paintFrame(g); }
	}

	private void paintFrame(Graphics g) {
		Graphics2D g2d = (Graphics2D) g;
		BufferedImage img = screen;
		g2d.drawImage(img, 0, 0, width, height, null);
		if (!mainMenu && !hideEverything && display && (!paused || dialogOpen)) {
			final int cs = CROSS * Math.max(1, scale);
			g2d.drawImage(crosshair, (width - cs) / 2, (height - cs) / 2, cs, cs, null);
			gui(g2d);
		}
		if (mainMenu) {
			// Front-end uses screen-anchored coordinates; scale its controls/fonts, not
			// the entire canvas, so top/bottom UI never drifts off-screen.
			Graphics2D front = (Graphics2D) g2d.create();
			drawFrontMenu(front);
			front.dispose();
		}
		if (paused) {
			Graphics2D menuGraphics = (Graphics2D) g2d.create();
			menuGraphics.translate(width / 2.0, height / 2.0);
			double menuScale = menuUiScale();
			menuGraphics.scale(menuScale, menuScale);
			menuGraphics.translate(-width / 2.0, -height / 2.0);
			drawMenu(menuGraphics);
			menuGraphics.dispose();
		}
		if (dead) drawDeath(g2d);
		if (modifyUi) {
			Graphics2D modifyGraphics=(Graphics2D)g.create();
			double uiScale=Math.max(1,scale);
			modifyGraphics.translate(width/2.0,height/2.0);
			modifyGraphics.scale(uiScale,uiScale);
			modifyGraphics.translate(-width/2.0,-height/2.0);
			drawModifyUi(modifyGraphics);
		}
		if (musicUi) {
			Graphics2D mg = (Graphics2D) g.create();
			mg.setColor(new Color(0, 0, 0, 170)); mg.fillRect(0, 0, width, height);
			double ms = musicUiScale();
			mg.translate(width / 2.0, height / 2.0); mg.scale(ms, ms); mg.translate(-width / 2.0, -height / 2.0);
			drawMusicUi(mg);
		}
	}

	private static Path sharedWorldsPath() { return Path.of(SHARED_WORLDS_DIR).toAbsolutePath(); }

	private static volatile List<File> worldListCache = Collections.emptyList();
	private static volatile long worldListStamp;

	static void invalidateWorldList() { worldListStamp = 0; }

	private static List<File> discoverSharedWorlds() {
		long now = System.currentTimeMillis();
		if (now - worldListStamp < 1500) return worldListCache;
		worldListStamp = now;
		return worldListCache = scanSharedWorlds();
	}

	private static List<File> scanSharedWorlds() {
		List<File> found = new ArrayList<>();
		try {
			Path dir = sharedWorldsPath();
			Files.createDirectories(dir);
			try (DirectoryStream<Path> ds = Files.newDirectoryStream(dir, "*.nexus")) {
				for (Path p : ds) {
					File f = p.toFile();
					if (validNexusFile(f) || validNexusFile(backupOf(f).toFile())) found.add(f);
				}
			}
		} catch (IOException ex) { front("World folder unavailable: " + ex.getMessage()); }
		found.sort(Comparator.comparing(f -> f.getName().toLowerCase(Locale.ROOT)));
		return found;
	}

	private static final Map<String, long[]> worldModeCache = new ConcurrentHashMap<>(); // path -> {lastModified, survival}

	/** Reads the survival flag from the save header; cached until the file changes. */
	static boolean worldIsSurvival(File f) {
		long lm = f.lastModified();
		long[] c = worldModeCache.get(f.getPath());
		if (c != null && c[0] == lm) return c[1] != 0;
		boolean s = false;
		try (DataInputStream in = new DataInputStream(Files.newInputStream(f.toPath()))) {
			byte[] hdr = new byte[116];
			in.readFully(hdr);
			s = hdr[115] != 0;
		} catch (IOException _) {}
		worldModeCache.put(f.getPath(), new long[] { lm, s ? 1 : 0 });
		return s;
	}

	private static int frontGuiScale() {
		// Honor the same GUI scale as the in-game HUD, but step down when needed
		// so bottom-anchored controls (especially Back) remain inside the window.
		int requested = Math.clamp(scale, 1, 3);
		int fit = Math.clamp(Math.min(width / 640, height / 480), 1, Integer.MAX_VALUE);
		return Math.clamp(requested, 1, fit);
	}

	private static final SimpleDateFormat WORLD_DATE_FMT = new SimpleDateFormat("MMM'.' d, yyyy 'at' H:mm:ss", Locale.ENGLISH);

	/** Trims text with a trailing ellipsis until it fits in maxW pixels. */
	private static String ellipsize(FontMetrics fm, String s, int maxW) {
		if (fm.stringWidth(s) <= maxW) return s;
		while (!s.isEmpty() && fm.stringWidth(s + "…") > maxW) s = s.substring(0, s.length() - 1);
		return s + "…";
	}

	static int createNameScroll; // horizontal scroll (px) of the Create World name field

	private void drawFrontMenu(Graphics2D g) {
		g.setRenderingHint(RenderingHints.KEY_ANTIALIASING, RenderingHints.VALUE_ANTIALIAS_ON);
		// Use the same neutral gray background for every main-menu screen.
		g.setColor(new Color(63, 63, 63, 127)); g.fillRect(0, 0, width, height);
		int gui = frontGuiScale();
		int panelW = Math.min(560 * gui, width - 32);
		int bw = Math.min(310 * gui, panelW - 36), bh = 42 * gui, gap = 10 * gui;
		int bx = (width - bw) / 2;
		g.setFont(pal(Font.BOLD, Math.clamp(width / 22, 30, 52) * gui)); g.setColor(Color.WHITE);
		FontMetrics fm = g.getFontMetrics();
		// The settings renderer supplies its own heading; don't draw the main-menu title here.
		if (frontScreen != 2 && frontScreen != 3) {
			String title = "Bitwise Nexus";
			g.drawString(title, (width - fm.stringWidth(title)) / 2, Math.max(76 * gui, height / 5));
			g.setFont(pal(Font.BOLD, 18 * gui)); g.setColor(new Color(225, 225, 225));
			String subtitle = "version " + VERSION; fm = g.getFontMetrics();
			g.drawString(subtitle, (width - fm.stringWidth(subtitle)) / 2, Math.max(108 * gui, height / 5 + 30 * gui));
		}
		int mainStack=3*bh+2*gap; int by = Math.min(height-mainStack-18*gui, Math.max(130*gui, height/2-mainStack/2));
		if (frontScreen == 0) {
			drawFrontButton(g,new Rectangle(bx,by,bw,bh),"Worlds",true);
			drawFrontButton(g,new Rectangle(bx,by+bh+gap,bw,bh),"Settings",true);
			drawFrontButton(g,new Rectangle(bx,by+2*(bh+gap),bw,bh),"Quit Game",true);
		} else if (frontScreen == 1) {
			List<File> worlds = discoverSharedWorlds();
			int listW=Math.min(620*gui,width-48), listTop=Math.max(78*gui, height/2-154*gui), listH=Math.min(238*gui,Math.max(82*gui,height/4+10*gui));
			int listX=(width-listW)/2;
			g.setColor(new Color(92,92,92,215)); g.fillRoundRect(listX,listTop,listW,listH,12*gui,12*gui);
			int rowH=36*gui, visible=Math.max(1,(listH-12*gui)/rowH);
			worldScroll = Math.clamp(worldScroll, 0, Math.max(0, worlds.size() - visible));
			if (worldSelection < worldScroll) worldScroll = worldSelection;
			if (worldSelection >= worldScroll + visible) worldScroll = worldSelection - visible + 1;
			worldScroll = Math.clamp(worldScroll, 0, Math.max(0, worlds.size() - visible));
			Graphics2D listGraphics=(Graphics2D)g.create();
			listGraphics.clipRect(listX+1,listTop+1,listW-2,listH-2);
			if(worlds.isEmpty()) { g.setFont(pal(Font.PLAIN,16*gui)); g.setColor(new Color(230,230,230)); String empty="No worlds"; fm=g.getFontMetrics(); g.drawString(empty,(width-fm.stringWidth(empty))/2,listTop+listH/2+fm.getAscent()/2); }
			for(int i=worldScroll;i<Math.min(worldScroll+visible,worlds.size());i++) {
				File f=worlds.get(i); Rectangle r=new Rectangle(listX+6*gui,listTop+6*gui+(i-worldScroll)*rowH,listW-12*gui,rowH-2*gui);
				listGraphics.setColor(i==worldSelection?new Color(125,125,125,235):new Color(65,65,65,220)); listGraphics.fillRoundRect(r.x,r.y,r.width,r.height,7*gui,7*gui);
				listGraphics.setColor(Color.WHITE); listGraphics.setFont(pal(Font.PLAIN,15*gui));
				String worldName=f.getName().endsWith(".nexus")?f.getName().substring(0,f.getName().length()-6):f.getName();
				String dateText=(worldIsSurvival(f)?"Survival":"Creative")+", modified: "+WORLD_DATE_FMT.format(new Date(f.lastModified()));
				FontMetrics rowFm=listGraphics.getFontMetrics();
				int pad=12*gui, maxTextW=Math.max(0,r.width-2*pad);
				int textY=r.y+(r.height+rowFm.getAscent())/2-3*gui;
				int dateW=rowFm.stringWidth(dateText);
				int nameRoom=maxTextW-dateW-12*gui;
				boolean showDate=nameRoom>=60*gui; // on very narrow windows, drop the date and keep the name readable
				if(!showDate) nameRoom=maxTextW;
				listGraphics.setColor(Color.WHITE);
				listGraphics.drawString(ellipsize(rowFm,worldName,nameRoom),r.x+pad,textY);
				if(showDate) {
					listGraphics.setColor(new Color(175,175,175));
					listGraphics.drawString(dateText,r.x+r.width-pad-dateW,textY);
				}
			}
			listGraphics.dispose();
			int actionW=Math.min(560*gui,width-48), actionX=(width-actionW)/2;
			int createY=Math.min(height-126*gui,listTop+listH+8*gui);
			drawFrontButton(g,new Rectangle(actionX,createY,actionW,bh),"Create World",true);
			int secondY = createY + bh + 8 * gui;
			int third = (actionW - 16 * gui) / 3;
			boolean hasSelection = !worlds.isEmpty() && worldSelection >= 0 && worldSelection < worlds.size();
			drawFrontButton(g, new Rectangle(actionX, secondY, third, bh), "Play Selected", hasSelection);
			drawFrontButton(g, new Rectangle(actionX + third + 8 * gui, secondY, third, bh), "Load File", true);
			drawFrontButton(g, new Rectangle(actionX + 2 * (third + 8 * gui), secondY, actionW - 2 * (third + 8 * gui), bh), "Delete", hasSelection);
			drawFrontButton(g, new Rectangle((width - Math.min(220 * gui, width - 40)) / 2, height - 52 * gui, Math.min(220 * gui, width - 40), 36 * gui), "Back", true);
		} else if (frontScreen == 2) {
			drawCreateWorld(g);
		} else if (frontScreen == 3) {
			// Use the in-game settings renderer and its bounded GUI-scale transform.
			boolean wasSettings=settingsMenu; int oldPage=settingsPage; settingsMenu=true;
			Graphics2D settingsGraphics=(Graphics2D)g.create();
			double s=menuUiScale();
			settingsGraphics.translate(width/2.0,height/2.0);
			settingsGraphics.scale(s,s);
			settingsGraphics.translate(-width/2.0,-height/2.0);
			drawMenu(settingsGraphics); settingsGraphics.dispose();
			settingsMenu=wasSettings; settingsPage=oldPage;
		}
		if (deleteConfirmWorld != null) {
			g.setColor(new Color(0, 0, 0, 175));
			g.fillRect(0, 0, width, height);

			int dialogW = Math.min(440 * gui, width - 32);
			int dialogH = 142 * gui;
			int dx = (width - dialogW) / 2;
			int dy = (height - dialogH) / 2;

			g.setColor(new Color(48, 48, 48, 250));
			g.fillRoundRect(dx, dy, dialogW, dialogH, 14 * gui, 14 * gui);
			g.setColor(new Color(190, 190, 190));
			g.drawRoundRect(dx, dy, dialogW, dialogH, 14 * gui, 14 * gui);

			g.setFont(pal(Font.BOLD, 18 * gui));
			g.setColor(Color.WHITE);
			FontMetrics dfm = g.getFontMetrics();
			String question = "Delete this world?";
			g.drawString(question,
					dx + (dialogW - dfm.stringWidth(question)) / 2,
					dy + 34 * gui);

			g.setFont(pal(Font.PLAIN, 13 * gui));
			dfm = g.getFontMetrics();

			String worldName = deleteConfirmWorld.getName();
			if (worldName.endsWith(".nexus")) {
				worldName = worldName.substring(0, worldName.length() - 6);
			}

			String message = "Are you sure you want to delete " + worldName + "?";
			g.setColor(new Color(220, 220, 220));
			g.drawString(ellipsize(dfm, message, dialogW - 28 * gui),
					dx + 14 * gui, dy + 61 * gui);

			int dbw = (dialogW - 30 * gui) / 2;
			int dby = dy + 82 * gui;

			drawFrontButton(g,
					new Rectangle(dx + 10 * gui, dby, dbw, 38 * gui),
					"Cancel", true);

			drawFrontButton(g,
					new Rectangle(dx + 20 * gui + dbw, dby,
							dialogW - 30 * gui - dbw, 38 * gui),
					"Delete World", true);
		}
		drawFrontMessage(g, gui);
	}

	static volatile long frontMessageTime;
	static void front(String s) { frontMessage = s == null ? "" : s; frontMessageTime = System.currentTimeMillis(); }

	private static void drawFrontMessage(Graphics2D g, int gui) {
		final String s = frontMessage;
		final long age = System.currentTimeMillis() - frontMessageTime;
		if (s == null || s.isEmpty() || age >= 5000) return;
		final int alpha = age < 4500 ? 255 : (int) (255 * (5000 - age) / 500.0);
		g.setFont(pal(Font.BOLD, 16 * gui));
		final FontMetrics fm = g.getFontMetrics();
		final String t = ellipsize(fm, s, width - 24);
		final int x = (width - fm.stringWidth(t)) / 2, y = height - 30 * gui;
		g.setColor(new Color(0, 0, 0, alpha * 3 / 4)); g.drawString(t, x + gui, y + gui);
		g.setColor(new Color(255, 190, 130, alpha)); g.drawString(t, x, y);
	}

	private static void drawFrontButton(Graphics2D g, Rectangle r, String text, boolean enabled) {
		g.setColor(enabled?new Color(72,72,72,235):new Color(42,42,42)); g.fillRoundRect(r.x,r.y,r.width,r.height,10,10);
		g.setColor(enabled?new Color(165,165,165):new Color(75,75,75)); g.drawRoundRect(r.x,r.y,r.width,r.height,10,10);
		g.setFont(pal(Font.BOLD,16*frontGuiScale())); g.setColor(enabled?Color.WHITE:new Color(135,135,135)); FontMetrics fm=g.getFontMetrics();
		g.drawString(text,r.x+(r.width-fm.stringWidth(text))/2,r.y+(r.height+fm.getAscent()-fm.getDescent())/2+2*frontGuiScale());
	}

	private File deleteConfirmWorld = null;

	private static boolean deleteWorldFiles(File world) {
		if (world == null || !world.exists()) return false;
		try (var walk = Files.walk(world.toPath())) {
			for (Path p : (Iterable<Path>) walk.sorted(Comparator.reverseOrder())::iterator) Files.delete(p);
			return true;
		} catch (IOException _) { return false; }
	}

	private void deleteWorld(File target) {
		if (target.exists() && deleteWorldFiles(target)) {
			try { Files.deleteIfExists(backupOf(target)); } catch (IOException _) {}
			worldModeCache.remove(target.getPath());
			invalidateWorldList();
			final int n = discoverSharedWorlds().size();
			worldSelection = n == 0 ? 0 : Math.min(worldSelection, n - 1);
			worldScroll = Math.clamp(worldScroll, 0, Math.max(0, n - 1));
			front("World deleted.");
		} else front("Could not delete world.");
	}

	private void frontMenuClick(int mx, int my) {
		int gui = frontGuiScale();

		if (deleteConfirmWorld != null) {
			int dialogW = Math.min(440 * gui, width - 32);
			int dialogH = 142 * gui;
			int dx = (width - dialogW) / 2;
			int dy = (height - dialogH) / 2;
			int dbw = (dialogW - 30 * gui) / 2;
			int dby = dy + 82 * gui;

			Rectangle cancelRect = new Rectangle(
					dx + 10 * gui, dby, dbw, 38 * gui
			);

			Rectangle deleteRect = new Rectangle(
					dx + 20 * gui + dbw, dby,
					dialogW - 30 * gui - dbw, 38 * gui
			);

			if (cancelRect.contains(mx, my)) {
				deleteConfirmWorld = null;
			} else if (deleteRect.contains(mx, my)) {
				File target = deleteConfirmWorld;
				deleteConfirmWorld = null;
				deleteWorld(target);
			} else if (mx < dx || mx >= dx + dialogW || my < dy || my >= dy + dialogH) {
				deleteConfirmWorld = null;
			}

			repaint();
			return;
		}

		int bw = Math.min(310 * gui, Math.min(560 * gui, width - 32) - 36);
		int bh = 42 * gui;
		int gap = 10 * gui;
		int bx = (width - bw) / 2;
		int mainStack = 3 * bh + 2 * gap;
		int by = Math.min(height - mainStack - 18 * gui, Math.max(130 * gui, height / 2 - mainStack / 2));

		if (frontScreen == 0) {
			if (new Rectangle(bx, by, bw, bh).contains(mx, my)) {
				frontScreen = 1;
				worldSelection = 0;
				worldScroll = 0;
				frontMessage = "";
			} else if (new Rectangle(bx, by + bh + gap, bw, bh).contains(mx, my)) {
				frontScreen = 3;
				settingsPage = 0;
			} else if (new Rectangle(bx, by + 2 * (bh + gap), bw, bh).contains(mx, my)) {
				saveOnShutdown();
				frame.dispose();
				System.exit(0);
			}

		} else if (frontScreen == 1) {
			invalidateWorldList();
			List<File> worlds = discoverSharedWorlds();

			int listW = Math.min(620 * gui, width - 48);
			int listTop = Math.max(78 * gui, height / 2 - 154 * gui);
			int listH = Math.min(238 * gui, Math.max(82 * gui, height / 4 + 10 * gui));
			int listX = (width - listW) / 2;
			int rowH = 36 * gui;
			int visible = Math.max(1, (listH - 12 * gui) / rowH);

			if (mx >= listX && mx <= listX + listW && my >= listTop + 6 * gui
					&& my < listTop + 6 * gui + visible * rowH) {
				int i = worldScroll + (my - (listTop + 6 * gui)) / rowH;

				if (i >= 0 && i < worlds.size()) {
					worldSelection = i;

					if (lastFrontClickIndex == i && System.currentTimeMillis() - lastFrontClickTime < 450) {
						File f = worlds.get(i);
						tasks.add(() -> doLoad(f));
						front("Loading " + f.getName() + "…");
					}

					lastFrontClickIndex = i;
					lastFrontClickTime = System.currentTimeMillis();
				}
			}

			int actionW = Math.min(560 * gui, width - 48);
			int actionX = (width - actionW) / 2;
			int createY = Math.min(height - 126 * gui, listTop + listH + 8 * gui);
			int secondY = createY + bh + 8 * gui;
			int third = (actionW - 16 * gui) / 3;

			boolean hasSelection = !worlds.isEmpty() && worldSelection >= 0 && worldSelection < worlds.size();

			if (new Rectangle(actionX, createY, actionW, bh).contains(mx, my)) {
				frontScreen = 2;
				createWorldName = "";
				createNameCaret = createNameAnchor = 0;
				createNameScroll = 0;
				ampEdit = Double.toString(createAmp);
				ampCaret = ampAnchor = ampEdit.length();
				ampEditFocused = false;
				createSurvival = false;
				frontMessage = "";

			} else if (hasSelection && new Rectangle(actionX, secondY, third, bh).contains(mx, my)) {
				File f = worlds.get(worldSelection);
				tasks.add(() -> doLoad(f));
				front("Loading " + f.getName() + "…");

			} else if (new Rectangle(actionX + third + 8 * gui, secondY, third, bh).contains(mx, my)) {
				loadExternalWorld();

			} else if (hasSelection
					&& new Rectangle(actionX + 2 * (third + 8 * gui), secondY, actionW - 2 * (third + 8 * gui), bh)
					.contains(mx, my)) {
				deleteConfirmWorld = worlds.get(worldSelection);
				frontMessage = "";

			} else if (new Rectangle((width - Math.min(220 * gui, width - 40)) / 2, height - 52 * gui,
					Math.min(220 * gui, width - 40), 36 * gui).contains(mx, my)) {
				frontScreen = 0;
				frontMessage = "";
			}

		} else if (frontScreen == 2) {
			createWorldClick(mx, my);

		} else if (frontScreen == 3) {
			settingsMenu = true;
			menuClick(mx, my);

			if (!settingsMenu) {
				frontScreen = 0;
				settingsPage = 0;
			}
		}

		repaint();
	}

	private void returnToMainMenu() {
		try {
			if (persistentStorage && activeSaveFile != null) {
				long deadline = System.currentTimeMillis() + 15000L;
				while (saveInProgress.get() && System.currentTimeMillis() < deadline) Thread.sleep(25L);
				flushDirty();
				writeSave(new SaveSnapshot(activeSaveFile, changedChunkSnapshot()));
				lastPersistentSave = System.currentTimeMillis();
			}
		} catch (Throwable t) { System.err.println("Autosave before returning to menu failed: " + t); }
		// Detach the saved world from the menu preview so no later autosave/shutdown
		// snapshot can accidentally serialize the preview's forced camera position.
		saveRequested = false;
		requestedSaveFile = null;
		activeSaveFile = null;
		persistentStorage = false;
		survival = false; dead = false; deathConfirm = false; leftDown = false; health = Activator.maxHealth(); resetBreak();
		Activator.setUpgrades(0, 0);
		paused = false; settingsMenu = false; quitConfirm = false; dialogOpen = false;
		mainMenu = true; frontScreen = 0; frontMessage = "";
		mainMenuPosition(true, true);
		needGround = false;
		mouseLookArmed = false;
		lock = false; focus = true;
		if (frame != null) frame.setCursor(Cursor.getDefaultCursor());
		center(); reloadChunks(false); lastMenuFrameNs = 0;
		repaint();
	}

	private void loadExternalWorld() {
		JFileChooser fc=new JFileChooser(); fc.setDialogTitle("Load Nexus world"); fc.setAcceptAllFileFilterUsed(false); fc.setFileFilter(new FileNameExtensionFilter("Nexus world (*.nexus)","nexus")); chooser(fc);
		if(fc.showOpenDialog(frame)!=JFileChooser.APPROVE_OPTION)return;
		File f=fc.getSelectedFile(); if(!validNexusFile(f)){front("Not a valid Nexus world.");return;}
		tasks.add(()->doLoad(f)); front("Loading "+f.getName()+"…");
	}

	static final double[] AMPS = { 1, 10, 100 };
	static final String[] AMP_NAMES = { "Normal Amp.", "High Amp.", "Ultra Amp." };
	static volatile double createAmp = 1.0;

	private static void commitAmpEdit() {
		ampEditFocused = false;
		try {
			double v = Double.parseDouble(ampEdit == null ? "" : ampEdit.trim());
			if (!Double.isFinite(v) || v <= 0) throw new NumberFormatException();
			createAmp = v;
		} catch (NumberFormatException _) {
			front("Amplitude must be a finite positive number.");
		}
		ampEdit = Double.toString(createAmp);
		ampCaret = ampAnchor = ampEdit.length();
	}

	private void createWorld() { tasks.add(this::createWorldNow); }

	private void createWorldNow() {
		if (!mainMenu) return;
		String name=createWorldName;
		if(name==null||!name.matches("[A-Za-z0-9_ -]{1,32}")||name.isBlank()){front("Use letters, numbers, spaces, _ or - (1–32 chars).");return;}
		try {
			Files.createDirectories(sharedWorldsPath()); File target=sharedWorldsPath().resolve(name+".nexus").toFile();
			if(target.exists()){front("A world with that name already exists.");return;}
			// Stop the title-screen preview before changing any player coordinates: it
			// writes its own fixed X/Y/Z and enables flight every preview frame.
			mainMenu = false;
			amp = createAmp; // the preview no longer owns amp; use the amplitude chosen on the Create World screen
			worldLoading = true;
			worldLoadReadyAt = 0L;
			fly = false;
			velX = velY = velZ = 0;
			mouseLookArmed = false;
			clearSaved(); savedChunks.clear(); chunkCache.clear(); pendingWrites.clear(); forgetDeferCache(); persistentStorage=false; activeSaveFile=null;
			survival = createSurvival;
			resetSurvivalState();
			// Clear the menu-preview chunks BEFORE selecting the random spawn. Otherwise
			// groundY() can inspect old preview chunks and then have them discarded here.
			reloadChunks(false);
			spawn(); // chooses fresh random X/Z, then computes Y from this world's terrain
			yaw = 0; pitch = 0;
			needGround = false; time=0; freezeTime = false; velX=velY=velZ=0;
			worldSpawnX.set(x); worldSpawnY.set(y); worldSpawnZ.set(z);
			activeSaveFile=target; persistentStorage=true; lastPersistentSave=System.currentTimeMillis(); lastSavedWorldVer=editVer;
			fly = false;
			lock=true; focus=true; frame.setCursor(hidden); center();
			doSave(target); frontMessage = ""; frontScreen=0;
			invalidateWorldList();
		} catch(Exception ex){worldLoading=false;worldLoadReadyAt=0L;front("Could not create world: " + ex.getMessage()); mainMenu=true;}
	}

	private void handleFrontKey(KeyEvent e) {
		int code=e.getKeyCode(); boolean ctrl=e.isControlDown()||e.isMetaDown();
		if ((frontScreen == 3 || frontScreen == 2) && handleRgbEditKey(code)) return;
		if(code==KeyEvent.VK_ESCAPE){if(frontScreen==0){return;} if(frontScreen==3){frontScreen=0;settingsMenu=false;settingsPage=0;} else if(frontScreen==2){frontScreen=1;frontMessage = "";} else {frontScreen=0;frontMessage = "";} return;}
		if(frontScreen==3){if(code==KeyEvent.VK_ENTER){settingsMenu=false;settingsPage=0;frontScreen=0;}return;}
		if(frontScreen == 1) {
			if (code == KeyEvent.VK_UP || code == KeyEvent.VK_DOWN) {
				List<File> worlds = discoverSharedWorlds();
				int count = worlds.size();

				if (count > 0) {
					worldSelection = (worldSelection + (code == KeyEvent.VK_DOWN ? 1 : -1) + count) % count;
				} else {
					worldSelection = 0;
				}

				repaint();
				return;
			}

			if (code == KeyEvent.VK_ENTER) {
				List<File> worlds = discoverSharedWorlds();
				if (worldSelection >= 0 && worldSelection < worlds.size()) {
					File selected = worlds.get(worldSelection);
					tasks.add(() -> doLoad(selected));
					front("Loading " + selected.getName() + "…");
				}
				return;
			}
		}
		if(frontScreen!=2)return;
		String value=createWorldName; int a=Math.min(createNameCaret,createNameAnchor), b=Math.max(createNameCaret,createNameAnchor);
		if(!ampEditFocused&&ctrl&&code==KeyEvent.VK_A){createNameAnchor=0;createNameCaret=value.length();return;}
		if(!ampEditFocused&&ctrl&&(code==KeyEvent.VK_C||code==KeyEvent.VK_X)){if(a!=b)try{Toolkit.getDefaultToolkit().getSystemClipboard().setContents(new StringSelection(value.substring(a,b)),null);}catch(Exception ignored){} if(code==KeyEvent.VK_X&&a!=b){createWorldName=value.substring(0,a)+value.substring(b);createNameCaret=createNameAnchor=a;}return;}
		if(!ampEditFocused&&ctrl&&code==KeyEvent.VK_V){try{Object data=Toolkit.getDefaultToolkit().getSystemClipboard().getData(DataFlavor.stringFlavor);if(data instanceof String){String clip=((String)data).replaceAll("[^A-Za-z0-9_ -]","");int room=32-(value.length()-(b-a));if(clip.length()>room)clip=clip.substring(0,Math.max(0,room));createWorldName=value.substring(0,a)+clip+value.substring(b);createNameCaret=createNameAnchor=a+clip.length();}}catch(Exception ignored){}return;}
		if (ampEditFocused) {
			String av=ampEdit==null?"":ampEdit;
			int aa=Math.min(ampCaret,ampAnchor), ab=Math.max(ampCaret,ampAnchor);
			if(code==KeyEvent.VK_ENTER){
				commitAmpEdit();
				if(!createWorldName.isEmpty())createWorld();return;
			}
			if(code==KeyEvent.VK_LEFT||code==KeyEvent.VK_RIGHT){
				int pos=ampCaret;
				if(ctrl){if(code==KeyEvent.VK_LEFT){while(pos>0&&Character.isWhitespace(av.charAt(pos-1)))pos--;while(pos>0&&!Character.isWhitespace(av.charAt(pos-1)))pos--;}else{while(pos<av.length()&&!Character.isWhitespace(av.charAt(pos)))pos++;while(pos<av.length()&&Character.isWhitespace(av.charAt(pos)))pos++;}}
				else if(e.isShiftDown())pos=Math.clamp(av.length(), 0, pos + (code == KeyEvent.VK_LEFT ? -1 : 1));
				else if(aa!=ab)pos=code==KeyEvent.VK_LEFT?aa:ab;else pos=Math.clamp(av.length(), 0, pos + (code == KeyEvent.VK_LEFT ? -1 : 1));
				ampCaret=pos;if(!e.isShiftDown())ampAnchor=pos;return;
			}
			if(code==KeyEvent.VK_HOME||code==KeyEvent.VK_END){ampCaret=code==KeyEvent.VK_HOME?0:av.length();if(!e.isShiftDown())ampAnchor=ampCaret;return;}
			if(code==KeyEvent.VK_BACK_SPACE||code==KeyEvent.VK_DELETE){
				if(aa!=ab){ampEdit=av.substring(0,aa)+av.substring(ab);ampCaret=ampAnchor=aa;}
				else if(code==KeyEvent.VK_BACK_SPACE&&ampCaret>0){ampEdit=av.substring(0,ampCaret-1)+av.substring(ampCaret);ampCaret--;ampAnchor=ampCaret;}
				else if(code==KeyEvent.VK_DELETE&&ampCaret<av.length()){ampEdit=av.substring(0,ampCaret)+av.substring(ampCaret+1);ampAnchor=ampCaret;}
				return;
			}
			char ac=e.getKeyChar();
			if(ac!=KeyEvent.CHAR_UNDEFINED&&("0123456789.eE+-".indexOf(ac)>=0)&&av.length()<32){ampEdit=av.substring(0,aa)+ac+av.substring(ab);ampCaret=ampAnchor=aa+1;}
			return;
		}
		if(code==KeyEvent.VK_ENTER){if(!createWorldName.isEmpty())createWorld();return;}
		if(code==KeyEvent.VK_LEFT){int pos=createNameCaret;if(ctrl){while(pos>0&&Character.isLetterOrDigit(value.charAt(pos-1)))pos--;while(pos>0&&value.charAt(pos-1)==' ')pos--;}else if(!e.isShiftDown()&&a!=b)pos=a;else pos=Math.max(0,pos-1);createNameCaret=pos;if(!e.isShiftDown())createNameAnchor=pos;return;}
		if(code==KeyEvent.VK_RIGHT){int pos=createNameCaret;if(ctrl){while(pos<value.length()&&Character.isLetterOrDigit(value.charAt(pos)))pos++;while(pos<value.length()&&value.charAt(pos)==' ')pos++;}else if(!e.isShiftDown()&&a!=b)pos=b;else pos=Math.min(value.length(),pos+1);createNameCaret=pos;if(!e.isShiftDown())createNameAnchor=pos;return;}
		if(code==KeyEvent.VK_HOME){createNameCaret=0;if(!e.isShiftDown())createNameAnchor=0;return;} if(code==KeyEvent.VK_END){createNameCaret=value.length();if(!e.isShiftDown())createNameAnchor=createNameCaret;return;}
		if(code==KeyEvent.VK_BACK_SPACE||code==KeyEvent.VK_DELETE){if(a!=b){createWorldName=value.substring(0,a)+value.substring(b);createNameCaret=createNameAnchor=a;}else if(code==KeyEvent.VK_BACK_SPACE&&createNameCaret>0){int from= createNameCaret - 1;if(ctrl)while(from>0&&Character.isLetterOrDigit(value.charAt(from-1)))from--;createWorldName=value.substring(0,from)+value.substring(createNameCaret);createNameCaret=createNameAnchor=from;}else if(code==KeyEvent.VK_DELETE&&createNameCaret<value.length()){int to=createNameCaret+1;if(ctrl)while(to<value.length()&&Character.isLetterOrDigit(value.charAt(to)))to++;createWorldName=value.substring(0,createNameCaret)+value.substring(to);createNameAnchor=createNameCaret;}return;}
		char ch=e.getKeyChar(); if(ch!=KeyEvent.CHAR_UNDEFINED&&createWorldName.length()<32&&(Character.isLetterOrDigit(ch)||ch=='_'||ch=='-'||ch==' ')){createWorldName=value.substring(0,a)+ch+value.substring(b);createNameCaret=createNameAnchor=a+1;}
	}

	private static Rectangle menuRect(int row) {
		int w = Math.clamp(width - 40, 260, 360);
		int h = 38, gap = 10;
		int count = settingsMenu ? 1 : 5;
		int total = count * h + (count - 1) * gap;
		int top = Math.max(100, (height - total) / 2 + 10);
		return new Rectangle((width - w) / 2, top + row * (h + gap), w, h);
	}

	private static double menuUiScale() {
		// Scale controls up with the selected/automatic GUI scale, but cap the
		// effective transform so the tallest page and its Back button stay visible.
		double requested = Math.clamp(scale, 1, 3);
		double fit = Math.max(0.75, (height - 24.0) / settingsContentHeight());
		return Math.min(requested, fit);
	}

	private static int menuTitleY() {
		if (settingsMenu && settingsPage == 1) return settingsY0() - 12;
		double screenY = Math.max(70, height / 5) + 3;
		return (int) Math.round(height / 2.0 + (screenY - height / 2.0) / menuUiScale());
	}

	static final double SENS_MIN = Math.PI / 9000.0, SENS_MAX = Math.PI / 900.0;
	static final double FLIGHT_MIN = 0.01, FLIGHT_MAX = 10, FLIGHT_CURVE = 5; // lower curve = closer to linear
	static final int DIST_MIN = 128, DIST_MAX = 4096, DIST_STEP = 64;

	static double sensFromT(double t) { return SENS_MIN * Math.pow(SENS_MAX / SENS_MIN, Math.clamp(t, 0.0, 1.0)); }

	static double tFromSens(double s) {
		s = Math.clamp(s, SENS_MIN, SENS_MAX);
		return Math.log(s / SENS_MIN) / Math.log(SENS_MAX / SENS_MIN);
	}

	static double flightFromT(double t) {
		t = Math.clamp(t, 0.0, 1.0);
		return FLIGHT_MIN + (FLIGHT_MAX - FLIGHT_MIN) * (Math.exp(FLIGHT_CURVE * t) - 1) / (Math.exp(FLIGHT_CURVE) - 1);
	}

	static double tFromFlight(double f) {
		f = Math.clamp(f, FLIGHT_MIN, FLIGHT_MAX);
		double u = (f - FLIGHT_MIN) / (FLIGHT_MAX - FLIGHT_MIN);
		return Math.log(1 + u * (Math.exp(FLIGHT_CURVE) - 1)) / FLIGHT_CURVE;
	}

	static int distFromT(double t) {
		return DIST_MIN + (int) Math.round(Math.clamp(t, 0.0, 1.0) * ((DIST_MAX - DIST_MIN) / DIST_STEP)) * DIST_STEP;
	}

	static double tFromDist(double d) { return (Math.clamp(d, DIST_MIN, DIST_MAX) - DIST_MIN) / (double) (DIST_MAX - DIST_MIN); }

	private static void drawButton(Graphics2D g, Rectangle r, String text) { drawButton(g, r, text, 1); }

	private static void drawButton(Graphics2D g, Rectangle r, String text, float borderWidth) {
		final boolean front = mainMenu && (frontScreen == 2 || frontScreen == 3);
		g.setColor(front ? new Color(72,72,72,235) : new Color(65,65,72));
		g.fillRoundRect(r.x,r.y,r.width,r.height,9,9);
		g.setColor(front ? new Color(165,165,165) : new Color(130,130,140));
		Stroke old = g.getStroke(); g.setStroke(new BasicStroke(borderWidth)); g.drawRoundRect(r.x,r.y,r.width,r.height,9,9); g.setStroke(old);
		g.setColor(Color.WHITE); g.setFont(pal(Font.BOLD, 15)); FontMetrics fm=g.getFontMetrics();
		g.drawString(text,r.x+(r.width-fm.stringWidth(text))/2,r.y+(r.height+fm.getAscent()-fm.getDescent())/2 + 3);
	}

	private static void drawSlider(Graphics2D g,int x,int y,int w,String label,double t,String value,boolean disabled) {
		g.setColor(disabled ? new Color(135,135,140) : Color.WHITE); g.drawString(label+": "+value,x,y+3);
		int sy=y+18; g.setColor(disabled ? new Color(65,65,68) : new Color(75,75,82)); g.fillRoundRect(x,sy,w,8,8,8);
		int px=x+(int)(Math.clamp(t, 0, 1) *w);
		g.setColor(disabled ? new Color(100,100,104) : new Color(105,180,255)); g.fillRoundRect(x,sy,Math.max(1,px-x),8,8,8);
		g.setColor(disabled ? new Color(150,150,154) : Color.WHITE); g.fillOval(px-6,sy-4,16,16);
	}

	private void applyRgbEdit() {
		try {
			if (rgbEditChannel == -2) {
				String hex=rgbEdit.trim().replace("#","");
				if(hex.length()==3) hex=""+hex.charAt(0)+hex.charAt(0)+hex.charAt(1)+hex.charAt(1)+hex.charAt(2)+hex.charAt(2);
				int c=Integer.parseInt(hex,16);
				red=((c>>16)&255)/255.0; green=((c>>8)&255)/255.0; blue=(c&255)/255.0;
			} else {
				double v= Math.clamp(Double.parseDouble(rgbEdit), 0, 1);
				if(rgbEditChannel==0)red=v; else if(rgbEditChannel==1)green=v; else if(rgbEditChannel==2)blue=v;
			}
		} catch(Exception ignored) {}
		rgbEditChannel=-1; rgbEdit="";
	}

	private static int settingsContentHeight() { return settingsHeight(settingsPage) + (settingsPage == 1 ? 100 : 14); }

	private static int settingsY0() {
		final int base = (height - settingsHeight(settingsPage)) / 2;
		return settingsPage == 1 ? Math.max(40, base) : Math.max(0, base); // page 1 leaves headroom for the title
	}

	private static double createUiScale() {
		final double requested = Math.clamp(scale, 1, 3);
		return Math.clamp((height - 24.0) / createHeight(), 0.5, requested);
	}

	/** {x0, w, top} in menu space. */
	private static int[] createGeom() {
		final double s = createUiScale();
		final int w = Math.clamp((int) (width / s) - 24, 240, 420);
		return new int[] { (width - w) / 2, w, height / 2 - createHeight() / 2 };
	}

	private void drawCreateWorld(Graphics2D g0) {
		final Graphics2D g = (Graphics2D) g0.create();
		g.setRenderingHint(RenderingHints.KEY_ANTIALIASING, RenderingHints.VALUE_ANTIALIAS_ON);
		final double s = createUiScale();
		g.translate(width / 2.0, height / 2.0); g.scale(s, s); g.translate(-width / 2.0, -height / 2.0);
		final Lay L = createLayout();
		g.setColor(Color.WHITE); g.setFont(pal(Font.BOLD, 22));
		centered(g, "Create World", width / 2, createGeom()[2] + 18);
		drawWidgets(g, L);
		drawNameField(g, L.rect(Wid.NAME));
		drawAmpField(g, L.rect(Wid.AMP_FIELD));
		g.dispose();
	}

	private static void drawNameField(Graphics2D g, Rectangle R) {
		final String name = createWorldName;
		g.setColor(new Color(78, 78, 78, 230)); g.fillRoundRect(R.x, R.y, R.width, R.height, 8, 8);
		g.setFont(pal(Font.PLAIN, 16));
		final FontMetrics fm = g.getFontMetrics();
		final int ty = R.y + (R.height + fm.getAscent() - fm.getDescent()) / 2, innerW = R.width - 20, textLeft = R.x + 10;
		final int caretIdx = Math.clamp(createNameCaret, 0, name.length());
		final int caretPx = fm.stringWidth(name.substring(0, caretIdx));
		createNameScroll = Math.clamp(createNameScroll, 0, caretPx);
		if (caretPx - createNameScroll > innerW) createNameScroll = caretPx - innerW;
		createNameScroll = Math.clamp(fm.stringWidth(name) - innerW, 0, createNameScroll);
		final int tx = textLeft - createNameScroll;
		final Graphics2D fg = (Graphics2D) g.create();
		fg.clipRect(textLeft, R.y, innerW + 1, R.height);
		final int a = Math.clamp(Math.min(createNameCaret, createNameAnchor), 0, name.length());
		final int b = Math.clamp(Math.max(createNameCaret, createNameAnchor), 0, name.length());
		if (b > a) {
			final int sx = tx + fm.stringWidth(name.substring(0, a)), ex = tx + fm.stringWidth(name.substring(0, b));
			fg.setColor(new Color(125, 125, 125, 220)); fg.fillRect(sx, R.y + 4, ex - sx, R.height - 8);
		}
		fg.setColor(Color.WHITE); fg.drawString(name, tx, ty);
		if (System.currentTimeMillis() % 1000 < 550) fg.drawLine(tx + caretPx, R.y + 6, tx + caretPx, R.y + R.height - 6);
		fg.dispose();
	}

	private static void drawAmpField(Graphics2D g, Rectangle R) {
		g.setColor(new Color(45, 47, 54)); g.fillRoundRect(R.x, R.y, R.width, R.height, 6, 6);
		g.setColor(ampEditFocused ? new Color(120, 190, 255) : new Color(90, 93, 104));
		g.drawRoundRect(R.x, R.y, R.width, R.height, 6, 6);
		g.setFont(pal(Font.PLAIN, 15));
		final FontMetrics fm = g.getFontMetrics();
		final String av = ampEdit == null ? "" : ampEdit;
		final int base = R.y + (R.height + fm.getAscent() - fm.getDescent()) / 2, tx = R.x + 52;
		g.setColor(new Color(220, 224, 232)); g.drawString("Amp:", R.x + 8, base);
		if (ampEditFocused) {
			final int aa = Math.clamp(Math.min(ampCaret, ampAnchor), 0, av.length()), ab = Math.clamp(Math.max(ampCaret, ampAnchor), 0, av.length());
			if (aa < ab) {
				final int sx = tx + fm.stringWidth(av.substring(0, aa)), ex = tx + fm.stringWidth(av.substring(0, ab));
				g.setColor(new Color(75, 112, 165)); g.fillRect(sx, R.y + 4, Math.max(1, ex - sx), R.height - 8);
			}
		}
		g.setColor(Color.WHITE); g.drawString(av, tx, base);
		if (ampEditFocused && System.currentTimeMillis() % 1000 < 550) {
			final int cx = tx + fm.stringWidth(av.substring(0, Math.clamp(ampCaret, 0, av.length())));
			g.drawLine(cx, R.y + 4, cx, R.y + R.height - 4);
		}
	}

	private static int caretFromX(String text, Font f, int px) {
		final FontMetrics fm = frame.getFontMetrics(f);
		int c = 0;
		while (c < text.length() && fm.stringWidth(text.substring(0, c + 1)) < px) c++;
		return c;
	}

	private void createWorldClick(int sx, int sy) {
		final Point m = toMenu(sx, sy, createUiScale());
		final Widget k = createLayout().hit(m.x, m.y);
		final Wid id = k == null ? null : k.id();
		if (ampEditFocused && id != Wid.AMP_FIELD) commitAmpEdit();
		if (id == null) return;
		switch (id) {
			case NAME -> {
				rgbEditChannel = -1; rgbEdit = "";
				createNameCaret = createNameAnchor = caretFromX(createWorldName, pal(Font.PLAIN, 16), m.x - (k.r().x + 10) + createNameScroll);
			}
			case GAMEMODE -> createSurvival = !createSurvival;
			case CAVES -> caves = !caves;
			case TERRAIN -> terrain3D = !terrain3D;
			case AMP_NORMAL, AMP_HIGH, AMP_ULTRA -> {
				createAmp = AMPS[id.ordinal() - Wid.AMP_NORMAL.ordinal()];
				ampEdit = Double.toString(createAmp); ampCaret = ampAnchor = ampEdit.length(); ampEditFocused = false;
			}
			case AMP_FIELD -> {
				ampEditFocused = true;
				ampCaret = ampAnchor = caretFromX(ampEdit, pal(Font.PLAIN, 15), Math.max(0, m.x - (k.r().x + 52)));
			}
			case CANCEL -> { frontScreen = 1; frontMessage = ""; }
			case CREATE -> createWorld();
			default -> { }
		}
	}

	private void drawMenu(Graphics2D g) {
		if (!(mainMenu && frontScreen == 3)) { g.setColor(new Color(18, 18, 20, 220)); g.fillRect(0, 0, width, height); }
		g.setRenderingHint(RenderingHints.KEY_ANTIALIASING, RenderingHints.VALUE_ANTIALIAS_ON);
		g.setFont(pal(Font.BOLD, Math.clamp(width / 24, 28, 42)));
		g.setColor(Color.WHITE);
		final String title = quitConfirm ? "Save and Quit?" : settingsMenu ? (settingsPage == 1 ? "Extra Settings" : "General Settings") : "Paused!";
		g.drawString(title, (width - g.getFontMetrics().stringWidth(title)) / 2, menuTitleY());
		g.setFont(pal(Font.BOLD, 15));
		if (quitConfirm) { drawButton(g, menuRect(1), "Yes"); drawButton(g, menuRect(2), "Cancel"); return; }
		if (settingsMenu) { drawWidgets(g, settingsLayout()); return; }
		drawButton(g, menuRect(1), "Return to Game");
		final Rectangle settings = menuRect(2), teleport = menuRect(2);
		settings.width = (settings.width - 8) / 2;
		teleport.x += teleport.width / 2 + 4;
		teleport.width = (teleport.width - 8) / 2;
		drawButton(g, settings, "Settings");
		drawButton(g, teleport, "Teleport");
		drawButton(g, menuRect(3), "Save and Quit");
	}

	private void menuClick(int mx, int my) {
		final Point m = toMenu(mx, my, menuUiScale());
		mx = m.x; my = m.y;
		if (quitConfirm) {
			if (menuRect(1).contains(mx, my)) tasks.add(this::returnToMainMenu);
			else if (menuRect(2).contains(mx, my)) quitConfirm = false;
			repaint(); return;
		}
		if (settingsMenu) { settingsClick(mx, my); repaint(); return; }
		if (menuRect(1).contains(mx, my)) {
			paused = false; settingsMenu = false; lock = true; mouseLookArmed = false;
			frame.setCursor(hidden); center();
		} else {
			final Rectangle settings = menuRect(2), teleport = menuRect(2);
			settings.width = (settings.width - 8) / 2;
			teleport.x += teleport.width / 2 + 4;
			teleport.width = (teleport.width - 8) / 2;
			if (settings.contains(mx, my)) { settingsMenu = true; settingsPage = 0; }
			else if (teleport.contains(mx, my)) openModifyDialog();
			else if (menuRect(3).contains(mx, my)) quitConfirm = true;
		}
		repaint();
	}

	private void menuSliderDrag(int sx, int sy) {
		final boolean front = mainMenu && frontScreen == 3;
		if (menuSliderTarget < 0 || !(front || (paused && settingsMenu))) return;
		final Wid id = WIDS[menuSliderTarget];
		final Rectangle r = settingsLayout().rect(id);
		if (r == null) return;
		applySlider(id, sliderT(r, toMenu(sx, sy, menuUiScale()).x));
		repaint();
	}

	// ======================= UI LAYOUT: single source of truth =======================
	enum Wid { SENS, SOUND_VOL, MUSIC_VOL, SOUND, MUSIC, GUI_SCALE, EXTRA, APPLY,
		FLIGHT, DIST, FOV, REACH, DEGREES, CLASSIC, BITWISE, FREEZE, BACKGROUND, AO,
		FOG_LABEL, FOG_R, FOG_G, FOG_B, FOG_SWATCH, FOG_HEX, FOG_PICK, BACK,           // FOG_R/G/B must stay consecutive
		NAME, HINT, GAMEMODE, CAVES, TERRAIN, AMP_NORMAL, AMP_HIGH, AMP_ULTRA, AMP_FIELD, CANCEL, CREATE } // AMP_* must stay consecutive
	enum WKind { BUTTON, SLIDER, LABEL, HINT, FIELD, SWATCH, CUSTOM }
	static final Wid[] WIDS = Wid.values();

	/** r == null until Lay.row places it. fixedW == 0 means "share the remaining width". */
	record Widget(Wid id, WKind kind, Rectangle r, String text, String value, double t, int arg, boolean disabled, float border, int fixedW) {
		Widget at(Rectangle rect) { return new Widget(id, kind, rect, text, value, t, arg, disabled, border, fixedW); }
	}

	private static Widget btn(Wid id, String text) { return btn(id, text, 1f); }
	private static Widget btn(Wid id, String text, float border) { return new Widget(id, WKind.BUTTON, null, text, "", 0, 0, false, border, 0); }
	private static Widget sld(Wid id, String label, double t, String value) { return new Widget(id, WKind.SLIDER, null, label, value, t, 0, false, 1f, 0); }
	private static Widget lbl(Wid id, String text) { return new Widget(id, WKind.LABEL, null, text, "", 0, 0, false, 1f, 0); }
	private static Widget hint(Wid id, String text) { return new Widget(id, WKind.HINT, null, text, "", 0, 0, false, 1f, 0); }
	private static Widget fld(Wid id, String text) { return new Widget(id, WKind.FIELD, null, text, "", 0, 0, false, 1f, 0); }
	private static Widget custom(Wid id) { return new Widget(id, WKind.CUSTOM, null, "", "", 0, 0, false, 1f, 0); }
	private static Widget swatch(Wid id, int rgb, int w) { return new Widget(id, WKind.SWATCH, null, "", "", 0, rgb, false, 1f, w); }
	private static Widget fixed(Widget k, int w) { return new Widget(k.id(), k.kind(), null, k.text(), k.value(), k.t(), k.arg(), k.disabled(), k.border(), w); }
	private static Widget disabled(Widget k, boolean d) { return new Widget(k.id(), k.kind(), k.r(), k.text(), k.value(), k.t(), k.arg(), d, k.border(), k.fixedW()); }

	/** Vertical stack. Every widget's rectangle comes from here and nowhere else. */
	private static final class Lay {
		static final int GAP = 8;
		final List<Widget> ws = new ArrayList<>();
		final int x0, w, top;
		int y;
		Lay(int x0, int w, int top) { this.x0 = x0; this.w = w; this.top = top; this.y = top; }

		void gap(int px) { y += px; }

		void row(int h, Widget... cols) {
			int fixedSum = 0, flex = 0;
			for (Widget c : cols) { if (c.fixedW() > 0) fixedSum += c.fixedW(); else flex++; }
			final int avail = w - GAP * (cols.length - 1) - fixedSum, fw = flex > 0 ? avail / flex : 0;
			int x = x0;
			for (Widget c : cols) {
				final int cw = c.fixedW() > 0 ? c.fixedW() : fw;
				ws.add(c.at(new Rectangle(x, y, cw, h)));
				x += cw + GAP;
			}
			y += h + GAP;
		}

		int height() { return Math.max(0, y - GAP - top); }

		Rectangle rect(Wid id) { for (Widget k : ws) if (k.id() == id) return k.r(); return null; }

		Widget hit(int mx, int my) {
			for (Widget k : ws) if (k.kind() != WKind.LABEL && k.kind() != WKind.HINT && k.r().contains(mx, my)) return k;
			return null;
		}
	}

	static final int SLD_H = 40;
	private static final int[] SETTINGS_H = new int[2];

	/** The one place where the settings pages are defined. Change a height or reorder a line and everything follows. */
	private static Lay buildSettings(int page, int x0, int w, int top) {
		final Lay L = new Lay(x0, w, top);
		if (page == 1) {
			L.row(SLD_H, sld(Wid.FLIGHT, "Flight Speed", tFromFlight(flight), "%.3f".formatted(flight)));
			L.row(SLD_H, sld(Wid.DIST, "Render Distance", tFromDist(dist), dist + " (" + radius + (radius == 1 ? " chunk" : " chunks") + ")"));
			L.row(SLD_H, sld(Wid.FOV, "FOV", (fov - FOV_MIN) / (FOV_MAX - FOV_MIN), "%.2f°".formatted(fov)));
			L.row(SLD_H, disabled(sld(Wid.REACH, "Block Reach", (reach - 2) / 48.0, Integer.toString(reach)), survival));
			L.row(32, btn(Wid.BACKGROUND, "Background: " + currentBackground().name()));
			L.gap(6);
			L.row(28, btn(Wid.CLASSIC, "Classic Mode: " + (classic ? "ON" : "OFF")), btn(Wid.BITWISE, "Bitwise Mode: " + (xor ? "ON" : "OFF")));
			L.row(28, btn(Wid.FREEZE, "Freeze Time: " + (freezeTime ? "ON" : "OFF")), btn(Wid.DEGREES, "Use Degrees: " + (degrees ? "ON" : "OFF")));
			L.row(SLD_H, sld(Wid.AO, "AO Strength", AO_STRENGTH, "%.2f%s".formatted(AO_STRENGTH, AO_STRENGTH == 0 ? " (Off)" : "")));
			L.row(16, lbl(Wid.FOG_LABEL, "Fog Color (RGB 0-1)"));
			final double[] rgb = { Math.clamp(red, 0.0, 1.0), Math.clamp(green, 0.0, 1.0), Math.clamp(blue, 0.0, 1.0) };
			final String[] n = { "R", "G", "B" };
			final Widget[] f = new Widget[3];
			for (int i = 0; i < 3; i++)
				f[i] = fld(WIDS[Wid.FOG_R.ordinal() + i], n[i] + ": " + "%.3f".formatted(rgb[i]) + (rgbEditChannel == i ? "  > " + rgbEdit : ""));
			L.row(28, f);
			final int fogColor = (int) (rgb[0] * 255) << 16 | (int) (rgb[1] * 255) << 8 | (int) (rgb[2] * 255);
			L.row(30, swatch(Wid.FOG_SWATCH, fogColor, 64),
					fixed(btn(Wid.FOG_HEX, "Hex: #" + (rgbEditChannel == -2 ? rgbEdit : "%06X".formatted(fogColor))), 110),
					btn(Wid.FOG_PICK, "Modify Fog Color"));
			L.gap(6);
			L.row(36, btn(Wid.BACK, "Back to General Settings"));
		} else {
			final double sens = Math.clamp(sensitivity, SENS_MIN, SENS_MAX);
			L.gap(18);
			L.row(SLD_H, sld(Wid.SENS, "Mouse Sensitivity", tFromSens(sens),
					"π / " + Math.round(Math.PI / sens) + " (relative: " + "%.2f".formatted(sens * (1800.0 / Math.PI)) + ")"));
			L.row(SLD_H, sld(Wid.SOUND_VOL, "Sound Volume", soundVolume / 2.0, Math.round(soundVolume * 100) + "%"),
					sld(Wid.MUSIC_VOL, "Music Volume", musicVolume / 2.0, Math.round(musicVolume * 100) + "%"));
			L.row(30, btn(Wid.SOUND, "Sounds: " + (sound ? "ON" : "OFF")), btn(Wid.MUSIC, "Music: " + (musicEnabled ? "ON" : "OFF")));
			L.row(30, btn(Wid.GUI_SCALE, "GUI Scale: " + Math.clamp(scale, 1, 3)));
			L.gap(4);
			L.row(48, btn(Wid.EXTRA, "Extra Settings  >"));
			L.row(36, btn(Wid.APPLY, "Apply & Close"));
		}
		return L;
	}

	private static Lay buildCreate(int x0, int w, int top) {
		final Lay L = new Lay(x0, w, top);
		L.row(36, custom(Wid.NAME));
		L.row(14, hint(Wid.HINT, "Name: letters, numbers, _ and - (max 32 chars)"));
		L.row(32, btn(Wid.GAMEMODE, "Gamemode: " + (createSurvival ? "Survival" : "Creative")));
		L.row(32, btn(Wid.CAVES, "Cave Generation: " + (caves ? "ON" : "OFF")));
		L.row(32, btn(Wid.TERRAIN, "3D Terrain: " + (terrain3D ? "ON" : "OFF")));
		L.gap(6);
		final Widget[] a = new Widget[3];
		for (int i = 0; i < 3; i++) a[i] = btn(WIDS[Wid.AMP_NORMAL.ordinal() + i], AMP_NAMES[i], createAmp == AMPS[i] ? 3f : 1f); // thick border = selected
		L.row(30, a);
		L.row(26, custom(Wid.AMP_FIELD));
		L.gap(10);
		L.row(36, btn(Wid.CANCEL, "Cancel"), btn(Wid.CREATE, "Create"));
		return L;
	}

	private static final int CREATE_TITLE_ROOM = 30, CREATE_PAD = 12;
	private static int createHeight() { return buildCreate(0, 100, 0).height() + CREATE_TITLE_ROOM + CREATE_PAD; }

	/** Heights never depend on width or state, so each page is measured once. */
	private static int settingsHeight(int page) {
		final int p = page == 1 ? 1 : 0;
		if (SETTINGS_H[p] == 0) SETTINGS_H[p] = buildSettings(p, 0, 100, 0).height();
		return SETTINGS_H[p];
	}

	private static Lay settingsLayout() {
		return buildSettings(settingsPage, Math.max(24, width / 2 - 210), Math.min(420, width - 48), settingsY0());
	}

	private static Lay createLayout() {
		final int[] g = createGeom();
		return buildCreate(g[0], g[1], g[2] + CREATE_TITLE_ROOM);
	}

	private static Point toMenu(int sx, int sy, double s) {
		return new Point((int) Math.round(width / 2.0 + (sx - width / 2.0) / s), (int) Math.round(height / 2.0 + (sy - height / 2.0) / s));
	}

	private static double sliderT(Rectangle r, int mx) { return Math.clamp((mx - r.x) / (double) r.width, 0.0, 1.0); }

	/** Every slider's effect, in one switch. t is 0..1. */
	private static void applySlider(Wid id, double t) {
		switch (id) {
			case SENS -> sensitivity = sensFromT(t);
			case SOUND_VOL -> soundVolume = 2 * t;
			case MUSIC_VOL -> musicVolume = 2 * t;
			case FLIGHT -> flight = flightFromT(t);
			case DIST -> requestDist(distFromT(t));
			case FOV -> { userFov = true; setFov(FOV_MIN + (FOV_MAX - FOV_MIN) * t); }
			case REACH -> { if (!survival) reach = (byte) (2 + Math.round(t * 48)); }
			case AO -> AO_STRENGTH = Math.round(t * 100) / 100.0;
			default -> { }
		}
	}

	/** Every settings button's effect, in one switch. */
	private void settingsAction(Wid id) {
		switch (id) {
			case SOUND -> sound = !sound;
			case MUSIC -> musicEnabled = !musicEnabled;
			case GUI_SCALE -> { userScale = true; scale = (byte) (Math.clamp(scale, 1, 3) % 3 + 1); }
			case EXTRA -> settingsPage = 1;
			case APPLY -> { if (rgbEditChannel >= 0) applyRgbEdit(); settingsMenu = false; settingsPage = 0; }
			case DEGREES -> degrees = !degrees;
			case CLASSIC -> classic = !classic;
			case BITWISE -> toggleXor();
			case FREEZE -> freezeTime = !freezeTime;
			case BACKGROUND -> cycleBackground();
			case FOG_R, FOG_G, FOG_B -> { rgbEditChannel = id.ordinal() - Wid.FOG_R.ordinal(); rgbEdit = ""; }
			case FOG_HEX -> { rgbEditChannel = -2; rgbEdit = ""; }
			case FOG_PICK -> {
				final Color c = pickFogColor(new Color((float) red, (float) green, (float) blue));
				if (c != null) { red = c.getRed() / 255.0; green = c.getGreen() / 255.0; blue = c.getBlue() / 255.0; }
			}
			case BACK -> { if (rgbEditChannel != -1) applyRgbEdit(); settingsPage = 0; }
			default -> { }
		}
	}

	private void settingsClick(int mx, int my) {
		final Widget k = settingsLayout().hit(mx, my);
		if (k == null || k.disabled()) return;
		if (k.kind() == WKind.SLIDER) {
			menuSliderTarget = k.id().ordinal();
			applySlider(k.id(), sliderT(k.r(), mx));
		} else settingsAction(k.id());
	}

	/** Draws any layout generically. CUSTOM widgets are drawn by their owner using Lay.rect(). */
	private static void drawWidgets(Graphics2D g, Lay L) {
		g.setFont(pal(Font.BOLD, 15));
		for (Widget k : L.ws) {
			final Rectangle r = k.r();
			switch (k.kind()) {
				case BUTTON -> drawButton(g, r, k.text(), k.border());
				case SLIDER -> drawSlider(g, r.x, r.y + 10, r.width, k.text(), k.t(), k.value(), k.disabled());
				case LABEL -> { g.setColor(Color.WHITE); g.setFont(pal(Font.BOLD, 15)); g.drawString(k.text(), r.x, r.y + 12); }
				case HINT -> { g.setColor(new Color(225, 225, 225)); g.setFont(pal(Font.PLAIN, 12)); g.drawString(k.text(), r.x, r.y + 11); }
				case FIELD -> {
					g.setColor(new Color(55, 55, 60)); g.fillRoundRect(r.x, r.y, r.width, r.height, 6, 6);
					g.setColor(Color.WHITE); g.setFont(pal(Font.BOLD, 15));
					final FontMetrics fm = g.getFontMetrics();
					g.drawString(k.text(), r.x + 8, r.y + (r.height + fm.getAscent() - fm.getDescent()) / 2);
				}
				case SWATCH -> { g.setColor(new Color(k.arg())); g.fillRoundRect(r.x, r.y, r.width, r.height, 6, 6); }
				case CUSTOM -> { }
			}
		}
	}

	/** Main thread only. */
	private static void update() {
		int wd = width;
		if (wd != fovWidth) {
			fovWidth = wd;
			if (!userScale) scale = (byte) autoGuiScale(wd);
			setFov(userFov ? fov : autoFov(wd));
		}
		int newResX = Math.max(1, (int) ((width / 8.0) * Math.pow(2, detail)));
		int newResY = Math.max(1, (int) ((height / 8.0) * Math.pow(2, detail)));
		if (resX != newResX || resY != newResY || buffer.length != newResX * newResY) {
			allocateBuffers(newResX, newResY);
			resX = newResX;
			resY = newResY;
		}
		Arrays.fill(buffer, 0);
	}

	// ------------------------------------------------------------------ save / load

	private static void chooser(Component component) {
		if (scale <= 1)
			return;

		Font font = component.getFont();

		if (font != null) {
			component.setFont(font.deriveFont(font.getSize2D() * scale));
		}

		if (component instanceof Container container) {
			for (Component child : container.getComponents()) {
				chooser(child);
			}
		}

		if (component instanceof JFileChooser chooser) {
			Dimension size = chooser.getPreferredSize();

			chooser.setPreferredSize(new Dimension(
					size.width,
					(int) (size.height * 1.5)
			));
		}
	}

	private static Map<Pos3, Cold> changedChunkSnapshot() {
		final Map<Pos3, Cold> chunks = new HashMap<>(Math.max(16, savedChunks.size() * 2));
		savedChunks.forEach((k, v) -> chunks.put(k, v instanceof Octree o ? o.frozen() : v));
		for (int s = 0; s < world.present.length; s++)
			if (world.present[s] && world.user[s]) {
				final Octree d = world.data[s];
				chunks.put(world.keyAt(s), d == null ? Raw.EMPTY : d.frozen());
			}
		return chunks;
	}

	private static final class SaveSnapshot {
		final File file;
		final Map<Pos3, Cold> chunks;
		final long pxi, pyi, pzi, sxi, syi, szi;
		final double pxf, pyf, pzf, sxf, syf, szf, pyaw, ppitch, amplitude, fr, fg, fb;
		final short renderDistance;
		final long worldTime;
		final boolean worldCaves, worldTerrain3D, worldClassic, worldXor, flight;
		final boolean sSurvival; final double sFlightSpeed; final int sHealth; final byte[][] sInvId; final int[][] sInvCount;
		final int sBonusHealth, sHasteLevel;
		final boolean sFreeze;
		final double svx, svy, svz;
		final long[] tele;
		SaveSnapshot(File file, Map<Pos3, Cold> chunks) {
			this.file = file; this.chunks = chunks;
			pxi = x.getIntegerPart(); pxf = x.getFractionalPart();
			pyi = y.getIntegerPart(); pyf = y.getFractionalPart();
			pzi = z.getIntegerPart(); pzf = z.getFractionalPart();
			sxi = worldSpawnX.getIntegerPart(); sxf = worldSpawnX.getFractionalPart();
			syi = worldSpawnY.getIntegerPart(); syf = worldSpawnY.getFractionalPart();
			szi = worldSpawnZ.getIntegerPart(); szf = worldSpawnZ.getFractionalPart();
			pyaw = yaw; ppitch = pitch; renderDistance = dist; worldTime = time; flight = fly;
			worldCaves = caves; worldTerrain3D = terrain3D; amplitude = amp; fr = red; fg = green; fb = blue;
			worldClassic = classic; worldXor = xor;
			sSurvival = Nexus.survival; sFlightSpeed = Nexus.flight; sHealth = Nexus.health;
			sInvId = copyIds(); sInvCount = copyCounts();
			sBonusHealth = Activator.bonusHealth; sHasteLevel = Activator.hasteLevel;
			sFreeze = freezeTime; svx = velX; svy = velY; svz = velZ;
			tele = Activator.snapshotTeleporters();
		}
	}

	static final ExecutorService savePool = Executors.newSingleThreadExecutor(Thread.ofPlatform().name("nexus-save").daemon().priority(Thread.MIN_PRIORITY + 1).factory());

	private static void doSave(File file) {
		persistentStorage = true;
		activeSaveFile = file;
		if (!saveInProgress.compareAndSet(false, true)) {
			// Never silently discard a save request while another write is running.
			requestedSaveFile = file;
			saveRequested = true;
			return;
		}
		flushDirty();
		// Snapshot includes player position, rotation, time, settings, and changed chunks.
		SaveSnapshot snapshot = new SaveSnapshot(file, changedChunkSnapshot());
		savePool.execute(() -> {
			try { writeSave(snapshot); }
			finally { saveInProgress.set(false); }
		});
	}

	private static SaveSnapshot snapshotOnMainThread(File file) {
		final CompletableFuture<SaveSnapshot> f = new CompletableFuture<>();
		tasks.add(() -> {
			try { flushDirty(); f.complete(new SaveSnapshot(file, changedChunkSnapshot())); }
			catch (Throwable t) { f.completeExceptionally(t); }
		});
		try { return f.get(3, TimeUnit.SECONDS); }
		catch (Exception e) { return new SaveSnapshot(file, changedChunkSnapshot()); } // main loop stuck: best effort
	}

	private static void saveOnShutdown() {
		if (shutdownSaveStarted) return;
		shutdownSaveStarted = true;
		try {
			File file = activeSaveFile;
			if (persistentStorage && file != null) {
				long deadline = System.currentTimeMillis() + 15_000L;
				while (saveInProgress.get() && System.currentTimeMillis() < deadline) Thread.sleep(25L);
				writeSave(snapshotOnMainThread(file));
			}
		} catch (Throwable t) {
			System.err.println("Final world save failed: " + t);
			t.printStackTrace();
		} finally {
			deleteStaleTmp();
		}
	}

	private static Path backupOf(File f) {
		return f.toPath().resolveSibling(f.getName() + ".bak");
	}

	/** Removes leftover half-written saves. Call only while no save is running. */
	static void deleteStaleTmp() {
		try (DirectoryStream<Path> ds = Files.newDirectoryStream(sharedWorldsPath(), "*.nexus.tmp")) {
			for (Path p : ds) try { Files.deleteIfExists(p); } catch (IOException _) {}
		} catch (IOException _) {}
	}

	/** Deletes any .bak whose main world file no longer exists. Call only while no save is running. */
	static void deleteOrphanBackups() {
		try (DirectoryStream<Path> ds = Files.newDirectoryStream(sharedWorldsPath(), "*.nexus.bak")) {
			for (Path bak : ds) {
				String n = bak.getFileName().toString();
				Path main = bak.resolveSibling(n.substring(0, n.length() - 4)); // strip ".bak"
				if (!Files.exists(main)) try { Files.deleteIfExists(bak); } catch (IOException _) {}
			}
		} catch (IOException _) {}
	}

	private static void writeSave(SaveSnapshot s) {
		synchronized (SAVE_LOCK) {
			writeSaveLocked(s);
		}
	}

	static int lastSavedWorldVer = -1;

	/** 60 s when blocks changed, otherwise only every 5 min. */
	static boolean autosaveDue(long now) {
		final long since = now - lastPersistentSave;
		if (since < 60_000L) return false;
		final int wv = editVer;
		if (wv == lastSavedWorldVer && since < 300_000L) return false;
		lastSavedWorldVer = wv;
		return true;
	}

	/** Backup = hard link to the previous save (instant). Falls back to a copy where links aren't supported. */
	private static void refreshBackup(Path target) {
		final Path backup = target.resolveSibling(target.getFileName() + ".bak");
		try {
			if (Files.exists(backup) && System.currentTimeMillis() - Files.getLastModifiedTime(backup).toMillis() <= 60_000L) return;
			Files.deleteIfExists(backup);
			try { Files.createLink(backup, target); }
			catch (IOException | UnsupportedOperationException | SecurityException _) { Files.copy(target, backup, StandardCopyOption.REPLACE_EXISTING); }
		} catch (IOException e) { System.err.println("Could not refresh world backup: " + e); }
	}

	private static void writeSaveLocked(SaveSnapshot s) {
		Path target = s.file.toPath();
		Path tmp = target.resolveSibling(target.getFileName() + ".tmp");
		try {
			try (DataOutputStream out = new DataOutputStream(new BufferedOutputStream(Files.newOutputStream(tmp), 1 << 16))) {
				out.writeInt(MAGIC);
				out.writeLong(s.pxi); out.writeDouble(s.pxf); out.writeLong(s.pyi); out.writeDouble(s.pyf); out.writeLong(s.pzi); out.writeDouble(s.pzf);
				out.writeDouble(s.pyaw); out.writeDouble(s.ppitch); out.writeShort(s.renderDistance);
				out.writeLong(s.worldTime); out.writeBoolean(s.flight); out.writeBoolean(s.worldCaves); out.writeBoolean(s.worldTerrain3D);
				out.writeDouble(s.amplitude); out.writeDouble(s.fr); out.writeDouble(s.fg); out.writeDouble(s.fb);
				out.writeBoolean(s.worldClassic); out.writeBoolean(s.worldXor);
				out.writeBoolean(s.sSurvival); out.writeDouble(s.sFlightSpeed); out.writeInt(s.sHealth);
				out.writeInt(s.sBonusHealth); out.writeInt(s.sHasteLevel);
				out.writeBoolean(s.sFreeze); out.writeDouble(s.svx); out.writeDouble(s.svy); out.writeDouble(s.svz);
				for (int p = 0; p < INV_PAGES; p++)
					for (int i = 0; i < INV_SLOTS; i++) { out.writeByte(s.sInvId[p][i]); out.writeInt(s.sInvCount[p][i]); }
				writeChunks(out, s);
			}
			if (Files.isRegularFile(target)) refreshBackup(target);
			try { Files.move(tmp, target, StandardCopyOption.REPLACE_EXISTING, StandardCopyOption.ATOMIC_MOVE); }
			catch (AtomicMoveNotSupportedException ex) { Files.move(tmp, target, StandardCopyOption.REPLACE_EXISTING); }
		} catch (Exception e) {
			e.printStackTrace();
			SwingUtilities.invokeLater(() -> JOptionPane.showMessageDialog(frame, "Failed to save world:\n" + e.getMessage()));
		} finally {
			try { Files.deleteIfExists(tmp); } catch (IOException _) {}
		}
	}

	private static void writeChunks(DataOutputStream out, SaveSnapshot s) throws IOException {
		out.writeInt(s.chunks.size());
		final Deflater def = new Deflater(Deflater.BEST_SPEED);
		try {
			final DeflaterOutputStream z = new DeflaterOutputStream(out, def, 1 << 16);
			final DataOutputStream cd = new DataOutputStream(z);
			int written = 0;
			for (var e : s.chunks.entrySet()) {
				if ((++written & 31) == 0) LockSupport.parkNanos(300_000L);
				final byte[] blob = blobOf(e.getValue());
				final Pos3 k = e.getKey();
				cd.writeLong(k.x()); cd.writeLong(k.y()); cd.writeLong(k.z());
				cd.writeInt(blob.length); cd.write(blob);
			}
			cd.writeInt(SPWN_TAG);
			cd.writeLong(s.sxi); cd.writeDouble(s.sxf); cd.writeLong(s.syi); cd.writeDouble(s.syf); cd.writeLong(s.szi); cd.writeDouble(s.szf);
			Activator.writeTeleporters(cd, s.tele);
			cd.flush(); z.finish();
		} finally { def.end(); }
	}

	private static boolean validNexusFile(File file) {
		if (file == null || !file.isFile()) return false;
		final String n = file.getName().toLowerCase(Locale.ROOT);
		if (!(n.endsWith(".nexus") || n.endsWith(".nexus.bak"))) return false;
		try (var in = new DataInputStream(new BufferedInputStream(Files.newInputStream(file.toPath())))) {
			final int m = in.readInt();
			return m == MAGIC || m == MAGIC_V10 || m == MAGIC_V9 || m == MAGIC_V8;
		} catch (IOException _) { return false; }
	}

	private static boolean savedSpawnObstructed(SplitDecimal sx, SplitDecimal sy, SplitDecimal sz) {
		final Map<Pos3, Octree> decoded = new HashMap<>();
		for (byte c = 0; c < 12; c++) {
			final long bx = blockAtPosition(sx, (c & 1) * 0.6 - 0.3);
			final long by = blockAtPosition(sy, ((c >> 2) - 1) * 0.8 + 0.65);
			final long bz = blockAtPosition(sz, (c >> 1 & 1) * 0.6 - 0.3);
			final Pos3 key = new Pos3(bx >> SHIFT, by >> SHIFT, bz >> SHIFT);
			final Cold saved = savedChunks.get(key);
			if (saved == null) continue; // unedited terrain was already accounted for by the saved ground height
			if (!decoded.containsKey(key)) decoded.put(key, restore(saved));
			final Octree tree = decoded.get(key);
			if (tree != null && tree.get((byte) (bx & MASK), (byte) (by & MASK), (byte) (bz & MASK)) != AIR) return false;
		}
		return true;
	}

	private static long blockAtPosition(SplitDecimal p, double offset) {
		return p.getIntegerPart() + (long)Math.floor(p.getFractionalPart() + offset);
	}

	private static void repairSavedSpawnIfBlocked() {
		if (savedSpawnObstructed(worldSpawnX, worldSpawnY, worldSpawnZ)) return;
		// Try the eight nearby directions at roughly sixteen blocks, preserving the world.
		for (byte radius = 16; radius == 16; radius+=16) {
			for (byte ring=0;ring<8;ring++) {
				double a=ring*Math.PI/4.0;
				SplitDecimal sx=copyOf(worldSpawnX), sz=copyOf(worldSpawnZ);
				shift(sx,Math.round(Math.cos(a)*radius)); shift(sz,Math.round(Math.sin(a)*radius));
				SplitDecimal sy=new SplitDecimal(); sy.setValue(estimateGround(floorOf(sx),floorOf(sz)));
				if (savedSpawnObstructed(sx, sy, sz)) { worldSpawnX.set(sx);worldSpawnY.set(sy);worldSpawnZ.set(sz); saveRequested=true;requestedSaveFile=activeSaveFile;return; }
			}
		}
		// Last resort: choose a new random coordinate in the full 65,536-wide range.
		Random random=new Random();
		for(byte i=0;i<32;i++) {
			SplitDecimal sx=new SplitDecimal(random.nextInt(131072)-65536+0.5), sz=new SplitDecimal(random.nextInt(131072)-65536+0.5);
			SplitDecimal sy=new SplitDecimal(); sy.setValue(estimateGround(floorOf(sx),floorOf(sz)));
			if(savedSpawnObstructed(sx, sy, sz)){worldSpawnX.set(sx);worldSpawnY.set(sy);worldSpawnZ.set(sz);saveRequested=true;requestedSaveFile=activeSaveFile;return;}
		}
	}

	private static void doLoad(File file) {
		fly = false; // Turn off title-screen flight before loading any world data.
		worldLoading = true;
		worldLoadReadyAt = 0L;
		velX = velY = velZ = 0;
		mouseLookArmed = false;
		Exception first;
		try { loadWorld(file, file); return; }
		catch (Exception e) { first = e; System.err.println("World load failed, trying backup: " + e); }

		Path bak = backupOf(file);
		if (Files.isRegularFile(bak)) {
			try {
				loadWorld(bak.toFile(), file);
				// Put the good copy back so the next save doesn't overwrite the backup with corrupt data.
				try { Files.copy(bak, file.toPath(), StandardCopyOption.REPLACE_EXISTING); } catch (IOException ignored) {}
				say("World was corrupt - restored from backup");
				return;
			} catch (Exception second) {
				second.printStackTrace();
			}
		}
		worldLoading = false; worldLoadReadyAt = 0L;
		first.printStackTrace();
		final String msg = String.valueOf(first.getMessage());
		front("Failed to load world.");
		SwingUtilities.invokeLater(() -> JOptionPane.showMessageDialog(frame, "Failed to load world:\n" + msg));
	}

	private static void loadWorld(File source, File save) throws Exception {
		final int MAX_BLOB = 2 * VOL + 16;
		try (var in = new DataInputStream(new BufferedInputStream(Files.newInputStream(source.toPath()), 1 << 16))) {
			final int magic = in.readInt();
			if (magic != MAGIC && magic != MAGIC_V10 && magic != MAGIC_V9 && magic != MAGIC_V8) throw new IOException("Not a Nexus save");
			final SplitDecimal nx = new SplitDecimal(in.readLong(), in.readDouble());
			final SplitDecimal ny = new SplitDecimal(in.readLong(), in.readDouble());
			final SplitDecimal nz = new SplitDecimal(in.readLong(), in.readDouble());
			final double nYaw = in.readDouble(), nPitch = in.readDouble();
			final short nDist = in.readShort();
			final long nTime = in.readLong();
			final boolean nFly = in.readBoolean(), nCaves = in.readBoolean(), nT3 = in.readBoolean();
			final double nAmp = in.readDouble(), nRed = in.readDouble(), nGreen = in.readDouble(), nBlue = in.readDouble();
			final boolean nClassic = in.readBoolean(), nXor = in.readBoolean();
			final boolean nSurvival = in.readBoolean();
			final double nFlightSpeed = in.readDouble();
			final int nHealth = in.readInt();
			int nBonus = 0, nHaste = 0;
			if (magic != MAGIC_V8) { nBonus = in.readInt(); nHaste = in.readInt(); }
			boolean nFreeze = false;
			double nVx = 0, nVy = 0, nVz = 0;
			if (magic == MAGIC) {
				nFreeze = in.readBoolean();
				nVx = in.readDouble(); nVy = in.readDouble(); nVz = in.readDouble();
				nVx = Double.isFinite(nVx) ? Math.clamp(nVx, -5.0, 5.0) : 0;
				nVy = Double.isFinite(nVy) ? Math.clamp(nVy, -5.0, 5.0) : 0;
				nVz = Double.isFinite(nVz) ? Math.clamp(nVz, -5.0, 5.0) : 0;
			}
			final byte[][] nInvId = new byte[INV_PAGES][INV_SLOTS];
			final int[][] nInvCount = new int[INV_PAGES][INV_SLOTS];
			for (int p = 0; p < INV_PAGES; p++)
				for (int i = 0; i < INV_SLOTS; i++) {
					byte id = in.readByte(); int cnt = in.readInt();
					if (id <= 0 || id >= BLOCK_COUNT || cnt <= 0) { id = AIR; cnt = 0; }
					nInvId[p][i] = id; nInvCount[p][i] = Math.min(cnt, STACK_MAX);
				}

			final int count = in.readInt();
			if (count < 0) throw new IOException("Invalid chunk count: " + count);
			final boolean legacyKeys = magic == MAGIC_V9 || magic == MAGIC_V8;
			final Map<Pos3, Cold> loaded = new HashMap<>(Math.min(count, 1 << 20) * 2);
			long[] nTele = EMPTY_LONGS;
			try (var cd = new DataInputStream(new InflaterInputStream(in))) {
				for (int i = 0; i < count; i++) {
					final Pos3 key = legacyKeys ? World.fromLegacy(cd.readLong()) : new Pos3(cd.readLong(), cd.readLong(), cd.readLong());
					final int len = cd.readInt();
					if (len < 0 || len > MAX_BLOB) throw new IOException("Invalid chunk length: " + len);
					final byte[] blob = new byte[len];
					cd.readFully(blob);
					loaded.put(key, len == 0 ? Raw.EMPTY : new Raw(blob));
				}
				boolean haveSpawn = false;
				try { // optional trailers
					if (cd.readInt() == SPWN_TAG) {
						worldSpawnX.set(new SplitDecimal(cd.readLong(), cd.readDouble()));
						worldSpawnY.set(new SplitDecimal(cd.readLong(), cd.readDouble()));
						worldSpawnZ.set(new SplitDecimal(cd.readLong(), cd.readDouble()));
						haveSpawn = true;
						if (cd.readInt() == TELE_TAG) nTele = Activator.readTeleporters(cd);
					}
				} catch (EOFException _) { }
				if (!haveSpawn) { worldSpawnX.set(nx); worldSpawnY.set(ny); worldSpawnZ.set(nz); }
			}

			x.set(nx); y.set(ny); z.set(nz);
			prevX.set(x); prevY.set(y); prevZ.set(z);
			yaw = nYaw; pitch = nPitch; time = nTime; fly = nFly;
			caves = nCaves; terrain3D = nT3; amp = nAmp;
			red = nRed; green = nGreen; blue = nBlue;
			classic = nClassic; xor = nXor;
			freezeTime = nFreeze;
			Activator.setUpgrades(nBonus, nHaste);
			applySurvivalState(nSurvival, nFlightSpeed, nHealth, nInvId, nInvCount);
			textures();
			velX = nVx; velY = nVy; velZ = nVz; // tick() and run() leave these alone while worldLoading

			setDist(nDist);
			reloadChunks(false);
			savedChunks.putAll(loaded);
			Activator.setTeleporters(nTele);
			for (Pos3 k : loaded.keySet()) userTopY = Math.min(userTopY, k.y() * SIZE);
			activeSaveFile = save;
			persistentStorage = true;
			if (magic != MAGIC) { requestedSaveFile = save; saveRequested = true; say("Save upgraded to NXS-B"); }
			repairSavedSpawnIfBlocked();
			mainMenu = false;
			frame.setCursor(hidden);
			frontScreen = 0;
			lock = true; focus = true;
			lastPersistentSave = System.currentTimeMillis();
			lastSavedWorldVer = editVer;
			needGround = false;
			prevX.set(x); prevY.set(y); prevZ.set(z);
			if (dead) die();
		}
	}

	private static byte[] encode(byte[] data) {
		byte[] out = SAVE_ENC.get();
		int n = 0, i = 0;
		final int len = data.length;
		while (i < len) {
			byte v = data[i];
			int j = i + 1;
			while (j < len && data[j] == v)
				j++;
			int run = j - i;
			out[n++] = v;
			while (run >= 0x80) {
				out[n++] = (byte) (run | 0x80);
				run >>>= 7;
			}
			out[n++] = (byte) run;
			i = j;
		}
		return Arrays.copyOf(out, n);
	}

	// ------------------------------------------------------------------ input

	private static void center() {
		if (robot == null) {
			try {
				robot = new Robot();
			} catch (AWTException e) {
				e.printStackTrace();
			}
		}
		if (robot != null && frame.isShowing()) {
			Point center = new Point(frame.getWidth() / 2, frame.getHeight() / 2);
			SwingUtilities.convertPointToScreen(center, frame);
			robot.mouseMove(center.x, center.y);
		}
	}

	private static void centered(Graphics2D g,String text,int cx,int y) { g.drawString(text,cx-g.getFontMetrics().stringWidth(text)/2,y); }

	static final int MODIFY_H = 256;

	private void drawModifyUi(Graphics2D g) {
		try {
			g.setColor(new Color(0,0,0,170)); g.fillRect(0,0,width,height);
			int w = Math.min(520, width - 32), h = MODIFY_H, x = (width-w)/2, y = (height-h)/2;
			g.setColor(new Color(27,28,33,245)); g.fillRoundRect(x,y,w,h,16,16);
			g.setColor(new Color(115,125,145)); g.drawRoundRect(x,y,w,h,16,16);
			g.setFont(pal(Font.BOLD,22)); g.setColor(Color.WHITE); centered(g,"Teleport",width/2,y+34);
			String[] labels = {"X Coordinate", "Y Coordinate", "Z Coordinate", "Time"};
			g.setFont(pal(Font.PLAIN,14));
			int rowY = y+58;
			for (int i=0;i<labels.length;i++) {
				int yy=rowY+i*34; g.setColor(new Color(220,224,232)); g.drawString(labels[i]+":",x+28,yy+20);
				Rectangle field = new Rectangle(x+190,yy,w-220,27);
				g.setColor(i==modifyFocus?new Color(65,86,112):new Color(45,47,54)); g.fillRoundRect(field.x,field.y,field.width,field.height,6,6);
				g.setColor(i==modifyFocus?new Color(120,190,255):new Color(90,93,104)); Stroke oldFieldStroke=g.getStroke(); g.setStroke(new BasicStroke(1.0f)); g.drawRoundRect(field.x,field.y,field.width,field.height,6,6); g.setStroke(oldFieldStroke);
				String val=modifyValues[i]==null?"":modifyValues[i];
				g.setFont(pal(Font.PLAIN,14)); FontMetrics fm=g.getFontMetrics(); int baseline=field.y+18, tx=field.x+9;
				if(i==modifyFocus){int a=Math.clamp(val.length(), 0, Math.min(modifyCaret, modifyAnchor)), b=Math.max(0,Math.min(val.length(),Math.max(modifyCaret,modifyAnchor)));
					if(a!=b){int sx=tx+fm.stringWidth(val.substring(0,a)), ex=tx+fm.stringWidth(val.substring(0,b)); g.setColor(new Color(75,112,165)); g.fillRect(sx,field.y+4,Math.max(1,ex-sx),field.height-8);}
				}
				g.setColor(Color.WHITE); g.drawString(val,tx,baseline);
				if(i==modifyFocus && (System.currentTimeMillis()%1000)<550){int cx=tx+fm.stringWidth(val.substring(0,Math.clamp(val.length(), 0, modifyCaret))); g.setColor(Color.WHITE); Stroke oldStroke=g.getStroke(); g.setStroke(new BasicStroke(0.5f)); g.drawLine(cx,field.y+5,cx,field.y+field.height-5); g.setStroke(oldStroke);}
			}
			int by = y + h - 52;
			drawButton(g,new Rectangle(x+20,by,(w-48)/2,32),"Apply & Teleport",0.8f);
			drawButton(g,new Rectangle(x+28+(w-48)/2,by,(w-48)/2,32),"Cancel",0.8f);
		} finally { g.dispose(); }
	}

	private static double musicUiScale() {
		final double req = Math.clamp(scale, 1, 3);
		return Math.clamp(Math.min((height - 24.0) / MUSIC_H, (width - 24.0) / MUSIC_W), 0.5, req);
	}

	/** 0 prev, 1 pause, 2 stop, 3 next, 4 set default, 5 apply, 6 close, 7 rate field, 8 length field (menu space). */
	private static Rectangle[] musicRects() {
		final int w = MUSIC_W, h = MUSIC_H, x = (width - w) / 2, y = (height - h) / 2;
		final Rectangle[] r = new Rectangle[9];
		final int bw = (w - 40 - 3 * 8) / 4, b3 = (w - 40 - 2 * 8) / 3;
		for (int i = 0; i < 4; i++) r[i] = new Rectangle(x + 20 + i * (bw + 8), y + 114, bw, 32);
		for (int i = 0; i < 3; i++) r[4 + i] = new Rectangle(x + 20 + i * (b3 + 8), y + h - 48, b3, 32);
		r[7] = new Rectangle(x + 190, y + 160, w - 220, 27);
		r[8] = new Rectangle(x + 190, y + 194, w - 220, 27);
		return r;
	}

	private static void loadMusicFields() {
		final int sel = musicSelected;
		musicFields = new String[] { Integer.toString(musicRate(sel)), Integer.toString(musicSeconds) };
		musicFieldsFor = sel;
		musicCaret = musicAnchor = musicFields[Math.clamp(musicFocus, 0, 1)].length();
	}

	private void openMusicDialog() {
		musicUi = true; dialogOpen = true; lock = false;
		frame.setCursor(Cursor.getDefaultCursor());
		musicFocus = 0; musicNote = ""; loadMusicFields();
		synchronized (input) { input.clear(); }
		repaint();
	}

	private void closeMusicDialog() { musicUi = false; dialogOpen = false; repaint(); }

	private void applyMusicFields() {
		try {
			final int sel = musicSelected;
			final int rate = clampRate(Integer.parseInt(musicFields[0].trim()));
			final int len = Math.clamp(Integer.parseInt(musicFields[1].trim()), MUSIC_LEN_MIN, MUSIC_LEN_MAX);
			musicRates[sel] = rate == Integer.parseInt(BYTEBEAT[sel][2]) ? 0 : rate;
			musicSeconds = len;
			saveSettings();
			musicFieldsFor = -1;
			if (musicEnabled) musicPlay(sel);
			musicNote = musicEnabled ? "Saved, restarting track..." : "Saved, music is disabled.";
		} catch (NumberFormatException ex) { musicNote = "Enter whole numbers only."; }
	}

	private void musicUiClick(int sx, int sy) {
		final Point m = toMenu(sx, sy, musicUiScale());
		final Rectangle[] R = musicRects();
		for (int i = 7; i <= 8; i++)
			if (R[i].contains(m)) {
				musicFocus = i - 7;
				musicCaret = musicAnchor = caretFromX(musicFields[musicFocus], pal(Font.PLAIN, 14), m.x - (R[i].x + 9));
				repaint(); return;
			}
		for (int i = 0; i < 7; i++)
			if (R[i].contains(m)) {
				musicNote = "";
				switch (i) {
					case 0 -> musicStep(-1);
					case 1 -> musicTogglePause();
					case 2 -> musicStop();
					case 3 -> musicStep(1);
					case 4 -> { musicDefaultName = BYTEBEAT[musicSelected][0]; saveSettings(); musicNote = "Default track saved."; }
					case 5 -> applyMusicFields();
					default -> closeMusicDialog();
				}
				break;
			}
		repaint();
	}

	private static void musicInsert(String s) {
		final StringBuilder d = new StringBuilder();
		for (char c : s.toCharArray()) if (c >= '0' && c <= '9') d.append(c);
		final String v = musicFields[musicFocus];
		final int a = Math.min(musicCaret, musicAnchor), b = Math.max(musicCaret, musicAnchor);
		final String nv = v.substring(0, a) + d + v.substring(b);
		if (nv.length() > 7) return;
		musicFields[musicFocus] = nv;
		musicCaret = musicAnchor = a + d.length();
	}

	private void handleMusicKey(KeyEvent e) {
		final int code = e.getKeyCode();
		final boolean ctrl = e.isControlDown() || e.isMetaDown(), shift = e.isShiftDown();
		if (code == KeyEvent.VK_ESCAPE) { closeMusicDialog(); return; }
		if (code == KeyEvent.VK_ENTER) { applyMusicFields(); return; }
		if (code == KeyEvent.VK_TAB) { musicFocus = 1 - musicFocus; musicCaret = musicAnchor = musicFields[musicFocus].length(); return; }
		final String v = musicFields[musicFocus];
		final int a = Math.min(musicCaret, musicAnchor), b = Math.max(musicCaret, musicAnchor);
		if (ctrl && code == KeyEvent.VK_A) { musicAnchor = 0; musicCaret = v.length(); return; }
		if (ctrl && code == KeyEvent.VK_V) {
			try { if (Toolkit.getDefaultToolkit().getSystemClipboard().getData(DataFlavor.stringFlavor) instanceof String clip) musicInsert(clip); }
			catch (Exception _) { }
			return;
		}
		if (code == KeyEvent.VK_LEFT || code == KeyEvent.VK_RIGHT) {
			final int pos = !shift && a != b ? (code == KeyEvent.VK_LEFT ? a : b)
					: Math.clamp(musicCaret + (code == KeyEvent.VK_LEFT ? -1 : 1), 0, v.length());
			musicCaret = pos; if (!shift) musicAnchor = pos;
			return;
		}
		if (code == KeyEvent.VK_HOME || code == KeyEvent.VK_END) {
			musicCaret = code == KeyEvent.VK_HOME ? 0 : v.length(); if (!shift) musicAnchor = musicCaret;
			return;
		}
		if (code == KeyEvent.VK_BACK_SPACE || code == KeyEvent.VK_DELETE) {
			if (a != b) { musicFields[musicFocus] = v.substring(0, a) + v.substring(b); musicCaret = musicAnchor = a; }
			else if (code == KeyEvent.VK_BACK_SPACE && musicCaret > 0) { musicFields[musicFocus] = v.substring(0, musicCaret - 1) + v.substring(musicCaret); musicCaret = musicAnchor = musicCaret - 1; }
			else if (code == KeyEvent.VK_DELETE && musicCaret < v.length()) musicFields[musicFocus] = v.substring(0, musicCaret) + v.substring(musicCaret + 1);
		}
	}

	private void drawMusicUi(Graphics2D g) {
		try {
			g.setRenderingHint(RenderingHints.KEY_ANTIALIASING, RenderingHints.VALUE_ANTIALIAS_ON);
			if (musicFieldsFor != musicSelected) loadMusicFields();
			final Rectangle[] R = musicRects();
			final int w = MUSIC_W, h = MUSIC_H, x = (width - w) / 2, y = (height - h) / 2;
			g.setColor(new Color(27, 28, 33, 245)); g.fillRoundRect(x, y, w, h, 16, 16);
			g.setColor(new Color(115, 125, 145)); g.drawRoundRect(x, y, w, h, 16, 16);
			g.setFont(pal(Font.BOLD, 22)); g.setColor(Color.WHITE); centered(g, "bytebeat :3", width / 2, y + 34);
			final String[] t = BYTEBEAT[musicSelected];
			final MusicVoice mv = musicVoice;
			String st = musicState;
			if (mv != null) st = (musicPaused ? "Paused" : "Playing") + " - " + mmss(mv.position / RATE) + " / " + mmss(mv.loopSamples / mv.rate);
			else if (musicStopped) st = "Stopped";
			g.setFont(pal(Font.PLAIN, 14));
			FontMetrics fm = g.getFontMetrics();
			g.setColor(new Color(220, 224, 232));
			g.drawString(ellipsize(fm, "Selected: " + t[0] + " by " + t[1], w - 40), x + 20, y + 62);
			g.drawString(ellipsize(fm, "Default: " + musicDefaultName, w - 40), x + 20, y + 82);
			g.drawString(ellipsize(fm, "Status: " + st, w - 40), x + 20, y + 102);
			drawButton(g, R[0], "Previous", 0.8f);
			drawButton(g, R[1], musicStopped ? "Play" : musicPaused ? "Resume" : "Pause", 0.8f);
			drawButton(g, R[2], "Stop", 0.8f);
			drawButton(g, R[3], "Next", 0.8f);
			drawButton(g, R[4], "Set as Default", 0.8f);
			drawButton(g, R[5], "Apply & Replay", 0.8f);
			drawButton(g, R[6], "Close", 0.8f);
			for (int i = 0; i < 2; i++) {
				final Rectangle f = R[7 + i];
				g.setFont(pal(Font.PLAIN, 14)); fm = g.getFontMetrics();
				g.setColor(new Color(220, 224, 232)); g.drawString(i == 0 ? "Sample Rate (Hz):" : "Track Length (s):", x + 20, f.y + 19);
				g.setColor(i == musicFocus ? new Color(65, 86, 112) : new Color(45, 47, 54)); g.fillRoundRect(f.x, f.y, f.width, f.height, 6, 6);
				g.setColor(i == musicFocus ? new Color(120, 190, 255) : new Color(90, 93, 104));
				final Stroke oldFieldStroke = g.getStroke(); g.setStroke(new BasicStroke(1.0f)); g.drawRoundRect(f.x, f.y, f.width, f.height, 6, 6); g.setStroke(oldFieldStroke);
				final String val = musicFields[i] == null ? "" : musicFields[i];
				final int tx = f.x + 9;
				if (i == musicFocus) {
					final int a = Math.clamp(Math.min(musicCaret, musicAnchor), 0, val.length()), b = Math.clamp(Math.max(musicCaret, musicAnchor), 0, val.length());
					if (a != b) {
						final int sx = tx + fm.stringWidth(val.substring(0, a)), ex = tx + fm.stringWidth(val.substring(0, b));
						g.setColor(new Color(75, 112, 165)); g.fillRect(sx, f.y + 4, Math.max(1, ex - sx), f.height - 8);
					}
				}
				g.setColor(Color.WHITE); g.drawString(val, tx, f.y + 18);
				if (i == musicFocus && System.currentTimeMillis() % 1000 < 550) {
					final int cx = tx + fm.stringWidth(val.substring(0, Math.clamp(musicCaret, 0, val.length())));
					g.setColor(Color.WHITE);
					final Stroke oldStroke = g.getStroke(); g.setStroke(new BasicStroke(0.5f));
					g.drawLine(cx, f.y + 5, cx, f.y + f.height - 5);
					g.setStroke(oldStroke);
				}
			}
			g.setFont(pal(Font.PLAIN, 12)); g.setColor(new Color(255, 200, 120));
			g.drawString(musicNote, x + 20, y + h - 60);
		} finally { g.dispose(); }
	}

	private void modifyUiClick(int mx,int my) {
		int w=Math.min(520,width-32),h=MODIFY_H,x=(width-w)/2,y=(height-h)/2,rowY=y+58;
		for(int i=0;i<modifyValues.length;i++){ Rectangle r=new Rectangle(x+190,rowY+i*34,w-220,27); if(r.contains(mx,my)){modifyFocus=i; String val=modifyValues[i]==null?"":modifyValues[i]; FontMetrics fm=getFontMetrics(pal(Font.PLAIN,14)); int target=mx-(r.x+9); modifyCaret=0; while(modifyCaret<val.length() && fm.stringWidth(val.substring(0,modifyCaret+1))<target) modifyCaret++; modifyAnchor=modifyCaret; repaint();return;} }
		int by=y+h-52;
		if(new Rectangle(x+20,by,(w-48)/2,32).contains(mx,my)) { applyModifyValues(); return; }
		else if(new Rectangle(x+28+(w-48)/2,by,(w-48)/2,32).contains(mx,my)) { modifyUi=false;dialogOpen=false;repaint();return; }
		repaint();
	}

	private void openModifyDialog() {
		if (survival) return;
		modifyUi = true; dialogOpen = true; lock = false;
		frame.setCursor(Cursor.getDefaultCursor());
		modifyValues = new String[] { coordStr(x, false), coordStr(y, true), coordStr(z, false), Long.toString(time) };
		modifyFocus = 0; modifyCaret = modifyValues[0].length(); modifyAnchor = modifyCaret;
		synchronized (input) { input.clear(); }
		repaint();
	}

	private void applyModifyValues() {
		try {
			final SplitDecimal nx = parseCoord(modifyValues[0]), nz = parseCoord(modifyValues[2]);
			final SplitDecimal ny = new SplitDecimal();
			parseCoord(modifyValues[1]).negate(ny); // displayed Y is -y
			final long nt = Long.parseLong(modifyValues[3].trim());
			tasks.add(() -> {
				boolean movedXZ = !nx.equals(x) || !nz.equals(z);
				time = nt;
				moveTo(nx, ny, nz, movedXZ ? !fly : needGround);
			});
			modifyUi = false; dialogOpen = false; repaint();
		} catch (NumberFormatException ex) { say("Invalid value: " + ex.getMessage()); }
	}

	// ------------------- feature locator (N = cycle target, B = teleport)
	static final String[] LOC_NAMES = {
			"Moss Basin", "Snow Basin", "Moss Cave", "Snow Cave", "Obsidian Cave", "Crystal Cave", "Basalt Cave",
			"Snowy Biome", "Icy Biome", "Desert Biome", "Plains Biome", "Autumn Forest", "Menger Sponge (Random)",
			"Mountain Range", "Giant Pyramid", "Menger Sponge (Iter. 5)", "Valley"
	};
	static int locTarget;
	static volatile String locMsg = "";
	static volatile long locMsgTime;
	private static final AtomicBoolean locBusy = new AtomicBoolean();

	static void say(String s) {
		locMsg = s;
		locMsgTime = System.currentTimeMillis();
	}

	/** Same width curve as carveCaves. */
	private static double caveWidthAt(double wy) {
		double t = Math.clamp((wy - CAVE_SURFACE_Y) / (CAVE_FULL_DENSITY_Y - CAVE_SURFACE_Y), 0.0, 1.0);
		t = t * t * (3.0 - 2.0 * t);
		return CAVE_SURFACE_WIDTH + (CAVE_W - CAVE_SURFACE_WIDTH) * t;
	}

	/** True if the two cave noise fields are both near zero here (inside a tunnel, with some margin). */
	private static boolean caveAir(double x, double y, double z) {
		double lim = caveWidthAt(y) * 0.8;
		double a = noise3(x * CAVE_XZ, y * CAVE_Y, z * CAVE_XZ, 0x2A) * 2 - 1;
		if (Math.abs(a) > lim)
			return false;
		double b = noise3(x * CAVE_XZ, y * CAVE_Y, z * CAVE_XZ, 0x6B) * 2 - 1;
		return Math.abs(b) <= lim;
	}

	/** True if no higher-priority cave biome claims this spot (same order carveCaves uses). */
	private static boolean dominant(int biome, long x, long y, long z) {
		for (int b : CB_ORDER) {
			if (b == biome)
				return true;
			if (zoneAt(b, x, y, z) > 0)
				return false;
		}
		return false;
	}

	/** Scans one column for a point that is inside a tunnel AND inside the biome zone. */
	private static double[] caveProbe(int biome, long wx, long wz) {
		long y0, y1;
		if (biome >= CB_OBSIDIAN) { // magma layer only
			y0 = (long) (TBASE + layer2(wx, wz)) + 12;
			y1 = y0 + 300;
		} else {
			if (biome == CB_SNOW && biomeAt(wx, wz) <= 1.4)
				return null; // snow caves only under snowy biomes
			y0 = (long) MOSS_Y0 + 8;
			y1 = (long) MOSS_Y3 - 8;
		}
		for (long y = y0; y <= y1; y += 4)
			if (zoneAt(biome, wx, y, wz) > 0.3 && dominant(biome, wx, y, wz) && caveAir(wx + 0.5, y + 0.5, wz + 0.5))
				return new double[] { wx + 0.5, y + 0.5, wz + 0.5 };
		return null;
	}

	private static double[] surfaceProbe(int t, long wx, long wz) {
		double n = biomeAt(wx, wz);

		boolean ok = t == 7 ? n > 1.4 && n < 1.85
				: t == 8 ? n > 1.85
				: t == 9 ? n < 0.65
				: t == 10 ? n > 0.8 && n < 1.3
				: t == 11 && isAutumnForest(wx, wz, n);

		return ok ? new double[] { wx + 0.5, 0, wz + 0.5 } : null;
	}

	/** One grid cell (gx, gz) for the given target; returns a world {x, y, z} or null. */
	private static double[] probe(int t, long gx, long gz, int cell) {
		if (t == 13) {
			long wx = gx * cell + cell / 2, wz = gz * cell + cell / 2;
			if (mountainRaw(wx, wz) < MTN_LO) return null; // cheap reject before the full lift calculation
			double l = mountainLift(wx, wz);
			return l > MTN_H * 0.35 ? new double[] { wx + 0.5, TBASE - l, wz + 0.5 } : null;
		}
		if (t == 14) {
			PyramidSite s = pyramidSite(gx, gz);
			return s == null ? null : new double[] { s.ax + 0.5, s.baseY - PYR_H - 4, s.az + 0.5 };
		}
		if (t == 12) {
			MengerSite s = mengerSite(gx, gz);
			return s.valid ? new double[] { s.ax + 0.5, s.surface - s.size / 2.0 + 0.5, s.az + 0.5 } : null;
		}
		if (t == 15) {
			MengerSite s = mengerSite(gx, gz);
			if (!s.valid || s.size != 243) return null;
			return new double[] { s.ax + 0.5 + 135, s.surface - s.size / 2.0 + 0.5, s.az + 0.5 };
		}
		if (t == 16) {
			if (!terrain3D) return null; // valleys only exist with 3D terrain
			final long cx0 = gx * cell, cz0 = gz * cell;
			// Cheap reject: the region noise is very smooth, so the cell centre (with margin) decides.
			if (noise3((cx0 + cell / 2.0) / VALLEY_REGION, 0, (cz0 + cell / 2.0) / VALLEY_REGION, 0x7B) < VALLEY_REGION_LO - 0.08) return null;
			double bestCut = 45, bx = 0, bz = 0; // ignore the shallow rim, only report real valley floors
			boolean found = false;
			for (int i = 0; i < cell; i += 16)
				for (int j = 0; j < cell; j += 16) {
					final double qx = cx0 + i, qz = cz0 + j, c = valleyCut(qx, qz);
					if (c > bestCut) { bestCut = c; bx = qx; bz = qz; found = true; }
				}
			return found ? new double[] { bx + 0.5, estimateGround((long) bx, (long) bz), bz + 0.5 } : null;
		}
		if (t < 2) {
			double[] b = basinAt(gx, gz);
			int want = t == 0 ? CB_MOSS : CB_SNOW;

			return b != null && (int) b[6] == want
					? new double[] { b[0], b[1], b[2] }
					: null;
		}

		long wx = gx * cell + cell / 2;
		long wz = gz * cell + cell / 2;

		// Targets 2–6 are caves, including Basalt Cave at index 6.
		if (t < 7)
			return caveProbe(t - 1, wx, wz);

		// Targets 7+ are surface biomes.
		return surfaceProbe(t, wx, wz);
	}

	static final double LOCATE_RADIUS = 5000;

	/** Rejects farlands garbage (non-finite or out-of-band basin heights). */
	private static boolean validHit(int t, double[] h) {
		if (!Double.isFinite(h[0]) || !Double.isFinite(h[1]) || !Double.isFinite(h[2])) return false;
		if (h[1] <= -1E9 || h[1] >= 1E9) return false;
		return t >= 2 || (h[1] >= TBASE + 40 && h[1] <= BASIN_MAX_Y + 64);
	}

	/** Square rings of cells around the player, stopping once no farther ring can hold a closer hit. */
	private static double[] search(int t, long px, long pz) {
		final int cell = t < 2 ? BASIN_CELL : t < 7 ? 32 : (t == 12 || t == 15) ? MENGER_CELL : t == 13 ? 512 : t == 14 ? PYR_CELL : t == 16 ? 256 : 64;
		final double limit = (t == 13 || t == 14 || t == 15 || t == 16) ? 100000 : LOCATE_RADIUS;
		final int rings = (int) Math.ceil(limit / cell);
		final long cx = Math.floorDiv(px, (long) cell), cz = Math.floorDiv(pz, (long) cell);
		double[] best = null;
		double bestD2 = limit * limit;
		for (int r = 0; r <= rings; r++) {
			double ringMin = Math.max(0, r - 1) * (double) cell;
			if (best != null && ringMin * ringMin > bestD2) break;
			for (long dx = -r; dx <= r; dx++)
				for (long dz = -r; dz <= r; dz += (Math.abs(dx) == r || r == 0) ? 1 : 2 * r) {
					double[] hit = probe(t, cx + dx, cz + dz, cell);
					if (hit == null || !validHit(t, hit)) continue;
					double ddx = hit[0] - px, ddz = hit[2] - pz, d2 = ddx * ddx + ddz * ddz;
					if (d2 < bestD2) { bestD2 = d2; best = hit; }
				}
		}
		return best;
	}

	static volatile long warmUntil;
	/** True for a while after a world (re)load: Render time-slices its expensive lighting. */
	static boolean lightWarming() { return System.currentTimeMillis() < warmUntil; }

	private static final AtomicBoolean heapTrimBusy = new AtomicBoolean();
	private static long lastHeapTrim;

	/**
	 * Releases CPU-side memory that only existed for chunks which are now gone.
	 * full = the world was cleared or the render radius shrank: also drops regenerable caches and trims the heap.
	 */
	static void releaseCpuMemory(boolean full) {
		forgetDeferCache();
		evictCache();
		prunePending(chunkOf(x), chunkOf(y), chunkOf(z), true);
		if (full) {
			CaveFog.clear();
			BASIN_CACHE.clear();
			MENGER_SITES.clear();
			PYRAMIDS.clear();
			for (Cold c : savedChunks.values()) if (c instanceof Octree o) o.dropCaches();
			for (Cold c : chunkCache.values()) if (c instanceof Octree o) o.dropCaches();
		}
		shrinkLoadBuffers();
		Render.releaseCaches();
		Particles.shrink();
		GpuTracer.trimHost();
		if (full) requestHeapTrim();
	}

	/** CAND only grows; give it back when the load sphere got much smaller. */
	private static void shrinkLoadBuffers() {
		final int[] lo = loadOrder;
		if (lo != null && CAND.length > 2L * lo.length) CAND = new long[0];
	}

	static void requestHeapTrim() {
		final long now = System.currentTimeMillis();
		if (now - lastHeapTrim < 10_000L || !heapTrimBusy.compareAndSet(false, true)) return;
		lastHeapTrim = now;
		Thread.ofPlatform().name("nexus-heap-trim").daemon().start(() -> {
			try {
				final long giveUp = System.currentTimeMillis() + 30_000L;
				while (!(mainMenu || paused || dialogOpen || titleIdle)) {
					if (System.currentTimeMillis() > giveUp) return;
					Thread.sleep(500);
				}
				System.gc();
			} catch (InterruptedException _) { Thread.currentThread().interrupt(); }
			finally { heapTrimBusy.set(false); }
		});
	}

	/** Main thread only. Drops every loaded chunk and any in-flight generation so nothing stale survives. */
	static void reloadChunks(boolean keepEdits) {
		GpuTracer.biomeGen++;
		MENGER_SITES.clear();
		PYRAMIDS.clear();
		lightVer++;
		for (GenJob j : jobs) j.future.cancel(true);
		jobs.clear(); jobKeys.clear();
		if (keepEdits) flushDirty(); else clearSaved();
		pendingWrites.clear(); pendingCount = 0;
		forgetDeferCache();
		chunkCache.clear(); cacheBytes = 0;
		world.clear(); // bumps the epoch: any batch still running is discarded
		featureQueue.clear();
		featureEpoch = world.epoch;
		lcx = Long.MIN_VALUE; lcy = lcz = 0;
		caveCheckX = Long.MIN_VALUE; caveSnap = true; caveTarget = 0;
		warmUntil = System.currentTimeMillis() + 1000L;
		chunkDirty = true;
		Particles.clear();
		releaseCpuMemory(true);
	}

	static void moveTo(SplitDecimal nx, SplitDecimal ny, SplitDecimal nz, boolean ground) {
		double dx = diff(nx, x), dy = diff(ny, y), dz = diff(nz, z);
		double far = TELEPORT_RELOAD_RADII * radius * SIZE;
		boolean reload = dx * dx + dy * dy + dz * dz > far * far;
		x.set(nx); y.set(ny); z.set(nz);
		prevX.set(x); prevY.set(y); prevZ.set(z);
		velX = velY = velZ = 0;
		kbX = kbY = kbZ = 0;
		Particles.clear();
		if (reload) reloadChunks(true);
		else cleanupOldChunks(true); // unload everything now outside the new render sphere
		chunkDirty = true;
		needGround = ground;
	}

	/** Used by the locator, whose results are plain doubles. */
	static void moveTo(double nx, double ny, double nz, boolean ground) {
		moveTo(new SplitDecimal(nx), new SplitDecimal(ny), new SplitDecimal(nz), ground);
	}

	private static void teleport(double[] p, boolean ground) {
		tasks.add(() -> moveTo(p[0], p[1], p[2], ground));
	}

	private static void locate(int t) {
		if (survival) return;
		if (t < 7 && !caves) {
			say("Enable caves first (F10)");
			return;
		}
		if (!locBusy.compareAndSet(false, true))
			return;
		final long px = floorOf(x), pz = floorOf(z);
		say("Searching for " + LOC_NAMES[t] + "...");
		Thread.ofPlatform().name("nexus-locate").daemon().start(() -> {
			try {
				double[] hit = search(t, px, pz);
				if (hit == null) say(LOC_NAMES[t] + ": none found nearby");
				else {
					say("%s at (%.0f, %.0f, %.0f)".formatted(LOC_NAMES[t], hit[0], -hit[1] + 0.0, hit[2]));
					teleport(hit, t >= 7);
				}
			} finally { locBusy.set(false); }
		});
	}

	/** floor(p) as a block coordinate. */
	static long floorOf(SplitDecimal p) { return p.getIntegerPart() + (long) Math.floor(p.getFractionalPart()); }

	/** p - floor(p), always in [0, 1). */
	static double fracOf(SplitDecimal p) {
		double f = p.getFractionalPart(), r = f - Math.floor(f);
		return r >= 1.0 ? Math.nextDown(1.0) : r;
	}

	/** floor(p + off) for a small offset (collision probes etc). */
	static long blockAt(SplitDecimal p, double off) {
		return p.getIntegerPart() + (long) Math.floor(p.getFractionalPart() + off);
	}

	static long chunkOf(SplitDecimal p) { return floorOf(p) >> SHIFT; }

	/** p += d (main thread only). */
	static void shift(SplitDecimal p, double d) {
		if (d != 0) { TMP.setValue(d); p.add(TMP, p); }
	}

	/** a - b as a double: exact for nearby values, saturates (never wraps) for huge gaps. Main thread only. */
	static double diff(SplitDecimal a, SplitDecimal b) {
		long ai = a.getIntegerPart(), bi = b.getIntegerPart(), d = ai - bi;
		if (((ai ^ bi) & (ai ^ d)) < 0) return (double) ai - (double) bi;
		a.subtract(b, TMP);
		return TMP.toDouble();
	}

	static SplitDecimal copyOf(SplitDecimal p) { SplitDecimal c = new SplitDecimal(); c.set(p); return c; }

	/** Exact decimal text -> split position ("123456789012345678.25", "1e18", ...). */
	static SplitDecimal parseCoord(String text) {
		java.math.BigDecimal v = new java.math.BigDecimal(text.trim());
		if (v.precision() - v.scale() > 19) throw new NumberFormatException("coordinate must be below 2^63");
		java.math.BigDecimal whole = v.setScale(0, java.math.RoundingMode.DOWN);
		long i;
		try { i = whole.longValueExact(); }
		catch (ArithmeticException _) { throw new NumberFormatException("coordinate must be below 2^63"); }
		return new SplitDecimal(i, v.subtract(whole).doubleValue());
	}

	static String coordStr(SplitDecimal p, boolean negate) {
		SplitDecimal c = new SplitDecimal();
		if (negate) p.negate(c); else c.set(p);
		return c.toString();
	}

	private static byte[] denseBuf() {
		byte[] b = GEN_DENSE.get();
		Arrays.fill(b, (byte) 0);
		return b;
	}

	/** Handles typing into the fog R/G/B/Hex boxes. Returns true if an edit was active (the key is consumed). */
	private boolean handleRgbEditKey(int code) {
		if (rgbEditChannel == -1) return false;
		if (code == KeyEvent.VK_ENTER) applyRgbEdit();
		else if (code == KeyEvent.VK_ESCAPE) { rgbEditChannel = -1; rgbEdit = ""; }
		else if (code == KeyEvent.VK_BACK_SPACE) { if (!rgbEdit.isEmpty()) rgbEdit = rgbEdit.substring(0, rgbEdit.length() - 1); }
		else if (rgbEditChannel == -2) { // hex
			char ch = 0;
			if (code >= KeyEvent.VK_0 && code <= KeyEvent.VK_9) ch = (char) code;
			else if (code >= KeyEvent.VK_NUMPAD0 && code <= KeyEvent.VK_NUMPAD9) ch = (char) ('0' + code - KeyEvent.VK_NUMPAD0);
			else if (code >= KeyEvent.VK_A && code <= KeyEvent.VK_F) ch = (char) code;
			if (ch != 0 && rgbEdit.length() < 6) rgbEdit += ch;
		} else { // 0..1 decimal
			char ch = 0;
			if (code >= KeyEvent.VK_0 && code <= KeyEvent.VK_9) ch = (char) ('0' + code - KeyEvent.VK_0);
			else if (code >= KeyEvent.VK_NUMPAD0 && code <= KeyEvent.VK_NUMPAD9) ch = (char) ('0' + code - KeyEvent.VK_NUMPAD0);
			else if (code == KeyEvent.VK_PERIOD || code == KeyEvent.VK_DECIMAL) ch = '.';
			if (ch != 0 && rgbEdit.length() < 5) rgbEdit += ch;
		}
		repaint();
		return true;
	}

	@Override
	public void keyPressed(KeyEvent e) {
		activity = System.currentTimeMillis();
		int code = e.getKeyCode();
		if (code == KeyEvent.VK_F11) { toggleFullscreenRequested = true; return; }
		if (mainMenu) { handleFrontKey(e); repaint(); return; }
		if (dead) { if (code == KeyEvent.VK_F2) takeScreenshot(); return; }
		if (musicUi) { handleMusicKey(e); repaint(); return; }
		if (!paused && !dialogOpen && code == KeyEvent.VK_K) {
			paused = true; settingsMenu = false; quitConfirm = false; lock = false;
			frame.setCursor(Cursor.getDefaultCursor()); synchronized (input) { input.clear(); }
			openMusicDialog(); return;
		}
		if (!survival && !paused && !dialogOpen && code == KeyEvent.VK_F10) { paused=true; settingsMenu=false; lock=false; frame.setCursor(Cursor.getDefaultCursor()); openModifyDialog(); return; }
		if (modifyUi) {
			if(code==KeyEvent.VK_ESCAPE){modifyUi=false;dialogOpen=false;repaint();return;}
			String value=modifyValues[modifyFocus]==null?"":modifyValues[modifyFocus];
			boolean ctrl=e.isControlDown() || e.isMetaDown();
			if(ctrl && code==KeyEvent.VK_A){modifyAnchor=0;modifyCaret=value.length();repaint();return;}
			if(ctrl && (code==KeyEvent.VK_C || code==KeyEvent.VK_X)){
				int a=Math.min(modifyCaret,modifyAnchor), b=Math.max(modifyCaret,modifyAnchor);
				if(a!=b){try{Toolkit.getDefaultToolkit().getSystemClipboard().setContents(new StringSelection(value.substring(a,b)),null);}catch(Exception ignored){} }
				if(code==KeyEvent.VK_X && a!=b){modifyValues[modifyFocus]=value.substring(0,a)+value.substring(b);modifyCaret=modifyAnchor=a;}
				repaint();return;
			}
			if(ctrl && code==KeyEvent.VK_V){
				try{Object data=Toolkit.getDefaultToolkit().getSystemClipboard().getData(DataFlavor.stringFlavor); if(data instanceof String clip){int a=Math.min(modifyCaret,modifyAnchor),b=Math.max(modifyCaret,modifyAnchor); modifyValues[modifyFocus]=value.substring(0,a)+clip+value.substring(b);modifyCaret=modifyAnchor=a+clip.length();}}catch(Exception ignored){} repaint();return;
			}
			if(code==KeyEvent.VK_TAB || code==KeyEvent.VK_ENTER){modifyFocus=(modifyFocus+1)%modifyValues.length; modifyCaret=modifyAnchor=(modifyValues[modifyFocus]==null?0:modifyValues[modifyFocus].length()); repaint();return;}
			if(code==KeyEvent.VK_LEFT){
				if(ctrl){int pos=Math.max(0,modifyCaret-1);while(pos>0&&Character.isWhitespace(value.charAt(pos)))pos--;while(pos>0&&!Character.isWhitespace(value.charAt(pos-1)))pos--;modifyCaret=pos;}
				else if(e.isShiftDown())modifyCaret=Math.max(0,modifyCaret-1);else if(modifyCaret!=modifyAnchor)modifyCaret=Math.min(modifyCaret,modifyAnchor);else modifyCaret=Math.max(0,modifyCaret-1);
				if(!e.isShiftDown())modifyAnchor=modifyCaret;repaint();return;
			}
			if(code==KeyEvent.VK_RIGHT){
				if(ctrl){int pos=Math.min(value.length(),modifyCaret);while(pos<value.length()&&!Character.isWhitespace(value.charAt(pos)))pos++;while(pos<value.length()&&Character.isWhitespace(value.charAt(pos)))pos++;modifyCaret=pos;}
				else if(e.isShiftDown())modifyCaret=Math.min(value.length(),modifyCaret+1);else if(modifyCaret!=modifyAnchor)modifyCaret=Math.max(modifyCaret,modifyAnchor);else modifyCaret=Math.min(value.length(),modifyCaret+1);
				if(!e.isShiftDown())modifyAnchor=modifyCaret;repaint();return;
			}
			if(code==KeyEvent.VK_HOME){modifyCaret=0;if(!e.isShiftDown())modifyAnchor=modifyCaret;repaint();return;}
			if(code==KeyEvent.VK_END){modifyCaret=value.length();if(!e.isShiftDown())modifyAnchor=modifyCaret;repaint();return;}
			if(code==KeyEvent.VK_BACK_SPACE || code==KeyEvent.VK_DELETE){
				int a=Math.min(modifyCaret,modifyAnchor),b=Math.max(modifyCaret,modifyAnchor);
				if(a!=b){modifyValues[modifyFocus]=value.substring(0,a)+value.substring(b);modifyCaret=modifyAnchor=a;}
				else if(code==KeyEvent.VK_BACK_SPACE&&modifyCaret>0){int from=modifyCaret-1;if(ctrl){while(from>0&&Character.isWhitespace(value.charAt(from)))from--;while(from>0&&!Character.isWhitespace(value.charAt(from-1)))from--;}modifyValues[modifyFocus]=value.substring(0,from)+value.substring(modifyCaret);modifyCaret=modifyAnchor=from;}
				else if(code==KeyEvent.VK_DELETE&&modifyCaret<value.length()){int to=modifyCaret+1;if(ctrl){while(to<value.length()&&!Character.isWhitespace(value.charAt(to)))to++;while(to<value.length()&&Character.isWhitespace(value.charAt(to)))to++;}modifyValues[modifyFocus]=value.substring(0,modifyCaret)+value.substring(to);modifyAnchor=modifyCaret;}
				repaint();return;
			}
			return;
		}

		if (paused) {
			if (handleRgbEditKey(code)) return;
			if (code == KeyEvent.VK_ESCAPE) { if(settingsMenu)settingsMenu=false; else if(quitConfirm)quitConfirm=false; else { paused=false; lock=true; mouseLookArmed=false; frame.setCursor(hidden); center(); } repaint(); return; }
			return;
		}
		if (code == KeyEvent.VK_ESCAPE) { paused=true; settingsMenu=false; quitConfirm=false; lock=false; frame.setCursor(Cursor.getDefaultCursor()); synchronized(input){input.clear();} repaint(); return; }
		if (code == KeyEvent.VK_F2) { takeScreenshot(); return; }
		if (code == KeyEvent.VK_CONTROL)
			sprintRequest = true;
		switch (code) {
			case KeyEvent.VK_P:
				if (detail < 3) {
					detail++;
					update = true;
				}
				break;
			case KeyEvent.VK_M:
				if (detail > -1) {
					detail--;
					update = true;
				}
				break;
			default:
				if (code >= 0 && code < 1024)
					synchronized (input) {
						input.set(code);
					}
				break;
		}
	}

	@Override
	public void keyReleased(KeyEvent e) {
		synchronized (input) {
			input.clear(e.getKeyCode());
		}
	}

	private void mouse() {
		if (mainMenu || paused || dialogOpen || dead || toggleFullscreenRequested)
			return;
		// The first event after entering/resuming a world only recenters the cursor;
		// do not interpret its old screen position as a look delta.
		if (!mouseLookArmed) {
			center();
			mouseLookArmed = true;
			return;
		}

		Point mousePos = MouseInfo.getPointerInfo().getLocation();
		Point framePos = frame.getLocationOnScreen();
		int centerX = framePos.x + frame.getWidth() / 2;
		int centerY = framePos.y + frame.getHeight() / 2;
		final int dxp = mousePos.x - centerX, dyp = mousePos.y - centerY;
		if (dxp == 0 && dyp == 0) return;
		lookDx.add(dxp);
		lookDy.add(dyp);
		center();
	}

	@Override
	public void mousePressed(MouseEvent e) {
		activity = System.currentTimeMillis();
		mouseButtonsDown++;
		if (mainMenu) {
			final Point fp = SwingUtilities.convertPoint((Component) e.getSource(), e.getPoint(), this);
			menuSliderTarget = -1;
			frontMenuClick(fp.x, fp.y);
			menuSliderDragging = menuSliderTarget >= 0;
			return;
		}
		if (dead) { Point dp = SwingUtilities.convertPoint((Component) e.getSource(), e.getPoint(), this); deathClick(dp.x, dp.y); return; }
		if (modifyUi) { Point p=SwingUtilities.convertPoint((Component)e.getSource(),e.getPoint(),this); double gs=Math.max(1,scale); int mx=(int)Math.round(width/2.0+(p.x-width/2.0)/gs), my=(int)Math.round(height/2.0+(p.y-height/2.0)/gs); modifyUiClick(mx,my); return; }
		if (musicUi) { Point mp = SwingUtilities.convertPoint((Component) e.getSource(), e.getPoint(), this); musicUiClick(mp.x, mp.y); return; }
		if (dialogOpen) return;
		if (paused) {
			final Point p = SwingUtilities.convertPoint((Component) e.getSource(), e.getPoint(), this);
			menuSliderTarget = -1;
			menuClick(p.x, p.y);
			menuSliderDragging = menuSliderTarget >= 0;
			return;
		}
		final int b = e.getButton();
		if (b == 1) leftDown = true;
		if (b == 1 || b == 3)
			tasks.add(() -> click(b));
		else if (b == 2)
			tasks.add(Nexus::pick);
	}

	@Override
	public void mouseReleased(MouseEvent e) { mouseButtonsDown = Math.max(0, mouseButtonsDown - 1); if (e.getButton() == 1) leftDown = false; menuSliderDragging = false; menuSliderTarget = -1; }

	@Override
	public void mouseEntered(MouseEvent e) {
		if (!paused && !dead && !mainMenu && !dialogOpen && !modifyUi) center();
		inside = true;
		if (frame.isFocused() && !lock) mouse();
	}

	@Override
	public void mouseExited(MouseEvent e) {
		inside = false;
	}

	public void mouseClicked(MouseEvent e) {}

	@Override
	public void mouseDragged(MouseEvent e) {
		if (dialogOpen) return;
		if(mainMenu){if(frontScreen==3&&menuSliderDragging){Point p=SwingUtilities.convertPoint((Component)e.getSource(),e.getPoint(),this);menuSliderDrag(p.x,p.y);}return;}
		if (paused) {
			if (menuSliderDragging) {
				Point p = SwingUtilities.convertPoint((Component)e.getSource(), e.getPoint(), this);
				menuSliderDrag(p.x, p.y);
			}
			return;
		}
		if (inside && frame.isFocused() && !lock)
			mouse();
	}

	@Override
	public void mouseMoved(MouseEvent e) {
		activity = System.currentTimeMillis();
		if (inside && frame.isFocused() && !lock)
			mouse();
	}

	@Override
	public void focusGained(FocusEvent e) {
		activity = focusTime = System.currentTimeMillis();
		focus = true;
		if (mainMenu && frame != null) frame.setCursor(Cursor.getDefaultCursor());
	}

	@Override
	public void focusLost(FocusEvent e) {
		leftDown = false;
		mouseButtonsDown = 0;
		lock = !mainMenu;
		focus = false;
		synchronized (input) {
			input.clear(); // avoid stuck keys after alt-tab
		}
	}

	private void scrollWorldList(MouseWheelEvent e) {
		final int gui = frontGuiScale(), listH = Math.min(238 * gui, Math.max(82 * gui, height / 4 + 10 * gui));
		final int visible = Math.max(1, (listH - 12 * gui) / (36 * gui));
		final int maxScroll = Math.max(0, discoverSharedWorlds().size() - visible);
		final int delta = Integer.signum(e.getWheelRotation()) * Math.max(1, Math.abs(e.getWheelRotation()));
		worldScroll = Math.clamp(worldScroll + delta, 0, maxScroll);
		repaint();
	}

	@Override
	public void mouseWheelMoved(MouseWheelEvent e) {
		if (mainMenu && frontScreen == 1) { scrollWorldList(e); return; }
		if (dead || paused || dialogOpen || hotbar.length == 0) return;
		int len = hotbar.length;
		int h = heldBlock + (e.getUnitsToScroll() < 0 ? -1 : 1);
		if (h < 0) h = len - 1;
		if (h >= len) h = 0;
		heldBlock = (byte) h;
	}

	public void keyTyped(KeyEvent e) {
		if (musicUi) { char c = e.getKeyChar(); if (c >= '0' && c <= '9') { musicInsert(String.valueOf(c)); repaint(); } return; }
		if (!modifyUi) return;
		char ch=e.getKeyChar();
		if (Character.isISOControl(ch)) return;
		if (!(Character.isDigit(ch) || ch=='-' || ch=='+' || ch=='.' || ch=='e' || ch=='E')) return;
		String value=modifyValues[modifyFocus]==null?"":modifyValues[modifyFocus];
		int a=Math.min(modifyCaret,modifyAnchor), b=Math.max(modifyCaret,modifyAnchor);
		modifyValues[modifyFocus]=value.substring(0,a)+ch+value.substring(b);
		modifyCaret=modifyAnchor=a+1;
		repaint();
	}
}

final class World {
	static final Octree UNLOADED = new Octree(0);
	int w;
	long[] kx, ky, kz, seen;
	boolean[] present, dirty, user, changed;
	int[] changedList;
	int changedN;
	boolean fullDirty = true;   // set on resize/clear: consumers must rescan everything
	Octree[] data;
	int epoch;

	World(int radius) { resize(radius); }

	void mark(int s) { if (!changed[s]) { changed[s] = true; changedList[changedN++] = s; } }

	void resize(int radius) {
		final long[] okx = kx, oky = ky, okz = kz, oseen = seen;
		final boolean[] op = present, od = dirty, ou = user;
		final Octree[] odata = data;
		w = 2 * radius + 1;
		final int n = w * w * w;
		kx = new long[n]; ky = new long[n]; kz = new long[n]; seen = new long[n];
		present = new boolean[n]; dirty = new boolean[n]; user = new boolean[n];
		changed = new boolean[n]; changedList = new int[n]; changedN = 0; fullDirty = true;
		data = new Octree[n];
		if (op != null)
			for (int i = 0; i < op.length; i++) {
				if (!op[i]) continue;
				final int s = slot(okx[i], oky[i], okz[i]);
				if (present[s]) continue;
				kx[s] = okx[i]; ky[s] = oky[i]; kz[s] = okz[i];
				present[s] = true; data[s] = odata[i]; dirty[s] = od[i]; user[s] = ou[i]; seen[s] = oseen[i];
			}
		worldVer++;
		streamVer++;
	}

	void clear() {
		epoch++;
		Arrays.fill(present, false);
		Arrays.fill(data, null);
		Arrays.fill(dirty, false);
		Arrays.fill(user, false);
		fullDirty = true;
		worldVer++;
	}

	static long seed(long cx, long cy, long cz) { return (cx & 0x1FFFFF) << 42 | (cy & 0x1FFFFF) << 21 | (cz & 0x1FFFFF); }
	static Pos3 fromLegacy(long k) { return new Pos3(k << 1 >> 43, k << 22 >> 43, k << 43 >> 43); }

	int slot(long cx, long cy, long cz) {
		return (Math.floorMod(cx, w) * w + Math.floorMod(cy, w)) * w + Math.floorMod(cz, w);
	}

	boolean matches(int s, long cx, long cy, long cz) { return present[s] && kx[s] == cx && ky[s] == cy && kz[s] == cz; }
	Pos3 keyAt(int s) { return new Pos3(kx[s], ky[s], kz[s]); }
	boolean has(long cx, long cy, long cz) { return matches(slot(cx, cy, cz), cx, cy, cz); }

	Octree chunk(long cx, long cy, long cz) {
		final int s = slot(cx, cy, cz);
		return matches(s, cx, cy, cz) ? data[s] : UNLOADED;
	}

	void put(long cx, long cy, long cz, Octree d) {
		final int s = slot(cx, cy, cz);
		data[s] = d; dirty[s] = false; user[s] = false;
		kx[s] = cx; ky[s] = cy; kz[s] = cz; present[s] = true;
		seen[s] = System.currentTimeMillis();
		mark(s);
		streamVer++;
	}

	void vacate(int s) {
		present[s] = false; data[s] = null; dirty[s] = false; user[s] = false;
		mark(s);
		streamVer++;
	}
}

final class GpuTracer {
	private static volatile GpuTracer inst;
	private static volatile boolean building, failed;
	static volatile int biomeGen; // bump when biome noise inputs change (world reload)
	static volatile long memReserved, memLive, memBudget, memTotal;
	static final AtomicLong genGpu = new AtomicLong(), genCpu = new AtomicLong();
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
			argInt(genBiomeK, 4, R, t); argInt(genBiomeK, 5, N, t); argInt(genBiomeK, 6, terrain3D ? 1 : 0, t);
			pws.set(J, 0, (long) N * N);
			ok((int) enqueue.invoke(queue, genBiomeK, 1, MemorySegment.NULL, pws, MemorySegment.NULL, 0, MemorySegment.NULL, MemorySegment.NULL), "biome enqueue");
		}
		return true;   // same in-order queue as the trace kernel, so no wait is needed
	}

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
			final long ccx = chunkOf(viewX), ccy = chunkOf(viewY), ccz = chunkOf(viewZ);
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
			requestHeapTrim();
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
	static boolean densityGrid(float[] g, double[] lift, long bx, long by, long bz) {
		final GpuTracer t = inst;
		if (t == null || !t.genReady || !gpuEnabled || failed || genRange(bx, by, bz)) return false;
		try {
			if (!t.densityOnGpu(g, lift, bx, by, bz)) return false;
			genGpu.incrementAndGet();
			return true;
		} catch (Throwable e) { genFault(t, e); return false; }
	}

	static boolean caveGrids(float[] ga, float[] gb, long bx, long by, long bz) {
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
		            __global const int* atlas, __global const uchar* crack, __global const float* fp, __global int* hov, PD) {
		  Ray r; initRay(&r, ox, oy, oz, dx, dy, dz);
		  int hoverPending = centre;
		  for (int steps = min((int)(3.0f * maxT) + 16, ip[9]); steps-- > 0;) {
		    float t; int axis = nextAxis(&r, &t);
		    if (t >= maxT) return 0;
		    advance(&r, axis);
		    int info;
		    for (;;) {
		      info = probe(r.bx, r.by, r.bz, pc, PA);
		      if (info < 0) return 0;
		      const int lg = info >> 8, cid = info & 255;
		      const int skip = cid == 0 || (cid == 7 && glassBehind(&r, axis, pc, PA));
		      if (!skip || lg == 0) break;
		      if (skipCube(lg, &r, maxT, &axis, &t, ip)) return 0;
		    }
		    const int id = info & 255;
		    if (id == 0 || (id == 7 && glassBehind(&r, axis, pc, PA))) continue;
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
			    const int got = primary(&h, fp[0], fp[1], fp[2], dx, dy, dz, maxT, centre, &pc, atlas, crack, fp, hov, PA);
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
			    out[gid] = pack3(res);
			    dep[gid] = h.t;
			  }
		""";
}

final class Render implements Callable<Void> {
	static int[] out;
	static int w, h;
	static double[] colX = new double[0], rowY = new double[0];
	static float[] invLen = new float[0];
	static double maxDist, px, py, pz, lx, ly, lz, rpx, rpy, rpz;
	static long pbx, pby, pbz;
	static double cachedFocal = Double.NaN;
	static int cachedW, cachedH;
	static double sunR, sunG, sunB, ambR, ambG, ambB, skyR, skyG, skyB;
	static boolean cls, hl;
	static long hvX, hvY, hvZ, lastStreamTick;
	static final AtomicInteger next = new AtomicInteger();
	static final double INF = Double.POSITIVE_INFINITY, EPS = 1e-4;
	static float[] depth = new float[0];
	static double xScale, yScale, shadowDist, lastShadowDist = -1;
	static int cachedWinW, cachedWinH;
	static final int SHADOW_RANGE = 128;
	static boolean[] opaque = new boolean[256];
	private int seenWorld = -1, seenStream = -1;
	Semaphore go;
	static final byte TILE = 16;
	static int tilesX, tilesTotal, fogStamp, sunVer, effStream = -1;
	static int[] tileOrder = new int[0];
	static long ceilY;
	static double marchDist;
	private long fqx = Long.MIN_VALUE, fqy, fqz;
	private int fogSeen = -1;
	static double slx, sly, slz;
	static long sunTick = Long.MIN_VALUE;
	/** Minimum skylight / ambient base once fully underground (surface values are 0.78 and 0.18). Lower = darker caves. */
	static final double CAVE_SKY_MIN = 0.035, CAVE_AMB_BASE = 0.045;
	static final int SKY_RAY = 256;          // sky-light ray length (was 64)
	private boolean hUnloaded;               // set by march(): the ray ended in an unloaded chunk
	private boolean shadowUnloaded;          // provisional shadow result crossed an unloaded chunk
	private boolean skyUnloaded;             // one or more sky samples crossed an unloaded chunk
	private double skyOpen = 1;              // fraction of sky rays that escaped (set by skyLight)
	private int seenLight = -1;
	private boolean lightProvisional;   // this block-light result used an unloaded chunk: don't cache it
	private double blR, blG, blB;
	/** How far (blocks) emitted light reaches, and how strong it is. */
	static final int LIGHT_R = 15;
	static final double BLOCK_LIGHT_GAIN = 0.6;     // the sphere is larger, so this is lowered to keep walls from clipping
	static final double LIGHT_NEAR = 64, LIGHT_FAR = 128; // exact nearby, then 2-block / 4-block cached light cells
	/** Hard ceiling on the emitted-light contribution per colour channel (the old code allowed 2.0). */
	static final double BLOCK_LIGHT_MAX = 1.0;
	static volatile boolean warmIncomplete;
	static long warmDeadline = Long.MAX_VALUE;
	static final long WARM_BUDGET_NS = 1_000_000_000L;
	private boolean fast;
	/** Light colour per emitter (default white). */
	static final double[][] GLOW_TINT = new double[BLOCK_COUNT][];
	private static final int LCACHE = 1 << 15;
	private final long[] lKey = new long[LCACHE];
	private final int[] lVal = new int[LCACHE];
	static volatile boolean shadowProvisional; // some shadow ray crossed an unloaded chunk this frame
	static final double EMIT_BOTTOM_SUN = 0.6;
	static final double LIGHT_MAX_T = 256;
	static boolean gpuActive;
	static int[] gpuHit = new int[0];
	private double gpuAo = -1;   // -1 = not provided by the GPU
	private int gpuSh = -1;      // -1 = not provided, else 0/1
	private int gpuBl = -1;      // -1 = not provided, else packed 10:10:10 block light
	static {
		for (byte i = 0; i < BLOCK_COUNT; i++) GLOW_TINT[i] = new double[] { 1, 1, 1 };
		GLOW_TINT[MAGMA]     = new double[] { 1.0, 0.50, 0.12 };
		GLOW_TINT[RUBY]      = new double[] { 1.0, 0.20, 0.30 };
		GLOW_TINT[AMETHYST]  = new double[] { 0.70, 0.30, 1.0 };
		GLOW_TINT[SAPPHIRE]  = new double[] { 0.30, 0.50, 1.0 };
		GLOW_TINT[TOPAZ]     = new double[] { 1.0, 0.85, 0.30 };
		GLOW_TINT[DIAMOND]   = new double[] { 0.60, 0.90, 1.0 };
		GLOW_TINT[EMERALD]   = new double[] { 0.30, 1.0, 0.40 };
		GLOW_TINT[TANZANITE] = new double[] { 0.0,  0.0,  1.0 };
		GLOW_TINT[RHODONITE] = new double[] { 1.0,  0.0,  1.0 };
		GLOW_TINT[DYNAMITE]  = new double[] { 1.0,  0.0,  0.0 };
	}

	private static int tileOrderX = -1, tileOrderY = -1;

	static void buildTileOrder(int tilesY) {
		if (tileOrder.length == tilesTotal && tileOrderX == tilesX && tileOrderY == tilesY) return;
		if (tileOrder.length != tilesTotal) tileOrder = new int[tilesTotal];
		int centreX = tilesX / 2, centreY = tilesY / 2, written = 0;
		int maxRing = Math.max(tilesX, tilesY);
		for (int ring = 0; ring < maxRing && written < tilesTotal; ring++) {
			int minX = centreX - ring, maxX = centreX + ring, minY = centreY - ring, maxY = centreY + ring;
			for (int tx = minX; tx <= maxX; tx++) {
				if (minY >= 0 && minY < tilesY && tx >= 0 && tx < tilesX) tileOrder[written++] = minY * tilesX + tx;
				if (maxY != minY && maxY >= 0 && maxY < tilesY && tx >= 0 && tx < tilesX) tileOrder[written++] = maxY * tilesX + tx;
			}
			for (int ty = minY + 1; ty < maxY; ty++) {
				if (ty < 0 || ty >= tilesY) continue;
				if (minX >= 0 && minX < tilesX) tileOrder[written++] = ty * tilesX + minX;
				if (maxX != minX && maxX >= 0 && maxX < tilesX) tileOrder[written++] = ty * tilesX + maxX;
			}
		}
		tileOrderX = tilesX; tileOrderY = tilesY;
	}

	private boolean fromGpu(int pixel, double dx, double dy, double dz) {
		final int o = pixel * 7, meta = gpuHit[o + 3];
		if ((meta & (1 << 12)) == 0) return false;
		final int step = ((meta >> 10) & 3) - 1;
		final float t = Float.intBitsToFloat(gpuHit[o + 4]);
		hBx = pbx + gpuHit[o]; hBy = pby + gpuHit[o + 1]; hBz = pbz + gpuHit[o + 2];
		hId = (byte) (meta & 0xFF); hAxis = (byte) ((meta >> 8) & 3); hSign = (byte) -step;
		hT = t;
		hHx = rpx + dx * t; hHy = rpy + dy * t; hHz = rpz + dz * t;
		final int c = gpuHit[o + 5];
		hR = (c >> 16 & 0xFF) / 255.0; hG = (c >> 8 & 0xFF) / 255.0; hB = (c & 0xFF) / 255.0;
		gpuSh = (meta & (1 << 24)) != 0 ? (meta >> 13) & 1 : -1;
		if ((meta & (1 << 14)) != 0) shadowProvisional = true;
		gpuAo = (meta & (1 << 15)) != 0 ? ((meta >> 16) & 0xFF) / 255.0 : -1;
		gpuBl = (meta & (1 << 25)) != 0 ? gpuHit[o + 6] : -1;
		return true;
	}

	/** True if the voxel the ray just stepped out of is glass (cheap: reuses the leaf cache). */
	private boolean glassBehind(long bx, long by, long bz, int axis, int sx, int sy, int sz) {
		int p = probe(bx - (axis == 0 ? sx : 0), by - (axis == 1 ? sy : 0), bz - (axis == 2 ? sz : 0));
		return p >= 0 && (p & 0xFF) == GLASS;
	}

	static volatile int dropGen;
	private int seenDrop;

	/** Drops the shared emitter lists. Per-thread buffers are dropped lazily by each thread (see call()). */
	static void releaseCaches() {
		for (int i = 0; i < SHARED_SLOTS; i++) SHARED.set(i, null);
		emitEpoch++;
		dropGen++;
		if (!gpuActive) gpuHit = new int[0];
	}

	static void prepare() {
		out = buffer;
		w = resX;
		h = resY;
		final int ww = width, wh = height;
		if (colX.length != w) colX = new double[w];
		if (rowY.length != h) rowY = new double[h];
		if (invLen.length != w * h) invLen = new float[w * h];
		if (depth.length != w * h) depth = new float[w * h];
		double invFocal = 1.0 / focal;
		xScale = invFocal * ww / (4.0 * w);
		yScale = invFocal * wh / (4.0 * h);
		if (cachedW != w || cachedH != h || cachedFocal != focal || cachedWinW != ww || cachedWinH != wh) {
			double xOrigin = w * 0.5, yOrigin = h * 0.5;
			for (int i = 0; i < w; i++)
				colX[i] = (i - xOrigin) * xScale;
			for (int j = 0; j < h; j++)
				rowY[j] = (j - yOrigin) * yScale;
			for (int row = 0; row < h; row++) {
				double fy = rowY[row];
				int base = row * w;
				for (int col = 0; col < w; col++) {
					double fx = colX[col];
					invLen[base + col] = (float) (1.0 / Math.sqrt(fx * fx + fy * fy + 1.0));
				}
			}
			cachedW = w;
			cachedH = h;
			cachedFocal = focal;
			cachedWinW = ww;
			cachedWinH = wh;
		}
		shadowDist = Math.min(dist, SHADOW_RANGE);
		if (shadowDist != lastShadowDist) { lastShadowDist = shadowDist; SHADOW.invalidate(); }
		maxDist = dist;
		marchDist = maxDist / (1.0 + 0.6 * Nexus.caveMix);  // fog is opaque by then (min density 1.0 outside, 1.6 in caves)
		ceilY = Math.min(Nexus.topBound(), Nexus.userTopY); // nothing exists above this row
		cls = classic;
		opaque = Nexus.OPAQUE;
		hl = display;
		hvX = hoveredX;
		hvY = hoveredY;
		hvZ = hoveredZ;
		pbx = Nexus.floorOf(Nexus.viewX);
		pby = Nexus.floorOf(Nexus.viewY);
		pbz = Nexus.floorOf(Nexus.viewZ);
		rpx = Nexus.fracOf(Nexus.viewX);
		rpy = Nexus.fracOf(Nexus.viewY);
		rpz = Nexus.fracOf(Nexus.viewZ);
		lx = light[0];
		ly = light[1];
		lz = light[2];
		long tk = Nexus.time;
		if (SHADOW_REFRESH_TICKS <= 0 || sunTick == Long.MIN_VALUE || tk < sunTick || tk - sunTick >= SHADOW_REFRESH_TICKS) {
			sunTick = tk;
			slx = lx; sly = ly; slz = lz;
			sunVer++;
			SHADOW.invalidate();
		}
		sunR = sunColor[0]; sunG = sunColor[1]; sunB = sunColor[2];
		ambR = ambColor[0]; ambG = ambColor[1]; ambB = ambColor[2];
		skyR = skyColor[0]; skyG = skyColor[1]; skyB = skyColor[2];
		final long nowMs = System.currentTimeMillis();
		final int wv = Nexus.worldVer, sv = Nexus.streamVer;
		if (sv != effStream && nowMs - lastStreamTick >= 500) { effStream = sv; lastStreamTick = nowMs; }
		if (wv != cacheWorld || effStream != cacheStream) {
			cacheWorld = wv; cacheStream = effStream;
			SKY.invalidate(); AO.invalidate(); SHADOW.invalidate();
		}
		final int lv = Nexus.lightVer;
		if (wv != emitWorld || effStream != emitStream || lv != emitLight) {
			emitWorld = wv; emitStream = effStream; emitLight = lv;
			emitEpoch++;
		}
		prepareFog();
		tilesX = (w + TILE - 1) / TILE;
		tilesTotal = tilesX * ((h + TILE - 1) / TILE);
		buildTileOrder((h + TILE - 1) / TILE);
		warmIncomplete = false;
		warmDeadline = Nexus.lightWarming() ? System.nanoTime() + WARM_BUDGET_NS : Long.MAX_VALUE;
		next.set(0);
	}

	private long ccx, ccy, ccz;
	private Octree cchunk;
	// leaf cache: an aligned cube (uniform id, or a packed 2x2x2 cell whose 8 bytes are in cval)
	private long cox, coy, coz, csz, cval;
	private int cinfo;
	private boolean cpk;
	// last hit
	private double hT, hHx, hHy, hHz, hR, hG, hB;
	private byte hAxis, hSign, hId;
	static double cave, fLR = 1, fLG = 1, fLB = 1, fogCamR, fogCamG, fogCamB;
	static final Fog camFog = new Fog();
	private final Fog fog = new Fog();
	private long hBx, hBy, hBz;

	@Override
	public Void call() {
		path.owner = null;
		if (seenDrop != dropGen) {
			seenDrop = dropGen;
			lastBucket = null;
			scratch.d = EMPTY_D; scratch.n = 0; scratch.valid = false;
		}
		if (!gpuActive) { gpuAo = -1; gpuSh = -1; gpuBl = -1; }
		if (seenLight != Nexus.lightVer || seenWorld != Nexus.worldVer || seenStream != effStream) {
			Arrays.fill(lKey, 0L);
			seenLight = Nexus.lightVer; seenWorld = Nexus.worldVer; seenStream = effStream;
		}
		ccx = ccy = ccz = Long.MIN_VALUE;
		cchunk = null;
		csz = 0;
		int tile;
		while ((tile = next.getAndIncrement()) < tilesTotal) {
			tile = tileOrder[tile];
			fast = Nexus.lightWarming() && System.nanoTime() < warmDeadline;
			if (fast) warmIncomplete = true;
			int c0 = (tile % tilesX) * TILE, r0 = (tile / tilesX) * TILE;
			int c1 = Math.min(w, c0 + TILE), r1 = Math.min(h, r0 + TILE);
			for (int row = r0; row < r1; row++)
				renderRow(row, c0, c1);
		}
		return null;
	}

	/** v + s, but stays at v instead of wrapping when it would overflow. */
	private static long sat(long v, int s) {
		long r = v + s;
		return ((v ^ r) & (s ^ r)) < 0 ? v : r;
	}

	private static long tex16(double v) {
		return ((long) Math.floor(v)) & 15;
	}

	/** Main thread only, call while workers are idle. */
	void beginParticleLight() { ccx = ccy = ccz = Long.MIN_VALUE; cchunk = null; csz = 0; path.owner = null; }

	static final double PARTICLE_RAY_DIST = 64;

	int litParticle(int c, long bx, long by, long bz, double dist) {
		fog.at(bx, 0.5, by, 0.5, bz, 0.5);
		final double ft = Math.min(1.0, dist * fog.dens / maxDist);
		final double fr = (c >> 16 & 255) / 255.0, fg = (c >> 8 & 255) / 255.0, fb = (c & 255) / 255.0;
		double lr, lg, lb;
		if (cls) {
			lr = lg = lb = 0.78;                       // classic blocks average about this
		} else {
			double open = 1;
			if (cave > 0.5) open = 0;                  // same rule as shadeModern
			else if (lightQ >= 2 && dist < PARTICLE_RAY_DIST) { skyLight(bx, by, bz); open = skyOpen; }
			// Ambient uses full sky outside caves, exactly like shadeModern; only the sun depends on cover.
			double shade = cave;
			double sky = 0.78 + (CAVE_SKY_MIN - 0.78) * shade;
			double base = 0.18 + (CAVE_AMB_BASE - 0.18) * shade;
			double amb = base + (1 - base) * Math.max(sky, 1.0 - shade);
			double sun = 0.45 * open;
			lr = ambR * amb + sunR * sun;
			lg = ambG * amb + sunG * sun;
			lb = ambB * amb + sunB * sun;
			if (Nexus.blockLightingEnabled && lightQ >= 1) {
				blockLightVoxel(bx, by, bz);
				lr += blR; lg += blG; lb += blB;
			}
		}
		int r = (int) ((fr * lr * (1 - ft) + fog.r * ft) * 255.0);
		int g = (int) ((fg * lg * (1 - ft) + fog.g * ft) * 255.0);
		int b = (int) ((fb * lb * (1 - ft) + fog.b * ft) * 255.0);
		r = Math.clamp(r, 0, 255);
		g = Math.clamp(g, 0, 255);
		b = Math.clamp(b, 0, 255);
		return r << 16 | g << 8 | b;
	}

	private final Octree.Path path = new Octree.Path();

	private int probe(long bx, long by, long bz) {
		if (csz > 0
				&& (bx & -csz) == cox
				&& (by & -csz) == coy
				&& (bz & -csz) == coz) {
			return cpk ? (int) ((cval >>> ((int) ((bx & 1) | ((by & 1) << 1) | ((bz & 1) << 2)) << 3)) & 0xFF) : cinfo;
		}
		long cx = bx >> SHIFT, cy = by >> SHIFT, cz = bz >> SHIFT;
		if (cx != ccx || cy != ccy || cz != ccz) {
			ccx = cx; ccy = cy; ccz = cz;
			cchunk = world.chunk(cx, cy, cz);
		}
		Octree c = cchunk;
		if (c == World.UNLOADED)
			return -1;
		int info = c == null ? 6 << 8 : c.findPath((int) (bx & MASK), (int) (by & MASK), (int) (bz & MASK), path);
		if (info < 0) { // mixed 2x2x2 cell: remember all 8 voxels
			cval = c.cells[info & Octree.PMASK];
			cpk = true;
			csz = 2;
			cox = bx & ~1L; coy = by & ~1L; coz = bz & ~1L;
			return (int) ((cval >>> ((int) ((bx & 1) | ((by & 1) << 1) | ((bz & 1) << 2)) << 3)) & 0xFF);
		}
		cpk = false;
		long sz = 1L << (info >> 8), m = -sz;
		cox = bx & m; coy = by & m; coz = bz & m;
		csz = sz;
		cinfo = info;
		return info;
	}

	private void renderRow(int row, int c0, int c1) {
		int base = row * w;
		double fy = rowY[row];
		double sp = sinPitch, cp = cosPitch, sy = sinYaw, cy = cosYaw;
		double temp = cp + fy * sp;
		double dyBase = fy * cp - sp;
		final int centerCol = w / 2, centerRow = h / 2;
		final boolean centerRowHit = row == centerRow;
		for (int col = c0; col < c1; col++) {
			double fx = colX[col];
			double inv = invLen[base + col];
			double dx = (fx * cy + temp * sy) * inv;
			double dy = dyBase * inv;
			double dz = (temp * cy - fx * sy) * inv;
			final boolean center = centerRowHit && col == centerCol;
			double r, g, b;
			depth[base + col] = Float.MAX_VALUE;
			if (gpuActive ? fromGpu(base + col, dx, dy, dz) : march(rpx, rpy, rpz, dx, dy, dz, marchDist, true, center)) {
				depth[base + col] = (float) hT;
				if (cls) shadeClassic(); else shadeModern();
				r = hR; g = hG; b = hB;
			} else if (cls) {
				r = fogCamR; g = fogCamG; b = fogCamB;
			} else if (dx * lx + dy * ly + dz * lz > 0.99) {
				r = sunR; g = sunG; b = sunB;
			} else { // sky blends into the biome fog at the horizon (and into cave fog underground)
				double k = Math.max(cave, 0.85 * Math.max(0, 1 - Math.abs(dy) * 3));
				r = skyR + (fogCamR - skyR) * k;
				g = skyG + (fogCamG - skyG) * k;
				b = skyB + (fogCamB - skyB) * k;
			}
			int ri = (int) (r * 255.0);
			int gi = (int) (g * 255.0);
			int bi = (int) (b * 255.0);
			if (ri < 0) ri = 0; else if (ri > 255) ri = 255;
			if (gi < 0) gi = 0; else if (gi > 255) gi = 255;
			if (bi < 0) bi = 0; else if (bi > 255) bi = 255;
			int rgb = (ri << 16) | (gi << 8) | bi;
			out[base + col] = rgb;
		}
	}

	/** Number of voxel-boundary crossings on one axis that happen strictly before te (at most cap). */
	private static long crossed(double tm, double td, double te, long cap) {
		if (tm >= te)
			return 0;
		long k = (long) Math.floor((te - tm) / td) + 1;
		while (k > 0 && tm + (k - 1) * td >= te) k--; // fix rounding in both directions
		while (tm + k * td < te) k++;
		return Math.min(k, cap);
	}

	private boolean occluded(double ox, double oy, double oz, double dx, double dy, double dz, double maxT) {
		if (dy < 0) {
			final double top = (double) (ceilY - pby);
			if (oy >= top) {
				double tUp = (oy - top) / -dy;
				if (tUp < maxT) maxT = tUp + 1e-6;
			}
		}
		long rx = (long) Math.floor(ox), ry = (long) Math.floor(oy), rz = (long) Math.floor(oz);
		long bx = pbx + rx, by = pby + ry, bz = pbz + rz;
		int sx = dx > 0 ? 1 : dx < 0 ? -1 : 0;
		int sy = dy > 0 ? 1 : dy < 0 ? -1 : 0;
		int sz = dz > 0 ? 1 : dz < 0 ? -1 : 0;
		double tdx = sx == 0 ? INF : 1.0 / Math.abs(dx);
		double tdy = sy == 0 ? INF : 1.0 / Math.abs(dy);
		double tdz = sz == 0 ? INF : 1.0 / Math.abs(dz);
		double tmx = sx == 0 ? INF : (sx > 0 ? (double) (rx + 1) - ox : ox - rx) * tdx;
		double tmy = sy == 0 ? INF : (sy > 0 ? (double) (ry + 1) - oy : oy - ry) * tdy;
		double tmz = sz == 0 ? INF : (sz > 0 ? (double) (rz + 1) - oz : oz - rz) * tdz;

		for (int steps = (int) (3 * maxT) + 16; steps-- > 0;) {
			byte axis;
			double t;
			if (tmx < tmy) {
				if (tmx < tmz) { axis = 0; t = tmx; } else { axis = 2; t = tmz; }
			} else {
				if (tmy < tmz) { axis = 1; t = tmy; } else { axis = 2; t = tmz; }
			}
			if (t >= maxT)
				return false;
			switch (axis) {
				case 0: bx = sat(bx, sx); tmx += tdx; break;
				case 1: by = sat(by, sy); tmy += tdy; break;
				default: bz = sat(bz, sz); tmz += tdz; break;
			}
			int info;
			for (;;) {
				info = probe(bx, by, bz);
				if (info < 0) {
					shadowUnloaded = true;
					return false; // unloaded: shadow rays under cover treat it as solid
				}
				int lg = info >> 8, cid = info & 0xFF;
				if ((cid != AIR && cid != GLASS) || lg == 0)
					break;
				long S = 1L << lg, M = -S;
				long x0c = bx & M, y0c = by & M, z0c = bz & M;
				long nx = sx > 0 ? x0c + S - bx : sx < 0 ? bx - x0c + 1 : 0;
				long ny = sy > 0 ? y0c + S - by : sy < 0 ? by - y0c + 1 : 0;
				long nz = sz > 0 ? z0c + S - bz : sz < 0 ? bz - z0c + 1 : 0;
				double ex = sx == 0 ? INF : tmx + (nx - 1) * tdx;
				double ey = sy == 0 ? INF : tmy + (ny - 1) * tdy;
				double ez = sz == 0 ? INF : tmz + (nz - 1) * tdz;
				byte ea;
				double te;
				if (ex <= ey && ex <= ez) { ea = 0; te = ex; }
				else if (ey <= ez) { ea = 1; te = ey; }
				else { ea = 2; te = ez; }
				if (te >= maxT)
					return false;
				long kx = ea == 0 ? nx : (sx == 0 ? 0 : crossed(tmx, tdx, te, nx - 1));
				long ky = ea == 1 ? ny : (sy == 0 ? 0 : crossed(tmy, tdy, te, ny - 1));
				long kz = ea == 2 ? nz : (sz == 0 ? 0 : crossed(tmz, tdz, te, nz - 1));
				if (kx != 0) { bx += sx * kx; tmx += kx * tdx; }
				if (ky != 0) { by += sy * ky; tmy += ky * tdy; }
				if (kz != 0) { bz += sz * kz; tmz += kz * tdz; }
				axis = ea;
				t = te;
			}
			byte id = (byte) (info & 0xFF);
			if (id == AIR || id == GLASS)
				continue;
			if (opaque[id])
				return true;
			// leaves / glass: same texel test as march()
			double hx = ox + dx * t, hy = oy + dy * t, hz = oz + dz * t;
			int texX, texY;
			if (axis == 1) {
				texX = (int) tex16(hx * 16);
				texY = (int) tex16(hz * 16);
				if (dy < 0.0)
					texY += 32;
			} else {
				texX = (int) tex16((hx + hz) * 16);
				texY = (int) tex16(hy * 16) + 16;
			}
			if ((atlas[texX + texY * 16 + id * 768] & 0xFFFFFF) != 0)
				return true;
		}
		return false;
	}

	/** Sub-cell index of (pb + h) at resolution G; wraps harmlessly past 2^59. */
	private static long cellIdx(long pb, double h, int G) {
		double f = Math.floor(h);
		return (pb + (long) f) * G + (long) Math.floor((h - f) * G);
	}

	/** Centre of sub-cell c, relative to the camera block pb. */
	private static double cellCentre(long c, long pb, int G) {
		return ((c - pb * G) + 0.5) / G;
	}

	private boolean inShadow(double hx, double hy, double hz, byte axis, byte sign, long fx, long fy, long fz, double t) {
		int G = SHADOW_GRID;
		double ox = hx, oy = hy, oz = hz;
		long key = 0;
		if (G > 0) {
			double fp = t * Math.max(xScale, yScale);
			while (G > 4 && G * fp * SHADOW_LOD > 1.0)
				G >>= 1;
			long cu, cv, nw;
			switch (axis) {
				case 0:
					cu = cellIdx(pby, hy, G); cv = cellIdx(pbz, hz, G); nw = fx;
					oy = cellCentre(cu, pby, G); oz = cellCentre(cv, pbz, G);
					break;
				case 1:
					cu = cellIdx(pbx, hx, G); cv = cellIdx(pbz, hz, G); nw = fy;
					ox = cellCentre(cu, pbx, G); oz = cellCentre(cv, pbz, G);
					break;
				default:
					cu = cellIdx(pbx, hx, G); cv = cellIdx(pby, hy, G); nw = fz;
					ox = cellCentre(cu, pbx, G); oy = cellCentre(cv, pby, G);
			}
			// world/stream/sun versions are handled by SHADOW.invalidate() in prepare()
			key = Cache.hash(cu, cv, nw, ((long) G << 4) ^ (axis << 1) ^ (sign > 0 ? 1L : 0L));
			int c = SHADOW.get(key);
			if (c >= 0)
				return c != 0;
		}
		double nx = axis == 0 ? sign : 0, ny = axis == 1 ? sign : 0, nz = axis == 2 ? sign : 0;
		shadowUnloaded = false;
		boolean s = occluded(ox + nx * EPS, oy + ny * EPS, oz + nz * EPS, slx, sly, slz, shadowDist);
		if (G > 0)
			SHADOW.commit(key, s ? 1 : 0, !shadowUnloaded);
		if (shadowUnloaded) shadowProvisional = true;
		return s;
	}

	private boolean march(double ox, double oy, double oz, double dx, double dy, double dz, double maxT, boolean primary, boolean center) {
		hUnloaded = false;
		final double tBase = 0;
		final double top = (double) (ceilY - pby);
		if (dy < 0 && oy >= top) {              // heading up from inside the terrain band: it can never hit anything past the ceiling
			double tUp = (oy - top) / -dy;
			if (tUp < maxT) maxT = tUp + 1e-6;
		}
		long rx = (long) Math.floor(ox), ry = (long) Math.floor(oy), rz = (long) Math.floor(oz);
		long bx = pbx + rx, by = pby + ry, bz = pbz + rz;
		int sx = dx > 0 ? 1 : dx < 0 ? -1 : 0;
		int sy = dy > 0 ? 1 : dy < 0 ? -1 : 0;
		int sz = dz > 0 ? 1 : dz < 0 ? -1 : 0;

		double tdx = sx == 0 ? INF : 1.0 / Math.abs(dx);
		double tdy = sy == 0 ? INF : 1.0 / Math.abs(dy);
		double tdz = sz == 0 ? INF : 1.0 / Math.abs(dz);
		double tmx = sx == 0 ? INF : (sx > 0 ? (double) (rx + 1) - ox : ox - rx) * tdx;
		double tmy = sy == 0 ? INF : (sy > 0 ? (double) (ry + 1) - oy : oy - ry) * tdy;
		double tmz = sz == 0 ? INF : (sz > 0 ? (double) (rz + 1) - oz : oz - rz) * tdz;
		boolean hoverPending = primary && center;

		for (int steps = (int) (3 * maxT) + 16; steps-- > 0;) {
			byte axis;
			double t;
			if (tmx < tmy) {
				if (tmx < tmz) { axis = 0; t = tmx; } else { axis = 2; t = tmz; }
			} else {
				if (tmy < tmz) { axis = 1; t = tmy; } else { axis = 2; t = tmz; }
			}
			if (t >= maxT)
				return false;
			switch (axis) {
				case 0: bx = sat(bx, sx); tmx += tdx; break;
				case 1: by = sat(by, sy); tmy += tdy; break;
				default: bz = sat(bz, sz); tmz += tdz; break;
			}
			int info;
			for (;;) {
				info = probe(bx, by, bz);
				if (info < 0) { hUnloaded = true; return false; }
				int lg = info >> 8, cid = info & 0xFF;
				// Air is skipped. Glass is skipped too when it is invisible to this ray (sky rays),
				// or when the ray is already inside glass (interior faces are never drawn).
				boolean skip = cid == AIR || (cid == GLASS && (!primary || glassBehind(bx, by, bz, axis, sx, sy, sz)));
				if (!skip || lg == 0)
					break;
				// Air cube of side 2^lg: jump to where the ray leaves it.
				long S = 1L << lg, M = -S;
				long x0c = bx & M, y0c = by & M, z0c = bz & M;
				long nx = sx > 0 ? x0c + S - bx : sx < 0 ? bx - x0c + 1 : 0;
				long ny = sy > 0 ? y0c + S - by : sy < 0 ? by - y0c + 1 : 0;
				long nz = sz > 0 ? z0c + S - bz : sz < 0 ? bz - z0c + 1 : 0;
				double ex = sx == 0 ? INF : tmx + (nx - 1) * tdx;
				double ey = sy == 0 ? INF : tmy + (ny - 1) * tdy;
				double ez = sz == 0 ? INF : tmz + (nz - 1) * tdz;
				byte ea;
				double te;
				if (ex <= ey && ex <= ez) { ea = 0; te = ex; }
				else if (ey <= ez) { ea = 1; te = ey; }
				else { ea = 2; te = ez; }
				if (te >= maxT)
					return false;
				long kx = ea == 0 ? nx : (sx == 0 ? 0 : crossed(tmx, tdx, te, nx - 1));
				long ky = ea == 1 ? ny : (sy == 0 ? 0 : crossed(tmy, tdy, te, ny - 1));
				long kz = ea == 2 ? nz : (sz == 0 ? 0 : crossed(tmz, tdz, te, nz - 1));
				if (kx != 0) { bx += sx * kx; tmx += kx * tdx; }
				if (ky != 0) { by += sy * ky; tmy += ky * tdy; }
				if (kz != 0) { bz += sz * kz; tmz += kz * tdz; }
				axis = ea;
				t = te;
			}
			byte id = (byte) (info & 0xFF);
			if (id == AIR || (id == GLASS && (!primary || glassBehind(bx, by, bz, axis, sx, sy, sz))))
				continue;

			double hx = ox + dx * t, hy = oy + dy * t, hz = oz + dz * t;
			int texX, texY;
			if (axis == 1) {
				texX = (int) tex16(hx * 16);
				texY = (int) tex16(hz * 16);
				if (dy < 0.0)
					texY += 32;
			} else {
				texX = (int) tex16((hx + hz) * 16);
				texY = (int) tex16(hy * 16) + 16;
			}
			byte step = (byte) (axis == 0 ? sx : axis == 1 ? sy : sz);

			if (hoverPending) {
				hoverPending = false;
				if (t + tBase < reach) {
					newHoverX = bx;
					newHoverY = by;
					newHoverZ = bz;
					hoveredType = getType(id);
					newDirX = axis == 0 ? -step : 0;
					newDirY = axis == 1 ? -step : 0;
					newDirZ = axis == 2 ? -step : 0;
				}
			}

			int raw = atlas[texX + texY * 16 + id * 768];
			boolean blockEdge = texX == 0 || (texY & 15) == 0 || texX == 15 || (texY & 15) == 15;
			boolean selectedEdge = primary && hl && !hideEverything && bx == hvX && by == hvY && bz == hvZ && blockEdge;
			// Draw the selection outline over transparent leaf texels too, so it stays a
			// continuous block-edge outline instead of tracing only the leaf texture.
			if ((raw & 0xFFFFFF) == 0 && !selectedEdge)
				continue; // Keep cutout transparency exact everywhere except the selection outline.
			int c;
			if (selectedEdge)
				c = 0xFFFFFF;
			else
				c = raw;
			final int bsg = breakStage;
			if (bsg >= 0 && !selectedEdge && bx == breakX && by == breakY && bz == breakZ)
				c = crackOverlay(c, texX, texY & 15, bsg);

			hT = t + tBase;
			hBx = bx;
			hBy = by;
			hBz = bz;
			hId = id;
			hAxis = axis;
			hSign = (byte) -step;
			hHx = hx;
			hHy = hy;
			hHz = hz;
			hR = (c >> 16 & 0xFF) / 255.0;
			hG = (c >> 8 & 0xFF) / 255.0;
			hB = (c & 0xFF) / 255.0;
			return true;
		}
		return false;
	}

	/** Per-frame fog setup: time-of-day tint for fog colors and the camera's own fog color. */
	static void prepareFog() {
		cave = Nexus.caveMix;
		if (cls) {
			fLR = fLG = fLB = 1;
		} else {
			double lv = 0.12 + 0.88 * smoothstep(-0.2, 0.35, -light[1]);
			double m = Math.max(1e-3, Math.max(skyR, Math.max(skyG, skyB)));
			fLR = lv * (0.65 + 0.35 * skyR / m);
			fLG = lv * (0.65 + 0.35 * skyG / m);
			fLB = lv * (0.65 + 0.35 * skyB / m);
		}
		camFog.at(pbx, rpx, pby, rpy, pbz, rpz);
		fogCamR = camFog.r; fogCamG = camFog.g; fogCamB = camFog.b;
	}

	private void shadeClassic() {
		final double hx = hHx, hy = hHy, hz = hHz;
		final byte axis = hAxis, sign = hSign;

		fogAt(hx, hy, hz);
		final double ft = Math.min(1.0, hT * fog.dens / maxDist);

		double shade = (0xFF - (axis + 2) % 3 * 50) / 255.0;
		shade *= 1.0 - ft;

		if (ft < FOG_SKIP
				&& !fast
				&& lightQ >= 1
				&& AO_STRENGTH > 0.0
				&& withinAORange(hx, hy, hz)
				&& hId >= 0
				&& hId < OPAQUE.length
				&& OPAQUE[hId]) {
			final long fx = hBx + (axis == 0 ? sign : 0);
			final long fy = hBy + (axis == 1 ? sign : 0);
			final long fz = hBz + (axis == 2 ? sign : 0);
			shade *= faceAO(hx, hy, hz, axis, fx, fy, fz, AO_STRENGTH * 0.5);
		}

		hR = hR * shade + fog.r * ft;
		hG = hG * shade + fog.g * ft;
		hB = hB * shade + fog.b * ft;
	}

	private void shadeModern() {
		// the skylight rays overwrite the h* fields, so copy everything first
		final double hx = hHx, hy = hHy, hz = hHz, t = hT, cr = hR, cg = hG, cb = hB;
		final byte axis = hAxis, sign = hSign, id = hId;
		final boolean fastTile = fast;
		final int q = fastTile ? 0 : lightQ;
		fogAt(hx, hy, hz);
		final double ft = Math.min(1, t * fog.dens / maxDist);
		final double gl = GLOW[id];

		if (ft >= FOG_SKIP) { // almost pure fog: flat ambient light is indistinguishable here
			hR = cr * (ambR * 0.55 + gl) * (1 - ft) + fog.r * ft;
			hG = cg * (ambG * 0.55 + gl) * (1 - ft) + fog.g * ft;
			hB = cb * (ambB * 0.55 + gl) * (1 - ft) + fog.b * ft;
			return;
		}

		final long fx = hBx + (axis == 0 ? sign : 0), fy = hBy + (axis == 1 ? sign : 0), fz = hBz + (axis == 2 ? sign : 0);

		double sky = 1, open = 1;
		// Ignore sky leakage in tall cave chambers while the camera is classified underground.
		if (cave > 0.5) { sky = 0; open = 0; }

		final boolean emitter = gl > 0;
		double sun = emitter ? Math.max(0, -ly) : Math.max(0, sign * (axis == 0 ? lx : axis == 1 ? ly : lz));
		if (sun > 0.02) {
			if (fastTile) sun *= 0.6;                       // placeholder until this tile is refined
			else if (open < 0.05) sun = 0;                  // fully roofed over: no direct outside light
			else if (!emitter && (gpuSh >= 0 ? gpuSh == 1 : inShadow(hx, hy, hz, axis, sign, fx, fy, fz, t))) sun = 0;
		}

		double ao = 1.0;
		if (AO_STRENGTH > 0.0
				&& !emitter
				&& q >= 1
				&& id < OPAQUE.length
				&& OPAQUE[id]
				&& withinAORange(hx, hy, hz)) {
			ao = faceAO(hx, hy, hz, axis, fx, fy, fz, AO_STRENGTH);
		}

		final double enclosed = 1 - smoothstep(0.0, 0.85, sky);
		final double shade = Math.max(cave, 0.35 * enclosed);
		sky = Math.max(0.78 + (CAVE_SKY_MIN - 0.78) * shade, sky);
		double softAO = 1.0 - (1.0 - ao) * 0.55;
		double base = 0.18 + (CAVE_AMB_BASE - 0.18) * shade;
		double amb = (base + (1.0 - base) * sky) * softAO;
		double k = sun * 0.55 * (0.78 + 0.22 * softAO);

		double bR = 0, bG = 0, bB = 0;
		if (Nexus.blockLightingEnabled && q >= 1 && ft < LIGHT_FOG_SKIP && t < LIGHT_MAX_T) {
			if (gpuBl >= 0) unpackLight(gpuBl); else blockLightFace(hx, hy, hz, axis, sign, fx, fy, fz, t, emitter);
			bR = blR; bG = blG; bB = blB;
		}

		double lr = ambR * amb + sunR * k + bR;
		double lg = ambG * amb + sunG * k + bG;
		double lb = ambB * amb + sunB * k + bB;

		hR = cr * (lr + gl) * (1 - ft) + fog.r * ft;
		hG = cg * (lg + gl) * (1 - ft) + fog.g * ft;
		hB = cb * (lb + gl) * (1 - ft) + fog.b * ft;
	}

	private boolean solid(long x, long y, long z) {
		int p = probe(x, y, z);
		if (p < 0) { solidUnloaded = true; return false; }
		int id = p & 0xFF;
		return id < OPAQUE.length && OPAQUE[id];
	}

	private double faceAO(double hx, double hy, double hz, byte axis, long fx, long fy, long fz, double strength) {
		if (gpuAo >= 0) {
			final double s = Math.clamp(gpuAo, 0.02, 1.0);
			return strength == 1.0 ? s : Math.max(0.02, Math.pow(s, strength));
		}
		if (strength <= 0.0) return 1.0;

		final double u = axis == 0 ? hy : hx;
		final double v = axis == 2 ? hy : hz;
		final double fu = u - Math.floor(u);
		final double fv = v - Math.floor(v);
		final double sample = Math.clamp(aoAt(fx, fy, fz, axis, fu, fv), 0.02, 1.0);

		return strength == 1.0 ? sample : Math.max(0.02, Math.pow(sample, strength));
	}

	private boolean withinAORange(double x, double y, double z) {
		final double dx = x - px;
		final double dy = y - py;
		final double dz = z - pz;

		return dx * dx + dy * dy + dz * dz <= 262144.0;
	}

	private double aoAt(long x, long y, long z, byte a, double fu, double fv) {
		final long key = Cache.hash(x, y, z, 0xA0L | a);
		int p = AO.get(key);
		if (p < 0) {
			solidUnloaded = false;
			final int um, up, vm, vp;
			switch (a) {
				case 0:
					um = solid(x, y - 1, z) ? 1 : 0; up = solid(x, y + 1, z) ? 1 : 0;
					vm = solid(x, y, z - 1) ? 1 : 0; vp = solid(x, y, z + 1) ? 1 : 0;
					break;
				case 1:
					um = solid(x - 1, y, z) ? 1 : 0; up = solid(x + 1, y, z) ? 1 : 0;
					vm = solid(x, y, z - 1) ? 1 : 0; vp = solid(x, y, z + 1) ? 1 : 0;
					break;
				default:
					um = solid(x - 1, y, z) ? 1 : 0; up = solid(x + 1, y, z) ? 1 : 0;
					vm = solid(x, y - 1, z) ? 1 : 0; vp = solid(x, y + 1, z) ? 1 : 0;
					break;
			}
			p = cornerAO(x, y, z, a, -1, -1, um, vm)
					| cornerAO(x, y, z, a,  1, -1, up, vm) << 2
					| cornerAO(x, y, z, a, -1,  1, um, vp) << 4
					| cornerAO(x, y, z, a,  1,  1, up, vp) << 6;
			AO.commit(key, p, !solidUnloaded);
		}
		final int a00 = p & 3, a10 = (p >> 2) & 3, a01 = (p >> 4) & 3, a11 = (p >> 6) & 3;
		final double lo = a00 + (a10 - a00) * fu;
		final double hi = a01 + (a11 - a01) * fu;
		return (lo + (hi - lo) * fv) / 3.0;
	}

	private int cornerAO(long x, long y, long z, byte axis, int i, int j, int s1, int s2) {
		if (s1 == 1 && s2 == 1) {
			return 0;
		}

		final boolean c = switch (axis) {
			case 0 -> solid(x, y + i, z + j);
			case 1 -> solid(x + i, y, z + j);
			default -> solid(x + i, y + j, z);
		};

		return 3 - (s1 + s2 + (c ? 1 : 0));
	}

	private static final double[][] SKY_OFFSETS = { { 0, 0, 1 } }; // {dx, dz, weight}
	private static final Cache SKY = new Cache(1 << 17), SHADOW = new Cache(1 << 19), AO = new Cache(1 << 18);
	private static int cacheWorld = -1, cacheStream = -1;
	private boolean solidUnloaded; // set by solid() when a probe hit an unloaded chunk

	private int skyRay(long cx, long fy, long cz) {
		final long key = Cache.hash(cx, fy, cz, 13L);
		int p = SKY.get(key);
		if (p >= 0) return p;
		boolean blocked = march((cx - pbx) + 0.5, (fy - pby) + 0.5, (cz - pbz) + 0.5, 0, -1, 0, SKY_RAY, false, false);
		if (blocked) p = (int) Math.round(Math.min(1, hT / 24.0) * 0.5 * 250);
		else if (hUnloaded && cave > 0.5) p = 125;
		else p = 255;
		if (hUnloaded) skyUnloaded = true;
		SKY.commit(key, p, !hUnloaded);
		return p;
	}

	private void skyLight(long fx, long fy, long fz) {
		final long key = Cache.hash(fx, fy, fz, 0x51L), key2 = Cache.hash(fx, fy, fz, 0x52L);
		int c = SKY.get(key), o = SKY.get(key2);
		if (c >= 0 && o >= 0) {
			skyOpen = o / 255.0;
			return;
		}
		double total = 0, wsum = 0, openW = 0;
		skyUnloaded = false;
		for (double[] off : SKY_OFFSETS) {
			long cx = fx + (long) off[0], cz = fz + (long) off[1];
			double w = off[2];
			if (w != 2 && solid(cx, fy, cz)) continue;
			int p = skyRay(cx, fy, cz);
			wsum += w;
			if (p == 255) { total += w; openW += w; } else total += w * p / 250.0;
		}
		int q = (int) Math.round(total / wsum * 255);
		skyOpen = openW / wsum;
		boolean done = !skyUnloaded;
		SKY.commit(key, q, done);
		SKY.commit(key2, (int) Math.round(skyOpen * 255), done);
	}

	/** fog.at() for a hit; neighbouring pixels landing in the same quarter-block reuse the result. */
	private void fogAt(double hx, double hy, double hz) {
		long qx = cellIdx(pbx, hx, 4), qy = cellIdx(pby, hy, 4), qz = cellIdx(pbz, hz, 4);
		if (qx == fqx && qy == fqy && qz == fqz && fogSeen == fogStamp)
			return;
		fog.at(pbx, hx, pby, hy, pbz, hz);
		fqx = qx; fqy = qy; fqz = qz; fogSeen = fogStamp;
	}

	// ---- per-texel block light ----
	static final double TEXEL_LOD = 1.0;            // texel cell ~ this fraction of a pixel footprint (higher = coarser/faster)
	static final double TEXEL_OFFSET = 1.0 / 32;    // sample sits half a texel in front of the face
	static final int EMIT_MAX = 96, BUCKET_SHIFT = 3, ACC = 256;
	private static final int[] GATHER_K = { 0, 2, 3, 4 };   // exact voxels, then 4/8/16-block clusters until <= EMIT_MAX
	private static final double[] EMPTY_D = new double[0];

	private static final class EmitList { long ox, oy, oz; int n, epoch; double[] d = EMPTY_D; boolean valid; }

	static final int SHARED_SLOTS = 4096;
	/** Immutable, epoch-stamped lists shared by every render thread. */
	private static final AtomicReferenceArray<EmitList> SHARED = new AtomicReferenceArray<>(SHARED_SLOTS);
	static int emitEpoch = 1;                                  // bumped in prepare() when world/stream/light versions move
	private static int emitWorld = -1, emitStream = -1, emitLight = -1;
	private static final double LIGHT_FOG_SKIP = 0.92;         // faces fogged beyond this skip block light entirely
	private final EmitList scratch = new EmitList();           // per-thread build buffer; also holds uncacheable (unloaded-chunk) results
	private EmitList lastBucket;
	private final Octree.GlowSink sink = this::addGlowBox;
	private final long[] accKey = new long[ACC];
	private final double[] accW = new double[ACC], accX = new double[ACC], accY = new double[ACC], accZ = new double[ACC],
			accR = new double[ACC], accG = new double[ACC], accB = new double[ACC];
	private final int[] accUsed = new int[EMIT_MAX];
	private int accCount, gk;
	private long accOx, accOy, accOz;
	private boolean accOverflow;

	private void accReset() {
		for (int j = 0; j < accCount; j++) accKey[accUsed[j]] = 0;
		accCount = 0; accOverflow = false;
	}

	private void accAdd(long key, double w, double px, double py, double pz, double[] tint) {
		if (key == 0) key = 1;
		int i = Long.hashCode(key) & (ACC - 1);
		for (;;) {
			if (accKey[i] == 0) {
				if (accCount >= EMIT_MAX) { accOverflow = true; return; }
				accKey[i] = key; accUsed[accCount++] = i;
				accW[i] = accX[i] = accY[i] = accZ[i] = accR[i] = accG[i] = accB[i] = 0;
				break;
			}
			if (accKey[i] == key) break;
			i = (i + 1) & (ACC - 1);
		}
		accW[i] += w; accX[i] += w * px; accY[i] += w * py; accZ[i] += w * pz;
		accR[i] += w * tint[0]; accG[i] += w * tint[1]; accB[i] += w * tint[2];
	}

	/** Fills e for its bucket origin. e.valid is false if an unloaded chunk was touched (result must not be cached). */
	private void gatherEmitters(EmitList e) {
		accOx = e.ox; accOy = e.oy; accOz = e.oz;
		final long x0 = e.ox - LIGHT_R - 1, y0 = e.oy - LIGHT_R - 1, z0 = e.oz - LIGHT_R - 1;
		final long x1 = e.ox + 8 + LIGHT_R, y1 = e.oy + 8 + LIGHT_R, z1 = e.oz + 8 + LIGHT_R;
		boolean unloaded = false;
		for (int k : GATHER_K) {
			accReset(); gk = k; unloaded = false;
			scan:
			for (long cz = z0 >> SHIFT; cz <= z1 >> SHIFT; cz++)
				for (long cy = y0 >> SHIFT; cy <= y1 >> SHIFT; cy++)
					for (long cx = x0 >> SHIFT; cx <= x1 >> SHIFT; cx++) {
						Octree c = world.chunk(cx, cy, cz);
						if (c == World.UNLOADED) { unloaded = true; continue; }
						if (c == null || !c.mayGlow()) continue;
						c.forEachGlow(cx << SHIFT, cy << SHIFT, cz << SHIFT, x0, y0, z0, x1, y1, z1, sink);
						if (accOverflow) break scan;
					}
			if (!accOverflow) break;
		}
		final int n = accCount;
		if (e.d.length < n * 6) e.d = new double[n * 6];
		for (int j = 0; j < n; j++) {
			final int i = accUsed[j], o = j * 6;
			final double inv = 1.0 / accW[i];
			e.d[o] = accX[i] * inv; e.d[o + 1] = accY[i] * inv; e.d[o + 2] = accZ[i] * inv;
			e.d[o + 3] = accR[i]; e.d[o + 4] = accG[i]; e.d[o + 5] = accB[i];
		}
		e.n = n;
		e.valid = !unloaded;
		accReset();
	}

	/** True if the box [ax,bx) x [ay,by) x [az,bz) cannot reach any point of the current bucket. */
	private boolean farFromBucket(long ax, long ay, long az, long bx, long by, long bz) {
		final long dx = Math.max(0, Math.max(ax - (accOx + 8), accOx - bx));
		final long dy = Math.max(0, Math.max(ay - (accOy + 8), accOy - by));
		final long dz = Math.max(0, Math.max(az - (accOz + 8), accOz - bz));
		return dx * dx + dy * dy + dz * dz >= (long) LIGHT_R * LIGHT_R;
	}

	private void addGlowBox(int id, long x0, long y0, long z0, long x1, long y1, long z1) {
		if (accOverflow || farFromBucket(x0, y0, z0, x1 + 1, y1 + 1, z1 + 1)) return;
		final long vol = (x1 - x0 + 1) * (y1 - y0 + 1) * (z1 - z0 + 1);
		final int k = (gk < 2 && vol > 8) ? 2 : gk;
		final long m = (1L << k) - 1;
		final double unit = GLOW[id] * BLOCK_LIGHT_GAIN;
		final double[] tint = GLOW_TINT[id];
		for (long cz = z0 >> k; cz <= z1 >> k; cz++) {
			final long lz0 = Math.max(z0, cz << k), lz1 = Math.min(z1, (cz << k) + m);
			for (long cy = y0 >> k; cy <= y1 >> k; cy++) {
				final long ly0 = Math.max(y0, cy << k), ly1 = Math.min(y1, (cy << k) + m);
				for (long cx = x0 >> k; cx <= x1 >> k; cx++) {
					final long lx0 = Math.max(x0, cx << k), lx1 = Math.min(x1, (cx << k) + m);
					if (farFromBucket(lx0, ly0, lz0, lx1 + 1, ly1 + 1, lz1 + 1)) continue;
					final double w = (double) ((lx1 - lx0 + 1) * (ly1 - ly0 + 1) * (lz1 - lz0 + 1)) * unit;
					accAdd(Cache.hash(cx, cy, cz, k), w,
							(lx0 + lx1 + 1) * 0.5 - accOx, (ly0 + ly1 + 1) * 0.5 - accOy, (lz0 + lz1 + 1) * 0.5 - accOz, tint);
					if (accOverflow) return;
				}
			}
		}
	}

	/** Cached emitter list for the 8^3 bucket containing world voxel (wx, wy, wz). Built once, shared by all threads. */
	private EmitList emittersFor(long wx, long wy, long wz) {
		final long bx = wx >> BUCKET_SHIFT, by = wy >> BUCKET_SHIFT, bz = wz >> BUCKET_SHIFT;
		final long ox = bx << BUCKET_SHIFT, oy = by << BUCKET_SHIFT, oz = bz << BUCKET_SHIFT;
		final int epoch = emitEpoch;
		EmitList e = lastBucket;
		if (e != null && e.valid && e.epoch == epoch && e.ox == ox && e.oy == oy && e.oz == oz) return e;
		final int slot = (int) (Cache.hash(bx, by, bz, 0xE1L) >>> 24) & (SHARED_SLOTS - 1);
		e = SHARED.get(slot);
		if (e != null && e.epoch == epoch && e.ox == ox && e.oy == oy && e.oz == oz) return lastBucket = e;

		scratch.ox = ox; scratch.oy = oy; scratch.oz = oz;
		gatherEmitters(scratch);
		if (!scratch.valid) return lastBucket = scratch;   // touched an unloaded chunk: use it now, never publish it

		final EmitList f = new EmitList();
		f.ox = ox; f.oy = oy; f.oz = oz; f.n = scratch.n; f.epoch = epoch; f.valid = true;
		f.d = scratch.n == 0 ? EMPTY_D : Arrays.copyOf(scratch.d, scratch.n * 6);
		SHARED.set(slot, f);                               // volatile publish: readers see a fully built list
		return lastBucket = f;
	}

	/** Falloff shape: 1.0 = linear, 2.0 = squared (gradual, closer to real light). Only 1.0 and 2.0 are supported. */
	static final boolean FALLOFF_SQUARED = true;

	/** t = distance / LIGHT_R in [0, 1). Returns 1 at the emitter, 0 at the edge of its reach. */
	private static double falloff(double t) {
		final double u = 1.0 - t;
		return FALLOFF_SQUARED ? u * u : u;
	}

	private void sumEmitters(EmitList e, double qx, double qy, double qz) {
		final double[] d = e.d;
		final double R2 = (double) LIGHT_R * LIGHT_R, invR = 1.0 / LIGHT_R;
		double sr = 0, sg = 0, sb = 0;
		for (int i = 0, end = e.n * 6; i < end; i += 6) {
			final double dx = d[i] - qx, dy = d[i + 1] - qy, dz = d[i + 2] - qz;
			final double q = dx * dx + dy * dy + dz * dz;
			if (q >= R2) continue;
			final double w = falloff(Math.sqrt(q) * invR);
			sr += w * d[i + 3]; sg += w * d[i + 4]; sb += w * d[i + 5];
		}
		final double peak = Math.max(sr, Math.max(sg, sb));
		if (peak > BLOCK_LIGHT_MAX) { final double k = BLOCK_LIGHT_MAX / peak; sr *= k; sg *= k; sb *= k; }
		blR = sr; blG = sg; blB = sb;
	}

	private void unpackLight(int v) {
		final double u = BLOCK_LIGHT_MAX / 1023.0;
		blR = (v & 1023) * u; blG = ((v >> 10) & 1023) * u; blB = ((v >> 20) & 1023) * u;
	}

	private void storeLight(int slot, long key) {
		if (lightProvisional) return;
		final double inv = 1023.0 / BLOCK_LIGHT_MAX;
		lVal[slot] = (int) Math.round(blR * inv) | (int) Math.round(blG * inv) << 10 | (int) Math.round(blB * inv) << 20;
		lKey[slot] = key;
	}

	private void blockLightFace(double hx, double hy, double hz, byte axis, byte sign, long fx, long fy, long fz, double t, boolean emitter) {
		blR = blG = blB = 0;
		// Downward faces sample from the middle of their own block (fy - 1), so the underside gets the same light as the sides.
		final boolean bottom = axis == 1 && sign > 0 && !emitter;
		final long ey = bottom ? fy - 1 : fy;
		if (t >= LIGHT_NEAR) { // far: cached 2- or 4-block cells, sampled at the cell centre
			final int s = t < LIGHT_FAR ? 1 : 2, half = (1 << s) >> 1;
			final long qx = fx >> s, qy = ey >> s, qz = fz >> s, ox = qx << s, oy = qy << s, oz = qz << s;
			final EmitList e = emittersFor(ox + half, oy + half, oz + half);
			lightProvisional = !e.valid;
			if (e.n == 0) return;
			final long key = Cache.hash(qx, qy, qz, 0x100L + s);
			final int slot = (int) (key >>> 20) & (LCACHE - 1);
			if (lKey[slot] == key) { unpackLight(lVal[slot]); return; }
			sumEmitters(e, ox - e.ox + half, oy - e.oy + half, oz - e.oz + half);
			storeLight(slot, key);
			return;
		}
		final EmitList e = emittersFor(fx, ey, fz); // the sample always lies inside this voxel
		lightProvisional = !e.valid;
		if (e.n == 0) return;
		int G = Nexus.blockLightDensity;
		final double fp = t * Math.max(xScale, yScale);
		while (G > 1 && G * fp * TEXEL_LOD > 1.0) G >>= 1;
		final long cu, cv, nw;
		final double px, py, pz;
		final double off = sign * TEXEL_OFFSET;
		switch (axis) {
			case 0:
				cu = cellIdx(pby, hy, G); cv = cellIdx(pbz, hz, G); nw = fx;
				px = (fx + (sign < 0 ? 1 : 0) - pbx) + off; py = cellCentre(cu, pby, G); pz = cellCentre(cv, pbz, G);
				break;
			case 1:
				cu = cellIdx(pbx, hx, G); cv = cellIdx(pbz, hz, G); nw = fy;
				px = cellCentre(cu, pbx, G); pz = cellCentre(cv, pbz, G);
				py = bottom ? (ey + 0.5 - pby) : (fy + (sign < 0 ? 1 : 0) - pby) + off;
				break;
			default:
				cu = cellIdx(pbx, hx, G); cv = cellIdx(pby, hy, G); nw = fz;
				px = cellCentre(cu, pbx, G); py = cellCentre(cv, pby, G); pz = (fz + (sign < 0 ? 1 : 0) - pbz) + off;
		}
		final long key = Cache.hash(cu, cv, nw, ((long) G << 4) ^ (axis << 1) ^ (sign > 0 ? 1L : 0L) ^ 0x4000L);
		final int slot = (int) (key >>> 20) & (LCACHE - 1);
		if (lKey[slot] == key) { unpackLight(lVal[slot]); return; }
		sumEmitters(e, (pbx - e.ox) + px, (pby - e.oy) + py, (pbz - e.oz) + pz);
		storeLight(slot, key);
	}

	/** Light at the centre of a voxel (used for particles). */
	private void blockLightVoxel(long bx, long by, long bz) {
		blR = blG = blB = 0;
		final EmitList e = emittersFor(bx, by, bz);
		lightProvisional = !e.valid;
		if (e.n == 0) return;
		sumEmitters(e, bx - e.ox + 0.5, by - e.oy + 0.5, bz - e.oz + 0.5);
	}
}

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
		if (!Nexus.sprint || below == AIR || moved < 1e-4) {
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
		final boolean gpuLit = GpuTracer.partLitN == count;
		final int[] litCols = GpuTracer.partLit;
		if (lr != null && !gpuLit) lr.beginParticleLight();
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
			if (gpuLit) col = litCols[i];
			else if (lr != null) col = lr.litParticle(col, oX + (long) Math.floor(pX[i]), oY + (long) Math.floor(pY[i]), oZ + (long) Math.floor(pZ[i]), d);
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

final class CaveFog {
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
	private static final ExecutorService pool = Executors.newFixedThreadPool(Math.clamp(THREADS / 2, 1, 4),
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

final class Fog {
	double r, g, b, dens; // result of the last at()
	// rgb + density: none, moss, snow, obsidian, crystal, basalt (indexed by CB_*)
	private static final double[][] CAVE = {
			{ .03, .04, .06, 2.4 }, { .10, .34, .14, 2.0 }, { .45, .65, .90, 1.6 }, { .17, .06, .28, 2.4 }, { .03, .04, .06, 2.4 }, { .10, .08, .07, 2.8 } };
	private static final int[] ASC = { CB_MOSS, CB_SNOW, CB_BASALT, CB_OBSIDIAN, CB_CRYSTAL }; // ascending priority
	private double sr, sg, sb, sd;
	private final double[] caveBlend = new double[4];
	// Per-renderer cache of biome-noise lattice samples. Interpolation keeps the
	// tint continuous while avoiding a full noise evaluation for every pixel.
	private static final int BIOME_CACHE_SIZE = 4096;
	private final long[] biomeX = new long[BIOME_CACHE_SIZE], biomeZ = new long[BIOME_CACHE_SIZE];
	private final double[] biomeNoise = new double[BIOME_CACHE_SIZE];
	private final boolean[] biomeUsed = new boolean[BIOME_CACHE_SIZE];

	/** Cached lattice samples plus bilinear interpolation: smooth across cells, cheap per pixel. */
	private double biomeSample(long gx, long gz) {
		long h = gx * 0x9E3779B97F4A7C15L ^ Long.rotateLeft(gz * 0xC2B2AE3D27D4EB4FL, 29);
		int i = Long.hashCode(h) & (BIOME_CACHE_SIZE - 1);
		if (biomeUsed[i] && biomeX[i] == gx && biomeZ[i] == gz)
			return biomeNoise[i];
		double v = Nexus.biomeVal(gx * 16.0, gz * 16.0);
		biomeUsed[i] = true; biomeX[i] = gx; biomeZ[i] = gz; biomeNoise[i] = v;
		return v;
	}

	private void surface(long bx, double ox, long bz, double oz) {
		double fox = Math.floor(ox), foz = Math.floor(oz);
		long ix = bx + (long) fox, iz = bz + (long) foz;
		long gx = Math.floorDiv(ix, 16L), gz = Math.floorDiv(iz, 16L);
		double fx = ((ix - gx * 16) + (ox - fox)) / 16.0, fz = ((iz - gz * 16) + (oz - foz)) / 16.0;
		fx = fx * fx * (3 - 2 * fx);
		fz = fz * fz * (3 - 2 * fz);
		double a = biomeSample(gx, gz), b = biomeSample(gx + 1, gz);
		double c = biomeSample(gx, gz + 1), d = biomeSample(gx + 1, gz + 1);
		double v = (a + (b - a) * fx) + ((c + (d - c) * fx) - (a + (b - a) * fx)) * fz;
		double dry = 1 - smoothstep(0.55, 0.75, v);
		double ice = smoothstep(1.75, 1.95, v);
		double snow = smoothstep(1.3, 1.5, v) * (1 - ice);
		double plain = Math.max(0, 1 - dry - snow - ice);
		sr = dry * .85 + plain * Nexus.red   + snow * .82 + ice * .55;
		sg = dry * .72 + plain * Nexus.green + snow * .90 + ice * .82;
		sb = dry * .48 + plain * Nexus.blue  + snow * .97 + ice;
		sd = dry + plain + snow * 1.3 + ice * 1.7;
	}

	private double[] cave(long bx, double ox, long by, double oy, long bz, double oz) {
		return CaveFog.sample(bx, ox, by, oy, bz, oz, caveBlend);
	}

	private static final ThreadLocal<double[]> CAVE_TMP = ThreadLocal.withInitial(() -> new double[4]);

	/** Fog colour + density of cave voxel (x,y,z). Pure, so any thread may call it. */
	static void caveNode(long x, long y, long z, float[] dst, int o) {
		final double[] c = CAVE_TMP.get();
		System.arraycopy(CAVE[0], 0, c, 0, 4);
		for (int b : ASC) {
			final double w = Nexus.zone(b, x, y, z);
			if (w > 0) for (int j = 0; j < 4; j++) c[j] += (CAVE[b][j] - c[j]) * w;
		}
		final int basin = Nexus.basinFogBiome(x, y, z);
		if (basin != CB_NONE) {
			final double w = Nexus.basinFogWeight(x, y, z);
			for (int j = 0; j < 4; j++) c[j] += (CAVE[basin][j] - c[j]) * w;
		}
		for (int j = 0; j < 4; j++) dst[o + j] = (float) c[j];
	}

	/** Fog colour and density at block (bx,by,bz) plus an offset (ox,oy,oz) that may stray outside 0..1. */
	void at(long bx, double ox, long by, double oy, long bz, double oz) {
		surface(bx, ox, bz, oz);
		r = sr * Render.fLR; g = sg * Render.fLG; b = sb * Render.fLB; dens = sd;
		double c = Render.cave;
		if (c > 0.002) {
			double[] k = cave(bx, ox, by, oy, bz, oz);
			r += (k[0] - r) * c; g += (k[1] - g) * c; b += (k[2] - b) * c; dens += (k[3] - dens) * c;
		}
	}
}

final class Octree implements Cold {
	static final int LEAF = 0x80000000, PACKED = 0xC0000000, PBIT = 0x40000000, PMASK = 0x3FFFFFFF;
	static final long ONES = 0x0101010101010101L;
	static final int[] EMPTY_I = new int[0];
	static final long[] EMPTY_L = new long[0];
	private static final int[] OFF = { 0, 1, 64, 65, 4096, 4097, 4160, 4161 };
	private static final int[] P_BLOCK = new int[8], P_ENTRY = new int[8]; // main-thread edits only
	private static final Octree[] UNIFORM = new Octree[256];
	private static final ThreadLocal<Octree> SCRATCH = ThreadLocal.withInitial(() -> new Octree(2048));
	private static final ThreadLocal<int[][]> SC = ThreadLocal.withInitial(() -> new int[7][8]);
	volatile byte[] blob;
	static {
		for (int i = 0; i < 256; i++) {
			Octree o = new Octree(0);
			o.root = LEAF | i;
			o.shared = true;
			UNIFORM[i] = o;
		}
	}

	static final class Path {
		final int[] blk = new int[7];
		int px, py, pz, minL = 99; // 99 = nothing cached
		Octree owner;
	}

	int findPath(int x, int y, int z, Path p) {
		final int[] a = n;
		final int[] blk = p.blk;
		int v, lg;
		if (p.owner == this && p.minL <= 6) {
			final int d = (x ^ p.px) | (y ^ p.py) | (z ^ p.pz);
			lg = Math.max(p.minL, 32 - Integer.numberOfLeadingZeros(d)); // smallest cached cube that contains both points
			v = blk[lg];
		} else {
			v = root;
			lg = 6;
		}
		while (v >= 0) {
			blk[lg] = v;
			lg--;
			v = a[v + (((x >> lg) & 1) | (((y >> lg) & 1) << 1) | (((z >> lg) & 1) << 2))];
		}
		p.owner = this; p.px = x; p.py = y; p.pz = z;
		p.minL = lg < 6 ? lg + 1 : 99;
		if ((v & PBIT) != 0)
			return v;
		return lg << 8 | (v & 0xFF);
	}

	int[] n;
	long[] cells = EMPTY_L;
	int root = LEAF; // LEAF = all air
	int top, free = -1, ctop, cfree = -1;
	boolean shared;  // immutable shared uniform chunk: copy() before editing
	int ver; private java.lang.ref.SoftReference<Octree> froze; private int frozeVer = -1;

	Octree(int cap) { n = cap == 0 ? EMPTY_I : new int[cap]; }

	static Octree uniform(int id) { return UNIFORM[id & 0xFF]; }

	boolean isEmpty() { return root == LEAF; }

	int memoryBytes() { return n.length * 4 + cells.length * 8 + 48; }

	/** Fresh editable copy of a shared uniform chunk. */
	Octree copy() {
		Octree o = new Octree(64);
		o.root = root;
		return o;
	}

	interface GlowSink { void accept(int id, long x0, long y0, long z0, long x1, long y1, long z1); }

	/** Reports every emitting leaf cube / packed voxel inside the inclusive world box, clipped to it. */
	void forEachGlow(long bx, long by, long bz, long cx0, long cy0, long cz0, long cx1, long cy1, long cz1, GlowSink sink) {
		glowWalk(root, 0, 0, 0, 64, Nexus.GLOW, bx, by, bz, cx0, cy0, cz0, cx1, cy1, cz1, sink);
	}

	private void glowWalk(int v, int x, int y, int z, int size, float[] glow, long bx, long by, long bz,
						  long cx0, long cy0, long cz0, long cx1, long cy1, long cz1, GlowSink sink) {
		final long wx = bx + x, wy = by + y, wz = bz + z;
		if (wx > cx1 || wx + size - 1 < cx0 || wy > cy1 || wy + size - 1 < cy0 || wz > cz1 || wz + size - 1 < cz0) return;
		if (v < 0) {
			if ((v & PBIT) != 0) {
				long p = cells[v & PMASK];
				for (int i = 0; i < 8; i++) {
					int id = (int) (p >>> (i << 3)) & 0xFF;
					if (id >= glow.length || glow[id] <= 0) continue;
					long vx = wx + (i & 1), vy = wy + ((i >> 1) & 1), vz = wz + ((i >> 2) & 1);
					if (vx >= cx0 && vx <= cx1 && vy >= cy0 && vy <= cy1 && vz >= cz0 && vz <= cz1)
						sink.accept(id, vx, vy, vz, vx, vy, vz);
				}
				return;
			}
			int id = v & 0xFF;
			if (id < glow.length && glow[id] > 0)
				sink.accept(id, Math.max(wx, cx0), Math.max(wy, cy0), Math.max(wz, cz0),
						Math.min(wx + size - 1, cx1), Math.min(wy + size - 1, cy1), Math.min(wz + size - 1, cz1));
			return;
		}
		final int h = size >> 1;
		for (int i = 0; i < 8; i++)
			glowWalk(n[v + i], x + ((i & 1) != 0 ? h : 0), y + ((i & 2) != 0 ? h : 0), z + ((i & 4) != 0 ? h : 0), h,
					glow, bx, by, bz, cx0, cy0, cz0, cx1, cy1, cz1, sink);
	}

	/** Drop spare capacity (call when a chunk goes to cold storage). */
	void compact() {
		if (top < n.length) n = Arrays.copyOf(n, top);
		if (ctop < cells.length) cells = ctop == 0 ? EMPTY_L : Arrays.copyOf(cells, ctop);
	}

	void reset() {
		root = LEAF; top = 0; free = -1; ctop = 0; cfree = -1;
	}

	/** Plain copy for a worker thread. Unlike frozen(), nothing is cached, so no memory is retained. */
	Octree snapshot() {
		if (shared) return this;
		Octree o = new Octree(0);
		o.root = root; o.top = top; o.ctop = ctop;
		o.n = Arrays.copyOf(n, top);
		o.cells = ctop == 0 ? EMPTY_L : Arrays.copyOf(cells, ctop);
		return o;
	}

	/** Block at local coordinates (0..63). */
	byte get(byte x, byte y, byte z) {
		int v = root, sh = 6;
		final int[] a = n;
		while (v >= 0) {
			sh--;
			v = a[v + (((x >> sh) & 1) | (((y >> sh) & 1) << 1) | (((z >> sh) & 1) << 2))];
		}
		if ((v & PBIT) != 0)
			return (byte) (cells[v & PMASK] >>> (((x & 1) | ((y & 1) << 1) | ((z & 1) << 2)) << 3));
		return (byte) v;
	}

	/**
	 * Uniform cube containing the voxel: returns (log2 size << 8 | id) (>= 0),
	 * or the raw PACKED entry (< 0) when the voxel lies in a mixed 2x2x2 cell.
	 */
	int find(int x, int y, int z) {
		int v = root, lg = 6;
		final int[] a = n;
		while (v >= 0) {
			lg--;
			v = a[v + (((x >> lg) & 1) | (((y >> lg) & 1) << 1) | (((z >> lg) & 1) << 2))];
		}
		if ((v & PBIT) != 0)
			return v;
		return lg << 8 | (v & 0xFF);
	}

	private int alloc(int v) {
		int b;
		if (free >= 0) {
			b = free;
			free = n[b];
		} else {
			b = top;
			top += 8;
			if (top > n.length)
				n = Arrays.copyOf(n, Math.max(64, n.length * 2));
		}
		Arrays.fill(n, b, b + 8, v);
		return b;
	}

	private void release(int b) {
		n[b] = free;
		free = b;
	}

	private int allocCell(long v) {
		int i;
		if (cfree >= 0) {
			i = cfree;
			cfree = (int) cells[i];
		} else {
			i = ctop++;
			if (i >= cells.length)
				cells = Arrays.copyOf(cells, Math.max(16, cells.length * 2));
		}
		cells[i] = v;
		return i;
	}

	private void releaseCell(int i) {
		cells[i] = cfree;
		cfree = i;
	}

	/** Drops the cached frozen copy and encoded blob. They are rebuilt on the next save. */
	void dropCaches() {
		froze = null;
		frozeVer = -1;
		if (!shared) blob = null;
	}

	boolean set(int x, int y, int z, byte b) {
		if (!setImpl(x, y, z, b)) return false;
		ver++;
		return true;
	}

	private boolean setImpl(int x, int y, int z, byte b) {
		final int id = b & 0xFF, lv = LEAF | id;
		if (root < 0) {
			if (root == lv) return false;
			root = alloc(root);
		}
		int node = root, entry = -1, d = 0, sh = 5;
		for (;;) {
			P_BLOCK[d] = node;
			P_ENTRY[d] = entry;
			d++;
			int idx = node + (((x >> sh) & 1) | (((y >> sh) & 1) << 1) | (((z >> sh) & 1) << 2));
			int v = n[idx];
			if (v >= 0) {
				node = v; entry = idx; sh--;
				continue;
			}
			int sub = ((x & 1) | ((y & 1) << 1) | ((z & 1) << 2)) << 3;
			if ((v & PBIT) != 0) { // edit inside a packed cell
				int ci = v & PMASK;
				long old = cells[ci];
				if (((old >>> sub) & 0xFF) == id) return false;
				long nv = (old & ~(0xFFL << sub)) | ((long) id << sub);
				if (nv != (nv & 0xFF) * ONES) {
					cells[ci] = nv;
					return true;
				}
				releaseCell(ci); // became uniform again
				n[idx] = LEAF | (int) (nv & 0xFF);
				break;
			}
			if (v == lv) return false;
			if (sh == 1) { // uniform 2x2x2 leaf -> packed cell
				long base = (long) (v & 0xFF) * ONES;
				long nv = (base & ~(0xFFL << sub)) | ((long) id << sub);
				n[idx] = PACKED | allocCell(nv);
				return true;
			}
			int c = alloc(v);
			n[idx] = c;
			node = c; entry = idx; sh--;
		}
		for (int i = d - 1; i >= 0; i--) { // merge uniform blocks back into leaves
			int blk = P_BLOCK[i], f = n[blk];
			if (f >= 0 || (f & PBIT) != 0)
				break;
			boolean same = true;
			for (int k = 1; k < 8; k++)
				if (n[blk + k] != f) { same = false; break; }
			if (!same)
				break;
			release(blk);
			if (P_ENTRY[i] < 0) root = f; else n[P_ENTRY[i]] = f;
		}
		return true;
	}

	/** Compress a dense chunk (index = x | y<<6 | z<<12). null = entirely air; uniform chunks are shared. */
	static Octree build(byte[] d) {
		Octree s = SCRATCH.get();
		s.reset();
		int r = s.make(d, 0, 0, 0, 6, SC.get());
		Octree res;
		if (r < 0) {
			int id = r & 0xFF;
			res = id == 0 ? null : uniform(id);
		} else {
			res = new Octree(0);
			res.root = r;
			res.n = Arrays.copyOf(s.n, s.top);
			res.cells = s.ctop == 0 ? EMPTY_L : Arrays.copyOf(s.cells, s.ctop);
			res.top = s.top;
			res.ctop = s.ctop;
		}
		if (s.n.length > 65536) s.n = new int[2048];
		if (s.cells.length > 8192) s.cells = EMPTY_L;
		return res;
	}

	private int make(byte[] d, int x, int y, int z, int lg, int[][] sc) {
		if (lg == 1) {
			int base = x | (y << 6) | (z << 12);
			byte f = d[base];
			if (d[base + 1] == f && d[base + 64] == f && d[base + 65] == f && d[base + 4096] == f
					&& d[base + 4097] == f && d[base + 4160] == f && d[base + 4161] == f)
				return LEAF | (f & 0xFF);
			long p = 0;
			for (int i = 0; i < 8; i++)
				p |= (long) (d[base + OFF[i]] & 0xFF) << (i << 3);
			return PACKED | allocCell(p);
		}
		int[] c = sc[lg];
		int h = 1 << (lg - 1);
		for (int i = 0; i < 8; i++)
			c[i] = make(d, x + ((i & 1) != 0 ? h : 0), y + ((i & 2) != 0 ? h : 0), z + ((i & 4) != 0 ? h : 0), lg - 1, sc);
		int f = c[0];
		boolean uni = f < 0 && (f & PBIT) == 0;
		for (int k = 1; k < 8 && uni; k++)
			if (c[k] != f) {
				uni = false;
				break;
			}
		if (uni)
			return f;
		int b = alloc(0);
		System.arraycopy(c, 0, n, b, 8);
		return b;
	}

	/** Expand into a dense array (length 64^3). */
	void toDense(byte[] out) {
		Arrays.fill(out, (byte) 0);
		expand(root, 0, 0, 0, 64, out);
	}

	private void expand(int v, int x, int y, int z, int size, byte[] out) {
		if (v < 0) {
			if ((v & PBIT) != 0) {
				long p = cells[v & PMASK];
				for (int i = 0; i < 8; i++) {
					byte id = (byte) (p >>> (i << 3));
					if (id != 0)
						out[(x + (i & 1)) | ((y + ((i >> 1) & 1)) << 6) | ((z + ((i >> 2) & 1)) << 12)] = id;
				}
				return;
			}
			byte id = (byte) v;
			if (id == 0) return;
			for (int zz = z; zz < z + size; zz++)
				for (int yy = y; yy < y + size; yy++) {
					int b = x | (yy << 6) | (zz << 12);
					Arrays.fill(out, b, b + size, id);
				}
			return;
		}
		int h = size >> 1;
		for (int i = 0; i < 8; i++)
			expand(n[v + i], x + ((i & 1) != 0 ? h : 0), y + ((i & 2) != 0 ? h : 0), z + ((i & 4) != 0 ? h : 0), h, out);
	}

	Octree frozen() {
		if (shared) return this;
		Octree f = froze == null ? null : froze.get();
		if (f != null && frozeVer == ver) return f; // unchanged since last snapshot: reuse
		Octree o = new Octree(0);
		o.root = root;
		o.top = top;
		o.ctop = ctop;
		o.n = Arrays.copyOf(n, top);
		o.cells = ctop == 0 ? EMPTY_L : Arrays.copyOf(cells, ctop);
		froze = new java.lang.ref.SoftReference<>(o);
		frozeVer = ver;
		return o;
	}

	private int glowVer = -1;
	private boolean glowFlag;

	/** True if the chunk may hold an emitting block. Conservative: freed nodes can give a false positive, never a false negative. */
	boolean mayGlow() {
		if (glowVer == ver) return glowFlag;
		boolean f = false;
		if (root < 0) {
			int id = root & 0xFF; f = id < Nexus.GLOW.length && Nexus.GLOW[id] > 0;
		} else {
			int nodeLimit = Math.max(0, Math.min(top, n == null ? 0 : n.length));
			for (int i = 0; i < nodeLimit && !f; i++) {
				int v = n[i];
				if (v >= 0) continue;
				if ((v & PBIT) != 0) {
					int ci = v & PMASK;
					if (cells == null || ci >= cells.length) continue; // ignore stale/corrupt packed-cell references
					long p = cells[ci];
					for (int k = 0; k < 8 && !f; k++) { int id = (int) (p >>> (k << 3)) & 0xFF; f = id < Nexus.GLOW.length && Nexus.GLOW[id] > 0; }
				} else { int id = v & 0xFF; f = id < Nexus.GLOW.length && Nexus.GLOW[id] > 0; }
			}
		}
		glowFlag = f; glowVer = ver;
		return f;
	}
}

final class Cache {
	private static final long TAG = ~0xFFFFFFL; // top 40 bits = key tag, bits 8..23 = generation, low 8 = payload
	private static final long K1 = 0x9E3779B97F4A7C15L, K2 = 0xC2B2AE3D27D4EB4FL, K3 = 0x165667B19E3779F9L, K4 = 0x27D4EB2F165667C5L;

	private final AtomicLongArray t;
	private final int mask;
	/** Written only by the main thread while workers are idle (the Semaphore handoff makes it visible). */
	private int gen = 1;

	Cache(int size) {
		if (size < 1 || (size & (size - 1)) != 0) throw new IllegalArgumentException("Cache size must be a power of two");
		t = new AtomicLongArray(size);
		mask = size - 1;
	}

	static long hash(long a, long b, long c, long d) {
		long h = a * K1;
		h = (h ^ (h >>> 29)) + b * K2;
		h = (h ^ (h >>> 29)) + c * K3;
		h = (h ^ (h >>> 29)) + d * K4;
		h ^= h >>> 32;
		h *= 0xD6E8FEB86659FD93L;
		h ^= h >>> 32;
		return h;
	}

	/** Instantly hides every entry. Main thread only, while no render worker is running. */
	void invalidate() {
		if (++gen > 0xFFFF) {
			gen = 1;
			for (int i = 0; i < t.length(); i++) t.lazySet(i, 0L);
		}
	}

	/** Payload 0..255, or -1 on a miss. */
	int get(long h) {
		long e = t.get((int) h & mask);
		return ((e ^ h) & TAG) == 0 && ((int) (e >>> 8) & 0xFFFF) == gen ? (int) (e & 0xFF) : -1;
	}

	void commit(long h, int v, boolean complete) {
		if (!complete) return;
		t.lazySet((int) h & mask, (h & TAG) | ((long) gen << 8) | (v & 0xFFL));
	}
}

final class SplitDecimal implements Comparable<SplitDecimal> {
	private long integerPart;
	private double fractionalPart;

	public SplitDecimal() { }

	public SplitDecimal(double value) {
		if (Double.isNaN(value) || Double.isInfinite(value)) {
			throw new IllegalArgumentException("Cannot split NaN or Infinite values.");
		}
		if (Math.abs(value) >= Long.MAX_VALUE) {
			throw new IllegalArgumentException("Value does not fit the long integer part.");
		}
		setValue(value);
	}

	public SplitDecimal(long integerPart, double fractionalPart) {
		if (Double.isNaN(fractionalPart) || Double.isInfinite(fractionalPart)) {
			throw new IllegalArgumentException("Cannot use NaN or Infinite fractional part.");
		}
		assign(integerPart, fractionalPart);
	}

	/* =================================================================
	 * MUTATORS
	 * ================================================================= */

	/** Sets this to {@code value}. Exact (truncation + subtraction of an integer is lossless). */
	public void setValue(double value) {
		long i = (long) value;
		this.integerPart = i;
		this.fractionalPart = value - i;
	}

	/** Sets this to {@code integerPart + fractionalPart}, normalizing any overflow / sign conflict. */
	public void setValues(long integerPart, double fractionalPart) {
		assign(integerPart, fractionalPart);
	}

	public void set(SplitDecimal other) {
		this.integerPart = other.integerPart;
		this.fractionalPart = other.fractionalPart;
	}

	public long getIntegerPart() { return integerPart; }
	public double getFractionalPart() { return fractionalPart; }
	public double toDouble() { return integerPart + fractionalPart; }

	/* =================================================================
	 * NORMALIZATION
	 * ================================================================= */

	/** General normalization: f may be any finite double. */
	private void assign(long i, double f) {
		if (f >= 1.0 || f <= -1.0) {
			long extra = (long) f;      // truncates toward zero, so |f - extra| < 1
			i += extra;
			f -= extra;
		}
		settle(i, f);
	}

	/** Precondition: |f| < 1. Only fixes a sign conflict between i and f, then stores. */
	private void settle(long i, double f) {
		if (i > 0L) {
			if (f < 0.0) {
				f += 1.0;
				i--;
				if (f >= 1.0) { f = 0.0; i++; }
			}
		} else if (i < 0L) {
			if (f > 0.0) {
				f -= 1.0;
				i++;
				if (f <= -1.0) { f = 0.0; i--; }
			}
		}
		this.integerPart = i;
		this.fractionalPart = f;
	}

	/* =================================================================
	 * ARITHMETIC (zero allocation; all inputs are read into locals before the write,
	 * so destination may alias this or other)
	 * ================================================================= */

	public void add(SplitDecimal other, SplitDecimal destination) {
		long i = this.integerPart + other.integerPart;
		final double x = this.fractionalPart, y = other.fractionalPart;
		double f = x + y;
		if (f >= 1.0)       { f = (x >= y) ? (x - 1.0) + y : (y - 1.0) + x; i++; }
		else if (f <= -1.0) { f = (x <= y) ? (x + 1.0) + y : (y + 1.0) + x; i--; }
		destination.settle(i, f);
	}

	public void subtract(SplitDecimal other, SplitDecimal destination) {
		long i = this.integerPart - other.integerPart;
		final double x = this.fractionalPart, y = -other.fractionalPart;
		double f = x + y;
		if (f >= 1.0)       { f = (x >= y) ? (x - 1.0) + y : (y - 1.0) + x; i++; }
		else if (f <= -1.0) { f = (x <= y) ? (x + 1.0) + y : (y + 1.0) + x; i--; }
		destination.settle(i, f);
	}

	public void negate(SplitDecimal destination) {
		destination.integerPart = -this.integerPart;
		destination.fractionalPart = -this.fractionalPart;
	}

	@Override
	public int compareTo(SplitDecimal o) {
		if (integerPart != o.integerPart) return integerPart < o.integerPart ? -1 : 1;
		return Double.compare(fractionalPart, o.fractionalPart);
	}

	@Override
	public boolean equals(Object o) {
		if (this == o) return true;
		if (!(o instanceof SplitDecimal that)) return false;
		return integerPart == that.integerPart && fractionalPart == that.fractionalPart;
	}

	@Override
	public int hashCode() {
		int h = Long.hashCode(integerPart);
		return 31 * h + (fractionalPart == 0.0 ? 0 : Double.hashCode(fractionalPart));
	}

	@Override
	public String toString() {
		if (fractionalPart == 0.0) return Long.toString(integerPart);
		String frac = BigDecimal.valueOf(Math.abs(fractionalPart)).stripTrailingZeros().toPlainString(); // "0.xxx"
		StringBuilder sb = new StringBuilder(frac.length() + 20);
		if (integerPart == 0L && fractionalPart < 0.0) sb.append('-');   // "-0" has no long representation
		sb.append(integerPart).append(frac, 1, frac.length());           // frac.substring(1) == ".xxx"
		return sb.toString();
	}

	public static String fmt3(SplitDecimal value, boolean negate) {
		final long i = value.integerPart;
		final double f = value.fractionalPart;
		final boolean negative = (i < 0 || (i == 0 && f < 0.0)) ^ negate;
		final String digits = Long.toString(i);
		final int start = digits.charAt(0) == '-' ? 1 : 0;
		final int integerLength = digits.length() - start;
		final int milli = (int) (Math.abs(f) * 1000.0);

		// The HUD calls this frequently; build the final string directly instead of
		// allocating substring/fraction strings on every coordinate update.
		if (i == 0L && milli == 0) return "0";
		StringBuilder result = new StringBuilder(integerLength + 8);
		if (negative) result.append('-');

		// Scientific notation for integer magnitudes with 11 or more digits.
		if (integerLength > 10) {
			result.append(digits.charAt(start));
			int end = digits.length();
			while (end > start + 1 && digits.charAt(end - 1) == '0') end--;
			if (end > start + 1) {
				result.append('.');
				result.append(digits, start + 1, end);
			}
			result.append('E').append(integerLength - 1);
			return result.toString();
		}

		result.append(digits, start, digits.length());
		if (milli != 0) {
			result.append('.');
			if (milli < 100) result.append('0');
			if (milli < 10) result.append('0');
			result.append(milli);
			while (result.charAt(result.length() - 1) == '0') result.setLength(result.length() - 1);
		}
		return result.toString();
	}
}

final class Activator {
	private Activator() {}

	// ======================= permanent upgrades =======================
	static final int MAX_HEART_CLAIMS = 10, HASTE_MAX = 10;
	static final double HASTE_PER_LEVEL = 0.10;
	/** With haste, any block that would take this long or less breaks instantly. */
	static final double INSTANT_BREAK_SECONDS = 0.2 + 1e-9;
	static volatile int bonusHealth, hasteLevel;

	static int maxHealth() { return MAX_HEALTH + bonusHealth; }

	static double hasteMultiplier() { return 1.0 + HASTE_PER_LEVEL * hasteLevel; }

	static void setUpgrades(int hearts, int haste) {
		bonusHealth = Math.clamp(hearts, 0, MAX_HEART_CLAIMS);
		hasteLevel = Math.clamp(haste, 0, HASTE_MAX);
	}

	/** Called from breakSeconds(): haste makes the quickest blocks instant. */
	static double adjustBreakSeconds(double s) {
		return hasteLevel > 0 && s <= INSTANT_BREAK_SECONDS ? 0.001 : s;
	}

	// ======================= items =======================
	static boolean isItem(byte id) { return id >= HEART_CRYSTAL && id <= MINOR_REGEN_CRYSTAL; }

	static void registerNames() {
		Nexus.NAMES[ACTIVATOR] = "Activator";
		Nexus.NAMES[HEART_CRYSTAL] = "Heart Crystal";
		Nexus.NAMES[REGEN_CRYSTAL] = "Regeneration Crystal";
		Nexus.NAMES[HASTE_CRYSTAL] = "Haste Crystal";
		Nexus.NAMES[MINOR_REGEN_CRYSTAL] = "Minor Regeneration Crystal";
	}

	/** Right click while holding an item. Returns true if the click was consumed (so nothing gets placed). */
	static boolean useHeld() {
		final byte id = hotbar[heldBlock];
		if (!isItem(id) || dead) return false;
		if (use(id) && survival) consumeHeld();
		return true;
	}

	private static boolean use(byte id) {
		switch (id) {
			case HEART_CRYSTAL:
				if (bonusHealth >= MAX_HEART_CLAIMS) { say("Extra health limit reached (" + MAX_HEART_CLAIMS + "/" + MAX_HEART_CLAIMS + ")"); return false; }
				bonusHealth++;
				health = Math.min(maxHealth(), health + 1);
				say("+1 max health (now " + maxHealth() + ")");
				return true;
			case REGEN_CRYSTAL:
				if (health >= maxHealth()) { say("Already at full health"); return false; }
				health = maxHealth();
				say("Fully healed");
				return true;
			case MINOR_REGEN_CRYSTAL:
				if (health >= maxHealth()) { say("Already at full health"); return false; }
				health = Math.min(maxHealth(), health + 1);
				say("+1 health");
				return true;
			case HASTE_CRYSTAL:
				if (hasteLevel >= HASTE_MAX) { say("Haste limit reached (+" + Math.round(HASTE_MAX * HASTE_PER_LEVEL * 100) + "%)"); return false; }
				hasteLevel++;
				say("Mining speed +" + Math.round(hasteLevel * HASTE_PER_LEVEL * 100) + "%");
				return true;
			default:
				return false;
		}
	}

	// ======================= textures =======================
	private static final String[] HEART = {
			"................",
			"................",
			"..XXXX....XXXX..",
			".XXXXXX..XXXXXX.",
			".XXXXXXXXXXXXXX.",
			".XXXXXXXXXXXXXX.",
			".XXXXXXXXXXXXXX.",
			".XXXXXXXXXXXXXX.",
			"..XXXXXXXXXXXX..",
			"...XXXXXXXXXX...",
			"....XXXXXXXX....",
			".....XXXXXX.....",
			"......XXXX......",
			".......XX.......",
			"................",
			"................" };

	private static boolean heartPx(int x, int y) {
		return x >= 0 && x < 16 && y >= 0 && y < 16 && HEART[y].charAt(x) == 'X';
	}

	/** Fills all 48 atlas rows (top / side / bottom) of an activator or item id. Called from textures(). */
	static void paintTexture(byte type, int[] atlas) {
		final int base = type * 768;
		for (byte y = 0; y < 48; y++)
			for (byte x = 0; x < 16; x++)
				atlas[base + x + y * 16] = texel(type, x, (byte) (y & 15));
	}

	private static int texel(byte type, byte x, byte y) {
		switch (type) {
			case ACTIVATOR: { // plain white XOR
				int v = (x ^ y) * 16 + 1;
				return 0xFF000000 | v << 16 | v << 8 | v;
			}
			case HEART_CRYSTAL: {
				if (!heartPx(x, y)) return 0;
				if (!heartPx(x - 1, y) || !heartPx(x + 1, y) || !heartPx(x, y - 1) || !heartPx(x, y + 1)) return 0xFF8A0B1E;
				if (x >= 2 && x <= 4 && y >= 2 && y <= 4) return 0xFFFF9AAA;
				return 0xFFE0203A;
			}
			default: {
				double d = Math.hypot(x - 7.5, y - 7.5);
				if (d > 7.9) return 0;
				boolean edge = d > 7.2 || (d >= 4.5 && d < 5.3);
				return switch (type) {
					case REGEN_CRYSTAL -> {
						if (d >= 4.5) yield edge ? 0xFF9E101F : 0xFFE0283A;
						yield d < 2.8 ? 0xFF63F281 : 0xFF25B842;
					}
					case MINOR_REGEN_CRYSTAL -> {
						if (d >= 4.5) yield edge ? 0xFF750E19 : 0xFFB52D3B;
						yield d < 2.8 ? 0xFFBFBFBF : 0xFF7F7F7F;
					}
					default -> {
						if (d < 4.5) yield 0;
						yield edge ? 0xFFB88A00 : 0xFFFFD21C;
					}
				};
			}
		}
	}

	// ======================= structure geometry =======================
	private static boolean loaded(long x, long y, long z) {
		return world.chunk(x >> SHIFT, y >> SHIFT, z >> SHIFT) != World.UNLOADED;
	}

	/** Relative to the interior centre: the 4 glass walls (3x3 each) and the top/bottom log layers (3x3 each). */
	private static boolean inShell(int rx, int ry, int rz) {
		int ax = Math.abs(rx), ay = Math.abs(ry), az = Math.abs(rz);
		if (ax > 2 || ay > 2 || az > 2) return false;
		if (ay == 2) return ax <= 1 && az <= 1;
		return ax == 2 && az <= 1 || az == 2 && ax <= 1;
	}

	private static byte shellBlock(int ry) { return Math.abs(ry) == 2 ? OAK_LOG : GLASS; }

	private static boolean structureAt(long cx, long cy, long cz) {
		for (int ry = -2; ry <= 2; ry++)
			for (int rx = -2; rx <= 2; rx++)
				for (int rz = -2; rz <= 2; rz++)
					if (inShell(rx, ry, rz) && getBlock(cx + rx, cy + ry, cz + rz) != shellBlock(ry))
						return false;
		return true;
	}

	/** Scans +-3 blocks around the activator for a complete structure that it touches. Returns the interior centre. */
	static long[] findStructure(long ax, long ay, long az) {
		for (int rx = -3; rx <= 3; rx++)
			for (int ry = -3; ry <= 3; ry++)
				for (int rz = -3; rz <= 3; rz++) {
					// (rx,ry,rz) = activator position relative to the candidate centre
					if (Math.abs(rx) <= 1 && Math.abs(ry) <= 1 && Math.abs(rz) <= 1) continue; // inside the interior
					if (inShell(rx, ry, rz)) continue;
					boolean touches = inShell(rx + 1, ry, rz) || inShell(rx - 1, ry, rz) || inShell(rx, ry + 1, rz)
							|| inShell(rx, ry - 1, rz) || inShell(rx, ry, rz + 1) || inShell(rx, ry, rz - 1);
					if (!touches) continue;
					long cx = ax - rx, cy = ay - ry, cz = az - rz;
					if (structureAt(cx, cy, cz)) return new long[] { cx, cy, cz };
				}
		return null;
	}

	// ======================= condensing =======================
	/** 3x3x3: coal corners, gold centre; iron on the top/bottom edge-middles, copper everywhere else (or swapped). */
	private static boolean cubeAt(long cx, long cy, long cz) {
		byte a = AIR, b = AIR;
		for (int x = -1; x <= 1; x++)
			for (int y = -1; y <= 1; y++)
				for (int z = -1; z <= 1; z++) {
					byte v = getBlock(cx + x, cy + y, cz + z);
					int nz = (x != 0 ? 1 : 0) + (y != 0 ? 1 : 0) + (z != 0 ? 1 : 0);
					if (nz == 3) { if (v != COAL) return false; }
					else if (nz == 0) { if (v != GOLD) return false; }
					else if (nz == 2 && y != 0) { if (a == AIR) a = v; else if (v != a) return false; }
					else { if (b == AIR) b = v; else if (v != b) return false; }
				}
		return (a == IRON && b == COPPER) || (a == COPPER && b == IRON);
	}

	/** Right click (empty hand) on any block of a finished cube turns it into one activator. */
	static boolean condenseAt(long hx, long hy, long hz) {
		for (int dx = -1; dx <= 1; dx++)
			for (int dy = -1; dy <= 1; dy++)
				for (int dz = -1; dz <= 1; dz++) {
					long cx = hx + dx, cy = hy + dy, cz = hz + dz;
					if (!cubeAt(cx, cy, cz)) continue;
					for (int x = -1; x <= 1; x++)
						for (int y = -1; y <= 1; y++)
							for (int z = -1; z <= 1; z++)
								setBlock(cx + x, cy + y, cz + z, x == 0 && y == 0 && z == 0 ? ACTIVATOR : AIR);
					block(ACTIVATOR, 1, cx, cy, cz);
					chunkDirty = true;
					say("Activator condensed");
					return true;
				}
		return false;
	}

	// ======================= crafting =======================
	private static final class Craft {
		final byte[] out = new byte[27];
		byte item = AIR;
		int itemCount;
		String name = "";
	}

	private static int idx(int x, int y, int z) { return x + 3 * y + 9 * z; }

	private static byte[] readInterior(long cx, long cy, long cz) {
		byte[] in = new byte[27];
		for (int x = 0; x < 3; x++)
			for (int y = 0; y < 3; y++)
				for (int z = 0; z < 3; z++) {
					long wx = cx - 1 + x, wy = cy - 1 + y, wz = cz - 1 + z;
					if (!loaded(wx, wy, wz)) return null;
					in[idx(x, y, z)] = getBlock(wx, wy, wz);
				}
		return in;
	}

	private static byte oreToBlock(byte ore) {
		return switch (ore) {
			case COAL_ORE -> COAL;
			case COPPER_ORE -> COPPER;
			case IRON_ORE -> IRON;
			case GOLD_ORE -> GOLD;
			default -> AIR;
		};
	}

	private static void fillCube(byte[] out, byte v) {
		for (byte x = 0; x < 2; x++) for (byte y = 0; y < 2; y++) for (byte z = 0; z < 2; z++) out[idx(x, y, z)] = v;
	}

	// shapes: {a, b, block} on a 3x3 slice; matched in every plane, slice and 90-degree rotation
	private static final int[][] HEART_PAT = { {0,0,RUBY}, {1,1,RUBY}, {2,0,RUBY}, {0,1,RUBY}, {2,1,RUBY}, {1,2,RUBY} };
	private static final int[][] REGEN_PAT = { {1,1,EMERALD}, {1,0,RUBY}, {0,1,RUBY}, {2,1,RUBY}, {1,2,RUBY} };
	private static final int[][] MINOR_PAT = { {1,1,GLASS}, {1,0,BRICKS}, {0,1,BRICKS}, {2,1,BRICKS}, {1,2,BRICKS} };
	private static final int[][] HASTE_PAT = { {0,0,TOPAZ}, {1,0,TOPAZ}, {2,0,TOPAZ}, {0,1,TOPAZ}, {2,1,TOPAZ}, {0,2,TOPAZ}, {1,2,TOPAZ}, {2,2,TOPAZ} };

	private static boolean matches(byte[] in, int n, int[][] pat) {
		if (n != pat.length) return false; // nothing else may be inside
		for (int plane = 0; plane < 3; plane++)
			for (int s = 0; s < 3; s++)
				for (int rot = 0; rot < 4; rot++) {
					boolean ok = true;
					for (int[] p : pat) {
						int a = p[0], b = p[1];
						for (int r = 0; r < rot; r++) { int t = a; a = 2 - b; b = t; }
						int x = plane == 2 ? s : a, y = plane == 0 ? b : plane == 1 ? s : a, z = plane == 0 ? s : b;
						if (in[idx(x, y, z)] != p[2]) { ok = false; break; }
					}
					if (ok) return true;
				}
		return false;
	}

	private static Craft item(byte id, String name) {
		Craft c = new Craft();
		c.item = id; c.itemCount = 1; c.name = name;
		return c;
	}

	private static Craft recipe(byte[] in) {
		int n = 0;
		for (byte b : in) if (b != AIR) n++;
		if (n == 0) return null;

		// 27 sand/coal checkerboard -> 27 dynamite
		if (n == 27) {
			byte p0 = in[0], p1 = in[1];
			if ((p0 == SAND && p1 == COAL) || (p0 == COAL && p1 == SAND)) {
				boolean ok = true;
				for (int x = 0; x < 3 && ok; x++) for (int y = 0; y < 3 && ok; y++) for (int z = 0; z < 3; z++)
					if (in[idx(x, y, z)] != (((x + y + z) & 1) == 0 ? p0 : p1)) {
						ok = false;
						break;
					}
				if (ok) { Craft c = new Craft(); Arrays.fill(c.out, DYNAMITE); c.name = "27 Dynamite"; return c; }
			}
		}
		// 27 dynamite -> 1 nuke
		if (n == 27) {
			boolean ok = true;
			for (byte b : in) {
				if (b != DYNAMITE) {
					ok = false;
					break;
				}
			}
			if (ok) {
				Craft c = new Craft();
				c.out[idx(1, 1, 1)] = NUKE;
				c.name = "Nuke";
				return c;
			}
		}
		// 8 ores (2x2x2) -> 1 block, 27 ores -> 8 blocks
		if (n == 8 || n == 27) {
			byte ore = AIR; boolean same = true;
			int[] min = { 3, 3, 3 }, max = { -1, -1, -1 };
			for (int x = 0; x < 3; x++) for (int y = 0; y < 3; y++) for (int z = 0; z < 3; z++) {
				byte b = in[idx(x, y, z)];
				if (b == AIR) continue;
				if (ore == AIR) ore = b; else if (b != ore) same = false;
				int[] p = { x, y, z };
				for (int k = 0; k < 3; k++) { min[k] = Math.min(min[k], p[k]); max[k] = Math.max(max[k], p[k]); }
			}
			byte res = same ? oreToBlock(ore) : AIR;
			if (res != AIR) {
				Craft c = new Craft();
				if (n == 27) { fillCube(c.out, res); c.name = "8 " + getType(res); return c; }
				if (max[0] - min[0] == 1 && max[1] - min[1] == 1 && max[2] - min[2] == 1) {
					c.out[idx(1, 1, 1)] = res; c.name = "1 " + getType(res); return c;
				}
			}
		}
		// 1 log -> 2x2x2 planks
		if (n == 1) {
			byte log = AIR;
			for (byte b : in) if (b != AIR) log = b;
			byte planks = log == OAK_LOG ? OAK_PLANKS : log == BIRCH_LOG ? BIRCH_PLANKS : AIR;
			if (planks != AIR) { Craft c = new Craft(); fillCube(c.out, planks); c.name = "8 " + getType(planks); return c; }
		}
		if (matches(in, n, HEART_PAT)) return item(HEART_CRYSTAL, "Heart Crystal");
		if (matches(in, n, REGEN_PAT)) return item(REGEN_CRYSTAL, "Regeneration Crystal");
		if (matches(in, n, MINOR_PAT)) return item(MINOR_REGEN_CRYSTAL, "Minor Regeneration Crystal");
		if (matches(in, n, HASTE_PAT)) return item(HASTE_CRYSTAL, "Haste Crystal");
		return null;
	}

	/** Right click on the activator: find the structure, match a recipe, replace the contents with the result. */
	static boolean craftAt(long ax, long ay, long az) {
		long[] c = findStructure(ax, ay, az);
		if (c == null) { say("No structure adjacent to Activator"); return true; }
		byte[] in = readInterior(c[0], c[1], c[2]);
		if (in == null) { say("Crafting area is not fully loaded"); return true; }
		Craft r = recipe(in);
		if (r == null) { say("No recipe matches"); return true; }
		if (survival && r.item != AIR) { // all-or-nothing; creative has every item in its hotbar page already
			long[] add = new long[256];
			add[r.item & 0xFF] = r.itemCount;
			if (commitInventory(new long[256], add)) return true;
		}
		for (int x = 0; x < 3; x++)
			for (int y = 0; y < 3; y++)
				for (int z = 0; z < 3; z++)
					setBlock(c[0] - 1 + x, c[1] - 1 + y, c[2] - 1 + z, r.out[idx(x, y, z)]);
		block(ACTIVATOR, 1, ax, ay, az);
		chunkDirty = true;
		say("Crafted " + r.name);
		return true;
	}

	static boolean onEmptyHandUse(long hx, long hy, long hz) {
		if (getBlock(hx, hy, hz) == ACTIVATOR)
			return handleTeleporter(hx, hy, hz) || craftAt(hx, hy, hz);
		return condenseAt(hx, hy, hz);
	}

	// ======================= teleporters =======================
	/** Registered teleporter, keyed by its activator position. partner == null means it is waiting for a link. */
	private static final class Link {
		final Pos3 pos; Pos3 partner;
		Link(Pos3 pos) { this.pos = pos; }
	}
	private static final LinkedHashMap<Pos3, Link> TELEPORTERS = new LinkedHashMap<>(); // insertion order = oldest first

	/** Reads blocks from the live world, or from the saved (player-edited) chunks if the area is unloaded. One decode per chunk. */
	private static final class Peek {
		private final HashMap<Pos3, Octree> decoded = new HashMap<>(8);
		byte at(long bx, long by, long bz) {
			final long cx = bx >> SHIFT, cy = by >> SHIFT, cz = bz >> SHIFT;
			Octree o = world.chunk(cx, cy, cz);
			if (o == World.UNLOADED) {
				final Pos3 k = new Pos3(cx, cy, cz);
				o = decoded.get(k);
				if (o == null && !decoded.containsKey(k)) {
					final Cold c = savedChunks.get(k);            // never edited => cannot hold a player-built structure
					o = c == null ? null : restore(c);
					decoded.put(k, o);
				}
			}
			return o == null ? AIR : o.get((byte) (bx & MASK), (byte) (by & MASK), (byte) (bz & MASK));
		}
	}

	/** True if a complete teleporter has its activator at (ax, ay, az). Layer 0 = floor (ay + 1), +y is down. */
	private static boolean intact(Peek w, long ax, long ay, long az) {
		if (w.at(ax, ay, az) != ACTIVATOR) return true;
		final long floor = ay + 1;
		for (int dx = -2; dx <= 2; dx++)
			for (int dz = -2; dz <= 2; dz++) {
				final int ex = Math.abs(dx), ez = Math.abs(dz);
				final long bx = ax + dx, bz = az + dz;
				final byte base = w.at(bx, floor, bz), roof = w.at(bx, floor - 3, bz);
				if (ex == 2 && ez == 2) { // pillar: 4 logs, floor level included
					if (base != OAK_LOG || roof != OAK_LOG || w.at(bx, floor - 1, bz) != OAK_LOG || w.at(bx, floor - 2, bz) != OAK_LOG) return true;
				} else if (ex == 2 || ez == 2) { // rim: bricks below, leaves above
					if (base != BRICKS || !isLeaves(roof)) return true;
				} else { // 3x3 interior
					if (roof != GLASS) return true;
					if (ex == 0 && ez == 0) { if (base != EMERALD) return true; }
					else if (ex + ez == 1) { if (base != TOPAZ) return true; }
					else if (base != RHODONITE && base != TANZANITE) return true;
					if (w.at(bx, floor - 2, bz) != AIR) return true;
					if ((ex != 0 || ez != 0) && w.at(bx, floor - 1, bz) != AIR) return true; // centre of level 1 is the activator
				}
			}
		return false;
	}

	/** Right click on an activator. Returns true if it was a teleporter (consumed); false lets crafting handle it. */
	static synchronized boolean handleTeleporter(long ax, long ay, long az) {
		final Pos3 here = new Pos3(ax, ay, az);
		final Peek w = new Peek();
		Link me = TELEPORTERS.get(here);
		if (intact(w, ax, ay, az)) {
			if (me == null) return false;                       // plain crafting activator
			unlinkAndForget(me);
			say("Teleporter damaged - link has been broken");
			return true;
		}
		if (me == null) {                                       // new teleporter: save it and start a link request
			me = new Link(here);
			TELEPORTERS.put(here, me);
			if (pair(me, w)) say("Teleporter saved - build a second one and activate it to link them");
			return true;
		}
		if (me.partner == null) {
			if (pair(me, w)) say("Waiting for a second teleporter to link with");
			return true;
		}
		final Pos3 to = me.partner;
		final Link other = TELEPORTERS.get(to);
		if (other == null || !here.equals(other.partner) || intact(w, to.x(), to.y(), to.z())) {
			TELEPORTERS.remove(to);                             // the far end is gone: it must be rebuilt and activated again
			me.partner = null;
			say("Link has been broken - teleporter at " + posStr(to.x(), to.y(), to.z()) + " is gone. Waiting for a new link");
			return true;
		}
		// Land on a corner tile (rhodonite/tanzanite): topaz would launch the player. Feet = floor - 1.54, exact long math.
		moveTo(new SplitDecimal(to.x() + 1, 0.5), new SplitDecimal(to.y() + 1, -1.54), new SplitDecimal(to.z() + 1, 0.5), false);
		say("Teleported to " + posStr(to.x(), to.y(), to.z()));
		return true;
	}

	/** Links me with the oldest waiting, still-intact teleporter. Stale waiting entries are dropped on the way. */
	private static boolean pair(Link me, Peek w) {
		for (var it = TELEPORTERS.values().iterator(); it.hasNext();) {
			final Link o = it.next();
			if (o == me || o.partner != null) continue;
			if (intact(w, o.pos.x(), o.pos.y(), o.pos.z())) { it.remove(); continue; }
			me.partner = o.pos;
			o.partner = me.pos;
			say("Teleporters linked! Right click the activator to travel");
			return false;
		}
		return true;
	}

	/** Forgets a destroyed teleporter; its partner (if any) goes back to waiting. */
	private static void unlinkAndForget(Link dead) {
		TELEPORTERS.remove(dead.pos);
		if (dead.partner != null) {
			final Link p = TELEPORTERS.get(dead.partner);
			if (p != null && dead.pos.equals(p.partner)) p.partner = null;
		}
	}

	// ---- persistence: 7 longs per teleporter {x, y, z, hasPartner, px, py, pz} ----
	static synchronized long[] snapshotTeleporters() {
		final long[] out = new long[TELEPORTERS.size() * 7];
		int i = 0;
		for (Link l : TELEPORTERS.values()) {
			final Pos3 p = l.partner;
			out[i++] = l.pos.x(); out[i++] = l.pos.y(); out[i++] = l.pos.z();
			out[i++] = p == null ? 0 : 1;
			out[i++] = p == null ? 0 : p.x(); out[i++] = p == null ? 0 : p.y(); out[i++] = p == null ? 0 : p.z();
		}
		return out;
	}

	static synchronized void setTeleporters(long[] d) {
		TELEPORTERS.clear();
		for (int i = 0; i + 6 < d.length; i += 7) {
			final Pos3 p = new Pos3(d[i], d[i + 1], d[i + 2]);
			final Link l = new Link(p);
			if (d[i + 3] != 0) l.partner = new Pos3(d[i + 4], d[i + 5], d[i + 6]);
			TELEPORTERS.put(p, l);
		}
		for (Link l : TELEPORTERS.values()) { // heal asymmetric/corrupt links
			if (l.partner == null) continue;
			final Link o = TELEPORTERS.get(l.partner);
			if (o == null || !l.pos.equals(o.partner)) l.partner = null;
		}
	}

	static synchronized void clearTeleporters() { TELEPORTERS.clear(); }

	static void writeTeleporters(DataOutputStream out, long[] d) throws IOException {
		out.writeInt(TELE_TAG);
		out.writeInt(d.length / 7);
		for (long v : d) out.writeLong(v);
	}

	static long[] readTeleporters(DataInputStream in) throws IOException {
		final int n = in.readInt();
		if (n < 0 || n > 1_000_000) throw new IOException("Invalid teleporter count: " + n);
		final long[] d = new long[n * 7];
		for (int i = 0; i < d.length; i++) d[i] = in.readLong();
		return d;
	}
}
