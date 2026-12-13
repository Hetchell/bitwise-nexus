package bitwise;

import bitwise.noise.Noises;
import bitwise.pekora.Config;
import bitwise.pekora.Gen;
import bitwise.terraingen.Basin;
import bitwise.terraingen.Caves;
import bitwise.terraingen.Pyramid;
import bitwise.terraingen.Terrain;
import static bitwise.terraingen.Caves.*;
import static bitwise.terraingen.Basin.*;

import java.awt.*;
import java.awt.datatransfer.*;
import java.awt.event.*;
import java.awt.image.*;
import java.io.*;
import java.lang.foreign.*;
import java.lang.invoke.MethodHandle;
import java.lang.reflect.Field;
import java.math.BigDecimal;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.text.*;
import java.time.Duration;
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
import bitwise.util.*;


public class Nexus extends JPanel implements KeyListener, MouseListener, MouseMotionListener, FocusListener, MouseWheelListener {
    /**
	 * 
	 */
	private static final long serialVersionUID = 1L;
	static final SplitDecimal x = new SplitDecimal(), y = new SplitDecimal(), z = new SplitDecimal();
    static final SplitDecimal prevX = new SplitDecimal(), prevY = new SplitDecimal(), prevZ = new SplitDecimal();
    static final SplitDecimal viewX = new SplitDecimal(), viewY = new SplitDecimal(), viewZ = new SplitDecimal();
    static final SplitDecimal TMP = new SplitDecimal();
    static final SplitDecimal worldSpawnX = new SplitDecimal(), worldSpawnY = new SplitDecimal(), worldSpawnZ = new SplitDecimal();
    static volatile SplitDecimal[] hudPos = { new SplitDecimal(), new SplitDecimal(), new SplitDecimal() }; // EDT-safe snapshot
    static double velX;
    static double velY;
    static double velZ;
    static double yaw = 0.5;
    static double pitch = -0.2;
    static double fov = 90;
    static double focal = 160;
    static double sinYaw;
    static double sinPitch;
    static double cosYaw;
    static double cosPitch;
    public static double amp = 1;
    static double flight = 0.1;
    static double sensitivity = Math.PI / 1800;
    volatile static boolean vSync = true;
	public static volatile boolean caves = true;
	public static volatile boolean terrain3D = true;
	static volatile boolean degrees;
	static volatile boolean lock;
	static volatile boolean focus;
	static volatile boolean inside;
	static volatile boolean update = true;
	static volatile boolean sprint;
	static volatile boolean fly;
	static volatile boolean fill;
	static volatile boolean display = true;
	static volatile boolean classic = true;
	static volatile boolean xor;
	static volatile boolean sprintRequest;
	static volatile boolean showFPS = true;
	static volatile boolean showXYZ = true;
	static volatile boolean showRot = true;
	static volatile boolean showCyan = true;
	static volatile boolean showMagenta = true;
	static volatile boolean showExtra = true;
	static volatile boolean freezeTime = false;
    static volatile boolean mouseLookArmed = false, worldLoading = false;
    static volatile int mouseButtonsDown = 0;
    static long worldLoadReadyAt = 0L;
    public static byte scale = 1, detail = 1, option, heldBlock, reach = 5;
    public final static int SIZE = 64;
    public final static int SHIFT = 6;
    final static int MASK = 63;
    public final static int VOL = SIZE * SIZE * SIZE;
    public static short dist = 768, radius = 12;
    static int width = 1280, height = 960, resX = 1, resY = 1;
    final static int THREADS = Math.max(1, Runtime.getRuntime().availableProcessors());
    final static int RENDER_THREADS = Math.clamp(THREADS - 2, 1, 8);
    final static int GEN_THREADS = Math.clamp(THREADS / 2, 2, 4);
    static final long NO_POS = Long.MIN_VALUE;
    volatile static long focusTime, hoveredX = NO_POS, hoveredY = NO_POS, hoveredZ = NO_POS, newHoverX = NO_POS, newHoverY = NO_POS, newHoverZ = NO_POS;
    volatile static int dirX, dirY, dirZ, newDirX, newDirY, newDirZ;
    static long activity = System.currentTimeMillis(), time, fps, frames, x0 = NO_POS, y0 = NO_POS, z0 = NO_POS, x1 = NO_POS, y1 = NO_POS, z1 = NO_POS, fpsTime = System.currentTimeMillis();
    public final static byte BLOCK_COUNT = 52;
	static final byte AXIS_X = 0;
	static final byte AXIS_Y = 1;
	static final byte AXIS_Z = 2;
	static final byte CROSS = 28;
	static final byte perlinRes = 127;
    final static int MAGIC = 0x4E585341;    // "NXSA" (3 x 64-bit chunk keys)
    final static int MAGIC_V9 = 0x4E585339; // legacy packed keys
    final static int MAGIC_V8 = 0x4E585338; // legacy
    static final int SPWN_TAG = 0x5350574E, TELE_TAG = 0x54454C50;
    static Pos3 homeKey;
    static final LinkedHashMap<Pos3, Cold> chunkCache = new LinkedHashMap<>();
    static final Map<Pos3, Cold> savedChunks = new HashMap<>();
    static final HashSet<Pos3> jobKeys = new HashSet<>();
    static final Map<Pos3, LongList> pendingWrites = new LinkedHashMap<>();
    static final long[] EMPTY_LONGS = new long[0];
    static final ArrayDeque<GenJob> jobs = new ArrayDeque<>();
    record GenJob(long cx, long cy, long cz, Pos3 key, Future<Octree> future, boolean features, boolean cached, int epoch) {}
    static volatile byte[] hotbar = new byte[]{};
    public static String VERSION = "2.6-beta.2";
    volatile static String hoveredType;
    static Vec3 light = new Vec3(0), sunColor = new Vec3(0), ambColor = new Vec3(0), skyColor = new Vec3(0);
    static final Vec3 SUN_LOW = new Vec3(1, 0.5, 0), SUN_DAY = new Vec3(1), SUN_NIGHT = new Vec3(0.3, 0.3, 0.5);
    static final Vec3 AMB_LOW = new Vec3(0.6, 0.5, 0.5), AMB_DAY = new Vec3(0.5), AMB_NIGHT = new Vec3(0.3, 0.3, 0.5);
    static final Vec3 SKY_LOW = Vec3.rgb(0x463C53), SKY_DAY = Vec3.rgb(0x51BAF7), SKY_NIGHT = new Vec3(0);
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
    static volatile String seed = "";
    private static int createField = 0;
    static volatile int createNameCaret = 0, createNameAnchor = 0;
    static volatile String ampEdit = "1";
    static volatile int ampCaret = 1, ampAnchor = 1;
    static volatile boolean ampEditFocused = false;
    static volatile String frontMessage = "";
    static volatile long lastMenuFrameNs = 0;
    static final String SHARED_WORLDS_DIR = "worlds";
    static volatile int settingsPage = 0; // 0 = General, 1 = Player / Render, 2 = World
    static volatile boolean hideEverything = false, guiEnabled = false, controlsUIEnabled = false;
    static volatile boolean musicEnabled = Config.MUSIC;
    static volatile double soundVolume = 1.0, musicVolume = 0.8;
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
    static int SHADOW_GRID = 8;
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
    static int fovWidth = -1;
    static long lastChunkCleanup;
    static double red = 0.3, green = 0.4, blue = 0.5;
    static volatile boolean toggleFullscreenRequested;
    static final String[] NAMES = new String[BLOCK_COUNT];
    static final Color HOTBAR_BG = new Color(0x33, 0x33, 0x33, 0x7F).darker(), HOTBAR_BORDER = Color.gray.darker();
    static int page;
    static boolean titleIdle;
    static final int MAX_LOAD_PER_PASS = 96;
    static final int MAX_IN_FLIGHT = GEN_THREADS * 12;
    static final long INSTALL_BUDGET_NS = 3_000_000L; // max time per frame spent installing finished chunks
    public final static byte AIR = 0;
    public final static byte GRASS = 1;
    public final static byte DIRT = 2;
    public final static byte STONE = 3;
    public final static byte BRICKS = 4;
    public final static byte OAK_LOG = 5;
    public final static byte LEAVES = 6;
    public final static byte GLASS = 7;
    public final static byte SLATE = 8;
    public final static byte DYNAMITE = 9;
    public final static byte SNOW = 10;
    public final static byte MAGMA = 11;
    public final static byte SAND = 12;
    public final static byte ICE = 13;
    public final static byte TOPAZ = 14;
    public final static byte EMERALD = 15;
    public final static byte RUBY = 16;
    public final static byte SAPPHIRE = 17;
    public final static byte AMETHYST = 18;
    public final static byte COPPER = 19;
    public final static byte IRON_ORE = 20;
    public final static byte COPPER_ORE = 21;
    public final static byte COAL_ORE = 22;
    public final static byte OBSIDIAN = 23;
    public final static byte CLAY = 24;
    public final static byte GRAVEL = 25;
    public final static byte OAK_PLANKS = 26;
    public final static byte IRON = 27;
    public final static byte COAL = 28;
    public final static byte ASH = 29;
    public final static byte CHECKERBOARD = 30;
    public final static byte MOSS = 31;
    public final static byte TANZANITE = 32;
    public final static byte RHODONITE = 33;
    public final static byte BASALT = 34;
    public final static byte MARBLE = 35;
    public final static byte BIRCH_LOG = 36;
    public final static byte BIRCH_PLANKS = 37;
    public final static byte RED_LEAVES = 38;
    public final static byte ORANGE_LEAVES = 39;
    public final static byte YELLOW_LEAVES = 40;
    public final static byte AUTUMN_GRASS = 41;
    public final static byte TILE = 42;
    public final static byte GOLD = 43;
    public final static byte GOLD_ORE = 44;
    public final static byte DIAMOND = 45;
    public final static byte QUARTZ = 46;
    public final static byte ACTIVATOR = 47;
    public final static byte HEART_CRYSTAL = 48;
    public final static byte REGEN_CRYSTAL = 49;
    public final static byte HASTE_CRYSTAL = 50;
    public final static byte MINOR_REGEN_CRYSTAL = 51;
    static volatile int lightQ = 2;   // 0 basic, 1 AO + glow, 2 AO + skylight
    static volatile boolean lanternEnabled = false, blockLightingEnabled = true;
    private long lastBlockLightDensityKey;
    static final String[] LIGHT_NAMES = { "Basic", "AO + Glow", "AO + Skylight" };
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
    private static final ThreadLocal<byte[]> SAVE_DENSE = ThreadLocal.withInitial(() -> new byte[VOL]);
    private static final ThreadLocal<byte[]> SAVE_ENC = ThreadLocal.withInitial(() -> new byte[VOL * 2 + 16]);
    static final byte[][] PAGES = {
            { GRASS, DIRT, STONE, BRICKS, OAK_LOG, LEAVES, GLASS, SLATE, OAK_PLANKS },
            { DYNAMITE, TOPAZ, EMERALD, ICE, TANZANITE, RHODONITE, SNOW, SAND, ASH },
            { BIRCH_LOG, BIRCH_PLANKS, RED_LEAVES, ORANGE_LEAVES, YELLOW_LEAVES, AUTUMN_GRASS, GOLD_ORE, GOLD, TILE },
            { COAL_ORE, COPPER_ORE, IRON_ORE, COAL, COPPER, IRON, MAGMA, OBSIDIAN, MOSS },
            { RUBY, SAPPHIRE, AMETHYST, DIAMOND, QUARTZ, CLAY, GRAVEL, BASALT, MARBLE },
            { CHECKERBOARD, ACTIVATOR, HEART_CRYSTAL, REGEN_CRYSTAL, HASTE_CRYSTAL, MINOR_REGEN_CRYSTAL, AIR, AIR, AIR }, };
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
        NAMES[GOLD_ORE] = "Gold Ore"; NAMES[DIAMOND] = "Diamond"; NAMES[QUARTZ] = "Quartz";
        Activator.registerNames();
    }
    // ======================= SURVIVAL =======================
    static volatile boolean survival = false, createSurvival = false, dead = false, deathConfirm = false, leftDown = false;
    static final int MAX_HEALTH = 5, INV_PAGES = 4, INV_SLOTS = 9, STACK_MAX = 99999;
    static final long DAMAGE_COOLDOWN_MS = 500;
    static final double FALL_SAFE = 10, FALL_EXTRA = 20; // 1 dmg at 10 blocks, +1 per extra 20
    static volatile int health = MAX_HEALTH;
    static long lastDamageMs;
    static double fallDist;
    static volatile int countFontSize = 12;                     // stack-count font (cycled in General Settings)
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
        if (!gamemode.isSurvival() || dead || !leftDown || fill || paused || dialogOpen || mainMenu || hy == NO_POS) { if (breakStage >= 0 || breakProgress != 0) resetBreak(); return; }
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
        if (!gamemode.isSurvival() || dead || pts <= 0) return;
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

    private static void checkDamage(byte below, double vy0, boolean wasStuck) {
        if (!gamemode.isSurvival()) return;
        survivalBreakTick();
        if (dead) { fallDist = 0; return; }
        double dy = diff(y, prevY);                              // +y is down
        if (fly || wasStuck || dy < 0) fallDist = 0; else fallDist += dy;
        if (vy0 > 0 && velY <= 0) {                              // landed this tick
            if (fallDist >= FALL_SAFE) damage(1 + (int) ((fallDist - FALL_SAFE) / FALL_EXTRA));
            fallDist = 0;
        }
        if (below == MAGMA) damage(1);
        long now = System.currentTimeMillis();
        if (!dead && health < Activator.maxHealth() && now - lastDamageMs >= 30_000L) {
            health++;
            lastDamageMs = now; // another point can regenerate after the next 30 damage-free seconds
        }
    }

    static void resetSurvivalState() {
        Activator.setUpgrades(0, 0);
        flashUntil = 0;
        for (int p = 0; p < INV_PAGES; p++) { Arrays.fill(invId[p], AIR); Arrays.fill(invCount[p], 0); }
        health = Activator.maxHealth(); dead = false; deathConfirm = false; page = 0; heldBlock = 0;
        fallDist = 0; lastDamageMs = System.currentTimeMillis(); leftDown = false;
        resetBreak();
    }

    /** Applies the state block of a loaded save. */
    private static void applyState(Gamemode mode, double flightSpeed, int hp, byte[][] ids, int[][] cnt) {
        flashUntil = 0;
        if (flightSpeed > 0 && Double.isFinite(flightSpeed)) {
        	flight = flightSpeed;
        }
        for (int p = 0; p < INV_PAGES; p++) { 
        	System.arraycopy(ids[p], 0, invId[p], 0, INV_SLOTS); System.arraycopy(cnt[p], 0, invCount[p], 0, INV_SLOTS); 
        }
        health = Math.clamp(hp, 0, Activator.maxHealth());
        gamemode = mode;
        dead = mode.isSurvival(); 
        deathConfirm = false; 
        page = 0; heldBlock = 0;
        fallDist = 0; lastDamageMs = System.currentTimeMillis(); leftDown = false;
        resetBreak();
        if (mode.isSurvival()) {
        	fly = false;
        }
    }

    /** Respawn: world spawn -> nearby spot -> random spot (repairSavedSpawnIfBlocked also saves the new spawn). */
    static void respawn() {
        flashUntil = 0;
        flushDirty();
        repairSavedSpawnIfBlocked();
        health = Activator.maxHealth(); dead = false; deathConfirm = false; fallDist = 0; lastDamageMs = System.currentTimeMillis(); fly = false;
        resetBreak();
        moveTo(copyOf(worldSpawnX), copyOf(worldSpawnY), copyOf(worldSpawnZ), true);
        lock = true; mouseLookArmed = false;
        frame.setCursor(hidden);
        center();
    }

    // ---- inventory ----
    static int pageCount() { 
    	return gamemode.isSurvival() ? INV_PAGES : PAGES.length; 
    }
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

    /** Survival fill: costs one held-type block per changed voxel, refunds every block it replaces. */
    private static void fillFromInventory(byte block, long x0, long y0, long z0, long x1, long y1, long z1) {
        long[] need = new long[256], repl = new long[256];
        for (long a = x0; a < x1; a++)
            for (long b = y0; b < y1; b++)
                for (long c = z0; c < z1; c++) {
                    if (isLoaded(a, b, c)) continue;
                    byte cur = getBlock(a, b, c);
                    if (cur == block) continue;
                    if (block != AIR) need[block & 0xFF]++;
                    if (cur != AIR) repl[cur & 0xFF]++;
                }
        if (commitInventory(need, repl)) return;
        fill(block, x0, y0, z0, x1, y1, z1, true);
        chunkDirty = true;
    }

    static final int DEEP_NEAR = 12, DEEP_NEAR2 = DEEP_NEAR * DEEP_NEAR; // chunks: full-depth loading inside this horizontal radius
    static final double DEEP_CULL_MIX = 0.5;       // caveMix below this = player is on the surface, so cull deep far chunks
    static final int UNDERGROUND_RADIUS_CAP = 24;  // chunks; underground fog hides anything farther
    static final int INSTANT_MAX = 8192;           // empty sky chunks installed per pass without a worker job
    static final int PENDING_MAX = 250_000;        // was 1_000_000 (boxed Longs in LinkedHashSets are heavy)

    /** Lowest y (largest, +y is down) that a surface can reach, plus margin. Chunks deeper than this are invisible from afar. */
    static long surfaceBottom() {
        if (terrain3D) return (long) Math.ceil(TBASE + 0.5 * TK * Math.abs(amp) * TDIV) + 96;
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

    /** Cold-storage chunk: either a live Octree or RLE bytes read from a file. Replaces the old `Object`. */
    sealed interface Cold permits Octree, Raw {}

    record Raw(byte[] bytes) implements Cold {
        static final Raw EMPTY = new Raw(new byte[0]);
    }

    static void main() {
        deleteStaleTmp();
        deleteOrphanBackups();
        Runtime.getRuntime().addShutdownHook(new Thread(Nexus::saveOnShutdown, "nexus-shutdown-save"));
        frame = new JFrame("Bitwise Nexus " + VERSION);
        Nexus nexus = new Nexus();
        frame.setSize(width, height);
        frame.setDefaultCloseOperation(WindowConstants.DO_NOTHING_ON_CLOSE);
        frame.addWindowListener(new WindowAdapter() { @Override public void windowClosing(WindowEvent e) { if (persistentStorage && activeSaveFile != null) { saveRequested = true; requestedSaveFile = activeSaveFile; } Nexus.saveOnShutdown(); frame.dispose(); System.exit(0); } });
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
        a[TOPAZ] = 0.25f; a[DIAMOND] = 0.25f; a[EMERALD] = 0.2f; a[DYNAMITE] = 0.05f;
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
    static double biomeVal(double wx, double wz) { return Terrain.biomeAt(wx, wz); }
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

    private static int cachedRate = 60;
    private static long rateStamp;

    private static int getRefreshRate() {
        long n = System.currentTimeMillis();
        if (n - rateStamp > 300000) {
            rateStamp = n;
            int rate = GraphicsEnvironment.getLocalGraphicsEnvironment().getDefaultScreenDevice().getDisplayMode().getRefreshRate();
            cachedRate = rate > 0 && rate < 1000 ? rate : 60;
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

    static final ExecutorService savePool = Executors.newSingleThreadExecutor(Thread.ofPlatform().name("nexus-save").daemon().priority(Thread.MIN_PRIORITY + 1).factory());

    /** Overflow-safe "inside the sphere of radius r" for raw 64-bit differences. */
    static boolean within(long dx, long dy, long dz, long r) {
        if (dx > r || dx < -r || dy > r || dy < -r || dz > r || dz < -r) return true;
        return dx * dx + dy * dy + dz * dz > r * r;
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
        if (Terrain.GEN != null) {
        	Terrain.GEN.remove();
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

    private static void drainFinished() {//this is called by line 2300. 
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

    static int trackIndex() {
        for (int i = 0; i < BYTEBEAT.length; i++) if (BYTEBEAT[i][0].equals(Nexus.FIRST_TRACK)) return i;
        return 0;
    }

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

    static int nextTrack() {
        int pick = -1;
        if (lastTrack < 0) { pick = trackIndex(); refill(bagRegular, false, pick); }
        else if (RND.nextDouble() < RARE_CHANCE) pick = draw(bagRare, true);
        if (pick < 0) pick = draw(bagRegular, false);
        return lastTrack = pick;
    }

    static void musicLoop() {
        try { Thread.sleep(Duration.ofSeconds(60)); } catch (InterruptedException _) { Thread.currentThread().interrupt(); return; }
        while (true) {
            try {
                if (!musicEnabled) { Thread.sleep(1000); continue; }
                final String[] track = BYTEBEAT[nextTrack()];
                final int rate = Integer.parseInt(track[2]);
                final short[] samples = renderBytebeat(track, rate);
                musicVoice = new MusicVoice(samples, samples.length, rate);
                say("Now playing: " + track[0] + " by " + track[1]);
                while (musicVoice != null && !musicVoice.finished() && musicEnabled) Thread.sleep(100);
                musicVoice = null;
                Thread.sleep(Duration.ofSeconds(60));
            } catch (InterruptedException _) {
                Thread.currentThread().interrupt(); return;
            } catch (Throwable e) {
                System.err.println("Bytebeat player error: " + e);
                e.printStackTrace();
                musicVoice = null;
                try { Thread.sleep(5000); } catch (InterruptedException _) { Thread.currentThread().interrupt(); return; }
            }
        }
    }

    static short[] renderBytebeat(String[] track, int rate) {
        return renderBytebeatJava(track[0], rate * BB_MAX_SECONDS);
    }

    static short[] renderBytebeatJava(String name, int count) {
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
                int[] notes={-8,-5,2,4,7,14,7,4,2,-5,-8,-5,2,4,7,14,-10,-6,1,2,6,13,6,2,1,-6,-10,-6,1,2,6,13};
                String melody="12132210", scale="34567777";
                int ni=((int) (double) i >> 13) & 31;
                double pitch = (double) i * 3.5 * Math.pow(2.0, notes[ni] / 12.0);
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
            out[i]=(short)Math.round(normalizeBytebeat(v)*32767f);
        }
        return out;
    }

    // Fast Java equivalent of x=t=>(1.22*t*1.0596**parseInt(...,36)&128)*(-t>>8&31)/16.
    // The source selects one of eight fixed characters; cache their base-36 powers instead of
    // parsing strings and exponentiating on every sample.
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

    static double steady(double T, double t) {
        int ti=(int)T; double b=Math.abs((ti&31)-16);
        double K=1+((1-((ti>>5)&3))%2-1)/6.0;
        int[] notes={-1,4,7};
        int n=Math.floorMod((int)(T*4%3),3);
        double first=(int)(t*Math.pow(2,notes[n]/12.0+K))&128;
        first *= ((ti>>8)!=0?12-T%12:0)/12.0;
        int divisor=((ti>>9)!=0?4:5);
        int table=(5514 >> ((int)(b%divisor)*4))&15;
        double second=(int)(t*Math.pow(2,K+(int)(b/5)-table/12.0))&128;
        return first+second;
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
                if (mv != null && musicEnabled) {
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
        if (below == AIR || gamemode == Gamemode.SPECTATOR)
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
            spawn();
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
                if (!mainMenu && persistentStorage && activeSaveFile != null && autosaveNow - lastPersistentSave >= 60_000L) {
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
                    // Keep menus/dialogs responsive while suspending simulation.
                    sigValid = false;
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
                // Hold the player completely still until the destination chunk has loaded
                // and had a brief settle period. This prevents gravity/movement from being
                // applied against partially loaded terrain immediately after world load.
                if (worldLoading) {
                    velX = velY = velZ = 0;
                    if (world.chunk(chunkOf(x), chunkOf(y), chunkOf(z)) != World.UNLOADED) {
                        if (worldLoadReadyAt == 0L) worldLoadReadyAt = System.currentTimeMillis() + 300L;
                        if (System.currentTimeMillis() >= worldLoadReadyAt) {
                            worldLoading = false;
                            worldLoadReadyAt = 0L;
                            prevX.set(x); prevY.set(y); prevZ.set(z);
                            velX = velY = velZ = 0;
                        }
                    } else worldLoadReadyAt = 0L;
                }
                // Do not serialize the entire world on the simulation thread. Persistent
                // chunks are retained in savedChunks as they unload and written on Save.
                if (needGround) {
                    needGround = false;
                    groundY(floorOf(x), floorOf(z));
                    velX = velY = velZ = 0;
                }
                if (update) {
                    update = false;
                    update();
                }
                updateHotbar();
                handleKeys();

                if (pitch <= -Math.PI / 2)
                    pitch = -Math.PI / 2;
                if (pitch >= Math.PI / 2)
                    pitch = Math.PI / 2;

                sinYaw = Math.sin(yaw);
                cosYaw = Math.cos(yaw);
                sinPitch = Math.sin(pitch);
                cosPitch = Math.cos(pitch);
                light.y = Math.sin(-time / 6000.0);
                light.z = Math.cos(-time / 6000.0);
                if (light.y < 0) {
                    Vec3.lerp(SUN_LOW, SUN_DAY, -light.y, sunColor);
                    Vec3.lerp(AMB_LOW, AMB_DAY, -light.y, ambColor);
                    Vec3.lerp(SKY_LOW, SKY_DAY, -light.y, skyColor);
                } else {
                    Vec3.lerp(SUN_LOW, SUN_NIGHT, light.y, sunColor);
                    Vec3.lerp(AMB_LOW, AMB_NIGHT, light.y, ambColor);
                    Vec3.lerp(SKY_LOW, SKY_NIGHT, light.y, skyColor);
                }

                start = runTicks(start);
                updateView();
                updateCaveMix();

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

    private static void drainTasks() {
        Runnable t;
        while ((t = tasks.poll()) != null) {
            try { t.run(); } catch (Throwable e) { e.printStackTrace(); }
        }
    }

    private static synchronized void mainMenuPosition(boolean resetYaw, boolean resetDist) {
        if (!mainMenu) return;
        fly = true;
        velX = velY = velZ = 0;
//		setting 1
//	    x.setValue(15493); y.setValue(96); z.setValue(17236);
//	    pitch = -2.0 / 3.0;
//	    if (resetYaw) yaw = 1.2;
//	    if (resetDist) setDist(368);
//		setting 2
//		x.setValue(-180); y.setValue(-130); z.setValue(-50);
//		pitch = 0;
//		if (resetYaw) yaw = 2;
//		if (resetDist) setDist(1024);
        x.setValue(-500); y.setValue(-30); z.setValue(-22000);
        pitch = -0.2;
        if (resetYaw) yaw = 0.5;
        if (resetDist) setDist(768);
    }

    static boolean computeIdle() {
        long now = System.currentTimeMillis();
        if (mouseButtonsDown > 0) activity = now;
        if (mainMenu) {
            activity = now;
            return false;
        }
        return now - activity > 15000;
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
        byte[] want = gamemode.isSurvival() ? invId[page % INV_PAGES] : (xor ? XOR_PAGE : PAGES[page]);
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
        if ((gamemode.isSurvival() || !xor) && fire(KeyEvent.VK_E, 200)) page = (page + 1) % pageCount();
        if ((gamemode.isSurvival() || !xor) && fire(KeyEvent.VK_Q, 200)) page = (page + pageCount() - 1) % pageCount();

        boolean f5 = key(KeyEvent.VK_F5);
        if (f5) {
            if (fire(KeyEvent.VK_1, 200)) showFPS = !showFPS;
            if (fire(KeyEvent.VK_2, 200)) showXYZ = !showXYZ;
            if (fire(KeyEvent.VK_3, 200)) showRot = !showRot;
            if (fire(KeyEvent.VK_4, 200)) showCyan = !showCyan;
            if (fire(KeyEvent.VK_5, 200)) showMagenta = !showMagenta;
            if (fire(KeyEvent.VK_6, 200)) showExtra = !showExtra;
        } else {
            byte[] hb = hotbar;
            for (int i = 0; i < hb.length; i++) {
                if (key(KeyEvent.VK_1 + i)) { heldBlock = (byte) i; break; }
            }
        }

        if (fire(KeyEvent.VK_F6, 200)) vSync = !vSync;
        if (fire(KeyEvent.VK_F7, 500)) fill = true;
        if (fill && fire(KeyEvent.VK_C, 250)) copyMode = !copyMode;
        if (fire(KeyEvent.VK_F8, 500)) {
            fill = false;
            boolean all = x0 != NO_POS && y0 != NO_POS && z0 != NO_POS && x1 != NO_POS && y1 != NO_POS && z1 != NO_POS;
            if (all) {
                long ax = Math.min(x0, x1), ay = Math.min(y0, y1), az = Math.min(z0, z1);
                long bx = Math.max(x0, x1) + 1, by = Math.max(y0, y1) + 1, bz = Math.max(z0, z1) + 1;
                if (copyMode) copyRegion(ax, ay, az, bx, by, bz);
                else if (gamemode.isSurvival()) fillFromInventory(hotbar[heldBlock], ax, ay, az, bx, by, bz);
                else fill(hotbar[heldBlock], ax, ay, az, bx, by, bz, true);
            }
            copyMode = false;
            x0 = y0 = z0 = x1 = y1 = z1 = NO_POS;
        }
        boolean creative = gamemode == Gamemode.CREATIVE;
        if (fire(KeyEvent.VK_F9, 150) && fire(KeyEvent.VK_0, 150)) {
        	setGamemode(gamemode.next());
        }
        if (fire(KeyEvent.VK_F12, 300)) { gpuEnabled = !gpuEnabled; if (gpuEnabled) GpuTracer.retry(); say("GPU renderer " + (gpuEnabled ? "enabled" : "disabled")); }
        if (key(KeyEvent.VK_U)) showFPS = showXYZ = showRot = showCyan = showMagenta = showExtra = true;
        if (creative && fire(KeyEvent.VK_F, 200)) fly = !fly;
        if (key(KeyEvent.VK_G)) outline();
        if (creative && fire(KeyEvent.VK_N, 250)) {
            locTarget = (locTarget + 1) % LOC_NAMES.length;
            say("Locate: " + LOC_NAMES[locTarget] + " (B to teleport)");
        }
        if (creative && fire(KeyEvent.VK_B, 500)) locate(locTarget);
        if (fire(KeyEvent.VK_L, 250)) {
            lightQ = (lightQ + 1) % 3;
            say("Lighting: " + LIGHT_NAMES[lightQ]);
        }
    }

    /** Flips creative <-> survival in place (inventory and upgrades are kept). */
    private static void toggleGamemode() {
        dead = false; deathConfirm = false; leftDown = false; fallDist = 0; page = 0; heldBlock = 0;
        resetBreak();
        if (survival) { survival = false; say("Gamemode set to Creative"); }
        else {
            survival = true; fly = false;
            health = Activator.maxHealth(); lastDamageMs = System.currentTimeMillis();
            say("Gamemode set to Survival");
        }
    }
    
    static void setGamemode(Gamemode next) {
        if (next == null) return;
        gamemode = next;
        dead = false;
        deathConfirm = false;
        leftDown = false;
        fallDist = 0;
        page = 0;
        heldBlock = 0;
        resetBreak();

        switch (gamemode) {
            case CREATIVE -> {
            	survival = false;
                fly = true;
                velX = velY = velZ = 0;
                needGround = true;
            }
            case SURVIVAL -> {
            	survival = true;
                fly = false;
                health = Activator.maxHealth();
                lastDamageMs = System.currentTimeMillis();
            }
            case SPECTATOR -> {
            	sigValid = false;
            	fly = true;
            	needGround = false;
            }
        }
        say("Gamemode set to " + gamemode.label);
    }
    
    static volatile Gamemode gamemode = Gamemode.CREATIVE;
    
    public enum Gamemode {
        CREATIVE("Creative"),
        SURVIVAL("Survival"),
        SPECTATOR("Spectator");

        final String label;
        private static final Gamemode[] VALUES = values();
        Gamemode(String label) { this.label = label; }

        Gamemode next() {
            Gamemode[] vals = values();
            return vals[(ordinal() + 1) % vals.length];
        }
        
        public boolean isSurvival() {
        	return this.label == "Survival";
        }
        
        public static Gamemode fromOrdinal(int i) {
        	return VALUES[i];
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

    private static long sigMix(long h, long v) { h = (h ^ v) * 0x9E3779B97F4A7C15L; return h ^ (h >>> 31); }

    private static boolean sceneUnchanged() {
        if (Render.warmIncomplete || Particles.count != 0) { sigValid = false; return false; }
        if (Render.shadowProvisional) {
            Render.shadowProvisional = false;
            shadowRetry = true;
        }
        if (shadowRetry && jobs.isEmpty() && featureQueue.isEmpty()) {
            shadowRetry = false;
            worldVer++;
            sigValid = false;
            return false;
        }
        long h = 7;
        h = sigMix(h, viewX.hashCode()); h = sigMix(h, viewY.hashCode()); h = sigMix(h, viewZ.hashCode());
        h = sigMix(h, Double.doubleToLongBits(yaw)); h = sigMix(h, Double.doubleToLongBits(pitch));
        h = sigMix(h, Double.doubleToLongBits(focal));
        h = sigMix(h, width * 65536L + height); h = sigMix(h, detail); h = sigMix(h, dist); h = sigMix(h, reach);
        h = sigMix(h, ((long) worldVer << 32) ^ streamVer);
        h = sigMix(h, lightQ | (classic ? 4 : 0) | (xor ? 8 : 0) | (lanternEnabled ? 16 : 0) | (display ? 32 : 0)
                | (hideEverything ? 64 : 0) | (caves ? 128 : 0) | (terrain3D ? 256 : 0) | (blockLightingEnabled ? 512 : 0) | (gpuEnabled ? 1024 : 0));
        h = sigMix(h, Double.doubleToLongBits(AO_STRENGTH));
        h = sigMix(h, Double.doubleToLongBits(red)); h = sigMix(h, Double.doubleToLongBits(green)); h = sigMix(h, Double.doubleToLongBits(blue));
        h = sigMix(h, Math.round(caveMix * 1000));
        h = sigMix(h, gamemode.ordinal());
        h = sigMix(h, Render.specClip ? 1L : 0L);
        h = sigMix(h, breakStage + 1L); h = sigMix(h, breakX ^ (breakY * 31) ^ (breakZ * 131));
        //this hash is to check if there is state change since last (N-1)T 
        boolean same = sigValid && h == lastSig && Math.abs(time - lastSigTime) < 10;
        //System.out.println(Render.specClip);
        if (!same) { 
        	lastSig = h; lastSigTime = time; sigValid = true; 
        	}
        return same;
    }

    // ------------------------------------------------------------------ physics

    private static void tick(long now) {
        if (worldLoading) {
            velX = velY = velZ = 0;
            return; // no gravity, input movement, or collision resolution during world load
        }
        if (!freezeTime) time++;
        if (gamemode.isSurvival()) fly = false;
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
        velX *= 0.5;
        velZ *= 0.5;
        velX += sinYaw * inputZ + cosYaw * inputX;
        velZ += cosYaw * inputZ - sinYaw * inputX;
        if (!fly) {
            velY += 0.003;
        } else {
            velY = 0;
            if (key(KeyEvent.VK_SHIFT))
                velY += flight;
            if (key(KeyEvent.VK_SPACE))
                velY -= flight;
        }

        byte below = getBlock(blockAt(x, 0), blockAt(y, 1.5), blockAt(z, 0));
        if (below == TOPAZ && velY <= 0)
            velY = -0.2;
        if (below == ICE) {
            velX *= 1.27;
            velZ *= 1.27;
        } else if (below == SAND) {
            velX *= 0.79;
            velZ *= 0.79;
        }

        final double vy0 = velY;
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
                    if (axis != AXIS_Z)
                        continue;
                    if (key(KeyEvent.VK_SPACE) && velY > 0) {
                        velY = -0.1;
                        break;
                    }
                    velY = 0;
                    break;
                }
            }
        }

        double dxMoved = diff(x, prevX), dzMoved = diff(z, prevZ);
        double moved = (dxMoved == 0.0 && dzMoved == 0.0) ? 0.0 : Math.hypot(dxMoved, dzMoved);
        step(fly ? AIR : below, moved);
        Particles.sprintTrail(fly ? AIR : below, moved);
        Particles.update();
        checkDamage(below, vy0, wasStuck);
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
    	if (gamemode == Gamemode.SPECTATOR) {
    		return false;
    	}
        return intersectsPlayer(NO_POS, NO_POS, NO_POS);
    }

    // ------------------------------------------------------------------ world generation

    /** Load/generate the destination's complete vertical chunk column before resolving ground.
     * This deliberately runs synchronously for teleports: using a noise estimate here can
     * put the player at absurd heights when coordinates exceed the precision of the noise.
     */
    private static void ensureGroundColumn(long bx, long bz) {
        final long cx = Math.floorDiv(bx, SIZE), cz = Math.floorDiv(bz, SIZE);
        final long first = Math.floorDiv(topBound(), SIZE);
        final long last = Math.floorDiv(surfaceBottom() - 1, SIZE);
        for (long cy = first; cy <= last; cy++) {
            if (world.chunk(cx, cy, cz) != World.UNLOADED) continue;
            final Pos3 key = new Pos3(cx, cy, cz);
            Cold saved = savedChunks.get(key);
            if (saved == null) {
                saved = chunkCache.remove(key);
                if (saved != null) cacheBytes -= sizeOf(saved);
            }
            final Octree data = saved == null ? Terrain.generate(cx, cy, cz, seedL) : restore(saved);
            final int slot = world.slot(cx, cy, cz);
            if (world.present[slot] && !world.matches(slot, cx, cy, cz)) unloadSlot(slot);
            world.put(cx, cy, cz, data);
            applyPending(cx, cy, cz);
        }
    }

    static void groundY(long bx, long bz) {
        ensureGroundColumn(bx, bz);
        long yy = topBound();
        final long end = surfaceBottom();
        while (yy < end) {
            final long cx = Math.floorDiv(bx, SIZE), cy = Math.floorDiv(yy, SIZE), cz = Math.floorDiv(bz, SIZE);
            final Octree c = world.chunk(cx, cy, cz);
            if (c == null) {
                yy = Math.min(end, (cy + 1) * SIZE);
                continue;
            }
            final int f = c.find((int) (bx & MASK), (int) (yy & MASK), (int) (bz & MASK));
            if (f < 0) {
                if (c.get((byte) (bx & MASK), (byte) (yy & MASK), (byte) (bz & MASK)) != AIR) {
                    Nexus.y.setValues(yy, -1.54);
                    return;
                }
                yy++;
            } else if ((f & 0xFF) != AIR) {
                Nexus.y.setValues(yy, -1.54);
                return;
            } else {
                yy = (yy | ((1L << (f >> 8)) - 1)) + 1;
            }
        }
        // The generated column contains no solid terrain; use its finite lower boundary,
        // never a potentially corrupted/unbounded noise estimate.
        Nexus.y.setValue(end - 1.54);
    }

    private static synchronized void spawn() {
        // Always determine a new world's spawn height with flight disabled.
        // This must happen before groundY() inspects the terrain column.
        fly = false;
        Random rand = new Random();
        int spawnX = rand.nextInt(65536) - 32768;
        int spawnZ = rand.nextInt(65536) - 32768;
        x.setValue(spawnX + 0.5);
        z.setValue(spawnZ + 0.5);
        groundY(floorOf(x), floorOf(z)); // estimate; refined from real blocks once the chunks exist
        needGround = true;
        chunkDirty = true;
        worldSpawnX.set(x); worldSpawnY.set(y); worldSpawnZ.set(z);
    }

    static double estimateGround(long bx, long bz) {
        if (terrain3D) {
            return Terrain.terrain3Dht(bx, bz, amp);
        }
        return Terrain.terrainHeight(bx, bz) - 1.54;
    }

    static long topBound() {
        if (terrain3D) {
            double half = 0.5 * TK * Math.abs(amp) * TDIV;
            return (long) Math.floor(TBASE - half - MTN_H) - 32;
        }
        double a = 127 * amp, b = (127 + 100 * amp) * amp;
        return (long) Math.floor(Math.min(a, b)) - 32;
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

    /** Chunk offsets inside the load sphere, nearest first, packed as three biased bytes. */
    private static int[] loadOrder(int r) {
        if (r == loadOrderR)
            return loadOrder;
        int side = 2 * r + 1;
        long[] tmp = new long[side * side * side];
        int c = 0;
        for (int dx = -r; dx <= r; dx++)
            for (int dy = -r; dy <= r; dy++)
                for (int dz = -r; dz <= r; dz++) {
                    int d2 = dx * dx + dy * dy + dz * dz;
                    if (d2 > r * r)
                        continue;
                    tmp[c++] = (long) d2 << 24 | ((dx + 128) | (long) (dy + 128) << 8 | (long) (dz + 128) << 16);
                }
        Arrays.sort(tmp, 0, c);
        int[] o = new int[c];
        for (int i = 0; i < c; i++)
            o[i] = (int) (tmp[i] & 0xFFFFFF);
        loadOrderR = r;
        return loadOrder = o;
    }


    static int loadResume, lastRing = -1, lastEpochSeen = -1;
    static boolean lastCull;

    private static void ensureChunks() {
        runFeatureQueue();//first pass
        drainFinished();//first pass, this is at line 1050
        final int room = Math.min(MAX_LOAD_PER_PASS, MAX_IN_FLIGHT - jobs.size());
        if (room <= 0) return;

        final long cx = chunkOf(x), cy = chunkOf(y), cz = chunkOf(z);
        final int er = effectiveRadius();
        final boolean cull = caveMix < DEEP_CULL_MIX;
        final boolean sameView = cx == lcx && cy == lcy && cz == lcz && er == lastLoadRadius && cull == lastCull
                && world.w == lastRing && world.epoch == lastEpochSeen;
        if (!chunkDirty && sameView) return;
        chunkDirty = false;
        lcx = cx; lcy = cy; lcz = cz; lastLoadRadius = er; lastCull = cull; lastRing = world.w; lastEpochSeen = world.epoch;

        final int[] order = loadOrder(er);
        if (CAND.length < order.length) CAND = new long[order.length];
        final long[] cand = CAND;
        final double fx = cosPitch * sinYaw, fy = -sinPitch, fz = cosPitch * cosYaw;
        final long bottom = surfaceBottom();
        final long airLimit = Math.min(topBound(), userTopY) - 160;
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
        MathHelper.selectSmallest(cand, m, n);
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
            final Future<Octree> f = features ? genPool.submit(() -> Terrain.generate(qx, qy, qz, seedL)) : genPool.submit(() -> restore(restoreValue));
            jobs.add(new GenJob(qx, qy, qz, key, f, features, cached, epoch));
            jobKeys.add(key);
        }
    }
    

    public static final double TBASE = 160;
    public static final double TDIV = 24;
    public static final double TK = 10;
    public static final double MTN_H = 512;
    static final double MTN_SCALE = 2048;
    static final double MTN_LO = 0.7;
    static final double MTN_HI = 0.8;

    // Cave tuning
    public static final int CAVE_STEP = 4;
    public static final int CAVE_N = SIZE / CAVE_STEP + 1;
    static final double CAVE_W = 0.195, CAVE_XZ = 1 / 40.0, CAVE_Y = 1 / 56.0;
    // Extra noise-field thickness for magma cave walls; ~20 blocks at the cave noise scale.
    private static final double MAGMA_WALL_THICKNESS = 0.5;
    private static final double CAVE_SURFACE_Y = 160;
    private static final double CAVE_FULL_DENSITY_Y = 1000;
    private static final double CAVE_SURFACE_WIDTH = 0.05;
    public static final ThreadLocal<float[]> GEN_G = ThreadLocal.withInitial(() -> new float[CAVE_N * (CAVE_N + 2) * CAVE_N]);
    public static final ThreadLocal<double[]> GEN_LIFT = ThreadLocal.withInitial(() -> new double[CAVE_N * CAVE_N]);
    public static final ThreadLocal<float[]> GEN_COL = ThreadLocal.withInitial(() -> new float[CAVE_N + 2]);
    private static final ThreadLocal<float[][]> CAVE_G = ThreadLocal.withInitial(() -> new float[2][CAVE_N * CAVE_N * CAVE_N]);
    private static final double MOSS_Y0 = 192, MOSS_Y1 = 256, MOSS_Y2 = 512, MOSS_Y3 = 768, MOSS_K = 2;
    private static final byte[] ORES        = { COAL_ORE, COPPER_ORE, IRON_ORE, GRAVEL, COAL, COPPER, IRON, RUBY, SAPPHIRE, AMETHYST, EMERALD, GOLD, GOLD_ORE, DIAMOND, TANZANITE, RHODONITE, QUARTZ, TOPAZ };
    private static final byte[] ORE_HOST    = { STONE, STONE, STONE, STONE, SLATE, SLATE, SLATE, MAGMA, MAGMA, MAGMA, MOSS, SLATE, STONE, MAGMA, MAGMA, MAGMA, MAGMA, MAGMA };
    private static final int[] ORE_PERCENT  = { 70, 45, 40, 25, 10, 6, 6, 2, 2, 2, 5, 5, 10, 4, 3, 3, 4, 3 };
    private static final double[] ORE_R_MIN = { 1.5, 1.5, 1.5, 2.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 0.8, 1.0, 1.0, 0.8, 1.0 };
    private static final double[] ORE_R_MAX = { 3.0, 2.5, 2.5, 2.5, 2.0, 1.8, 1.8, 1.6, 1.6, 1.6, 1.0, 1.8, 1.8, 1.4, 1.6, 1.6, 1.4, 1.6 };
    private static final double LAYER1 = 128, LAYER2 = 1024, LAYER_BLEND = 8;
    // layer1 / layer2 never leave these ranges (see layer1 and layer2)
    private static final double L1_MIN = LAYER1 - 60, L1_MAX = LAYER1 + 60, L2_MIN = LAYER2 - 250, L2_MAX = LAYER2 + 250;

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
                    boolean crystal = magmaY && Caves.deepCrystalZone(baseX + lx + 2, baseY + ly + 2, baseZ + lz + 2);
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

    // ---- Surface Menger sponges ----
    // Candidates are world-grid aligned, so each intersecting chunk independently generates its own slice.
    public static final int MENGER_CELL = 768;
    public static final int MENGER_MAX_SIZE = 81;

    public static long mengerSurfaceY(long wx, long wz) {
        if (!terrain3D) return Terrain.terrainHeight(wx, wz);
        double half = 0.5 * TK * Math.abs(amp) * TDIV;
        double lift = Terrain.mountainLift(wx, wz), plains = Terrain.plainsAt(wx, wz);
        long lo = (long) Math.floor(TBASE - half - lift) - 2;
        long hi = (long) Math.ceil(TBASE + half) + 2;
        for (int i = 0; i < 64 && hi - lo > 1; i++) {
            long mid = lo + (hi - lo) / 2;
            if (Terrain.density(wx, mid, wz, plains, lift) > 0) hi = mid; else lo = mid;
        }
        return hi - 1;
    }

    public static final class MengerSite {
        public final long gx, gz, ax, az, surface; 
        final int size; 
        final byte block; 
        public final boolean valid;
        MengerSite(long gx, long gz) { this.gx = gx; this.gz = gz; ax = az = surface = 0; size = 0; block = AIR; valid = false; }
        MengerSite(long gx, long gz, long ax, long az, long surface, int size, byte block) {
            this.gx = gx; this.gz = gz; this.ax = ax; this.az = az; this.surface = surface; this.size = size; this.block = block; valid = true;
        }
    }
    private static final ConcurrentHashMap<Long, MengerSite> MENGER_SITES = new ConcurrentHashMap<>();

    public static MengerSite mengerSite(long gx, long gz) {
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
        long ax = gx * MENGER_CELL + 32 + (long) (Noises.hash3(ix, 0, iz, 0x4D5351) * (MENGER_CELL - 64));
        long az = gz * MENGER_CELL + 32 + (long) (Noises.hash3(ix, 0, iz, 0x4D5352) * (MENGER_CELL - 64));
        double plains = Terrain.plainsAt(ax, az);
        double terrainRoll = Noises.hash3(ix, 0, iz, 0x4D5353);
        if (plains < 0.65 ? terrainRoll > 0.50 : terrainRoll > 0.72) return new MengerSite(gx, gz); // cheap reject first
        double slope = Math.max(
                Math.max(Math.abs(mengerSurfaceY(ax - 12, az) - mengerSurfaceY(ax + 12, az)),
                        Math.abs(mengerSurfaceY(ax, az - 12) - mengerSurfaceY(ax, az + 12))),
                Math.max(Math.abs(mengerSurfaceY(ax - 12, az - 12) - mengerSurfaceY(ax + 12, az + 12)),
                        Math.abs(mengerSurfaceY(ax - 12, az + 12) - mengerSurfaceY(ax + 12, az - 12))));
        if (plains < 0.65 ? slope > 32 : slope > 14) return new MengerSite(gx, gz);
        double iterRoll = Noises.hash3(ix, 0, iz, 0x4D5354);
        int size = iterRoll < 0.60 ? 9 : iterRoll < 0.90 ? 27 : 81;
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
        return isAutumnForest(wx, wz, Terrain.biomeAt(wx, wz));
    }

    /** biomeVal is the already computed noise(wx / 512, wz / 512). */
    public static boolean isAutumnForest(long wx, long wz, double biomeVal) {
        if (biomeVal < AUTUMN_BIOME_MIN || biomeVal > AUTUMN_BIOME_MAX)
            return false;
        return Noises.noise3(wx / AUTUMN_SCALE, 0, wz / AUTUMN_SCALE, 0xAF7) > AUTUMN_THRESHOLD;
    }

    private static boolean autumnChunkPossible(long baseX, long baseZ) {
        long fx0 = (long) Math.floor((baseX - 2) / AUTUMN_SCALE), fx1 = (long) Math.floor((baseX + SIZE + 2) / AUTUMN_SCALE);
        long fz0 = (long) Math.floor((baseZ - 2) / AUTUMN_SCALE), fz1 = (long) Math.floor((baseZ + SIZE + 2) / AUTUMN_SCALE);
        for (long xi = fx0; xi <= fx1 + 1; xi++)
            for (long zi = fz0; zi <= fz1 + 1; zi++)
                if (Noises.hash3((int) xi, 0, (int) zi, 0xAF7) > AUTUMN_THRESHOLD) return true;
        return false;
    }

    private static void autumnForestFeatures(long cx, long cy, long cz) {
        long baseX = cx * SIZE, baseY = cy * SIZE, baseZ = cz * SIZE;
        Octree d = world.chunk(cx, cy, cz);
        if (d == null || d == World.UNLOADED || !autumnChunkPossible(baseX, baseZ))
            return;
        if (terrain3D) {
            double half = 0.5 * TK * Math.abs(amp) * TDIV;
            if (baseY + SIZE < TBASE - half - 32 || baseY > TBASE + half + 32)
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

        buildAutumnTree(tx, ty, tz, th, r);
    }

    private static void buildAutumnTree(long x, long terrainY, long z, int h, Random rand) {
        // Birch trunk
        for (long yy = terrainY - 1; yy >= terrainY - h; yy--) {
            setBlock(x, yy, z, BIRCH_LOG);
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
                                if (getBlock(bx, by, bz) != BIRCH_LOG && getBlock(bx, by, bz) == AIR)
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
    static final int GLASS_PERCENT = 12;        // % of candidate cells that actually hold a sphere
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
                if (Noises.hash3(ix, 0, iz, 0x61A55) * 100 >= GLASS_PERCENT)
                    continue;
                long ax = gx * GLASS_CELL + 16 + (long) (Noises.hash3(ix, 0, iz, 0x61A56) * (GLASS_CELL - 32));
                long az = gz * GLASS_CELL + 16 + (long) (Noises.hash3(ix, 0, iz, 0x61A57) * (GLASS_CELL - 32));
                if (ax < baseX || ax >= baseX + SIZE || az < baseZ || az >= baseZ + SIZE)
                    continue;
                if (Terrain.biomeAt(ax, az) >= GLASS_DESERT_MAX)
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
                long cell = colKey * 31 + lx * 7L + lz;

                long iceSeed = cell ^ 0x51F1CEL;
                if (firstInt(iceSeed, 20) == 0 && Noises.noise(wx / 512.0, wz / 512.0) >= 1.45) {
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
                double val = Noises.noise(tx / 512.0, tz / 512.0);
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

    static void setBlock(long x, long y, long z, byte block) {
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
        else { worldVer++; world.user[s] = true; }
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
        if (gamemode.isSurvival()) {                                          // pass 1: price the paste, then pay all-or-nothing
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

    private static void outline() {
        if (gamemode.isSurvival()) return;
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
    static final int BLAST_RADIUS = 5;
    static final double DMG_POINT_BLANK = 1.0, DMG_CLOSE = 3.0; // 3 dmg <= 1 block, 2 dmg <= 3 blocks, then 1 dmg
    static volatile boolean gpuEnabled = true;
    static volatile int atlasVer;

    /** Damage at the player from a blast centred on this block: 3/2/1 by distance, minus the blast resistance between the two. */
    private static int blastDamage(long cx, long cy, long cz) {
        final double dx = (x.getIntegerPart() - cx) + (x.getFractionalPart() - 0.5);
        final double dy = (y.getIntegerPart() - cy) + (y.getFractionalPart() + 0.65 - 0.5); // body centre, not the eyes
        final double dz = (z.getIntegerPart() - cz) + (z.getFractionalPart() - 0.5);
        final double d = Math.sqrt(dx * dx + dy * dy + dz * dz);
        if (d > BLAST_RADIUS + 2) return 0;
        final int base = d <= DMG_POINT_BLANK ? 3 : d <= DMG_CLOSE ? 2 : 1;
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

    private static void explode(long centerX, long centerY, long centerZ) {
        boom(centerX, centerY, centerZ);
        final int power = BLAST_RADIUS, r2 = power * power;
        final Deque<long[]> stack = new ArrayDeque<>();
        stack.push(new long[] { centerX, centerY, centerZ });
        final Set<Pos3> detonated = new HashSet<>();
        final long[] loot = gamemode.isSurvival() ? new long[256] : null;
        int worst = 0;
        while (!stack.isEmpty()) {
            final long[] c = stack.pop();
            if (!detonated.add(new Pos3(c[0], c[1], c[2]))) continue;
            if (gamemode.isSurvival()) worst = Math.max(worst, blastDamage(c[0], c[1], c[2]));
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
                            if (energy <= explosionResistance(block)) continue;
                            setBlock(bx, by, bz, AIR);
                            Particles.debris(bx, by, bz, block, c[0], c[1], c[2]);
                            if (block == DYNAMITE) stack.push(new long[] { bx, by, bz });
                            else if (loot != null) loot[block & 0xFF]++;
                        }
                    }
                }
            }
        }
        if (worst > 0) damage(worst);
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
        final boolean emptyHand = hotbar[heldBlock] == AIR;      // captured first: placing your last block must not trigger the dynamite/emerald code below
        if (fill) {
            if (has) {
                if (button == 1) { x0 = hx; y0 = hy; z0 = hz; }
                else if (button == 3) { x1 = hx; y1 = hy; z1 = hz; }
            }
        } else if (has) {
            if (button == 1) {
                if (gamemode == Gamemode.CREATIVE) {           //if creative. Survival breaking is hold-to-break, see survivalBreakTick()
                    block(getBlock(hx, hy, hz), 0, hx, hy, hz);
                    Particles.burst(hx, hy, hz, getBlock(hx, hy, hz));
                    setBlock(hx, hy, hz, AIR);
                }
            } else if (button == 3 && !(gamemode.isSurvival() && emptyHand)) {
                long px = hx + dirX, py = hy + dirY, pz = hz + dirZ;
                byte placed = hotbar[heldBlock];
                if (placed == AIR || !intersectsPlayer(px, py, pz)) {
                    setBlock(px, py, pz, placed);
                    block(placed, 1, px, py, pz);
                    if (gamemode.isSurvival()) consumeHeld();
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
            if (b == DYNAMITE) explode(hx, hy, hz);
            else if (b == EMERALD && !gamemode.isSurvival()) buildTree(hx, hy + 1, hz, 5, new Random());
        }
    }

    private static void pick() {
        if (hoveredY == NO_POS) return;
        byte id = getBlock(hoveredX, hoveredY, hoveredZ);
        if (id == AIR) return;
        if (gamemode.isSurvival()) { // only selects something you already own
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
            if (type >= ACTIVATOR) { Activator.paintTexture(type, atlas); continue; }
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
                        double pNoise = Noises.texNoise(x, y);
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
                                        gsd_tempA = (int) (Noises.texNoise(y, x * 0.25) * 255 * (180 - Math.sin(x * Math.PI) * 50) / 100);
                                    } else {
                                        gsd_tempA = (int) (Noises.texNoise(x, y * 0.25) * 255 * (180 - Math.sin(x * Math.PI) * 50) / 100);
                                    }
                                } else {
                                    gsd_tempA = (int) (Noises.texNoise(x, y * 0.25) * 255 * (180 - Math.sin(x * Math.PI) * 50) / 100);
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
                            case SNOW:
                                tint = 0xFFFFFF;
                                break;
                            case MARBLE: {
                                double broad = Noises.texNoise(x * 0.19 + 3.2, y * 0.19 - 7.1);
                                double medium = Noises.texNoise(x * 0.57 - 13.0, y * 0.57 + 5.0);
                                double grain = Noises.texNoise(x * 1.13 + 17.0, y * 1.13 - 9.0);
                                double fine = Noises.texNoise(x * 2.35 - 4.0, y * 2.35 + 23.0);
                                double fleck = Noises.hash3(x, y, MARBLE, 0x71A);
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
        double tone = 0.93 + 0.12 * Noises.hash3(board, lx > jx ? 1 : 0, type, 0x9A1);
        // Long streaks along the board: stretched in x, sharp in y.
        double streak = Noises.texNoise(lx * 0.15 + board * 3.1, ly * 1.6 + 0.5);
        // A bit of per-pixel grit on top.
        double grit = Noises.hash3(lx, ly, type, 0x9A2);
        double f = tone * (0.84 + 0.22 * streak + 0.08 * grit);
        // Occasional dark grain line
        if (Noises.hash3(lx >> 2, ly, type, 0x9A3) < 0.12)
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
            int br = 196 - (int) (Noises.hash3(lx, ly, 0, 0xB20) * 32) + (m % 3) * 32;
            return shade(0xE6D4A4, Math.min(1.0, br / 255.0) * 1.05);
        }
        if (Noises.hash3(lx, ly, 1, 0xB21) < 0.08)
            return 0x4A4845;
        return shade(0xE9E6DC, 0.7 + 0.3 * Noises.texNoise(lx * 0.5, ly * 0.5) + 0.1 * Noises.hash3(lx, ly, 2, 0xB22));
    }

    private static int birchSide(int lx, int ly) {
        switch (BIRCH_MARKS[(ly & 15) * 16 + (lx & 15)]) {
            case 1: return 0x2E2C2A;
            case 2: return 0x3A3835;
            case 3: return 0xBDBAB0;
        }
        // Vertical streaks like the oak log's side grain (stretched in y, sharp in x)
        double streak = Noises.texNoise(lx * 1.5 + 3.7, ly * 0.25);
        double grit = Noises.hash3(lx, ly, 1, 0xB36);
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
    static Font pal(int style, int size) {
        return FONTS.computeIfAbsent(((long) style << 32) | size, _ -> new Font("Palatino Linotype", style, size));
    }

    private static long ramStamp;
    private static String ramText = "";

    private static String ramText() {
        long n = System.currentTimeMillis();
        if (n - ramStamp > 100) {
            ramStamp = n;
            Runtime rt = Runtime.getRuntime();
            double used = rt.totalMemory() - rt.freeMemory();
            ramText = "RAM Used: " + fmtMem(used) + ", VRAM: " + fmtMem(GpuTracer.memLive);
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
        if (gamemode.isSurvival()) drawSlotCounts(g2d, hotbarX, hotbarY, slot, padding, sc);
        g2d.setColor(Color.white);
        g2d.setStroke(hotbarStroke);
        g2d.drawRect(hotbarX + heldBlock * slot, hotbarY, slot, slot);
        if (gamemode.isSurvival()) {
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
            if (showFPS) {
                g2d.setColor(Color.red);
                if (vSync) {
                    ln(g2d, fps + " FPS (VSync)");
                } else {
                    ln(g2d, fps + " FPS");
                }
            }
            if (showXYZ) {
                SplitDecimal[] p = hudPos;
                g2d.setColor(Color.yellow);
                ln(g2d, "X: " + SplitDecimal.fmt3(p[0], false));
                ln(g2d, "Y: " + SplitDecimal.fmt3(p[1], true));
                ln(g2d, "Z: " + SplitDecimal.fmt3(p[2], false));
            }
            if (showRot) {
                SplitDecimal[] p = hudPos;
                long fx = floorOf(p[0]), fy = -floorOf(p[1]), fz = floorOf(p[2]);
                g2d.setColor(Color.green);
                ln(g2d, "Chunk: (" + (fx >> SHIFT) + ", " + (fy >> SHIFT) + ", " + (fz >> SHIFT) + ")");
                ln(g2d, "Index: (" + (fx & MASK) + ", " + (fy & MASK) + ", " + (fz & MASK) + ")");
                if (degrees)
                    ln(g2d, "Rotation: (" + format(yaw * (180 / Math.PI), FMT1) + ", " + format(pitch * (180 / Math.PI), FMT1) + ")");
                else
                    ln(g2d, "Rotation: (" + format(yaw, FMT3) + ", " + format(pitch, FMT3) + ")");
            }
            if (showCyan) {
                g2d.setColor(Color.cyan);
                ln(g2d, "Time: " + time);
                ln(g2d, "Render Distance: " + dist + " (" + radius + ")");
            }
            if (showMagenta) {
                g2d.setColor(Color.magenta);
                ln(g2d, "Window Size: " + width + "x" + height + " (" + resX + "x" + resY + ", 1/" + (1 << 2 * (3 - detail)) + ")");
                String mode = classic && xor ? "Retro" : xor ? "Bitwise" : classic ? "Classic" : "Complex";
                ln(g2d, "Render Mode: " + mode);
            }
            if (showExtra) {
                g2d.setColor(Color.white);
                ln(g2d, "Hotbar Page: " + (page + 1) + "/" + pageCount() + " (particles: " + Particles.count + ")");
                ln(g2d, ramText());
                if (fly)
                    ln(g2d, "Flight enabled!");
                if (hoveredY != NO_POS)
                    ln(g2d, "Looking at " + posStr(hoveredX, hoveredY, hoveredZ) + " : " + hoveredType);
                if (fill) {
                    ln(g2d, "Fill mode active!");
                    ln(g2d, "Block A: " + posStr(x0, y0, z0));
                    ln(g2d, "Block B: " + posStr(x1, y1, z1));
                    ln(g2d, "Copy mode " + (copyMode ? "ON" : "OFF"));
                }
            }
        } else if (option == 2 && controlsUIEnabled) {
            g2d.setColor(Color.white);
            ln(g2d, "Bitwise Nexus " + VERSION + ", made on November 27, 2026");
            g2d.setColor(Color.red);
            ln(g2d, "Interface controls: F1 to hide all, F3 toggles HUD, F4 toggles controls HUD");
            g2d.setColor(Color.yellow);
            ln(g2d, "Original code from TheSunCat's Minecraft4k-Reversed, heavily modified by hypernebulae!");
            g2d.setColor(Color.green);
            ln(g2d, "Move: WASD");
            ln(g2d, "Jump: Space - Sprint: Ctrl");
            ln(g2d, "Move Camera: Arrow Keys - Mouse");
            ln(g2d, "Break Block: Left Click - Place Block: Right Click");
            ln(g2d, "Pick Block: Middle Click");
            g2d.setColor(Color.cyan);
            ln(g2d, "Enable Flight: F");
            ln(g2d, "Change Block Type: [1-" + hb.length + "] or Scroll Wheel");
            ln(g2d, "Change Pixel Scale: P+ / M-");
            ln(g2d, "Toggle Display Debug: F5+[1-6] - U to reset");
            ln(g2d, "Take Screenshot: F2");
            ln(g2d, "Toggle VSync: F6");
            ln(g2d, "Toggle Fullscreen: F11");
            ln(g2d, "Reset Rotation: T");
            g2d.setColor(Color.magenta);
            ln(g2d, "Switch Hotbar: Q/E");
            ln(g2d, "Fill Mode: F7; Left/Right Click to set Block A/B; F8 to execute, places held block");
            ln(g2d, "Copy Mode: C to toggle while Fill Mode is on");
            ln(g2d, "Spawn Chunk Outline: G");
            ln(g2d, "Open Teleport Menu: F10");
            ln(g2d, "Change Lighting: L");
            ln(g2d, "Locate Feature: N to cycle target, B to teleport");
            ln(g2d, "Change Block Light Density: O");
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
        } catch (IOException ex) { frontMessage = "World folder unavailable: " + ex.getMessage(); }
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
        if (!frontMessage.isEmpty()) { g.setFont(pal(Font.PLAIN,13*gui)); g.setColor(new Color(255,190,130)); fm=g.getFontMetrics(); g.drawString(frontMessage,(width-fm.stringWidth(frontMessage))/2,height-18*gui); }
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

                if (target.exists() && deleteWorldFiles(target)) {
                    try { Files.deleteIfExists(backupOf(target)); } catch (IOException _) {}
                    invalidateWorldList();
                    List<File> remaining = discoverSharedWorlds();
                    worldSelection = remaining.isEmpty() ? -1 : Math.min(worldSelection, remaining.size() - 1);
                    worldScroll = Math.clamp(worldScroll, 0, remaining.size() - 1);
                    worldModeCache.remove(target.getPath());
                    frontMessage = "World deleted.";
                } else {
                    frontMessage = "Could not delete world.";
                }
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
                        frontMessage = "Loading " + f.getName() + "…";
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
                seed = "";
                seedL = 0L;
                createNameCaret = createNameAnchor = 0;
                createNameScroll = 0;
                createSeedCaret = createSeedAnchor = 0;
                createSeedScroll = 0;
                ampEdit = Double.toString(amp);
                ampCaret = ampAnchor = ampEdit.length();
                ampEditFocused = false;
                seedFocused = false;
                createSurvival = false;
                frontMessage = "";

            } else if (hasSelection && new Rectangle(actionX, secondY, third, bh).contains(mx, my)) {
                File f = worlds.get(worldSelection);
                tasks.add(() -> doLoad(f));
                frontMessage = "Loading " + f.getName() + "…";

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
        survival = false; 
        gamemode = Gamemode.CREATIVE;
        dead = false; deathConfirm = false; leftDown = false; health = Activator.maxHealth(); resetBreak();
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
        File f=fc.getSelectedFile(); if(!validNexusFile(f)){frontMessage="Not a valid Nexus world.";return;}
        tasks.add(()->doLoad(f)); frontMessage="Loading "+f.getName()+"…";
    }

    static final double[] AMPS = { 1, 10, 100 };
    static final String[] AMP_NAMES = { "Normal Amp.", "High Amp.", "Ultra Amp." };

    /** Applies the typed amplitude (or restores the last valid one) and unfocuses the field. */
    private static void commitAmpEdit() {
        ampEditFocused = false;
        try {
            double v = Double.parseDouble(ampEdit == null ? "" : ampEdit.trim());
            if (!Double.isFinite(v) || v <= 0) throw new NumberFormatException();
            amp = v;
        } catch (NumberFormatException _) {
            frontMessage = "Amplitude must be a finite positive number.";
        }
        ampEdit = Double.toString(amp);
        ampCaret = ampAnchor = ampEdit.length();
    }
    
    private static long translate(String seed) {
    	if (seed == null || seed.length() == 0) {
    		return new Random().nextLong();
    	} else {
    		byte[] bytes = seed.getBytes(StandardCharsets.UTF_8);
    		long hash = 0xcbf29ce484222325L;
    		for (int i = 0; i < bytes.length; i++) {
    			hash ^= (bytes[i] & 0xff);
    			hash *= 1099511628211L;
    		}
    		return hash;
    	}
    }
    
    public static long seedL;

    private void createWorld() {
        String name=createWorldName;
        String seedStr = seed;
        if(name==null||!name.matches("[A-Za-z0-9_ -]{1,32}")||name.isBlank()){frontMessage="Use letters, numbers, spaces, _ or - (1–32 chars).";return;}
        try {
            Files.createDirectories(sharedWorldsPath()); File target=sharedWorldsPath().resolve(name+".nexus").toFile();
            if(target.exists()){frontMessage="A world with that name already exists.";return;}
            // Stop the title-screen preview before changing any player coordinates: it
            // writes its own fixed X/Y/Z and enables flight every preview frame.
            mainMenu = false;
            worldLoading = true;
            worldLoadReadyAt = 0L;
            seedL = translate(seedStr);
            fly = false;
            velX = velY = velZ = 0;
            mouseLookArmed = false;
            clearSaved(); savedChunks.clear(); chunkCache.clear(); pendingWrites.clear(); forgetDeferCache(); persistentStorage=false; activeSaveFile=null;
            survival = createSurvival;
            if (createSurvival) {
            	gamemode = Gamemode.SURVIVAL;
            }
            resetSurvivalState();
            // Clear the menu-preview chunks BEFORE selecting the random spawn. Otherwise
            // groundY() can inspect old preview chunks and then have them discarded here.
            reloadChunks(false);
            spawn(); // chooses fresh random X/Z, then computes Y from this world's terrain
            yaw = 0; pitch = 0;
            needGround = false; time=0; velX=velY=velZ=0;
            worldSpawnX.set(x); worldSpawnY.set(y); worldSpawnZ.set(z);
            activeSaveFile=target; persistentStorage=true; lastPersistentSave=System.currentTimeMillis();
            fly = false;
            lock=true; focus=true; frame.setCursor(hidden); center();
            doSave(target); frontMessage=""; frontScreen=0;
            invalidateWorldList();
        } catch(Exception ex){worldLoading=false;worldLoadReadyAt=0L;frontMessage="Could not create world: "+ex.getMessage(); mainMenu=true;}
    }

    private void handleFrontKey(KeyEvent e) {
        int code=e.getKeyCode(); boolean ctrl=e.isControlDown()||e.isMetaDown();
        if ((frontScreen == 3 || frontScreen == 2) && handleRgbEditKey(code)) return;
        if(code==KeyEvent.VK_ESCAPE){if(frontScreen==0){return;} if(frontScreen==3){frontScreen=0;settingsMenu=false;settingsPage=0;} else if(frontScreen==2){frontScreen=1;frontMessage="";} else {frontScreen=0;frontMessage="";} return;}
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
                    frontMessage = "Loading " + selected.getName() + "…";
                }
                return;
            }
        }
        if(frontScreen!=2)return;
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
        } else if (seedFocused) {
        	String sv = seed == null ? "" : seed;
            int sa = Math.min(createSeedCaret, createSeedAnchor), sb = Math.max(createSeedCaret, createSeedAnchor);
            if (ctrl && code == KeyEvent.VK_A) { createSeedAnchor = 0; createSeedCaret = sv.length(); return; }
            if (ctrl && (code == KeyEvent.VK_C || code == KeyEvent.VK_X)) {
                if (sa != sb) try { Toolkit.getDefaultToolkit().getSystemClipboard().setContents(new StringSelection(sv.substring(sa, sb)), null); } catch (Exception ignored) {}
                if (code == KeyEvent.VK_X && sa != sb) { seed = sv.substring(0, sa) + sv.substring(sb); createSeedCaret = createSeedAnchor = sa; }
                return;
            }
            if (ctrl && code == KeyEvent.VK_V) {
                try {
                    Object data = Toolkit.getDefaultToolkit().getSystemClipboard().getData(DataFlavor.stringFlavor);
                    if (data instanceof String clip) {
                        int room = 32 - (sv.length() - (sb - sa));
                        if (clip.length() > room) clip = clip.substring(0, Math.max(0, room));
                        seed = sv.substring(0, sa) + clip + sv.substring(sb);
                        createSeedCaret = createSeedAnchor = sa + clip.length();
                    }
                } catch (Exception ignored) {}
                return;
            }
            if (code == KeyEvent.VK_ENTER) { if (!createWorldName.isEmpty()) createWorld(); return; }
            if (code == KeyEvent.VK_LEFT || code == KeyEvent.VK_RIGHT) {
                int pos = createSeedCaret;
                if (e.isShiftDown()) pos = Math.clamp(pos + (code == KeyEvent.VK_LEFT ? -1 : 1), 0, sv.length());
                else if (sa != sb) pos = code == KeyEvent.VK_LEFT ? sa : sb;
                else pos = Math.clamp(pos + (code == KeyEvent.VK_LEFT ? -1 : 1), 0, sv.length());
                createSeedCaret = pos;
                if (!e.isShiftDown()) createSeedAnchor = pos;
                return;
            }
            if (code == KeyEvent.VK_HOME || code == KeyEvent.VK_END) {
                createSeedCaret = code == KeyEvent.VK_HOME ? 0 : sv.length();
                if (!e.isShiftDown()) createSeedAnchor = createSeedCaret;
                return;
            }
            if (code == KeyEvent.VK_BACK_SPACE || code == KeyEvent.VK_DELETE) {
                if (sa != sb) { seed = sv.substring(0, sa) + sv.substring(sb); createSeedCaret = createSeedAnchor = sa; }
                else if (code == KeyEvent.VK_BACK_SPACE && createSeedCaret > 0) { seed = sv.substring(0, createSeedCaret - 1) + sv.substring(createSeedCaret); createSeedCaret--; createSeedAnchor = createSeedCaret; }
                else if (code == KeyEvent.VK_DELETE && createSeedCaret < sv.length()) { seed = sv.substring(0, createSeedCaret) + sv.substring(createSeedCaret + 1); createSeedAnchor = createSeedCaret; }
                return;
            }
            char sc = e.getKeyChar();
            if (sc != KeyEvent.CHAR_UNDEFINED && !Character.isISOControl(sc) && sv.length() < 32) {
                seed = sv.substring(0, sa) + sc + sv.substring(sb);
                createSeedCaret = createSeedAnchor = sa + 1;
            }
            return;
        } else {
            String value=createWorldName;int a=Math.min(createNameCaret,createNameAnchor), b=Math.max(createNameCaret,createNameAnchor);
            if(ctrl&&code==KeyEvent.VK_A){createNameAnchor=0;createNameCaret=value.length();return;}
            if(ctrl&&(code==KeyEvent.VK_C||code==KeyEvent.VK_X)){if(a!=b)try{Toolkit.getDefaultToolkit().getSystemClipboard().setContents(new StringSelection(value.substring(a,b)),null);}catch(Exception ignored){} if(code==KeyEvent.VK_X&&a!=b){createWorldName=value.substring(0,a)+value.substring(b);createNameCaret=createNameAnchor=a;}return;}
            if(ctrl&&code==KeyEvent.VK_V){try{Object data=Toolkit.getDefaultToolkit().getSystemClipboard().getData(DataFlavor.stringFlavor);if(data instanceof String){String clip=((String)data).replaceAll("[^A-Za-z0-9_ -]","");int room=32-(value.length()-(b-a));if(clip.length()>room)clip=clip.substring(0,Math.max(0,room));createWorldName=value.substring(0,a)+clip+value.substring(b);createNameCaret=createNameAnchor=a+clip.length();}}catch(Exception ignored){}return;}
            if(code==KeyEvent.VK_ENTER){if(!createWorldName.isEmpty())createWorld();return;}
            if(code==KeyEvent.VK_LEFT){int pos=createNameCaret;if(ctrl){while(pos>0&&Character.isLetterOrDigit(value.charAt(pos-1)))pos--;while(pos>0&&value.charAt(pos-1)==' ')pos--;}else if(!e.isShiftDown()&&a!=b)pos=a;else pos=Math.max(0,pos-1);createNameCaret=pos;if(!e.isShiftDown())createNameAnchor=pos;return;}
            if(code==KeyEvent.VK_RIGHT){int pos=createNameCaret;if(ctrl){while(pos<value.length()&&Character.isLetterOrDigit(value.charAt(pos)))pos++;while(pos<value.length()&&value.charAt(pos)==' ')pos++;}else if(!e.isShiftDown()&&a!=b)pos=b;else pos=Math.min(value.length(),pos+1);createNameCaret=pos;if(!e.isShiftDown())createNameAnchor=pos;return;}
            if(code==KeyEvent.VK_HOME){createNameCaret=0;if(!e.isShiftDown())createNameAnchor=0;return;} if(code==KeyEvent.VK_END){createNameCaret=value.length();if(!e.isShiftDown())createNameAnchor=createNameCaret;return;}
            if(code==KeyEvent.VK_BACK_SPACE||code==KeyEvent.VK_DELETE){if(a!=b){createWorldName=value.substring(0,a)+value.substring(b);createNameCaret=createNameAnchor=a;}else if(code==KeyEvent.VK_BACK_SPACE&&createNameCaret>0){int from= createNameCaret - 1;if(ctrl)while(from>0&&Character.isLetterOrDigit(value.charAt(from-1)))from--;createWorldName=value.substring(0,from)+value.substring(createNameCaret);createNameCaret=createNameAnchor=from;}else if(code==KeyEvent.VK_DELETE&&createNameCaret<value.length()){int to=createNameCaret+1;if(ctrl)while(to<value.length()&&Character.isLetterOrDigit(value.charAt(to)))to++;createWorldName=value.substring(0,createNameCaret)+value.substring(to);createNameAnchor=createNameCaret;}return;}
            char ch=e.getKeyChar(); 
            if(ch!=KeyEvent.CHAR_UNDEFINED&&createWorldName.length()<32&&(Character.isLetterOrDigit(ch)||ch=='_'||ch=='-'||ch==' ')){createWorldName=value.substring(0,a)+ch+value.substring(b);createNameCaret=createNameAnchor=a+1;}
            return;
        }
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
        drawSeedField(g, L.rect(Wid.SEED));
        drawAmpField(g, L.rect(Wid.AMP_FIELD));
        g.dispose();
    }
    
    private static void drawSeedField(Graphics2D g, Rectangle R) {
    	final String name = seed;
    	g.setColor(new Color(78, 78, 78, 230)); g.fillRoundRect(R.x, R.y, R.width, R.height, 8, 8);
        g.setFont(pal(Font.PLAIN, 16));
        final FontMetrics fm = g.getFontMetrics();
        final int ty = R.y + (R.height + fm.getAscent() - fm.getDescent()) / 2, innerW = R.width - 20, textLeft = R.x + 10;
        final int caretIdx = Math.clamp(createSeedCaret, 0, name.length());
        final int caretPx = fm.stringWidth(name.substring(0, caretIdx));
        createSeedScroll = Math.clamp(createSeedScroll, 0, caretPx);
        if (caretPx - createSeedScroll > innerW) createSeedScroll = caretPx - innerW;
        createSeedScroll = Math.clamp(fm.stringWidth(name) - innerW, 0, createSeedScroll);
        final int tx = textLeft - createSeedScroll;
        final Graphics2D fg = (Graphics2D) g.create();
        fg.clipRect(textLeft, R.y, innerW + 1, R.height);
        final int a = Math.clamp(Math.min(createSeedCaret, createSeedAnchor), 0, name.length());
        final int b = Math.clamp(Math.max(createSeedCaret, createSeedAnchor), 0, name.length());
        if (b > a) {
            final int sx = tx + fm.stringWidth(name.substring(0, a)), ex = tx + fm.stringWidth(name.substring(0, b));
            fg.setColor(new Color(125, 125, 125, 220)); fg.fillRect(sx, R.y + 4, ex - sx, R.height - 8);
        }
        fg.setColor(Color.WHITE); fg.drawString(name, tx, ty);
        if (System.currentTimeMillis() % 1000 < 550) fg.drawLine(tx + caretPx, R.y + 6, tx + caretPx, R.y + R.height - 6);
        fg.dispose();
    }
    
    static int createSeedCaret = 0;
    static int createSeedScroll = 0;
    static int createSeedAnchor = 0;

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
    
    static volatile boolean seedFocused = false;

    private void createWorldClick(int sx, int sy) {
        final Point m = toMenu(sx, sy, createUiScale());
        final Widget k = createLayout().hit(m.x, m.y);
        final Wid id = k == null ? null : k.id();
        if (ampEditFocused && id != Wid.AMP_FIELD) commitAmpEdit(); // leaving the field applies it
        if (id == null) return;
        switch (id) {
            case NAME -> {
                rgbEditChannel = -1; rgbEdit = "";
                seedFocused = false;
                ampEditFocused = false;
                createNameCaret = createNameAnchor = caretFromX(createWorldName, pal(Font.PLAIN, 16), m.x - (k.r().x + 10) + createNameScroll);
            }
            case SEED -> {
                rgbEditChannel = -1; rgbEdit = "";
                seedFocused = true;
                ampEditFocused = false;
                createSeedCaret = createSeedAnchor = caretFromX(seed, pal(Font.PLAIN, 16), m.x - (k.r().x + 10) + createSeedScroll);
            }
            case GAMEMODE -> createSurvival = !createSurvival;
            case CAVES -> caves = !caves;
            case TERRAIN -> terrain3D = !terrain3D;
            case AMP_NORMAL, AMP_HIGH, AMP_ULTRA -> {
                amp = AMPS[id.ordinal() - Wid.AMP_NORMAL.ordinal()];
                ampEdit = Double.toString(amp); ampCaret = ampAnchor = ampEdit.length(); ampEditFocused = false;
            }
            case AMP_FIELD -> {
            	seedFocused = false;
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
        FLIGHT, DIST, FOV, REACH, DEGREES, CLASSIC, BITWISE, FREEZE, LANTERN, AO,
        FOG_LABEL, FOG_R, FOG_G, FOG_B, FOG_SWATCH, FOG_HEX, FOG_PICK, BACK,           // FOG_R/G/B must stay consecutive
        NAME, SEED, HINT, GAMEMODE, CAVES, TERRAIN, AMP_NORMAL, AMP_HIGH, AMP_ULTRA, AMP_FIELD, CANCEL, CREATE } // AMP_* must stay consecutive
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
            L.row(SLD_H, sld(Wid.REACH, "Block Reach", (reach - 2) / 48.0, Integer.toString(reach)));
            L.row(32, btn(Wid.DEGREES, "Use Degrees: " + (degrees ? "ON" : "OFF")));
            L.gap(6);
            L.row(28, btn(Wid.CLASSIC, "Classic Mode: " + (classic ? "ON" : "OFF")), btn(Wid.BITWISE, "Bitwise Mode: " + (xor ? "ON" : "OFF")));
            L.row(28, btn(Wid.FREEZE, "Freeze Time: " + (freezeTime ? "ON" : "OFF")), btn(Wid.LANTERN, "Lantern: " + (lanternEnabled ? "ON" : "OFF")));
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

    /** Create World screen. Starts below the title. */
    private static Lay buildCreate(int x0, int w, int top) {
        final Lay L = new Lay(x0, w, top);
        L.row(36, custom(Wid.NAME));
        L.row(14, hint(Wid.HINT, "Name: letters, numbers, _ and - (max 32 chars)"));
        L.row(36, custom(Wid.SEED));
        L.row(14, hint(Wid.HINT, "Seed: letters, numbers"));
        L.row(32, btn(Wid.GAMEMODE, "Gamemode: " + (createSurvival ? "Survival" : "Creative")));
        L.row(32, btn(Wid.CAVES, "Cave Generation: " + (caves ? "ON" : "OFF")));
        L.row(32, btn(Wid.TERRAIN, "3D Terrain: " + (terrain3D ? "ON" : "OFF")));
        L.gap(6);
        final Widget[] a = new Widget[3];
        for (int i = 0; i < 3; i++) a[i] = btn(WIDS[Wid.AMP_NORMAL.ordinal() + i], AMP_NAMES[i], amp == AMPS[i] ? 3f : 1f); // thick border = selected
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
            case FOV -> setFov(FOV_MIN + (FOV_MAX - FOV_MIN) * t);
            case REACH -> reach = (byte) (2 + Math.round(t * 48));
            case AO -> AO_STRENGTH = Math.round(t * 100) / 100.0;
            default -> { }
        }
    }

    /** Every settings button's effect, in one switch. */
    private void settingsAction(Wid id) {
        switch (id) {
            case SOUND -> sound = !sound;
            case MUSIC -> musicEnabled = !musicEnabled;
            case GUI_SCALE -> scale = (byte) (Math.clamp(scale, 1, 3) % 3 + 1);
            case EXTRA -> settingsPage = 1;
            case APPLY -> { if (rgbEditChannel >= 0) applyRgbEdit(); settingsMenu = false; settingsPage = 0; }
            case DEGREES -> degrees = !degrees;
            case CLASSIC -> classic = !classic;
            case BITWISE -> toggleXor();
            case FREEZE -> freezeTime = !freezeTime;
            case LANTERN -> lanternEnabled = !lanternEnabled;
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
        if (k == null) return;
        if (k.kind() == WKind.SLIDER) {
            menuSliderTarget = k.id().ordinal(); // dragging continues in menuSliderDrag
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
            scale = (byte) autoGuiScale(wd);
            setFov(autoFov(wd));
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
        //final boolean sSurvival; 
        final int gamemode;
        final double sFlightSpeed; final int sHealth; final byte[][] sInvId; final int[][] sInvCount;
        final int sBonusHealth, sHasteLevel;
        final long[] tele;
        final long seed;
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
            //sSurvival = Nexus.survival; 
            this.gamemode = Nexus.gamemode.ordinal();
            sFlightSpeed = Nexus.flight; sHealth = Nexus.health;
            sInvId = copyIds(); sInvCount = copyCounts();
            sBonusHealth = Activator.bonusHealth; sHasteLevel = Activator.hasteLevel;
            this.seed = Nexus.seedL;
            tele = Activator.snapshotTeleporters();
        }
    }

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

    private static void saveOnShutdown() {
        if (shutdownSaveStarted) return;
        shutdownSaveStarted = true;
        try {
            File file = activeSaveFile;
            if (persistentStorage && file != null) {
                long deadline = System.currentTimeMillis() + 15_000L;
                while (saveInProgress.get() && System.currentTimeMillis() < deadline)
                    Thread.sleep(25L);
                writeSave(new SaveSnapshot(file, changedChunkSnapshot()));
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

    private static void writeSaveLocked(SaveSnapshot s) {
        Path target = s.file.toPath();
        Path tmp = target.resolveSibling(target.getFileName() + ".tmp");
        try {
            try (DataOutputStream out = new DataOutputStream(new BufferedOutputStream(Files.newOutputStream(tmp), 1 << 16))) {
                out.writeInt(MAGIC);
                out.writeLong(s.seed);
                out.writeLong(s.pxi); out.writeDouble(s.pxf); out.writeLong(s.pyi); out.writeDouble(s.pyf); out.writeLong(s.pzi); out.writeDouble(s.pzf);
                out.writeDouble(s.pyaw); out.writeDouble(s.ppitch); out.writeShort(s.renderDistance);
                out.writeLong(s.worldTime); out.writeBoolean(s.flight); out.writeBoolean(s.worldCaves); out.writeBoolean(s.worldTerrain3D);
                out.writeDouble(s.amplitude); out.writeDouble(s.fr); out.writeDouble(s.fg); out.writeDouble(s.fb);
                out.writeBoolean(s.worldClassic); out.writeBoolean(s.worldXor);
                out.writeByte(s.gamemode); 
                out.writeDouble(s.sFlightSpeed); out.writeInt(s.sHealth);
                out.writeInt(s.sBonusHealth); out.writeInt(s.sHasteLevel);
                for (int p = 0; p < INV_PAGES; p++)
                    for (int i = 0; i < INV_SLOTS; i++) { out.writeByte(s.sInvId[p][i]); out.writeInt(s.sInvCount[p][i]); }
                writeChunks(out, s);
            }
            if (Files.isRegularFile(target)) {
                final Path backup = target.resolveSibling(target.getFileName() + ".bak");
                try {
                    final boolean stale = !Files.exists(backup) || System.currentTimeMillis() - Files.getLastModifiedTime(backup).toMillis() > 60_000L;
                    if (stale) Files.copy(target, backup, StandardCopyOption.REPLACE_EXISTING);
                } catch (IOException backupError) { System.err.println("Could not refresh world backup: " + backupError); }
            }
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
            for (var e : s.chunks.entrySet()) {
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
            return m == MAGIC || m == MAGIC_V9 || m == MAGIC_V8;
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
            SplitDecimal sx=new SplitDecimal(random.nextInt(65536)-32768+0.5), sz=new SplitDecimal(random.nextInt(65536)-32768+0.5);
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
        JOptionPane.showMessageDialog(frame, "Failed to load world:\n" + first.getMessage());
    }

    private static void loadWorld(File source, File save) throws Exception {
        final int MAX_BLOB = 2 * VOL + 16;
        try (var in = new DataInputStream(new BufferedInputStream(Files.newInputStream(source.toPath()), 1 << 16))) {
            final int magic = in.readInt();
            if (magic != MAGIC && magic != MAGIC_V9 && magic != MAGIC_V8) throw new IOException("Not a Nexus save");
            Nexus.seedL = in.readLong();
            final SplitDecimal nx = new SplitDecimal(in.readLong(), in.readDouble());
            final SplitDecimal ny = new SplitDecimal(in.readLong(), in.readDouble());
            final SplitDecimal nz = new SplitDecimal(in.readLong(), in.readDouble());
            final double nYaw = in.readDouble(), nPitch = in.readDouble();
            final short nDist = in.readShort();
            final long nTime = in.readLong();
            final boolean nFly = in.readBoolean(), nCaves = in.readBoolean(), nT3 = in.readBoolean();
            final double nAmp = in.readDouble(), nRed = in.readDouble(), nGreen = in.readDouble(), nBlue = in.readDouble();
            final boolean nClassic = in.readBoolean(), nXor = in.readBoolean();
            final Gamemode mode = Gamemode.fromOrdinal(in.readByte());
            final double nFlightSpeed = in.readDouble();
            final int nHealth = in.readInt();
            int nBonus = 0, nHaste = 0;
            if (magic != MAGIC_V8) { nBonus = in.readInt(); nHaste = in.readInt(); }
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
            final boolean legacyKeys = magic != MAGIC;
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
            Activator.setUpgrades(nBonus, nHaste);
            applyState(mode, nFlightSpeed, nHealth, nInvId, nInvCount);
            textures();
            velX = velY = velZ = 0;

            setDist(nDist);
            reloadChunks(false);
            savedChunks.putAll(loaded);
            Activator.setTeleporters(nTele);
            for (Pos3 k : loaded.keySet()) userTopY = Math.min(userTopY, k.y() * SIZE);
            activeSaveFile = save;
            persistentStorage = true;
            if (magic != MAGIC) { requestedSaveFile = save; saveRequested = true; say("Save upgraded to NXSA"); }
            repairSavedSpawnIfBlocked();
            mainMenu = false;
            frame.setCursor(hidden);
            frontScreen = 0;
            lock = true; focus = true;
            lastPersistentSave = System.currentTimeMillis();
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

    private void modifyUiClick(int mx,int my) {
        int w=Math.min(520,width-32),h=MODIFY_H,x=(width-w)/2,y=(height-h)/2,rowY=y+58;
        for(int i=0;i<modifyValues.length;i++){ Rectangle r=new Rectangle(x+190,rowY+i*34,w-220,27); if(r.contains(mx,my)){modifyFocus=i; String val=modifyValues[i]==null?"":modifyValues[i]; FontMetrics fm=getFontMetrics(pal(Font.PLAIN,14)); int target=mx-(r.x+9); modifyCaret=0; while(modifyCaret<val.length() && fm.stringWidth(val.substring(0,modifyCaret+1))<target) modifyCaret++; modifyAnchor=modifyCaret; repaint();return;} }
        int by=y+h-52;
        if(new Rectangle(x+20,by,(w-48)/2,32).contains(mx,my)) { applyModifyValues(); return; }
        else if(new Rectangle(x+28+(w-48)/2,by,(w-48)/2,32).contains(mx,my)) { modifyUi=false;dialogOpen=false;repaint();return; }
        repaint();
    }

    private void openModifyDialog() {
        if (gamemode.isSurvival()) return;
        modifyUi = true; dialogOpen = true; lock = false;
        frame.setCursor(Cursor.getDefaultCursor());
        velX = velY = velZ = 0;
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
            "Snowy Biome", "Icy Biome", "Desert Biome", "Plains Biome", "Autumn Forest", "Menger Sponge",
            "Mountain Range", "Giant Pyramid"
    };
    static int locTarget;
    static volatile String locMsg = "";
    static volatile long locMsgTime;
    private static final AtomicBoolean locBusy = new AtomicBoolean();

    static void say(String s) {
        locMsg = s;
        locMsgTime = System.currentTimeMillis();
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
            if (biome == CB_SNOW && Terrain.biomeAt(wx, wz) <= 1.4)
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
        double n = Terrain.biomeAt(wx, wz);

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
            if (Terrain.mountainRaw(wx, wz) < MTN_LO) return null; // cheap reject before the full lift calculation
            double l = Terrain.mountainLift(wx, wz);
            return l > MTN_H * 0.35 ? new double[] { wx + 0.5, TBASE - l, wz + 0.5 } : null;
        }
        if (t == 14) {
            Pyramid.PyramidSite s = Pyramid.pyramidSite(gx, gz);
            return s == null ? null : new double[] { s.ax() + 0.5, s.baseY() - Pyramid.PYR_H - 4, s.az() + 0.5 };
        }
        if (t == 12) {
            MengerSite s = mengerSite(gx, gz);
            return s.valid ? new double[] { s.ax + 0.5, s.surface - s.size / 2.0 + 0.5, s.az + 0.5 } : null;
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
        return t >= 2 || (h[1] >= TBASE + 40 && h[1] <= BASIN_MAX_Y + 64);
    }

    /** Square rings of cells around the player, stopping once no farther ring can hold a closer hit. */
    private static double[] search(int t, long px, long pz) {
        final int cell = t < 2 ? BASIN_CELL : t < 7 ? 32 : t == 12 ? MENGER_CELL : t == 13 ? 512 : t == 14 ? Pyramid.PYR_CELL : 64;
        final double limit = (t == 13 || t == 14) ? 100000 : LOCATE_RADIUS;
        final int rings = (int) Math.ceil(limit / cell);
        final long cx = Math.floorDiv(px, (long) cell), cz = Math.floorDiv(pz, (long) cell);
        double[] best = null;
        double bestD2 = limit * limit;
        for (int r = 0; r <= rings; r++) {
            double ringMin = Math.max(0, r - 1) * (double) cell;
            if (best != null && ringMin * ringMin > bestD2) break;
            for (long dx = -r; dx <= r; dx++)
                for (long dz = -r; dz <= r; dz += (Math.abs(dx) == r || r == 0) ? 1 : 2L * r) {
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
            Basin.clear();
            MENGER_SITES.clear();
            Pyramid.clear();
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

    /** Asks the JVM to collect and shrink the heap. Throttled to once per 10 s and run off the main thread. */
    static void requestHeapTrim() {
        final long now = System.currentTimeMillis();
        if (now - lastHeapTrim < 10_000L || !heapTrimBusy.compareAndSet(false, true)) return;
        lastHeapTrim = now;
        Thread.ofPlatform().name("nexus-heap-trim").daemon().start(() -> {
            try { System.gc(); } finally { heapTrimBusy.set(false); }
        });
    }

    /** Main thread only. Drops every loaded chunk and any in-flight generation so nothing stale survives. */
    static void reloadChunks(boolean keepEdits) {
        GpuTracer.biomeGen++;
        MENGER_SITES.clear();
        Pyramid.clear();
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
        if (gamemode.isSurvival()) return;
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

    public static byte[] denseBuf() {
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
        if (gamemode == Gamemode.CREATIVE && !paused && !dialogOpen && code == KeyEvent.VK_F10) { paused=true; settingsMenu=false; lock=false; frame.setCursor(Cursor.getDefaultCursor()); openModifyDialog(); return; }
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
        if (code == KeyEvent.VK_ESCAPE) { paused=true; settingsMenu=false; quitConfirm=false; lock=false; frame.setCursor(Cursor.getDefaultCursor()); synchronized(input){input.clear();} velX=velY=velZ=0; repaint(); return; }
        if (code == KeyEvent.VK_F2) { takeScreenshot(); return; }
        if (code == KeyEvent.VK_O) {
            long now = System.currentTimeMillis();
            if (now - lastBlockLightDensityKey >= 250) {
                lastBlockLightDensityKey = now;
                int density = blockLightDensity;
                blockLightDensity = density >= 16 ? 1 : density << 1;
                lightVer++;
                say("Block light density: " + blockLightDensity + "x" + blockLightDensity);
                update = true;
                repaint();
            }
            return;
        }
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
        yaw += (mousePos.x - centerX) * sensitivity;
        pitch -= (mousePos.y - centerY) * sensitivity;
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
        if (!paused && !dead) center();
        inside = true;
        if (frame.isFocused() && !lock)
            mouse();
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

    @Override
    public void mouseWheelMoved(MouseWheelEvent e) {
        if (mainMenu && frontScreen == 1) {
            int gui=frontGuiScale(), listH=Math.min(238*gui,Math.max(82*gui,height/4+10*gui));
            int visible=Math.max(1,(listH-12*gui)/(36*gui));
            int count=discoverSharedWorlds().size();
            worldScroll=Math.max(0, Math.clamp(count - visible, 0, worldScroll + Integer.signum(e.getWheelRotation()) * Math.max(1, Math.abs(e.getWheelRotation()))));
            repaint(); return;
        }
        if (dead) return;
        int len = hotbar.length;
        int h = heldBlock + (e.getUnitsToScroll() < 0 ? -1 : 1);
        if (h < 0) h = len - 1;
        if (h >= len) h = 0;
        heldBlock = (byte) h;
    }

    public void keyTyped(KeyEvent e) {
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
    
    /** Returns the nearest basin's cave-biome fog type near/inside a basin. */
	public static int basinFogBiome(long wx, long wy, long wz) {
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
				weight = Math.max(weight, 1.0 - MathHelper.smoothstep(0.78, 1.65, shape));
			}
		return weight;
	}
    
}

