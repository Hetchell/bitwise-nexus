package bitwise;

import static bitwise.Nexus.ACTIVATOR;
import static bitwise.Nexus.AIR;
import static bitwise.Nexus.BIRCH_LOG;
import static bitwise.Nexus.BIRCH_PLANKS;
import static bitwise.Nexus.BRICKS;
import static bitwise.Nexus.COAL;
import static bitwise.Nexus.COAL_ORE;
import static bitwise.Nexus.COPPER;
import static bitwise.Nexus.COPPER_ORE;
import static bitwise.Nexus.DYNAMITE;
import static bitwise.Nexus.EMERALD;
import static bitwise.Nexus.GLASS;
import static bitwise.Nexus.GOLD;
import static bitwise.Nexus.GOLD_ORE;
import static bitwise.Nexus.HASTE_CRYSTAL;
import static bitwise.Nexus.HEART_CRYSTAL;
import static bitwise.Nexus.IRON;
import static bitwise.Nexus.IRON_ORE;
import static bitwise.Nexus.MASK;
import static bitwise.Nexus.MAX_HEALTH;
import static bitwise.Nexus.MINOR_REGEN_CRYSTAL;
import static bitwise.Nexus.OAK_LOG;
import static bitwise.Nexus.OAK_PLANKS;
import static bitwise.Nexus.REGEN_CRYSTAL;
import static bitwise.Nexus.RHODONITE;
import static bitwise.Nexus.RUBY;
import static bitwise.Nexus.SAND;
import static bitwise.Nexus.SHIFT;
import static bitwise.Nexus.TANZANITE;
import static bitwise.Nexus.TELE_TAG;
import static bitwise.Nexus.TOPAZ;
import static bitwise.Nexus.block;
import static bitwise.Nexus.chunkDirty;
import static bitwise.Nexus.commitInventory;
import static bitwise.Nexus.consumeHeld;
import static bitwise.Nexus.dead;
import static bitwise.Nexus.fallDist;
import static bitwise.Nexus.getBlock;
import static bitwise.Nexus.getType;
import static bitwise.Nexus.health;
import static bitwise.Nexus.heldBlock;
import static bitwise.Nexus.hotbar;
import static bitwise.Nexus.isLeaves;
import static bitwise.Nexus.moveTo;
import static bitwise.Nexus.posStr;
import static bitwise.Nexus.restore;
import static bitwise.Nexus.savedChunks;
import static bitwise.Nexus.say;
import static bitwise.Nexus.setBlock;
import static bitwise.Nexus.survival;
import static bitwise.Nexus.world;

import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.IOException;
import java.util.Arrays;
import java.util.HashMap;
import java.util.LinkedHashMap;

import bitwise.Nexus.Cold;
import bitwise.Nexus.Pos3;

public final class Activator {
	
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
        if (use(id) && Nexus.gamemode.isSurvival()) consumeHeld();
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
        if (Nexus.gamemode.isSurvival() && r.item != AIR) { // all-or-nothing; creative has every item in its hotbar page already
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
        fallDist = 0;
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
