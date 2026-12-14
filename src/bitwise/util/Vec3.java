package bitwise.util;

public final class Vec3 {
    public double x, y, z;

    public Vec3(double val) {
        x = y = z = val;
    }

    public Vec3(double x, double y, double z) {
        this.x = x;
        this.y = y;
        this.z = z;
    }

    public static void lerp(Vec3 a, Vec3 b, double t, Vec3 out) {
        out.x = a.x + (b.x - a.x) * t;
        out.y = a.y + (b.y - a.y) * t;
        out.z = a.z + (b.z - a.z) * t;
    }

    public static Vec3 rgb(int rgb) {
        return new Vec3(((rgb >> 16) & 0xFF) / 255.0, ((rgb >> 8) & 0xFF) / 255.0, (rgb & 0xFF) / 255.0);
    }
}
