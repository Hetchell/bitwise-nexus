package bitwise.util;

import java.math.BigDecimal;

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
