package bitwise.util;

import java.util.Arrays;

/** Primitive growable list: replaces LinkedHashSet<Long> (a boxed Long + entry per element). */
public final class LongList {
    private long[] a = new long[8];
    private int n;
    
    public void add(long v) { 
    	if (n == a.length) a = Arrays.copyOf(a, n << 1); a[n++] = v; 
    }
    
    public int size() { 
    	return n; 
    }
    
    public long get(int i) { 
    	return a[i]; 
    }
}
