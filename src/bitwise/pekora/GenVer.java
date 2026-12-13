package bitwise.pekora;

import java.util.Arrays;

public abstract class GenVer {
	
	abstract public void remove();
	
	abstract public void populate(byte[] data, long cx, long cy, long cz);
	
	
	public double[] setReturnArray(ThreadLocal<double[]> arr, int size) {
		double[] s = arr.get();
		if (s == null || s.length < size) {
			s = new double[size];
			arr.set(s);
		}
		Arrays.fill(s, 0, size, 0.0D);
		return s;
	}

	@FunctionalInterface
	public interface ArrayFiller {

		double[] fill(int size);

	}

}
