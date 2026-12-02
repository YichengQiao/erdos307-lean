"""Certified integer outer bounds for the two reciprocal-mass windows."""
import argparse
from fractions import Fraction
from math import isqrt
from pathlib import Path


def bounds(primes, tail_min, scale):
    h = sum((Fraction(1,p) for p in primes), Fraction())
    if h*h <= 4:
        raise ValueError("this two-window case needs core mass above two")
    lo = (h*h-4) * scale**2
    hi = lo + 4 * (h/tail_min + Fraction(1,tail_min**2)) * scale**2
    root_lo = isqrt(lo.numerator // lo.denominator)
    root_hi = isqrt(hi.numerator // hi.denominator) + 1
    center = h*scale
    below = center.numerator // center.denominator
    above = -(-center.numerator // center.denominator)
    n = len(primes)
    return [((below-root_hi)//2-n,(above-root_lo+1)//2),
            ((below+root_lo)//2-n,(above+root_hi+1)//2)]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("core",type=Path)
    ap.add_argument("minimum",type=int)
    ap.add_argument("out",type=Path)
    args = ap.parse_args()
    primes = list(map(int,args.core.read_text().split()))
    bands = bounds(primes,args.minimum,1<<60)
    args.out.write_text("\n".join(f"{a} {b}" for a,b in bands)+"\n")
    print("threshold",args.minimum,"full-side fixed-point windows",bands)


if __name__=="__main__":
    main()
