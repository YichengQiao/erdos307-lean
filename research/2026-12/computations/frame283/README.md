# The smaller extra prime on the fixed 283 support

Let F consist of the primes at most 271 and the prime 283. Suppose two finite prime sets solve the reciprocal-product equation and their union is F with two distinct new primes u<v. The combined computation gives u<100,000,000. The lower-end ledger also requires u=1087, u=1471, or 1500<u. This is an external exact computation. The companion Lean package establishes the lower-end alternatives for each fresh prime. The upper bound does not assume a height limit on v.

The inherited same-side test checks every allocation modulo its pivot primes. Files under prior contain the complete two enumeration tables and a stand-alone C++ implementation. The inherited analytic masses in prior/mass/README.md derive outward-rounded closed windows on both roots from the positivity of the two new terms. In an opposite-side split put 2 in X, let Y=F minus X, and write a,b for their products and A,B for their reciprocal-sum numerators. Rigidity gives A x+a=b y and B y+b=a x, so the unique tails are x=(b²+aB)/e and y=(a²+bA)/e with e=ab−AB>0. The 58 undecided memberships are exhaustive. The earlier search used exact GMP division on every window match for min(x,y)≥10^11. The suite regenerates all 8,993 bands and the windows of that baseline byte for byte.

For each smaller shell [L,U) use the same windows at L. The fixed core forces x and y both 3 or both 7 modulo 8 (the theorem tail_classes in prior/Scenario283.lean). Let g=a/2, τ=prod(F)/2 modulo 8, s be the odd primes in X summed modulo 8, and T the sum of all odd primes modulo 8. Then a/g=2, b/g=τ, A/g=1+2s, B/g=τ(T−s) modulo 8. Substitution in both cross equations leaves s=3 or 7 for the given core. Either class makes e odd. Compute both quotients modulo 2^64 by inversion of e. Since U<2^64 and at least one actual tail is in [L,U), a mask can survive only if at least one of the two residues is in that interval. Each survivor receives a full GMP frame check. The larger tail may exceed 2^64. The tiles partition closed integer sums without removing equal weights.

| Smaller-tail shell | Modulo 8 survivors | Modulo 2^64 survivors | Positive rational frames | Both rational tails at least L | Integral pair |
|---|---:|---:|---:|---:|---:|
| [10^10,10^11) | 327,210,733 | 4 | 4 | 2 | 0 |
| [10^9,10^10) | 3,272,202,270 | 1 | 1 | 1 | 0 |
| [10^8,10^9) | 32,722,013,744 | 2 | 2 | 0 | 0 |

An alternative four-part permutation enumerated 1,308,844,609 unfiltered matches in the first shell and applied modulo 8 afterwards. It recovered the same four masks and their two residues. An independent rational calculation recovers the actual fractional tails for all seven word survivors across the three shells. The controls check 16,384 genuine masks and 45 planted boundary and wrap-around frames. A non-author separately checked the modulo 8 reduction and the word-filter completeness. The lower two shells use the primary exhaustive matcher. The historical two same-side raw tables agree on every pivot.

## Replay

Use GNU/Linux, Python 3, g++ with OpenMP/C++20, GMP development headers, GNU time and PARI/GP. If needed, supply the GMP installation prefix in GMP_PREFIX, or the full GP executable in GP with its runtime libraries on LD_LIBRARY_PATH. Run from an independent extracted copy. The concise pass checks the entire manifest, the two same-side tables, all lower factors and grids, the small controls and all seven terminal survivors.

```sh
python3 -B replay_upper.py
python3 -B replay_upper.py --full --threads 8
```

The full command recomputes the baseline, all three modular sweeps and the alternate first-shell enumeration. The lowest shell took 237 seconds with ten threads on the original host. Expected band tables include every zero-count band. For a full regeneration of the earlier same-side traversal run the following separately in an extracted copy.

```sh
cd prior
g++ -O3 -std=c++20 -pthread independent283.cpp -o rerun283
./rerun283 core.txt 0 58 4 independent.tsv
python3 compare.py
```

