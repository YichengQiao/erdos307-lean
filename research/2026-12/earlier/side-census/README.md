# Side sizes at support size 61

Suppose two finite prime sets have reciprocal sums with product one, and their union has size 61. Exact computations exclude sides with fewer than 11 primes, and separately exclude a side with 12 primes. The 11+50 split remains possible under these particular tests.

For a prime set $S$, write $D(S)=\prod_{p\in S}p$ and $N(S)=\sum_{p\in S}D(S)/p$. Since the numerator is a unit at every prime divisor of the denominator, the two reduced fractions give $N(P)=D(Q)$ and $N(Q)=D(P)$. In particular $P$ and $Q$ are disjoint. The case of a side of size $k$ therefore has $61-k$ primes on the other side.

## Coverage through size 10

| Side size | Scope of the evidence |
| --- | --- |
| 0–4 | The Lean baseline proves at least five on each side. [Original theorem](https://github.com/YichengQiao/erdos307-lean/blob/1e734662c7e994e0fef252bfff1170dadb6e32c5/Erdos307/Side61.lean) |
| 5–8, 10 | Earlier complete side enumerations covered 5, 7, 8 and 10. Size 6 was also excluded by the Lean declaration `Erdos307.FiveLeft.neither_six`. The SHA-256 of the original combined archive containing these cases and the initial size-9 reductions is in [source identifiers](sources.tsv). |
| 9 | The initial reductions leave the first three primes $(2,3,t)$ with $t=5,7,11,13,17$. The five disjoint branch ledgers below give the finite and large-tail populations. |

| Third prime | Finite eight-prime cores | Seven-prime cores admitting two large tails |
| ---: | ---: | ---: |
| 5 | 13,928,814 | 38,666 |
| 7 | 535,711,592 | 5,242,449 |
| 11 | 219,878,096 | 1,924,028 |
| 13 | 113,983,494 | 954,211 |
| 17 | 32,091,469 | 229,682 |

The sum of the reciprocals of the smallest 58 primes plus $3/3001$ is strictly below 2, whereas any solution has total reciprocal sum at least 2. Thus at most two support primes can exceed 3000. The size-9 calculation splits at the eighth prime of the chosen side. When it is at most 3000, the eighth-prime prefix is bounded and the last prime is treated by integer identities, congruences and reciprocal-sum bounds. When the eighth prime exceeds 3000, both large primes are on that side. Enumeration of the other side, followed by recovery of the missing product and sum, checks their full range.

Run `python3 -B verify_counts.py` here to verify the published size-9 terminal counts, the transitions between successive filters, and the cross-checks below for size 12. For size 9 the files reproduce the final ledgers. The original larger enumerations for sizes up to 10 are identified by hash for provenance. The complete lower bound of 11 is an external computational result.

## The separate 12+49 computation

The parity of the reduced numerator puts 2 on the 49-prime side. Product and reciprocal-mass bounds then force the 12-prime side to start with one of $(3,5,11,13)$ and $(3,5,7,r)$ for $r=11,13,17,19$. All subsequent branches are checked using the integer identities above. The last prime has no imposed height cutoff.

The 24 rows contain 304,348,037 bounded eleven-prime cores and 505,571 ten-prime cores for the two-large-tail case. The two largest subtrees have 270 and 148 recorded shards. The quick check compares each shard with its planned row counts and verifies that the two final filters have empty survivor files. [All 24 rows](twelve-totals.txt)

For complete regeneration, use Python 3.12 or newer, GNU coreutils, a C++ compiler and GMP development headers on Linux. Run the following commands from this directory. The optional `GMP_PREFIX` sets the library prefix for non-system installations.

```sh
mkdir twelve-work
tar -xzf twelve-replay.tar.gz -C twelve-work
cd twelve-work
python3 -Bu replay_all.py --jobs 4
```

The kit contains the C++ and Python sources, initial conditions, pinned per-shard hashes and reference results. The original complete replay recorded `Verified all elapsed 575.76 exit 0`. This public kit preserves the computation and its expected data, omits the original machine logs, and regenerates the package manifests. [Replay kit](twelve-replay.tar.gz) · [Source identifiers](sources.tsv)
