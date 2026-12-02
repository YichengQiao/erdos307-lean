# A fourth prime of 19 on an eleven-term side

Suppose two finite sets of primes satisfy the reciprocal-product equation and their union has 61 elements. An eleven-element side cannot start, in increasing order, with 2, 5, 7, 19. The computation has no input height bound on the largest prime of that side. Earlier work supplies the separate exclusions for other prefixes.

The finite sector has 3,281 ordered shards and 13,437,504 nine-prime prefixes. It tests 1,836,517,324 ten-prime cores when the tenth prime is at most 3,000. The high sector has 803 shards and 3,285,882 nine-prime prefixes, with 2,380,903,804 lookups to recover the last coordinate on the opposite side. In this sector the tenth and eleventh primes may both exceed 3,000. The height bound 1,079 applies to the opposite fifty-prime side. The archived ledger has zero unresolved endings. See [the mathematical details](METHOD-zh.md) and [the final counts](verified.json).

```sh
python3 -B check_ledger.py
python3 -B positive_recovery.py
python3 -Bu replay.py --jobs 8 --high-jobs 2
```

The first command checks ordering, counts and the SHA-256 digest of each sector in the stored ledger. The last command regenerates all shards in a new temporary directory and compares their complete canonical byte stream with `shards.jsonl.gz`. It also runs independent finite-sector samples and high-sector checks, and exercises synthetic positive recovery. The full reference run took 836 seconds with eight finite-sector and two high-sector workers. Use Linux, Python 3.10+, g++ with C++17 and GMP development headers/libraries including libgmpxx. Set `GMP_PREFIX` for a non-system installation. Allow several GiB of temporary storage. Lower the worker counts to share CPU with other jobs.

The original assembly used earlier archives to retrieve fixed C++ sources. Their five required templates are included as plain source under `src/templates`; the generator applies the same substitutions and uses the same canonical shard digests.
