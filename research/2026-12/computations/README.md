# Exact computations for Erdős problem 307

For a finite prime set `S`, write `D(S)` for its product, `N(S) = sum(D(S)/p for p in S)`, and `sigma(S) = N(S)/D(S)`. A solution requires both exact equalities `N(P)=D(Q)` and `N(Q)=D(P)`. These programs test explicitly stated families and arithmetic certificates. The unrestricted existence question remains open.

| Directory | Reproduced statement | Entry point from that directory |
| --- | --- | --- |
| [two-more](two-more/README.md) | No two fresh prime factors complete any of 60,780 listed blocks in the three-prime construction with `q=3` | `python3 -B review.py` |
| [paired](paired/README.md) | 44,096 positive nonsquare discriminants exclude the specified one-factor completions on both sides, at every height | `python3 -B paired.py` and `python3 -B review.py` |
| [squarefree-halves](squarefree-halves/README.md) | A 228-step ECPP certificate verifies a 2,221-digit prime. In its explicit construction 211 distinct primes and 208 exact local divisibilities are verified | `python3 -B independent_ecpp.py` |
| [frame283](frame283/README.md) | For the fixed 59-prime core, the smaller of the two fresh primes is strictly less than 100,000,000 | `python3 -B replay_upper.py --full --threads 8` |
| [eleven19](eleven19/README.md) | A 61-prime solution cannot have an eleven-term side beginning with 2, 5, 7, 19 | `python3 -Bu replay.py --jobs 8 --high-jobs 2` |
| [marked](marked/README.md) | Integer certificates for the marked-core census, including the fresh closures of zero-based cases 2 and 38 | Follow the version-specific commands in the directory README |

### Environment

Run the examples with assertions enabled in Python 3.10 or newer. The larger replays were tested on 64-bit GNU/Linux. The C++ replays use a C++17/20 compiler, GMP with the C++ interface and, for the fixed 283 core, OpenMP and GNU time. The ECPP and Lenstra checks require PARI/GP with `primecertisvalid` and `divisorslenstra`. Set `GP` or `GMP_PREFIX` for a locally installed copy, or install the system packages. Individual directories state their requirements and measured costs. Use a disposable writable copy for scripts that regenerate data or historical logs. The public manifests list file SHA-256 digests relative to their directory.

All claims in this directory have the scope of their input conditions. Synthetic coefficient controls and the example satisfying a single crossing are marked explicitly. The Lean statements and their build instructions are distributed separately. The retained license in [frame283/prior](frame283/prior/UPSTREAM-LICENSE) accompanies the historical source there.
