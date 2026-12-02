# A three-prime left side and two squarefree factors

For distinct odd primes `q` and `Y=(q+2)m²−2` with positive odd `m`, take `P={2,q,Y}`. Then `N(P)=UV` with coprime odd factors `U=(q+2)m−2`, `V=(q+2)m+2`. If `UV` is squarefree, the only possible partner consists of its prime divisors. The remaining crossing is characterized by the two integer branches in [METHOD.md](METHOD.md).

**Certified partial construction.** At index 41 in `mass-candidate.json`, `Y` is a 2,221-decimal-digit prime. A 228-step elliptic-curve certificate is supplied in both readable and PARI binary form. The fixed left set is `{2,3,Y}`. Of the prime factors required on the right, 103 are assigned to U and 105 to V. All 211 listed primes are distinct, each prescribed factor on the right has valuation one, and its local condition `N(P)/p ≡ D(P) (mod p)` holds. The fixed reciprocal mass exceeds two. Two residual factors of 836 and 832 decimal digits remain. Their full factorizations and derivative numerators are undetermined, so the reciprocal-product equation is open for this parameter.

```sh
python3 -B verify_ecpp.py
python3 -B independent_ecpp.py
python3 -B deficits.py
python3 -B residual_ranks.py
```

The first two verifiers check the exact subject integer and the certificate with PARI. The independent check also recomputes the parameter from Y and verifies all 208 square-modulus congruences. They take seconds to about a minute, without repeating certificate generation. The binary certificate SHA-256 is `e70d9eb85cf6db4ae27235171bb22d86faed0924eeed8bbce615d04813e36642`. `mass-candidate.log` records the earlier probable-prime discovery. The subsequent ECPP verification proves primality.

**Additional finite searches and controls.** The first-cross example in `positive-first.json` has 3+63 actual primes and gives exactly `N(P)=D(Q)`. Its reciprocal product is about 0.821714 and the other crossing fails. A separate divisor search completely eliminates 246 prescribed cores across 984 cases and 8,742 signed divisor classes. Its cuts cover every possible prime height for the indicated one-factor extension. The rank and three-factor checks constrain the biased branch; the small and synthetic coefficient tests are recorded separately.

```sh
python3 -B controls.py
python3 -B first_control.py
python3 -B inverse.py
python3 -B small.py
python3 -B rank_law.py
python3 -B triple.py 8001
python3 -B mass_seed.py
python3 -B mass_candidate.py
python3 -B check_candidate.py
```

Python 3.10+ and PARI/GP are sufficient. Put `gp` on PATH or set `GP`. These single-process checks take seconds to several minutes each. `exact_candidate.py` is optional ECPP generation (substantially more time and memory); run it on a scratch copy after moving any existing binary certificate out of that copy. `ecm_candidate.py` optionally repeats the finite factor searches with GNU GMP-ECM. The two parameter sets are its defaults and `60 40 30000 3000000`. No factor was found in those bounded searches.
