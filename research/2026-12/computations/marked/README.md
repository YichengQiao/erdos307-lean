# Marked prime cores

A row fixes two disjoint prime sets $S,T_0$. Adjoin two distinct fresh primes $x,y$ to $S$ and two distinct fresh primes $r<z$ to $T_0$, with all four new entries distinct from the fixed entries and each other. **38 of the 42 rows admit no solution to the reciprocal-sum product equation for any heights of these four primes.** The remaining zero-based rows are **6, 16, 23 and 31**. This is an external integer calculation for the 42 specified inputs.

## Replay

Use Python 3.11 or later and PARI/GP 2.15 or later with the `divisorslenstra` function. Put `gp` on PATH or set `GP` to its executable. The precomputed polynomial certificates are checked using the Python standard library. Run in this directory with Python assertions enabled.

```sh
sha256sum -c SHA256SUMS
python3 -B controls.py
python3 -B verify.py
```

The full verification took about 85 seconds on the release test machine. The controls compare 40,941 small divisor problems against direct enumeration (22,105 positives) and recover a planted polynomial-certificate divisor. For selected stages use `--stage initial`, `--stage four` or `--stage two`. Each stage reads the 42 original rows, recomputes the admissible right marker and certifies the 143 distinct input primes. A list of previous candidates near a square is present in the original input file. Only the explicitly verified complete exclusions enter the total.

| Source of exclusion | Zero-based rows or count | Coverage checked |
|---|---|---|
| Empty interval for the product of the two left tails | 29 | Exact rational mass bound, product bounds and residue progression |
| Divisors in residue classes | 19, 22, 41 | 285,120, 25,000 and 4 classes respectively, all empty |
| Polynomial certificates for a complete divisor interval | 9, 12, 27, 34 | 22, 9, 62 and 7 contiguous bands respectively |
| Polynomial certificates after removing one certified prime factor | 2, 38 | 94 and 126 contiguous bands respectively across both factor placements |

## Why the calculation covers unbounded primes

Write $D(A)=\prod_{p\in A}p$ and $N(A)=\sum_{p\in A}D(A)/p$. Each prime reciprocal sum is already reduced. The product equation therefore forces both crossed integer equalities. The two smallest available primes bound the extended left reciprocal sum from above by $L$. The right-side mass is at most $N(T_0)/D(T_0)+2/r$. In every row these bounds force a unique prime $r$, recorded as the marker.

Set $T=T_0\cup\{r\}$, $s=D(S),a=N(S),t=D(T),b=N(T)$, $d=st-ab$, and $h=bs$. The two crossed equalities are $sxy=bz+t$ and $axy+s(x+y)=tz$. Hence

```text
dxy = h(x+y)+t²,       (dx−h)(dy−h) = h²+d t² = N.
```

Both factors are positive. Order the two left primes so $x\le y$ and put $x_0=\max(2,\lfloor h/d\rfloor+1)$. The product $K=xy$ lies strictly above $4h^2/d^2$ and at most $x_0(hx_0+t^2)/(dx_0-h)$, since $x(hx+t^2)/(dx-h)$ decreases while $x\le y$. Its residue modulo $h$ is fixed by $dK\equiv t^2\pmod h$. These integer bounds establish the first 29 exclusions.

For the other rows one of the two factors of $N$ is at most its integer square root. When a certified prime $f\mid N$ is removed from either factor, the remaining factors multiply to $R=N/f$. In row 2, checking units modulo 24 and the quadratic character of $-d$ on the odd factor $dx-h$ forces $x=5\pmod{12}$. Both normalized factor classes are checked. In row 38 the classes modulo $d$ suffice. Row 19 uses a seven-prime wheel and the unpeeled factor. Its removed prime occurs exactly once, both endpoints can be interchanged, and the three new entries exceed every wheel prime.

For a tested divisor $F=r_0+Dk\mid R$, let $j$ be the interval midpoint and set $C\equiv j+r_0/D\pmod R$. Then $F\mid C+k-j$. The low Taylor coefficients of the supplied polynomials at $-C$ have enough powers of $R$ to force $F^m\mid P(k-j)$. The strict absolute upper bound on the whole closed interval forces this value to vanish. A small-modulus common-root test and direct checks of listed integer roots finish each band. The verifier checks adjacency, both endpoints and all residue classes.

## Provenance

The inputs and eight compressed polynomial certificates were extracted from three verified source archives. Their SHA-256 digests are below. The public driver reconstructs every claimed row from the raw prime supports and uses PARI to certify input primes and enumerate the three earlier divisor searches. The polynomial pass for rows 2 and 38 uses the independent reviewer’s synthetic-division checker.

| Archived stage | Source SHA-256 |
|---|---|
| Original 42 inputs, first 32 exclusions | `e8c7ce61babbb4ef34b8d87a4c0f12400193c8b26502687c63613720f96e4a0d` |
| Four subsequent fully covered cores | `a1f89a867000858ec11c5661bb4e1a065fd7c699b52cfa50c162bfda2687f903` |
| Two final fully covered cores | `0d59ce3a36434dcc6a83ff38d5bd7feb739fdc878054f0e9a90104e5f34ec1f5` |

