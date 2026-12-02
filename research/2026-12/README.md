# Two-block constructions and restrictions at 61 primes

Yicheng Qiao · December 3, 2026

Erdős problem 307 asks whether two finite sets of primes can have reciprocal sums whose product is exactly one. The existence question remains open. This update gives an exact construction criterion for a three-prime side and excludes families of possible solutions. [Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Original question](https://www.erdosproblems.com/307)

## An exact test for a three-prime side

For a finite prime set $S$, let $D(S)$ be its product and $N(S)=\sum_{p\in S} D(S)/p$. A solution requires both $N(P)=D(Q)$ and $N(Q)=D(P)$. Take $P=\{2,q,y\}$ with $q$ an odd prime, $m$ a positive odd integer and $y=(q+2)m^2-2$ a prime distinct from $2$ and $q$. Put $U=(q+2)m-2$ and $V=(q+2)m+2$. These coprime integers multiply to $N(P)$. A repeated prime factor rules out a partner. For squarefree $U,V$, write $A,B$ for their respective prime factors. The unique candidate $Q=A\cup B$ works if and only if one row holds in both columns. [Lean theorem](lean/Frame5/HalfIff.lean)

| Case | $N(A)$ | $N(B)$ |
|---|---:|---:|
| First | $q(m-1)$ | $q(m+1)$ |
| Second | $(2q+2)m-q-2$ | $q-2-2m$ |

Given two ordered, disjoint sets of prescribed factors with one prime still to add to each, there are at most four possible values of $q$. The paper gives the two quadratics and proves their leading coefficient is nonzero. For 11,024 prescribed pairs in two orders, all 44,096 discriminants were positive nonsquares. A separate candidate has three certified left primes, including a 2,221-digit prime, and 208 prescribed right factors. Two remaining cofactors have 836 and 832 digits. Their factorizations and the full right-side equality are unresolved. [Elimination](appendix/PairedElim.lean) · [Leading coefficient and root bound](appendix/Leading.lean) · [Computations and replay instructions](computations/README.md)

## Restrictions at 61 primes

| Domain | Conclusion | Verification |
|---|---|---|
| Union consists of the first 59 primes and two distinct larger primes | All placements are excluded, for arbitrary heights of both primes. | [Lean and independent restatement](earlier/README.md) |
| Fixed core $F=\{p\text{ prime}:p\le271\}\cup\{283\}$ and two distinct fresh primes $u,v$ | Both exceed 1086. Any one at most 1500 belongs to $\{1087,1471\}$. The other prime has no assumed upper bound. | [Lean theorem](lean/Frame5/Region.lean) · [90-row certificate ledger](verification/fixed-core-rows.jsonl) |
| Same core $F$ | The smaller tail is below $10^8$. Both tails may exceed 1500 in the remaining range. | [External integer enumeration](computations/README.md) |
| Any 61-prime solution | Each side has at least 11 primes. A split into 12 and 49 primes is excluded at arbitrary heights. | [Coverage, exact integer checks and 12+49 replay](earlier/side-census/README.md) |
| 11 primes on one side and 50 on the other | The prefix $(2,5,7,19)$ is excluded at all heights. Combined with preceding exclusions, a side starting with $(2,5)$ has fourth prime 11, 13 or 17. | [External search and certificates](computations/README.md) |

The two small alternatives 1087 and 1471 remain open. The global lower bound is 61. The results apply to specified families within that layer.

## Reproduce the proofs and paper

Use the pinned Lean 4.30.0 toolchain and mathlib manifest. From this directory run

```sh
sha256sum -c SHA256SUMS
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean ../appendix/NonAuthor.lean
lake env lean ../appendix/PairedElim.lean
lake env lean ../appendix/Leading.lean
```

The independent build began with zero project object files and reused a compiled cache of the pinned external dependencies. It completed 8,551 Lake jobs in 1,376.66 seconds with a peak resident set of 29,789,716 KiB. The five warnings come from imported modules. The seven project audit declarations, two independently written restatements and four appendix declarations all report only `propext`, `Classical.choice` and `Quot.sound`. Machine-local directory names in the public logs have been replaced with placeholders. [Build transcript](verification/build.txt) · [Printed theorems](verification/theorems.txt) · [13 axiom reports](verification/axioms.txt)

For a lower-memory check, copy [the alternative Region.lean](portable/Region.lean) over `lean/Frame5/Region.lean` in a separate copy of the project before running the build. With compiled dependencies the independent module check took 44.77 seconds and 7.76 GiB. Its two public theorem statements match the frozen version byte for byte. [Independent module check](verification/portable-region.txt)

To typeset the four-page paper, run `pdflatex -halt-on-error paper.tex` twice in `paper/`.

## Attribution

Vico Bonfioli obtained the computational 61-prime lower bound and supplied the upstream reductions used here. This repository's earlier release completed the Lean certification of that bound. The paper also cites Ufnarovski and Åhlander's work on the arithmetic derivative. OpenAI Codex agents assisted with algebra, search, formalization and independent replay. The upstream license notice accompanies the Lean project. [Bonfioli's fixed revision](https://github.com/ElVec1o/erdos307/tree/36c3b7979a77e003fcf47016e41f2f7133495415) · [Baseline release](https://github.com/YichengQiao/erdos307-lean/tree/1e734662c7e994e0fef252bfff1170dadb6e32c5) · [Provenance](../../PROVENANCE.md)

