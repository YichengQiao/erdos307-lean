# A Lean proof of the 61-prime lower bound for Erdős problem 307

Let $P,Q$ be finite sets of primes. If the product of their two reciprocal
sums is one, then $P\cup Q$ contains **at least 61 distinct primes**.
The existence of such a pair at any cardinality remains open.

**December 3, 2026.** A new Lean theorem gives an exact two-block test for
a three-prime side. A separate theorem excludes the first 59 primes with
any two larger primes. For the core formed by replacing 277 with 283,
either fresh prime at most 1500 must be 1087 or 1471. The accompanying
four-page paper by Yicheng Qiao gives the proofs and the construction.
[Research update, code and replay instructions](research/2026-12/README.md) ·
[Paper (PDF)](research/2026-12/paper/paper.pdf) · [LaTeX](research/2026-12/paper/paper.tex)

The main Lean theorem applies to arbitrary finite sets of primes, with no
upper bound on the primes and no assumed disjointness. The formal proof
certifies the exclusion of the remaining 60-prime supports in Vico
Bonfioli's earlier computational lower bound. The certificate checks run
inside the Lean kernel. [Sources and attribution](PROVENANCE.md)

| Formal conclusion | Lean declaration |
|---|---|
| Every solution uses at least 61 distinct primes | [Erdos307.erdos307_sixtyone](Erdos307/TailInversion/Progress3698.lean) |
| At support size 61, each side contains at least five primes | [Erdos307.Side61.five_each_of_sixtyone](Erdos307/Side61.lean) |
| A side of size at most three forces at least 208 distinct primes | [Erdos307.ThreeSide.three_primes_require_208](Erdos307/ThreeSide.lean) |

## Build and check

Use Lean 4.30.0 and Python 3.10 or later. With [elan](https://github.com/leanprover/elan)
installed, the provided toolchain file selects Lean. Run these commands at
the repository root.

```sh
python3 scripts/verify.py
lake exe cache get
lake build
lake env lean Audit.lean
python3 replay.py
lake build Erdos307.Side61 Erdos307.ThreeSide
lake env lean SideAudit.lean
```

The cache command fetches the pinned mathlib dependencies. The first build
compiles the main theorem and its project certificates. The first audit prints
eight declarations and their transitive axioms. The Python replay compares
all 3,698 concrete support rows in the compiled Lean registry with the text
ledgers and checks that the remainder is empty. The final build and audit
check the two side-cardinality theorems. A complete first build requires
space and time for several thousand Lean modules.

The three main conclusions use `propext`, `Classical.choice`, and `Quot.sound`.
The saved axiom reports and an inventory of the independent build are in
[verification](verification/README.md).
