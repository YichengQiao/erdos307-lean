# A missing prime among the first 59

Let $P,Q$ be finite sets of primes such that their reciprocal sums multiply to one. If $|P\cup Q|=61$, at least one prime at most 277 is absent from $P\cup Q$. The statement quantifies over both sets and puts no upper bound on the two extra primes. [Lean theorem](Next61Opp/First59.lean)

For the core of 59 primes, let $d$ be their product and let $k$ be their reciprocal sum multiplied by $d$, plus $2d$. The proof derives a necessary quadratic character from the original equation. Here $k$ is 3 modulo 4 and the computed Jacobi symbol $(d/k)$ is $-1$, contradicting the required sign. [Original-equation reduction](Next61Opp/TwoTail.lean)

Install elan and run these commands from this directory. The lock files select Lean 4.30.0 and the mathlib revision.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The recorded clean verification built 19 project modules in dependency order. The final audit lists `propext`, `Classical.choice`, and `Quot.sound`. The build transcript excerpt preserves the module names, original resource measurements, and axiom output. The public audit file restates the theorem using the finite sets in the question. [Build record](verified-build.txt) · [Recorded axioms](axioms.log) · [Audit command input](Audit.lean)

The three modules under `Next61Opp/` give this fixed-core development. The supporting modules under `Erdos307/` are taken from the pinned development of Vico Bonfioli. His MIT code notice is reproduced here. Yicheng Qiao's research used OpenAI Codex for formalization and checks. [Pinned upstream](https://github.com/ElVec1o/erdos307/tree/36c3b7979a77e003fcf47016e41f2f7133495415) · [Upstream license](UPSTREAM-LICENSE)
