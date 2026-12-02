# Simultaneous one-factor completion of two prescribed blocks

Start with the disjoint 103-prime and 105-prime blocks in `blocks.json`. Each may omit zero or one of its listed primes. Append one new prime per block, use each assignment of the two block orders and test both branches of the three-prime identity. These choices give 11,024 base pairs and 44,096 elimination quadratics. Every quadratic has a nonzero leading coefficient and a strictly positive nonsquare discriminant. No rational `q` survives, with no height bound on `q`, the parameter or either added prime.

```sh
python3 -B controls.py
python3 -B paired.py
python3 -B review.py
python3 -B independent.py
python3 -B mass_sieve.py
```

Python 3.10+ and seconds to several minutes on one CPU suffice. `review.py` eliminates the two unknowns in the reverse order and checks the square-root brackets. `independent.py` interpolates from the raw linear identities and reads the original input from the sibling `squarefree-halves` directory. `positive.json` contains synthetic coefficient controls. `mass_sieve.py` gives a shorter numerical exclusion for the same input in the genuine-prime setting. The formal appendices `PairedElim.lean` and `Leading.lean` can be checked with the matching Lean 4.30 project.
