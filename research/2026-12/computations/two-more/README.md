# Two further prime factors in a fixed block

For the three-prime family `P={2,3,5m²−2}`, with positive odd `m` and three distinct primes, let `U=5m−2`, `V=5m+2`. The ordinary branch requires `3U−5N(U)=9` and `3V−5N(V)=−9` for squarefree blocks, where `N(W)` sums `W/p` over `p|W`. At `q=3` the second, biased branch would give a negative numerator.

If the factors of a block form a fixed squarefree core of product `d` and numerator `a`, together with two new distinct primes `r<s`, put `H=3d−5a` and take `t=9` for U and `t=−9` for V. The original condition gives `Hrs=5d(r+s)+t`. It forces `H>0` and `r>5d/H`. Since `Hr²≤10dr+9`, the inclusive upper endpoint is the integer part of `(10d+sqrt(100d²+36H))/(2H)`. Each possible `s` is then recovered by integer division. This covers arbitrarily large last factors. The other block is unrestricted.

The expanded baskets contain 60,780 cores, including the original 17,850. There are 430 empty intervals and 1,248,676 first-prime tests across both signs and both marker primes. No integer second factor survived. All four observed first-prime endpoints (439, 417, 74,850, 434,094) are below 500,000. The shared eight primes are 7, 11, 13, 17, 19, 23, 29, 31. The source specifies every basket and checks its 2,203-bit Mersenne marker with Lucas–Lehmer.

```sh
python3 -B two_more.py                  # Baseline baskets
python3 -B two_more.py 500000 --next    # Complete expanded baskets
python3 -B review.py                   # Clean replay and separate integer endpoint reconstruction
```

Python's standard library suffices for these data. Each run takes seconds. The controls include direct two-dimensional enumeration of 2,156 small systems and 21 planted integer coefficient solutions for each sign.
