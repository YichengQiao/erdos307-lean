# Earlier results on the 61-prime case

These results concern finite prime sets whose reciprocal sums multiply to one and whose union contains exactly 61 primes. The existence of such a pair, at support size 61 or at any larger size, remains open.

| Result | Evidence |
| --- | --- |
| At least one of the first 59 primes is absent. | Complete Lean 4.30.0 project with pinned dependencies, an audit file and a saved clean-build record. [Project](first59/README.md) · [Source archive](first59-source.tar.gz) |
| Both sides have at least 11 elements. | Exact integer computations covering the smaller side sizes, together with Lean checks for some constituent cases. [Coverage and branch ledgers](side-census/README.md) |
| The split into 12 and 49 primes is impossible. | Exact integer enumeration, with a portable full-replay kit and per-branch records. [Reproduction instructions](side-census/README.md) |

The last two statements allow arbitrarily large primes. The size-11 lower bound leaves 11+50 open. All three strengthen the description of a possible 61-element support. The earlier public repository gives the unconditional lower bound of 61 for the entire problem. [December baseline](https://github.com/YichengQiao/erdos307-lean/tree/1e734662c7e994e0fef252bfff1170dadb6e32c5)
