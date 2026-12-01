# Verification records

[proof-sources.sha256](proof-sources.sha256) lists the exact Lean sources,
both ledgers, the registry replay, the upstream license, and the toolchain and
Lake configuration. Run `python3 scripts/verify.py` from the repository root
to check all of these files and the source identities in the cold inventory.

[cold-modules.tsv](cold-modules.tsv) lists source and compiled-object SHA-256
digests for each of the 5,958 independently built main-proof modules. The
first 1,434 modules were compiled in an earlier phase of the same isolated
cold tree and rechecked against the frozen source. The remaining 4,524 were
compiled in its final phase. External mathlib artifacts were cached.
The times in the final-command report refer to the terminal commands after
all prerequisites had been compiled.

[build.json](build.json) records the toolchain, manifest, command returns and
the hashes of the source evidence. [axioms.txt](axioms.txt) extracts the
axiom reports from the main and supplementary audits. The supplementary
cardinality proofs were rebuilt from source in a separate integration using
cached main-proof and mathlib dependencies.
