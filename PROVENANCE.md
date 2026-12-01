# Sources and attribution

Vico Bonfioli's work supplies the earlier computational 61-prime lower bound
and the upstream Lean development. This repository includes the upstream
definitions and reductions, the local certificate modules and assembly for
the 60-prime exclusion, and two additional results about the sizes of the
two sides. OpenAI Codex assisted with the coverage proofs, certificate
generation, arithmetic search and build verification. Separate agents
reconstructed the support ledger and checked the main theorem. [Pinned upstream source](https://github.com/ElVec1o/erdos307/tree/36c3b7979a77e003fcf47016e41f2f7133495415)

The main-development sources and support ledgers were extracted byte for byte
from `JSP-000258-Progress3698.zip` (SHA-256
`29e383f07fbfeab9ed70dfb502aa7273ecc32f1f0bd99d04f6fee8b112ca661a`).
The side-cardinality modules come from `JSP-000258-Post60-supplement.zip`
(SHA-256 `946ab329e12e83be6b537ef3efbea4cb140f7bda74f0b4c36499ff1c5cf4047a`).
All inputs necessary to compile the three stated theorems are available
directly in this tree, alongside the pinned Lean and Lake manifests.

The 28 proof files with paths also present in the pinned upstream Lean
tree match their upstream Git blobs after CRLF-to-LF conversion. The
frozen release's line endings are preserved here. [Per-file provenance](verification/upstream-files.tsv)

Bonfioli's license notice is reproduced verbatim in
[UPSTREAM-LICENSE](UPSTREAM-LICENSE). It specifies MIT for upstream source
code and CC BY 4.0 for his paper. The additional project material has no separately declared license in this release.
