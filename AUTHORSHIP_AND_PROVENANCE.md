# Authorship and provenance

[Citation](CITATION.cff) · [Item-level contributions](docs/AI_ATTRIBUTION.md) · [Evidence ledger](docs/provenance.json)

论文的 966 条闭包与当前的 1,072 条闭包属于不同快照。链接版改写了四个调用点，原始回执仍对应归档版本。

## Citable snapshot

**Riemann mapping theorem in Metamath** · 0.1.0 · [source tree](https://github.com/epistemic-frontier/riemann-mapping-theorem/tree/d821d4facb9ff8e0870c4a6e8a92d50cf58f16af) · 20 December 2026

`d821d4facb9ff8e0870c4a6e8a92d50cf58f16af`

Cite the 0.1.0 Metamath package at the pinned commit and the v1 paper separately. For a reproduced proof, specify the archived, compressed or linked form and its dependency pins.

The related [Hexagon 2612.02036v1](https://hexagonmath.org/2612.02036v1) record credits Mingli Yuan, discloses OpenAI Codex and reports human understanding of **some parts**. Its CC BY 4.0 terms and understanding declaration apply to that paper. No software license was inferred for this repository.

The CFF commit identifies the source being cited, before the addition of this record. Version numbers come from `pyproject.toml`. Only a recorded release warrants a release date. Mingli Yuan is the proposed bibliographic credit. The contribution ledger preserves additional credits at their documented scope.

## Evidence and limits

The paper points to the c82a38c proof. In the current source, `rmfinal` reaches 1,072 project statements. The [package comparison](evidence/package-comparison.json) records one imported project label, `ppf1fd`, in its closure. The original result `f1fd` was contributed to set.mm by BTernaryTau. Use the complete 400-proof package. The like-named Cayley application lacks this deduction.

The [generator](tools/package.py) replaces exactly four blocks. Expand `ppf1fd` at each site with its actual terms and hypothesis to recover the archived token stream. The linked `rmext` body is a derivative of the archived response. Keep the original packet and the rewrite record together. Three local short IDs in the README have no retrieved full Git object and are retained solely as research leads.

## Ordinary proof history

| Snapshot | Project proofs | RPN steps | Endpoint closure | Closure steps |
|---|---:|---:|---:|---:|
| [88f6bc69](https://github.com/epistemic-frontier/riemann-mapping-theorem/commit/88f6bc69424edc4389c3a191f7bbaf7ac870fd31) | 536 | 213,778 | pending | pending |
| [90083f21](https://github.com/epistemic-frontier/riemann-mapping-theorem/commit/90083f214d7aeb59af85ad1deec100b50a8b576e) | 962 | 526,232 | pending | pending |
| [c82a38c7](https://github.com/epistemic-frontier/riemann-mapping-theorem/commit/c82a38c7c2ff4c8ee54443dccb89c6a484b026b8) | 1,205 | 874,580 | 966 | 782,897 |
| [aaed2d88](https://github.com/epistemic-frontier/riemann-mapping-theorem/commit/aaed2d888ee2f2580e34d991a2bc43e234ab74da) | 1,311 | 695,427 | 1,072 | 603,744 |

The closure includes `rmfinal` itself. The baseline [c82a38c7](https://github.com/epistemic-frontier/riemann-mapping-theorem/commit/c82a38c7c2ff4c8ee54443dccb89c6a484b026b8) retains 1,205 interfaces. Across that comparison, 482 earlier proof bodies changed and 106 labels were added. Re-encoding the current ordinary proofs gives 185,240 stored operations with 1,311 exact RPN round trips. See [the compression lock](evidence/compression.json).

## Reproduction inputs

Use [sources.json](sources.json) for the set.mm revision, the C verifier and ProofScaffold. The [project guide](README.md) describes the actual commands. The project and installation payload hashes have different inputs.

Host transport [c107bef3](https://github.com/epistemic-frontier/proof-scaffold/commit/c107bef31f371da78866008bbfc2db3f52bf8ce7) · proof checks [3a3f6ea3](https://github.com/epistemic-frontier/proof-scaffold/commit/3a3f6ea3140a18e843bebc8a07a226de4e70fa49) · compression and packaging [e1a59c2d](https://github.com/epistemic-frontier/proof-scaffold/commit/e1a59c2d5e677a918efcdc25993114df4a018fbd).

## Maintaining the record

1. Keep the original task, raw replies, source commit, statement, mandatory hypotheses and distinct-variable restrictions. Preserve prior credits alongside any new role.
2. For each edit, retain the parent and child hashes, labels, dependency changes and transformation. Check byte equality for a copy, ordered expansion for compression, and inlining for a claimed reversible helper. A matching interface alone supports only a statement comparison.
3. For a package move, record the origin path and commit as well as the receiving unit, version, entry and payload digest. Test consumers separately and keep their installation paths distinct.
4. Record failures as well as successes. Distinguish automated verification, source review and human assessment. Git names, trailers, worker IDs and hashes alone cannot authenticate an author or establish independent review.
5. At release, update the CFF and append a new ledger snapshot after reviewing the previous one. Do not replace historic packets or silently move an earlier claim to the latest commit.

The companion JSON uses SHA-256 on raw files unless a field names tokens. Token digests join whitespace-delimited tokens with a single ASCII space and no trailing newline. Null means unestablished. No part of this ledger is a digital signature.
