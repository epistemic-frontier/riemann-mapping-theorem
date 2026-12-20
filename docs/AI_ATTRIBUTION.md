# AI attribution and contribution evidence

[Citation](../CITATION.cff) · [Provenance](../AUTHORSHIP_AND_PROVENANCE.md) · [Machine-readable ledger](provenance.json)

逐项区分研究构思、证明、工具、审查和机检。宿主标识只用于回查任务。作者身份、模型版本和独立审稿须另有证据。

Each question below is an editorial summary of the documented objective. The sources do not establish first utterance dates. “Codex” is a disclosed tool or Git credit. No underlying model version is inferred. Each result is limited to its cited artifact.

## Initial handoffs

The [receipts](../evidence/handoff/receipts.json) first appear here at [88f6bc69](https://github.com/epistemic-frontier/riemann-mapping-theorem/commit/88f6bc69424edc4389c3a191f7bbaf7ac870fd31). Open a label for the archived reply and its goal for the request. The final column concerns the ordinary `rmfinal` closure. A checked helper can lie outside it.

| Target | Host label | Assigned goal | Module | RPN steps | In closure |
|---|---|---|---|---:|:---:|
| [`rmmob`](../evidence/handoff/rmmob/response.json) | `/root/mobius` | [The real-parameter Mobius involution maps the open disk into itself](../evidence/handoff/rmmob/request.json) | [rmmob](../proofs/rmmob.mm) | 33 | Yes |
| [`rmrate`](../evidence/handoff/rmrate/response.json) | `/root/roots` | [The strict scalar gain in the omitted-point step for 0 &lt; r &lt; 1](../evidence/handoff/rmrate/request.json) | [rate](../proofs/rate.mm) | 292 | Yes |
| [`rmext`](../evidence/handoff/rmext/response.json) | `/root/extremal` | [Deduce a surjection from a maximal map and strict improvement for each omitted point](../evidence/handoff/rmext/request.json) | [extremal](../proofs/extremal.mm) | 406 | Yes |
| [`rmscan`](../evidence/handoff/rmscan/response.json) | `/root/scan` | [An inner Euclidean radius guarantees the Cayley reading bounds](../evidence/handoff/rmscan/request.json) | [scan](../proofs/scan.mm) | 364 | No |
| [`rmblas`](../evidence/handoff/rmblas/response.json) | `/root/blaschke` | [The normalized quadratic inverse correction contracts the modulus in the disk](../evidence/handoff/rmblas/request.json) | [rmblas](../proofs/rmblas.mm) | 284 | Yes |
| [`rmhol`](../evidence/handoff/rmhol/response.json) | `/root/analytic` | [Holomorphicity of the identity on an open complex domain](../evidence/handoff/rmhol/request.json) | [rmhol](../proofs/rmhol.mm) | 178 | Yes |

Request and response digests cover the raw files. The target, foundation hash, host field, conclusion and ordered normal proof were checked separately. The original receipt belongs to the original reply. A derived artifact can point back to it with an explicit transformation record.

### What changed below an unchanged reply

The six local proofs still match their replies. The table compares each target’s transitive project dependencies at the receipt commit and in the present ordinary source. Counts include the target and exclude set.mm. The changed-body column lists existing dependencies with revised RPN.

| Target | First | Current | Added dependencies | Changed bodies |
|---|---:|---:|---|---|
| `rmmob` | 5 | 10 | `rmctrl217`, `rmrg319`, `rmts267`, `rmut134`, `rmut248` | `rmmbcden`, `rmmbid` |
| `rmrate` | 11 | 14 | `rmctrl086`, `rmts267`, `rmut134` | `rmrtfrac`, `rmrtpoly`, `rmrtrp` |
| `rmext` | 1 | 1 | — | — |
| `rmscan` | 9 | 9 | — | — |
| `rmblas` | 12 | 17 | `rmctrl217`, `rmrg319`, `rmts267`, `rmut134`, `rmut248` | `rmmbcden`, `rmmbid` |
| `rmhol` | 1 | 1 | — | — |

No earlier dependency was dropped in these six comparisons. No common contract digest changed. Reuse the original credit for the local reply and cite the refactor separately for changed dependencies.

## Contribution records

### RM01 · How can a hyperbolic construction retain a holomorphic inverse?

The paired extremal argument carries a left inverse through the compactness step. A Blaschke correction rules out an omitted point.

The v1 disclosure credits Mingli Yuan with the program, problem and direction. OpenAI Codex assisted with the argument, proof construction, checks and drafting. The v1 endpoint uses the 966-statement closure at c82a38c. The present refactor has another closure.

[485b48b3](https://github.com/epistemic-frontier/riemann-mapping-theorem/commit/485b48b3e35385ee45441a8b61fbc1b95a50593a) · [c82a38c7](https://github.com/epistemic-frontier/riemann-mapping-theorem/commit/c82a38c7c2ff4c8ee54443dccb89c6a484b026b8) · [PR #1](https://github.com/epistemic-frontier/riemann-mapping-theorem/pull/1) · [External source](https://hexagonmath.org/2612.02036v1) · [target.txt](../docs/target.txt) · [proof.md](../docs/proof.md) · [pair.mm](../proofs/pair.mm)

### RM02 · Which obligations led to rmfinal?

The first six assignments were recorded at 88f6bc6. The next stage left the origin estimate open. The square-contour estimate rmorigin8 discharges it in the final proof.

The paper reports six initial workers and Codex assistance with construction. No worker receipt covers all of rmfinal. The endpoint proves existence. The auxiliary scan estimate is outside its closure.

[88f6bc69](https://github.com/epistemic-frontier/riemann-mapping-theorem/commit/88f6bc69424edc4389c3a191f7bbaf7ac870fd31) · [90083f21](https://github.com/epistemic-frontier/riemann-mapping-theorem/commit/90083f214d7aeb59af85ad1deec100b50a8b576e) · [c82a38c7](https://github.com/epistemic-frontier/riemann-mapping-theorem/commit/c82a38c7c2ff4c8ee54443dccb89c6a484b026b8) · [c3660362](https://github.com/epistemic-frontier/riemann-mapping-theorem/commit/c3660362848399f1b4fc29416e9463430260ca0a) · [PR #1](https://github.com/epistemic-frontier/riemann-mapping-theorem/pull/1) · [receipts.json](../evidence/handoff/receipts.json) · [final.mm](../proofs/final.mm) · [contracts.json](../evidence/contracts.json)

### RM03 · How did shared selectors and repeated contexts change the proof?

The revised corpus adds 106 helpers relative to the paper snapshot. The endpoint still takes seven steps. Its project closure includes all 106 additions.

The integration commit credits Codex. The project describes two searches, 67 then 39 helpers. Only the aggregate delta is established here from reachable Git objects. The local intermediate c25bd0f and search IDs 5b6365c and b4e4824 remain reported leads. None is used as a fixed Git source.

[c82a38c7](https://github.com/epistemic-frontier/riemann-mapping-theorem/commit/c82a38c7c2ff4c8ee54443dccb89c6a484b026b8) · [aaed2d88](https://github.com/epistemic-frontier/riemann-mapping-theorem/commit/aaed2d888ee2f2580e34d991a2bc43e234ab74da) · [PR #2](https://github.com/epistemic-frontier/riemann-mapping-theorem/pull/2) · [joint.mm](../proofs/joint.mm) · [rmbllimsub.mm](../proofs/rmbllimsub.mm) · [factor.mm](../proofs/factor.mm) · [core.json](../evidence/core.json)

### RM04 · How did the shared lemma enter the package?

Four callers replace a 15-step derivation by six steps using ppf1fd from the full 400-proof unit. The linked rmext has 397 steps and restores the 406-step archived reply.

The compatibility source credits BTernaryTau for f1fd. The local proof, package generator and integration have distinct source records. The integration trailer credits Codex. The packet still binds the archived rmext. There is no fresh worker attribution for the rewritten body. The seven-proof unit cannot supply the lemma.

[755534d3](https://github.com/epistemic-frontier/riemann-mapping-theorem/commit/755534d35c3d0f03c3ea466c00f66f9d782f26c0) · [aaed2d88](https://github.com/epistemic-frontier/riemann-mapping-theorem/commit/aaed2d888ee2f2580e34d991a2bc43e234ab74da) · [PR #2](https://github.com/epistemic-frontier/riemann-mapping-theorem/pull/2) · [External source](https://github.com/epistemic-frontier/parallel-postulate/blob/74a90551751b2e6643961a302740aee695c3cfcc/proofs/compat.mm) · [package.py](../tools/package.py) · [extremal.mm](../linked/extremal.mm) · [normalize.mm](../linked/normalize.mm) · [rmmbembed.mm](../linked/rmmbembed.mm) · [pyproject.toml](../pyproject.toml)

### RM05 · Which assertions and dependencies survive linking?

The comparison covers 53,419 assertion frames. Four edges to ppf1fd enter the graph. Only that project label enters the dependency closure of rmfinal from the other package.

The automated comparison records frame and edge evidence. No independent human assessment is established. A preserved interface does not imply an identical proof or imply that the Tarski result was used.

[aaed2d88](https://github.com/epistemic-frontier/riemann-mapping-theorem/commit/aaed2d888ee2f2580e34d991a2bc43e234ab74da) · [d821d4fa](https://github.com/epistemic-frontier/riemann-mapping-theorem/commit/d821d4facb9ff8e0870c4a6e8a92d50cf58f16af) · [PR #2](https://github.com/epistemic-frontier/riemann-mapping-theorem/pull/2) · [compare_packages.py](../tools/compare_packages.py) · [package-comparison.json](../evidence/package-comparison.json)

### RM06 · Can the endpoint be checked apart from auxiliary work?

Metamath C and mmverify check the full source. The extracted 1,072-statement closure has a separate C check. Both compressed builds are checked with both verifiers.

The verification reports identify implementations. The v1 disclosure records partial human understanding and explicitly describes the draft as unreviewed. The project rejects six truncated replies and a truncated final proof. This does not certify authors or the natural-language translation.

[c82a38c7](https://github.com/epistemic-frontier/riemann-mapping-theorem/commit/c82a38c7c2ff4c8ee54443dccb89c6a484b026b8) · [aaed2d88](https://github.com/epistemic-frontier/riemann-mapping-theorem/commit/aaed2d888ee2f2580e34d991a2bc43e234ab74da) · [PR #2](https://github.com/epistemic-frontier/riemann-mapping-theorem/pull/2) · [External source](https://hexagonmath.org/2612.02036v1) · [check.py](../tools/check.py) · [core.py](../tools/core.py) · [compress.py](../tools/compress.py) · [report.json](../evidence/report.json) · [compression.json](../evidence/compression.json)

## This record

OpenAI Codex prepared this candidate metadata, compared the source artifacts and ran local checks on 20 December 2026. The request came from Mingli Yuan. This later work is separate from the historical contributions. No approval of this draft by the named contributor is assumed.
