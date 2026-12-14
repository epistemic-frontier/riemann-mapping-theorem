# Riemann mapping theorem

**English** · [简体中文](README.zh-CN.md)

This is a Metamath formalization in progress. The [precise target](docs/target.txt) asks for a bijection from every nonempty simply connected proper open subset of the complex plane to the open unit disk, with a complex derivative everywhere on the source and an inverse with a complex derivative everywhere on the disk. The general theorem is **open** here. [rmgoalform](proofs/syntax.mm) checks the syntax of the target only.

**Current reduction.** [rmdiskbound](proofs/diskbound.mm) derives the exact goal from one estimate. Every holomorphic self-map of the unit disk should have derivative of modulus at most 8 at zero, even if it moves zero. The implication has no essential hypotheses. Its antecedent remains to be proved. [rmfromdisk](proofs/diskbound.mm) records that antecedent as its sole essential hypothesis. The recorded run covers 962 new proof statements including the syntax check.

## Verified mathematics

| Result | Scope |
|---|---|
| [rmballfull](proofs/balls.mm) | All positive-radius complex balls satisfy the hypotheses and conclusion. The explicit maps and derivatives are in [ball.mm](proofs/ball.mm). |
| [rmexsqcov](proofs/square.mm) | Squaring on the punctured plane is a covering map. This permits a normalized continuous square root via `cvmlift3`. [rmmbhol](proofs/rmmbhol.mm) proves complex differentiability for a continuous root of a nonvanishing holomorphic function. |
| [rmblfactor](proofs/rmblfactor.mm) | For a missing point one can factor the given map through a quadratic Blaschke product. The covering premise is discharged in [reduce.mm](proofs/reduce.mm). |
| [rmpairup](proofs/pair.mm) | The factorization preserves the existence of a holomorphic left inverse on the entire disk. |
| [rmpaired and rmbridge](proofs/reduce.mm) | A bounded reduction followed by transfer to the general domain. The two essential premises of `rmbridge` are the initial embedding and closedness of the scalar ranges. |
| [rmembed](proofs/embedjoin.mm) | The initial embedding into a simply connected subdomain of the disk containing zero is proved under the original domain hypotheses. |
| [rmconditional](proofs/conditional.mm) | A normalized normal-family statement implies the general conclusion. Successive extractions for the two maps preserve the left inverse identity in the limit. |
| [rmestconditional](proofs/estfull.mm) | Compactness reduces to a local derivative estimate. Translation and scaling then reduce that estimate to the bound at the origin. |
| [rmsckboundary](proofs/boundary.mm), [rmscstop](proofs/scanstop.mm) | The four Cayley readings detect boundary points. A quantitative stopping result requires a positive lower bound and an explicit update law. |

The project follows Mingli Yuan's Cayley and Riemann mapping notes. The paired argument simplifies the last stage. Start from an open, simply connected $A\subseteq\mathbb D$ containing zero. Keep holomorphic pairs $f:A\to\mathbb D$ and $g:\mathbb D\to\mathbb D$ with $f(0)=0$ and $g\circ f=\mathrm{id}_A$. The inclusions give an initial pair. At an omitted point, a factorization $f=B\circ q$ yields the pair $(q,g\circ B)$. The new value at a fixed nonzero $x\in A$ has strictly larger modulus. A maximizing pair therefore solves the bounded problem. Under the normal-family hypothesis the attainable moduli form a closed set, so a maximizer exists.

## Reproduce

Use Python 3.11 or later, Git, Bash and a C compiler. From the repository root run

```sh
bash tools/replay.sh
```

The script fetches [pinned sources](sources.json), appends the modules in [proof order](proofs/order), and checks the full database with both Metamath and ProofScaffold's `mmverify`. ProofSession separately replays every new statement. The [checkpoint contracts](evidence/contracts.json) record statements, essential hypotheses and distinct-variable constraints. [The report](evidence/report.json) records direct dependencies and verifier results. The database includes upstream mathboxes. The extension contains no new axioms or definitions.

Six workers used ProofScaffold's host transport. [Receipts](evidence/handoff/receipts.json) bind the returned proof streams to their submitted goals. Verification compares them with the assembled streams and also requires rejection of six truncated proofs. These receipts concern the six assigned lemmas. The full verification covers all modules.

Research branch. No submission to `set.mm` or journal is implied.
