# Riemann mapping theorem in Metamath

**English** · [简体中文](README.zh-CN.md) · [Proof guide](docs/proof.md) · [Exact assertion](docs/target.txt)

[Citation](CITATION.cff) · [Authorship and provenance](AUTHORSHIP_AND_PROVENANCE.md) · [AI contributions](docs/AI_ATTRIBUTION.md)

[**rmfinal**](proofs/final.mm) proves the following statement over the pinned `set.mm` database.

> Every nonempty simply connected proper open subset of the complex plane admits a bijection onto the open unit disk. The bijection and its inverse are complex differentiable at every point of their respective domains.

The final assertion has **no essential hypotheses** (`$e`). Its three mandatory typing hypotheses declare a class `A` and the bound variables `f` and `z`. The required distinct-variable pairs are `A f`, `A z` and `f z`. The domain conditions occur inside the theorem. The result asserts existence. A prescribed base point, a derivative normalization, uniqueness and a convergence rate lie outside its statement.

## How the proof works

From Mingli Yuan's Cayley notes we retain a pair of maps. After embedding the domain in the disk, write $0\in\Omega\subseteq\mathbb D$. Maintain holomorphic maps $f:\Omega\to\mathbb D$ and $g:\mathbb D\to\mathbb D$ with $f(0)=0$ and $g\circ f=\mathrm{id}_{\Omega}$. Fix any $x\in\Omega$ distinct from zero. Compactness gives a pair maximizing $|f(x)|$. If $f$ omits a point, a quadratic Blaschke product yields a factorization $f=B\circ q$. The updated pair $(q,g\circ B)$ has a strictly larger value at $x$. Hence $f$ is onto, and the stored left inverse becomes the holomorphic inverse.

| Landmark | What is checked |
|---|---|
| [rmexsqcov](proofs/square.mm), [rmembed](proofs/embedjoin.mm) | A covering-space lift supplies the square root needed for a bounded embedding. |
| [rmblfactor](proofs/rmblfactor.mm), [rmpairup](proofs/pair.mm), [rmmaxbh](proofs/bounded.mm) | A missing point allows an improvement in the paired family. |
| [rmgoursat](proofs/goursat.mm), [rmblannall](proofs/rmblann.mm) | Zero square integrals on ordinary domains and invariance across a punctured square annulus. |
| [rmvanish and rmorigin8](proofs/final.mm) | The contour remainder vanishes. Every holomorphic disk self-map satisfies $\lvert h'(0)\rvert\leq 8$. |
| [rmdiag](proofs/diag.mm), [rmestnormal](proofs/arzela.mm), [rmjointcl](proofs/seqnormal.mm) | Subsequence extraction, locally uniform convergence and attainment in the paired family. |
| [rmdiskbound](proofs/diskbound.mm), [rmfinal](proofs/final.mm) | The origin estimate discharges the last analytic premise of the general mapping theorem. |

The [four-reading levels](proofs/levels.mm) and [conditional stopping estimate](proofs/scanstop.mm) are auxiliary results. The proof of existence does not use the convergence of an iterative scanning procedure. It uses choice principles from the base library.

## ProofScaffold package

Install the 400-proof distribution from the root of the [matching parallel-postulate checkout](https://github.com/epistemic-frontier/parallel-postulate/tree/705b1b080bad28bce3ef8d63fb97883712798e1c). The seven-proof application with the same name in the Cayley repository omits `ppf1fd`.

The package imports the same pinned `setmm` foundation as [parallel-postulate](https://github.com/epistemic-frontier/parallel-postulate) and imports its deduction `ppf1fd`. The theorem turns an injection into a function under a hypothesis. The four callers are `rmrtnormal`, `rmmbembed`, `rmmbembbh` and `rmext`, all reachable from `rmfinal`. Each call takes six proof steps in place of fifteen. No Tarski geometry result occurs in that dependency path.

Use ProofScaffold 0.3.1 with the [pinned database](sources.json) saved as `../set.mm`. Run from this checkout using a fresh proof path. Place the matching parallel-postulate checkout next to this one.

```sh
export SKFD_PATH="$PWD/.skfd-packages"
skfd install ../set.mm --name setmm --foundation
skfd install ../parallel-postulate
python3 tools/package.py
skfd install .
skfd lint riemann-mapping-theorem
skfd lint --review --json riemann-mapping-theorem
skfd format --check .
skfd verify riemann-mapping-theorem --level 1 --compressed
skfd index build riemann-mapping-theorem
```

The pinned demo package adds four `parallel-postulate::demo-ppf1fd` findings for the callers listed above. The rule traces use of a supported theorem. To suppress only these four messages, run

```sh
skfd lint --review --json --ignore-inherited parallel-postulate::demo-ppf1fd riemann-mapping-theorem
```

[pyproject.toml](pyproject.toml) declares the [entry](package.mm), direct imports and expected payload hashes. `uv build` also produces a wheel for `skfd install`. The three package variants under `linked/` are derived from the original files. The generator checks that undoing the four substitutions recovers their exact token streams. [compare_packages.py](tools/compare_packages.py) compares indexes of the concatenated originals and the linked package, including every mandatory frame and the dependency path from `rmfinal`. Run `python3 tools/package.py --write` to regenerate the package sources after reviewing a change. Keep the archived sources and evidence for the original replay unchanged.

The [comparison record](evidence/package-comparison.json) covers 53,419 assertion frames. After the ordinary replays in both checkouts, reproduce it in the package environment above.

```sh
python3 - <<'PYTHON'
from pathlib import Path
base = Path("../set.mm").read_bytes()
pp = Path("../parallel-postulate/build/parallel.mm").read_bytes()
rm = Path("build/riemann.mm").read_bytes()
assert pp.startswith(base) and rm.startswith(base)
Path("build/original.mm").write_bytes(pp + b"\n" + rm[len(base):])
PYTHON
skfd index build build/original.mm -o build/original.sqlite
skfd index build riemann-mapping-theorem -o build/linked.sqlite
python3 tools/compare_packages.py build/original.sqlite build/linked.sqlite
```

## Reproduce

Use Git, Bash, Python 3.11 or later and a C compiler. From this repository run

```sh
bash tools/replay.sh
```

The first run fetches the three [pinned dependencies](sources.json). Subsequent runs reuse the checkouts. To inspect the assertion with the native verifier after replay, run

```sh
build/metamath 'set scroll continuous' 'read build/riemann.mm' \
  'show statement rmfinal /full' 'show trace_back rmfinal /axioms' 'exit'
```

| Check | Recorded result |
|---|---|
| [Complete database](evidence/report.json) | 48,618 upstream proofs plus 1,311 project statements in 171 modules. Native Metamath and ProofScaffold `mmverify` check all 49,929. |
| [Project replay](tools/check.py) | ProofSession checks all 1,311, including one syntax judgement, [rmgoalform](proofs/syntax.mm). Seven truncated proofs are rejected. |
| [Endpoint extraction](evidence/core.json) | 1,072 reachable statements including the endpoint, from 151 modules. Splitting scopes, renaming hypotheses and sorting again gives 49,690 proofs including the upstream database. Native Metamath verifies them independently. |
| [Interfaces](evidence/contracts.json) | The final assertion agrees with the target token for token. All 3,090 upstream `$a` frames, including definitions and syntax, are unchanged. No new `$a`, declarations or incomplete proofs are allowed. |

The build produces `build/riemann.mm` (full database), `build/required.mm` (reachable extension only) and `build/core.mm` (upstream plus that extension). [The proof order](proofs/order) fixes the full assembly. [The extraction program](tools/core.py) computes reachability again from ordinary RPN tokens. The branch includes the upstream mathboxes through the pinned database and has its own project section. It is a separate extension, with no upstream submission implied.

## Compressed replay

Run `bash tools/replay.sh --compressed` from the repository root. This first repeats the original audit, then fetches a separate [pinned](sources.json) ProofScaffold 0.1.0 checkout. The [encoder](tools/compress.py) changes only the text between `$=` and `$.` in project proofs. It decodes the result and matches every ordered RPN label for all 1,311 statements. The original proof files and verification records remain the source of truth.

| Project extension | Original | Compressed |
|---|---:|---:|
| Bytes including declarations, comments and the leading newline | 3,790,570 | 1,257,184 |
| Stored operations including saves and recalls | 695,427 | 185,240 |

Both `mmverify` and the Metamath C program verify `build/riemann.compressed.mm`. To assemble it independently, append `build/riemann.extension.mm` directly to the pinned `set.mm` without inserting any separator. The 1,072-statement closure of `rmfinal` is emitted separately in `build/required.compressed.mm`. Both verifiers check it with the pinned base in `build/core.compressed.mm` (49,690 proofs). See the [locked hashes and totals](evidence/compression.json) and the generated `build/compression-by-label.json` for individual costs.

## Collaboration

Six workers exchanged initial tasks and replies through ProofScaffold's host transport. [Receipts](evidence/handoff/receipts.json) bind those six proof streams to their assigned goals. The rest of the project used shared theorem interfaces and ProofSession checks. The complete replay covers all modules. The [proof guide](docs/proof.md) distinguishes the two kinds of evidence and gives mathematical references.

## Joint subsequences and lemma extraction

At local snapshot `c25bd0f`, relative to `c366036`, the project used 787,780 ordinary RPN steps, down from 874,580. The dependencies of `rmfinal` used 696,097 project steps, down from 782,897, including 67 new helper proofs. The endpoint itself still takes seven steps. Six general rounds precede a search near the shared selectors and one factorization search. A second search from the same six-round input supplies additional general lemmas. At the sole overlapping caller rmmax we kept the shorter complete derivation.

The [joint subsequence](proofs/joint.mm) carries both maps along one selector. The [reindexing rule](proofs/rmbllimsub.mm) preserves a composition equation. Convergence has its own proof. For alternating positive and negative identity maps on the disk, crossing the even and odd limits breaks the equation while preserving the modulus. In the [pair update](proofs/pair.mm), `rmsquare1` takes a factorization and a left inverse as inputs. It costs 41 steps and removes 89 steps from the caller, saving 48 overall.

The original pinned checkers replay the result. The six initial receipts, target and reviewed interfaces are retained. ProofScaffold experiment `5b6365c` supplied discovery only. The counts measure stored proof steps. They imply neither minimality nor faster search.

## Conditional uniqueness and repeated context

From local snapshot `c25bd0f` the project went from 787,780 to **695,427** ordinary RPN steps. The closure of `rmfinal` went from 696,097 to **603,744**, including all 39 new helper proofs. The unchanged endpoint takes seven steps. All six archived proofs and the pinned checkers are unchanged.

[Pointed lifts](proofs/lift.mm), [maximum and improvement](proofs/extremal.mm) and inverse recovery meet in the dependencies of `rmmaxbh`. ProofScaffold `b4e4824` matched typed rule signatures and used these paths to focus a search for repeated syntax within a proof. In [rmstep](proofs/factor.mm) the original 7,489 steps became 4,449 plus 832 for `rmfull062`, saving 2,208. Each edit inlines back to the prior derivation.

Two four-pass runs each priced 1,600 candidates and added 32 helpers. One ordinary multi-caller pass, a guided pass and two unrestricted single-caller passes saved 78,280 steps. Replacing the guided pass with another unrestricted pass saved 89,364. Both runs independently found the same `rmstep` lemma. Its declaration and caller agree after renaming. The final proof keeps the latter run and seven disjoint guided edits for an additional 2,989 steps. Total saving across the union is 92,353. The join guides search only. The endpoint uses no extra phase condition or analytic rigidity assumption.
