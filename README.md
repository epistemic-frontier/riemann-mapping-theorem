# Riemann mapping theorem in Metamath

**English** · [简体中文](README.zh-CN.md) · [Proof guide](docs/proof.md) · [Exact assertion](docs/target.txt)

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

The package imports the same pinned `setmm` foundation as [parallel-postulate](https://github.com/epistemic-frontier/parallel-postulate) and imports its deduction `ppf1fd`. The theorem turns an injection into a function under a hypothesis. The four callers are `rmrtnormal`, `rmmbembed`, `rmmbembbh` and `rmext`, all reachable from `rmfinal`. Each call takes six proof steps in place of fifteen. No Tarski geometry result occurs in that dependency path.

Use ProofScaffold 0.1.0 with the [pinned database](sources.json) saved as `../set.mm`. Run from this checkout using a fresh proof path. Place the matching parallel-postulate checkout next to this one.

```sh
export SKFD_PATH="$PWD/.skfd-packages"
skfd install ../set.mm --name setmm --foundation
skfd install ../parallel-postulate
python3 tools/package.py
skfd install .
skfd lint riemann-mapping-theorem
skfd format --check .
skfd verify riemann-mapping-theorem --level 1 --compressed
skfd index build riemann-mapping-theorem
```

[pyproject.toml](pyproject.toml) declares the [entry](package.mm), direct imports and expected payload hashes. `uv build` also produces a wheel for `skfd install`. The three package variants under `linked/` are derived from the original files. The generator checks that undoing the four substitutions recovers their exact token streams. [compare_packages.py](tools/compare_packages.py) compares indexes of the concatenated originals and the linked package, including every mandatory frame and the dependency path from `rmfinal`. Run `python3 tools/package.py --write` to regenerate the package sources after reviewing a change. Keep the archived sources and evidence for the original replay unchanged.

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
| [Complete database](evidence/report.json) | 48,618 upstream proofs plus 1,205 project statements in 171 modules. Native Metamath and ProofScaffold `mmverify` check all 49,823. |
| [Project replay](tools/check.py) | ProofSession checks all 1,205, including one syntax judgement, [rmgoalform](proofs/syntax.mm). Seven truncated proofs are rejected. |
| [Endpoint extraction](evidence/core.json) | 966 reachable statements including the endpoint, from 151 modules. Splitting scopes, renaming hypotheses and sorting again gives 49,584 proofs including the upstream database. Native Metamath verifies them independently. |
| [Interfaces](evidence/contracts.json) | The final assertion agrees with the target token for token. All 3,090 upstream `$a` frames, including definitions and syntax, are unchanged. No new `$a`, declarations or incomplete proofs are allowed. |

The build produces `build/riemann.mm` (full database), `build/required.mm` (reachable extension only) and `build/core.mm` (upstream plus that extension). [The proof order](proofs/order) fixes the full assembly. [The extraction program](tools/core.py) computes reachability again from ordinary RPN tokens. The branch includes the upstream mathboxes through the pinned database and has its own project section. It is a separate extension, with no upstream submission implied.

## Collaboration

Six workers exchanged initial tasks and replies through ProofScaffold's host transport. [Receipts](evidence/handoff/receipts.json) bind those six proof streams to their assigned goals. The rest of the project used shared theorem interfaces and ProofSession checks. The complete replay covers all modules. The [proof guide](docs/proof.md) distinguishes the two kinds of evidence and gives mathematical references.
