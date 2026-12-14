# Reading the proof

[简体中文](proof.zh-CN.md) · [Repository](../README.md) · [Endpoint](../proofs/final.mm)

## The statement and its scope

The variable `A` in the [target](target.txt) ranges over classes. Membership in the topology of `CCfld` states openness, `C.` is proper inclusion, and `SConn` on the restricted topology includes path connectedness. Nonemptiness is explicit. The conclusion uses the graph of a bijection `f` and its converse. Each domain is contained in the domain of the corresponding complex derivative `CC _D`. There is no predicate for a pre-existing Riemann map or a conformal metric on the source.

For a short path through the files, read `rmfinal` backwards. [rmfromdisk](../proofs/diskbound.mm) exposes a single analytic premise. [rmorigin8](../proofs/final.mm) proves exactly that premise. The two parts can be read independently.

## The geometric argument

1. **Embed.** Pick $p$ outside the source and lift $z-p$ through the squaring cover of the punctured plane. The lift $h$ is holomorphic, since the difference quotient factors through $h(z)+h(z_0)$ locally. Its inverse on the image is $u\mapsto u^2+p$. The image is open and disjoint from its negative. A reciprocal with a pole in the negative image, scaling and a disk automorphism produce a bounded image $\Omega$ containing zero. See [square](../proofs/square.mm), [rootrange](../proofs/rootrange.mm), [embedding](../proofs/embedjoin.mm) and [simple connectivity transfer](../proofs/connect.mm).
2. **Retain a left inverse.** Use holomorphic $f:\Omega\to\mathbb D$, $g:\mathbb D\to\mathbb D$ with $f(0)=0$ and $gf=\mathrm{id}_{\Omega}$, where juxtaposition here denotes composition. The initial maps are inclusion and identity. Injectivity follows. There is no requirement that $g(\mathbb D)\subseteq\Omega$.
3. **Remove an omission.** Write a missing value as $a=r\xi$, $|\xi|=1$, set $s=\sqrt r$, $b=2s/(1+r)$ and $m_t(z)=(t-z)/(1-tz)$. Lift $H^2=m_r(\bar\xi f)$ on the fixed source with $H(0)=s$. With $q=\xi m_s(H)$ and $B(z)=z\,m_b(\bar\xi z)$, direct algebra gives $B\circ q=f$. The new pair is $(q,g\circ B)$. For $z\ne0$ in the disk, $|B(z)|<|z|$. The identity $1-|m_t(z)|^2=(1-t^2)(1-|z|^2)/|1-tz|^2$ suffices. See [factorization](../proofs/rmblfactor.mm) and [pair update](../proofs/pair.mm).
4. **Maximize.** The possible values of $|f(x)|$ for one fixed $x\in\Omega\setminus\{0\}$ form a nonempty bounded closed set. A maximizing pair can omit no point. At surjectivity $g$ takes values in $\Omega$ and is the inverse. Compose with the initial embedding and change the disk notation from a metric ball to the explicit set in the target.

## The analytic argument

Write $C_r(H)$ for the counterclockwise integral on the boundary of the square $[-r,r]^2$. The formal terms are sums of four real-parameter integrals.

- [Goursat](../proofs/goursat.mm) follows by quartering. If a square violates the bound $\epsilon\,\mathrm{side}^2$, a child violates it too. At the point of a nested sequence of bad squares, differentiability makes the affine remainder uniformly small compared with the side. [Opposite sides cancel](../proofs/aff.mm) for the affine part. This contradicts the bad-square condition.
- For a disk self-map $h$, put $G=(h-h(0))/z^2$, $K=1/z$ and $W=G-h'(0)K$ on the punctured disk. Subdivide a centered square into nine. Apply Goursat only on the eight outer cells to get [annular invariance](../proofs/rmblann.mm). On the inner boundaries $W=o(1/|z|)$ gives $C_r(W)\to0$. [Iteration](../proofs/rad.mm) therefore forces $C_{1/2}(W)=0$.
- Each side of the kernel integral contributes at least one to the imaginary part, by integrating $r/(r^2+t^2)\geq1/(2r)$. Thus $|C_{1/2}(K)|\geq4$. On that boundary $|G|\leq8$ and the perimeter is four. [The ratio](../proofs/derivative.mm) gives $\lvert h'(0)\rvert\leq8$.
- Apply the bound to $w\mapsto (u(z+Rw)-v(z+Rw))/t$ when the difference has modulus below $t$ on the larger compact neighborhood. This bounds derivative differences by $8t/R$. Comparison with zero gives equicontinuity. A [diagonal subsequence](../proofs/diag.mm) on a countable dense set, using a free ultrafilter, becomes uniformly Cauchy on compact sets. The same estimate gives locally uniform convergence of derivatives, so the limit is holomorphic.
- A limit $L$ initially has $|L|\leq1$. Apply [weak compactness again](../proofs/weak.mm) to $L^n/2$. A subsequential limit has modulus zero or one half. Connectedness and the fixed zero rule out one half. Extract twice for the pairs. At any $y$, a compact disk inside $\mathbb D$ contains the tail of $f_n(y)$ and its limit. Uniform convergence there passes $g_n(f_n(y))=y$ to the limit. This proves [the required closedness](../proofs/seqnormal.mm).

## What came from the Cayley notes

The four readings in disk coordinates are $q_j(w)=|i^j-w|^2/(1-|w|^2)$ for $0\leq j<4$. A common sublevel set is an intersection of four closed disks. The [level lemmas](../proofs/levels.mm), [boundary lemmas](../proofs/boundary.mm) and [conditional stopping estimate](../proofs/scanstop.mm) retain parts of the scan. The extremal proof uses the paired transformation directly. No inference from finitely sampled arcs, a rate of convergence, or the assertion that every stage of an exhaustion terminates is required.

## Prior work and checks

A. F. Beardon's [hyperbolic proof](https://doi.org/10.1007/s40315-025-00584-5) already optimizes two-point separation. Deng, Jiang and Zhang give an [iterative construction](https://html.rhhz.net/ZGKXYDXXB/1614913116217-1274099046.htm). Compare the [Isabelle/HOL development](https://isabelle.in.tum.de/website-Isabelle2026-RC0/dist/library/HOL/HOL-Complex_Analysis/Riemann_Mapping.html). No priority claim is intended.

The six [host receipts](../evidence/handoff/receipts.json) cover the initial round of worker assignments. All later inferences are recorded as ordinary Metamath proof streams. The dependency list in [core.json](../evidence/core.json) is computed for this particular proof, with no claim of minimality among possible proofs. The underlying library uses choice, real and complex number axioms and previously established topology and analysis. See the `ax_labels` for `rmfinal` in the [full report](../evidence/report.json).
