# 证明导读

[English](proof.md) · [项目首页](../README.zh-CN.md) · [终点](../proofs/final.mm)

## 先读终点

[目标公式](target.txt)的 `A` 是类变量。属于 `CCfld` 的拓扑表示开性，`C.` 表示真包含，限制拓扑上的 `SConn` 包括道路连通性。非空条件单独写出。结论把双射 `f` 和它的逆关系分别放到复导数算子 `CC _D` 下，要求在各自的定义域上处处可微。源域无需预先给定共形坐标或双曲度量。

可以从 `rmfinal` 倒读。[rmfromdisk](../proofs/diskbound.mm) 仅保留一项解析前提，[rmorigin8](../proofs/final.mm) 恰好证明这一项。两部分可以独立阅读。

## 几何部分

1. **有界嵌入。** 取源域外一点 $p$。将 $z-p$ 沿去心平面的平方覆盖提升为 $h$。在差商中提出因子 $h(z)+h(z_0)$ 即可证明 $h$ 全纯。像上的逆是 $u\mapsto u^2+p$。像集是开集，与其负像不交。在负像中取极点，作倒数变换与缩放，再作圆盘自同构，得到含零的有界像域 $\Omega$。参见[平方覆盖](../proofs/square.mm)、[根的像](../proofs/rootrange.mm)、[嵌入](../proofs/embedjoin.mm)与[单连通性的转移](../proofs/connect.mm)。
2. **保留左逆。** 取全纯映射 $f:\Omega\to\mathbb D$、$g:\mathbb D\to\mathbb D$，满足 $f(0)=0$ 与 $g\circ f=\mathrm{id}_{\Omega}$。初始的一对是包含映射与恒等映射。左逆关系保证 $f$ 单射。在此阶段没有假设 $g(\mathbb D)\subseteq\Omega$。
3. **利用遗漏点。** 写 $a=r\xi$，其中 $|\xi|=1$。置 $s=\sqrt r$、$b=2s/(1+r)$、$m_t(z)=(t-z)/(1-tz)$。在固定源域上取 $H^2=m_r(\bar\xi f)$，指定 $H(0)=s$。取 $q=\xi m_s(H)$、$B(z)=z\,m_b(\bar\xi z)$，直接计算得 $B\circ q=f$。故 $(q,g\circ B)$ 仍是可行的一对。对圆盘内非零的 $z$，有 $|B(z)|<|z|$。这里用 $1-|m_t(z)|^2=(1-t^2)(1-|z|^2)/|1-tz|^2$ 即可。参见[分解](../proofs/rmblfactor.mm)与[更新](../proofs/pair.mm)。
4. **取极值。** 固定 $x\in\Omega\setminus\{0\}$。所有可达的 $|f(x)|$ 构成非空有界闭集。取到最大值以后，遗漏点将导致严格增大，故 $f$ 满射。此时 $g$ 自动取值于 $\Omega$，就是逆映射。最后复合初始嵌入，将度量开球改写为目标中的显式集合。

## 解析部分

以 $C_r(H)$ 表示沿 $[-r,r]^2$ 边界的逆时针积分。形式系统中它是四条边上实参数积分的带方向之和。

- [古萨定理](../proofs/goursat.mm)用四等分证明。若某正方形的积分模超过 $\epsilon$ 乘以面积，至少有一块子正方形仍然超界。嵌套方形的公共点处有复导数，因而仿射近似的误差相对边长可以任意小。[仿射部分在对边上抵消](../proofs/aff.mm)，余项的积分又不足以超界，矛盾。
- 对圆盘自映射 $h$，在去心盘上置 $G=(h-h(0))/z^2$、$K=1/z$、$W=G-h'(0)K$。将中心正方形分成九格，只对外围八格应用古萨定理，得到[方环上的积分不变性](../proofs/rmblann.mm)。内圈上 $W=o(1/|z|)$，故 $C_r(W)\to0$。[逐次缩小](../proofs/rad.mm)即得 $C_{1/2}(W)=0$。
- 由 $r/(r^2+t^2)\geq1/(2r)$，每条有向边对核积分的虚部都至少贡献 1。因此 $|C_{1/2}(K)|\geq4$。同一边界上 $|G|\leq8$，周长为 4。[相除](../proofs/derivative.mm)即得 $\lvert h'(0)\rvert\leq8$。
- 取较大的紧邻域，若其上 $|u-v|<t$，对 $w\mapsto (u(z+Rw)-v(z+Rw))/t$ 使用上述估计，就得到导数差模的上界 $8t/R$。取零函数作比较给出等度连续性。用自由超滤在可数稠密集上[提取子列](../proofs/diag.mm)，再推广为紧集上一致柯西。同一估计保证导数局部一致收敛，因而极限全纯。
- 最初只知道极限 $L$ 满足 $|L|\leq1$。对 $L^n/2$ [再次使用弱紧性](../proofs/weak.mm)，子列极限的模只可能为零或二分之一。由连通性与零点条件排除后一种。对成对映射先后选取子列。给定 $y$，可在圆盘内部取一个紧圆盘，包含 $f_n(y)$ 的尾部及其极限。在该紧圆盘上一致收敛，使得 $g_n(f_n(y))=y$ 可以传到极限。这就证明了[所需的闭性](../proofs/seqnormal.mm)。

## 与 Cayley 札记的关系

四个读数是 $q_j(w)=|i^j-w|^2/(1-|w|^2)$，其中 $0\leq j<4$。共同的下水平集是四个闭圆盘的交。[层](../proofs/levels.mm)、[边界](../proofs/boundary.mm)与[带条件的停止估计](../proofs/scanstop.mm)保留了部分扫描论证。极值证明直接使用映射对的更新，不依赖有限采样、收敛速度或每一层都能通过的断言。

## 先例和证据

A. F. Beardon 的[双曲证明](https://doi.org/10.1007/s40315-025-00584-5)已经使用两点间距的极大化。邓富声、姜炜文、张旭俊给出了[迭代构造](https://html.rhhz.net/ZGKXYDXXB/1614913116217-1274099046.htm)。另可对照 [Isabelle/HOL 中的形式化](https://isabelle.in.tum.de/website-Isabelle2026-RC0/dist/library/HOL/HOL-Complex_Analysis/Riemann_Mapping.html)。本项目不主张优先权。

六份[协作回执](../evidence/handoff/receipts.json)记录首轮派发。后续推理以普通 Metamath 证明序列保存。[core.json](../evidence/core.json)给出当前证明实际需要的条目，未断言在所有可能证明中最少。基础库包括选择原理、实数与复数公理以及已建立的拓扑与分析结果。具体依赖见[完整报告](../evidence/report.json)中 `rmfinal` 的 `ax_labels`。
