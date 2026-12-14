# 黎曼映射定理

[English](README.md) · **简体中文**

本项目用 Metamath 形式化[黎曼映射定理](docs/target.txt)。要求从非空、单连通的复平面真开子集到开单位圆盘存在双射，正逆两个映射在各自定义域上处处复可微。**一般情形尚未完成。** [rmgoalform](proofs/syntax.mm) 仅核对目标的语法。

**当前归约。** [rmdiskbound](proofs/diskbound.mm) 已证明，只要每个单位圆盘全纯自映射在原点的导数模不超过 8，原命题就成立。映射无需固定原点。该蕴含式没有外部假设，前件仍需证明。[rmfromdisk](proofs/diskbound.mm) 将同一个前件列为唯一实质假设。当前记录包含 962 个新增条目，其中包括目标公式的语法检查。

## 已验证的部分

| 命题 | 范围 |
|---|---|
| [rmballfull](proofs/balls.mm) | 任意正半径圆盘满足所有前提与结论。[ball.mm](proofs/ball.mm) 给出具体映射和导数。 |
| [rmexsqcov](proofs/square.mm) | 去心复平面上的平方映射是覆盖映射，因而可以用 `cvmlift3` 选取指定初值的连续平方根。[rmmbhol](proofs/rmmbhol.mm) 证明无零全纯函数的连续平方根全纯。 |
| [rmblfactor](proofs/rmblfactor.mm) | 对遗漏点给出二次 Blaschke 乘积的分解。[reduce.mm](proofs/reduce.mm) 消去覆盖假设。 |
| [rmpairup](proofs/pair.mm) | 分解后仍有定义在整个单位圆盘上的全纯左逆。 |
| [rmpaired 和 rmbridge](proofs/reduce.mm) | 从有界情形归约到一般问题。`rmbridge` 保留初始嵌入、标量像集闭性两项实质前提。 |
| [rmembed](proofs/embedjoin.mm) | 从原命题的假设推出到含零的单连通圆盘子域的双全纯嵌入。 |
| [rmconditional](proofs/conditional.mm) | 从归一化正规族命题推出一般结论。对一对映射依次选取子列，再把左逆关系传给极限。 |
| [rmestconditional](proofs/estfull.mm) | 将紧性归约到局部导数估计。随后用平移与缩放归约到圆盘原点处的粗界。 |
| [rmsckboundary](proofs/boundary.mm)、[rmscstop](proofs/scanstop.mm) | 用四个 Cayley 读数刻画层的边界。在正下界与递推关系成立时给出停止步数上界。 |

本项目从苑明理的 Cayley 模型与黎曼映射定理笔记出发。设 $A\subseteq\mathbb D$ 是含零的单连通开集。保留一对全纯映射 $f:A\to\mathbb D$ 与 $g:\mathbb D\to\mathbb D$，使 $f(0)=0$ 且 $g\circ f=\mathrm{id}_A$。初始时取包含映射与恒等映射。在遗漏点作分解 $f=B\circ q$，就得到新的一对 $(q,g\circ B)$。固定 $A$ 中一个非零点，其像的模严格增大。因此取到最大值的候选必为满射，相应的模值集在正规族假设下是闭集。

## 复核

准备 Python 3.11 或更高版本、Git、Bash 和 C 编译器。在项目根目录运行

```sh
bash tools/replay.sh
```

脚本按[固定版本](sources.json)获取依赖，依[清单](proofs/order)组装，调用 Metamath 与 ProofScaffold 的 `mmverify` 检查全库，再用 ProofSession 逐条重放新增命题。[关键命题](evidence/contracts.json)列明陈述、实质前提与变量互异条件。[报告](evidence/report.json)记录依赖和验证结果。使用了上游 mathbox，未新增公理或定义。

六个智能体经 ProofScaffold 的主机接口提交首批引理。[回执](evidence/handoff/receipts.json)与合并后的证明逐项核对，每份证明删去最后一步后都必须被拒绝。回执对应六个指定引理，全库验证覆盖所有模块。本分支供研究审阅，未向上游或期刊投稿。
