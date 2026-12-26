# 黎曼映射定理的 Metamath 形式化

[English](README.md) · **简体中文** · [证明导读](docs/proof.zh-CN.md) · [目标公式](docs/target.txt)

[引用](CITATION.cff) · [署名与来源](AUTHORSHIP_AND_PROVENANCE.md) · [逐项 AI 贡献](docs/AI_ATTRIBUTION.md)

[**rmfinal**](proofs/final.mm) 在指定版本的 `set.mm` 上证明了如下命题。

> 复平面的任一非空、单连通真开子集都与开单位圆盘之间存在双射，且该双射与逆映射在各自定义域内处处复可微。

终点没有实质假设（`$e`）。三个必需的类型假设只声明类 `A` 与约束变量 `f`、`z`。三个互异条件是 `A f`、`A z`、`f z`。源域条件写在命题内部。这一版本证明存在性，未把指定基点、导数归一化、唯一性或收敛速度纳入终点。

## 思路

我们从苑明理的 Cayley 札记中保留了成对的映射。先嵌入圆盘，得到 $0\in\Omega\subseteq\mathbb D$。考虑全纯映射对 $f:\Omega\to\mathbb D$、$g:\mathbb D\to\mathbb D$，满足 $f(0)=0$ 且 $g\circ f=\mathrm{id}_{\Omega}$。固定任一非零点 $x\in\Omega$。由紧性可取到使 $|f(x)|$ 最大的一对。若 $f$ 遗漏一点，可用二次 Blaschke 乘积分解 $f=B\circ q$，新的一对 $(q,g\circ B)$ 会严格增大该模值。于是 $f$ 必为满射，先前保留的全纯左逆也就成为真正的逆映射。

| 关键命题 | 所证明的内容 |
|---|---|
| [rmexsqcov](proofs/square.mm)、[rmembed](proofs/embedjoin.mm) | 由覆盖提升选取平方根，构造有界嵌入。 |
| [rmblfactor](proofs/rmblfactor.mm)、[rmpairup](proofs/pair.mm)、[rmmaxbh](proofs/bounded.mm) | 遗漏点使二元候选族中的映射可以严格改进。 |
| [rmgoursat](proofs/goursat.mm)、[rmblannall](proofs/rmblann.mm) | 方形围道上的古萨定理，以及穿孔方环内的积分不变性。 |
| [rmvanish、rmorigin8](proofs/final.mm) | 余项的围道积分为零。任一全纯圆盘自映射满足 $\lvert h'(0)\rvert\leq 8$。 |
| [rmdiag](proofs/diag.mm)、[rmestnormal](proofs/arzela.mm)、[rmjointcl](proofs/seqnormal.mm) | 提取子列、紧集上一致收敛、极值可达。 |
| [rmdiskbound](proofs/diskbound.mm)、[rmfinal](proofs/final.mm) | 用原点导数界消去最后一项解析前提，得到一般定理。 |

[四读数层](proofs/levels.mm)与[带条件的停止估计](proofs/scanstop.mm)是另行机检的结果。主证明不依赖逐层扫描算法的收敛性。证明用到了基础库中的选择原理。

## ProofScaffold 证明包

这里需要 [parallel-postulate 固定版本](https://github.com/epistemic-frontier/parallel-postulate/tree/705b1b080bad28bce3ef8d63fb97883712798e1c) 仓库根目录的 400 条证明完整版。Cayley 仓库的同名七条证明应用包不提供 `ppf1fd`。

本包与[平行公设包](https://github.com/epistemic-frontier/parallel-postulate)共用一份固定的 `setmm`，并调用其中的 `ppf1fd`，在给定假设下从单射推出映射。四个调用者 `rmrtnormal`、`rmmbembed`、`rmmbembbh`、`rmext` 都在 `rmfinal` 的依赖链上。每处从 15 步减到 6 步。这条引用没有用到 Tarski 几何的结论。

使用 ProofScaffold 0.3.1，将[指定版本的数据库](sources.json)保存为 `../set.mm`。从仓库根目录运行，选用新的安装目录。平行公设包应放在同级目录。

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

固定的演示包会为上述四个调用者各给出一条 `parallel-postulate::demo-ppf1fd` 提示。这条规则仅跟踪调用，`ppf1fd` 仍受支持。如要仅忽略这四条提示，可运行

```sh
skfd lint --review --json --ignore-inherited parallel-postulate::demo-ppf1fd riemann-mapping-theorem
```

[pyproject.toml](pyproject.toml) 声明[入口](package.mm)、直接依赖和所需的内容摘要。`uv build` 可生成供 `skfd install` 使用的 wheel。`linked/` 下的三个包版本由原文件生成。生成器反向恢复四处推导，要求逐词一致。[compare_packages.py](tools/compare_packages.py) 比较原始合卷与包链接结果的索引，核对所有断言的必要假设、互异条件以及 `rmfinal` 的实际引用路径。修改后可用 `python3 tools/package.py --write` 重新生成入口及包文件。原始证明和验收记录另行保留，仍可按下节独立重放。

[比对记录](evidence/package-comparison.json)覆盖 53,419 个断言。两仓均完成普通证明重放后，可在上述包环境中复核。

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

## 复核

准备 Git、Bash、Python 3.11 或更高版本及 C 编译器，在本仓库运行

```sh
bash tools/replay.sh
```

首次运行会拉取[固定版本](sources.json)的三个依赖。后续可复用已有检出。运行后可单独检查终点与公理依赖。

```sh
build/metamath 'set scroll continuous' 'read build/riemann.mm' \
  'show statement rmfinal /full' 'show trace_back rmfinal /axioms' 'exit'
```

| 检查 | 记录 |
|---|---|
| [完整数据库](evidence/report.json) | 上游 48,618 条证明，项目 171 个模块新增 1,311 个条目。原生 Metamath 与 ProofScaffold 的 `mmverify` 均验证全部 49,929 条。 |
| [逐条重放](tools/check.py) | ProofSession 验证全部新增条目，其中一条是目标公式的语法判断 [rmgoalform](proofs/syntax.mm)。七项截断证明均被拒绝。 |
| [终点依赖提取](evidence/core.json) | 包含终点在内，共需 151 个模块中的 1,072 个条目。将作用域拆开，给假设重新命名并重新排序，连同原库共 49,690 条，原生 Metamath 全部通过。 |
| [接口检查](evidence/contracts.json) | 终点与目标公式逐记号一致。上游 3,090 个 `$a` 框架（含定义与语法）全部保持不变。禁止引入新公理、定义、变量声明或未完成的证明。 |

`build/riemann.mm` 是合并后的完整数据库，`build/required.mm` 是只保留终点依赖的扩展，`build/core.mm` 是后者加上原库。[装配顺序](proofs/order)固定完整版本，[提取程序](tools/core.py)直接读取逆波兰式证明，重新计算依赖。固定的上游数据库含有个人研究区，项目另起独立研究区。此仓库是独立扩展，未向上游提交。

## 压缩重放

在项目根目录运行 `bash tools/replay.sh --compressed`。脚本先完成原有审计，再单独检出[固定版本](sources.json)的 ProofScaffold 0.1.0。[压缩程序](tools/compress.py)只改动项目证明中 `$=` 与 `$.` 之间的内容。程序重新解码，对全部 1,311 条证明逐一比较逆波兰式标签和次序。原始证明与验收记录保持不变。

| 项目新增部分 | 原版 | 压缩版 |
|---|---:|---:|
| 字节数，含声明、注释和开头的换行符 | 3,790,570 | 1,257,184 |
| 存储操作数，含保存与取回 | 695,427 | 185,240 |

`mmverify` 与 Metamath C 程序均验证 `build/riemann.compressed.mm`。也可把 `build/riemann.extension.mm` 直接接在固定的 `set.mm` 后面，无需另加分隔符。另生成仅含 `rmfinal` 所需 1,072 条的 `build/required.compressed.mm`，接入固定底库后得到 `build/core.compressed.mm`，两套验证器核过全部 49,690 条证明。摘要及总量见[核验记录](evidence/compression.json)，各条证明的成本见运行后生成的 `build/compression-by-label.json`。

## 协作记录

六个智能体通过 ProofScaffold 的宿主接口接收首轮任务并交回证明。[回执](evidence/handoff/receipts.json)将六份证明与所分配的目标一一对应。此后协作通过共享命题接口与 ProofSession 检查进行。完整重放覆盖全部模块。数学背景与验证范围见[证明导读](docs/proof.zh-CN.md)。

## 联合子列与引理抽取

在本地快照 `c25bd0f` 这一版，与 `c366036` 相比，普通逆波兰式证明共从 874,580 步减至 787,780 步。`rmfinal` 的项目依赖由 782,897 步减至 696,097 步，计入新增的 67 条辅助引理。终点自身仍是 7 步。抽取先后使用六轮一般模式、联合子列邻域搜索和复合分解搜索，最终合并同一起点的另一轮全局搜索。对唯一的重叠调用者 rmmax，保留较短的完整推导。全部保持普通证明格式。

[共同子列](proofs/joint.mm)中，两张映射要用同一个指标输送。[重新编号规则](proofs/rmbllimsub.mm)只保留复合等式，收敛性另证。取正负恒等映射交替出现，前向取偶数、返回取奇数，就会得到错误的复合，尽管模长不变。[更新映射对](proofs/pair.mm)时，`rmsquare1` 把分解和左逆作为两个输入。引理需要 41 步，调用者减少 89 步，净省 48 步。

重放使用原来固定的校验器，保留六份初始回执、目标公式和接口。搜索程序来自 ProofScaffold 实验分支的 `5b6365c`，不参与验证。以上数字衡量存储的证明步骤，未给出最小性或搜索速度的结论。

## 条件唯一性与重复上下文

从本地快照 `c25bd0f` 起，普通逆波兰式证明由 787,780 步减至 **695,427** 步。`rmfinal` 的依赖闭包由 696,097 步减至 **603,744** 步，已计入新增的 39 条辅助引理。终点本身仍为 7 步，六份回执对应的证明和固定校验器均未改变。

[指定基点值的提升](proofs/lift.mm)、[极值与遗漏点改进](proofs/extremal.mm)、逆映射恢复的证明路径在 `rmmaxbh` 汇合。ProofScaffold `b4e4824` 按带类型的完整规则识别这些路径，在附近搜索单条证明内的重复语法项。例如 [rmstep](proofs/factor.mm) 由 7,489 步变为 4,449 步，辅助引理 `rmfull062` 需 832 步，净省 2,208 步。每处改写内联后都能恢复原推导。

两条路线各评估 1,600 个候选、采用 32 条引理。一次普通多调用者抽取、一次定向搜索和两次全库单调用者抽取净省 78,280 步。将定向轮替换为一次全库抽取净省 89,364 步。两组都找到了 `rmstep` 的同一引理，改名后引理声明与调用者证明完全一致。最终在后一条路线的基础上合入另外七处定向改写，另省 2,989 步。合并后总计净省 92,353 步。依赖汇合只用于定位搜索范围。终点没有增加相位条件或解析刚性假设。
