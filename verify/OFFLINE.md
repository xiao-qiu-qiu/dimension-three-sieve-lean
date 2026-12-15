# 三维下界筛 · Lean 4.36.0

解压后在包根目录运行以下命令。只需 Lean 4.36.0 发行版中的 `leanchecker`，可断网执行。

```powershell
leanchecker --from-export three-sieve-export.jsonl
```

成功回执为 `Lean default kernel accepts the solution`，退出码 0。

也可以用 Python 3 标准库先检查导出的 SHA256、目标证明值和公理，再从临时空目录回放。`--bin` 可指定 Lean 4.36.0 发行版的 `bin` 目录。第二条命令独立核对导出表达式中的分数、严格不等式和应用定理的证明依赖。

```powershell
python -B Replay-ThreeSieve.py
python -B check-export-types.py three-sieve-export.jsonl
```

## 定理

`src/Main.lean` 中的四项结论同时导出。`src/Audit.lean` 和 `audit/Audit.log` 给出关键定义与完整类型。

| `ThreeSieve` 中的定理 | 范围 |
|---|---|
| `lower_sieve_6390` | 双侧维数三。绝对水平 `1 < s < 639/100`，余项按 `4^ω` 加权，筛后比例的下极限至少 `exp(-3γ)/10000`。 |
| `one_sided_lower_sieve_6390` | 标准上维数乘积条件。对固定 `B ≥ 0` 存在统一阈值和正余项容差，保留上述比例。 |
| `three_class_cover_6390` | 至多 `k` 个素数，每素数至多 `min 3 (p-1)` 个禁类。连续覆盖长度至多 `C k^(639/100)`。 |
| `cubic_ideal_cover_6390` | 任意三次数域、非零整理想、局部可容许的平移量。实闭区间长度至少 `D (1+ω(Na))^(639/100)` 即有互素平移。`D` 与域无关。 |

## 证明与复核

`src/Sifting.lean` 在选定局部常数之前选择半径窗口，令 `s = 1 + 2b`，右端点 `b < 539/200`。`src/Price.lean` 和 `src/Positive.lean` 合成 `21/10000` 的标记能量下界。`src/CloudSieve.lean` 吸收余项。`src/Fill.lean` 在固定有限格上补充独立事件，用 `src/ExtraSift.lean` 将结论逐步传回原样本。

`audit/passed.log` 记录新目录的逐模块复编。`audit/tools/WholeAudit.lean` 检查本题所有源文件及上游 Mertens 模块中的每条声明，结果在 `audit/WholeAudit.log`。导出中有且仅有 `propext`、`Classical.choice`、`Quot.sound` 三条公理。`SHA256SUMS` 给出包内其余文件的摘要。

源码版复编所需的 Mathlib 及其依赖版本由 `lake-manifest.json` 锁定，Mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。上游 `Mertens.lean` 放在 `upstream/Conjectures/` 下，保留原来源和 Apache-2.0 声明。内核回放只读取联合导出文件。工具链版本见 `lean-toolchain` 和 `audit/version.log`。

证明依据 `ThreeSieve.tex`、`ThreeExact.py` 与 `IteratedOneSided.tex`，复用同一研究工作区的二维筛形式化。本次 Lean 证明与复验工具主要由 AI 系统完成。Lean 与 Mathlib 的许可证随包提供。
