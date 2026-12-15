# 三维下界筛 6.390 与三次数域一致理想间隙界（Lean 4.36.0）

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#验证摘要与致谢)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [English README](README.md) · [英文论文 PDF (9 页)](paper/dimension_three_sieve_paper.pdf) · [中文译本 PDF (2 页)](paper/dimension_three_sieve_paper_zh.pdf) · [独立复验指南](verify/AGENT_VERIFY_GUIDE.md)

本仓库包含三维下界筛严格低于 **$6.390$**（严格推进 Blight 2010 年的 $6.458$ 公开基准）的无条件 **Lean 4.36.0** 形式化证明与中英文论文，含双侧与**单侧上维数**版本、三禁类覆盖界 $O(k^{6.390})$ 以及无对数因子的**三次数域一致理想间隙界** $D(1+\omega(N\mathfrak{a}))^{6.390}$。

---

## 核心定理（4 条 `ThreeSieve` 导出定理）

- `ThreeSieve.lower_sieve_6390`：双侧三维下界筛，$1 < s < 639/100$，$4^{\omega}$ 余项，下极限 $\ge e^{-3\gamma}/10000$
- `ThreeSieve.one_sided_lower_sieve_6390`：仅需**单侧上维数**乘积条件的三维下界筛（保留 $4^{\omega}$ 余项）
- `ThreeSieve.three_class_cover_6390`：至多 $k$ 个素数、每素数至多禁 $\min(3,p-1)$ 类 $\implies$ 覆盖长度 $\le C k^{6.390}$
- `ThreeSieve.cubic_ideal_cover_6390`：适用于全部三次数域 $[K:\mathbb{Q}]=3$ 的一致常数 $D$，给出理想互素平移间隙 $D(1+\omega(N\mathfrak{a}))^{6.390}$

---

## 离线一键内核复验（无需 Mathlib / Lake）

从 **GitHub Release (`v1.0.0`)** 下载 `ThreeSieve-4.36.0-offline.zip`（82.7 MB），解压后运行：

```bash
python -B Replay-ThreeSieve.py --bin /path/to/lean-4.36.0/bin
```

成功标志：`SHA256 343bc91d292758fb94d5637fbf976a976e265aae169d44eec38856daa9256d3d`（49,069 条定理），公理严格为 `{Classical.choice, Quot.sound, propext}`，`Lean default kernel accepts the solution`（退出码 `0`）。

---

## 验证摘要与致谢

- **源码规模**：90 个模块、1,308 条声明、1,117 条定理，零 `sorry`、零自定义公理，全部有理证书在 Lean 内核中完成验证。
- **AI 贡献声明**：本研究通过人机协作完成。核心数学证明、有理证书与 Lean 4 形式化**主要由 AI 系统（GPT-6.3-Astra，经由 Dots 与 Codex）完成**，依托 Mathlib 及 Goldbach 证明仓中的单条初等 Mertens 引理。**Gemini 4 Neon**（Antigravity）协助完成了审计、复验包封装、中英文论文修订与仓库整理。人类作者负责选题、工作流编排、独立复验与学术诚信审核，并对公开发布的成果承担责任。
