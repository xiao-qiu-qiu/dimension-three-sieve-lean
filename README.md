# A Three-Dimensional Lower Sieve Below 6.390 & Uniform Cubic Ideal Gaps (Lean 4)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#verification-summary)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [中文说明 (README_zh.md)](README_zh.md) · [English Paper PDF (9 pages)](paper/dimension_three_sieve_paper.pdf) · [中文译本 PDF (2 pages)](paper/dimension_three_sieve_paper_zh.pdf) · [Verification Guide](verify/AGENT_VERIFY_GUIDE.md)

An unconditional **Lean 4.36.0** formalization and self-contained manuscript proving positivity in a three-dimensional lower sieve strictly below level $z^{6.390}$ (improving Blight's published 6.458 baseline), including a **one-sided** upper-dimension formulation, the three-class integer covering bound $O(k^{6.390})$, and a **field-uniform** cubic number field ideal gap bound $D(1+\omega(N\mathfrak{a}))^{6.390}$ with no extra logarithmic factor.

---

## Main Results (4 Exported Theorems in `ThreeSieve`)

All four declarations live in [`lean/src/Main.lean`](lean/src/Main.lean) under namespace `ThreeSieve`:

| Lean Declaration | Mathematical Result |
|---|---|
| `ThreeSieve.lower_sieve_6390` | Balanced dimension-3 lower sieve at level $1 < s < 6.390$ with $4^{\omega}$ remainder and lower constant $e^{-3\gamma}/10000$ |
| `ThreeSieve.one_sided_lower_sieve_6390` | **One-sided** upper-dimension product hypothesis alone, retaining $4^{\omega}$ remainder and $e^{-3\gamma}/10000$ |
| `ThreeSieve.three_class_cover_6390` | $\le k$ primes, $\le \min(3, p-1)$ forbidden classes per prime $\implies$ covered interval length $\le C k^{6.390}$ |
| `ThreeSieve.cubic_ideal_cover_6390` | Field-uniform constant $D$ over all cubic number fields $[K:\mathbb{Q}]=3$: every $[x,y]$ of length $\ge D(1+\omega(N\mathfrak{a}))^{6.390}$ contains $n \in \mathbb{Z}$ with $\mathfrak{a}+(\alpha+n)=\mathcal{O}_K$ |

---

## Offline Kernel Replay (Zero Mathlib / Lake Needed)

Download `ThreeSieve-4.36.0-offline.zip` (82.7 MB, binary-free) from **GitHub Release (`v1.0.0`)**, unzip it, and run with official **Lean 4.36.0** (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Python 3.10+:

```bash
python -B Replay-ThreeSieve.py --bin /path/to/lean-4.36.0/bin
```

Expected verified output (exit code `0`):
- `SHA256 343bc91d292758fb94d5637fbf976a976e265aae169d44eec38856daa9256d3d` (`three-sieve-export.jsonl`, 533,193,266 bytes, 49,069 theorem records)
- All 4 `ThreeSieve.*` targets present; axioms strictly `{Classical.choice, Quot.sound, propext}`
- `Lean default kernel accepts the solution` · `leanchecker exit 0`

---

## Verification Summary & AI Contribution Statement

- **Proof corpus**: 90 modules (1,308 declarations, 1,117 theorems), zero `sorry`, zero custom axioms; all rational certificates verified inside Lean's kernel.
- **AI Contribution Statement**: This work was conducted through human–AI collaboration. The core mathematical proof, rational certificates, and Lean 4 formalization were developed **primarily by AI systems** (GPT-6.3-Astra via Dots and Codex), over Mathlib and a single elementary Mertens lemma from the locked [Goldbach proof repository](https://github.com/CGandGameEngineLearner/goldbach-proofs) (adapted from `PrimeNumberTheoremAnd`). **Gemini 4 Neon** (via Antigravity) assisted with independent auditing, verification-kit packaging, manuscript editing, the Chinese edition, and repository setup. The human author directed problem selection, workflow orchestration, independent verification, and academic integrity review, and assumes responsibility for the published results.
