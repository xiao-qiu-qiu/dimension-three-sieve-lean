# Independent Verification Guide — Dimension-Three Lower Sieve 6.390 (`ThreeSieve`)

## Fast-Track Offline Kernel Replay (Zero Mathlib / Lake Needed)

1. Install official **Lean 4.36.0** (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and **Python 3.10+**.
2. Download and unzip `ThreeSieve-4.36.0-offline.zip` (82.7 MB, SHA-256 `b63441dc4fd9dac336ff3c23a98148321d8568274c6cbb1021e17adaa4184a6c`).
3. Run:

```bash
python -B Replay-ThreeSieve.py --bin /path/to/lean-4.36.0/bin
python -B check-export-types.py three-sieve-export.jsonl
```

### Expected Output (Exit Code `0`)
- `SHA256 343bc91d292758fb94d5637fbf976a976e265aae169d44eec38856daa9256d3d` (`three-sieve-export.jsonl`, 533,193,266 bytes, 49,069 theorem records)
- All 4 targets (`lower_sieve_6390`, `one_sided_lower_sieve_6390`, `three_class_cover_6390`, `cubic_ideal_cover_6390`) verified; axioms strictly `{Classical.choice, Quot.sound, propext}`
- `Lean default kernel accepts the solution` · `leanchecker exit 0`

### AI Agent Anti-Cheating Checklist
- Scan `src/*.lean` for `\bsorry\b`, `\badmit\b`, `^\s*axiom\b`, `native_decide`, `@[implemented_by`, `@[extern`, `unsafe` — confirm **0 hits**.
- Inspect `src/Main.lean`: confirm strict `s < 639/100`, genuine one-sided product condition in `one_sided_lower_sieve_6390`, and field-uniform constant `D` before `∀ {K}` in `cubic_ideal_cover_6390`.
