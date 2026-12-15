import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat

open Real Finset

namespace ThreeSieve

private theorem log_factor_bound {B t : ℝ} (hB : 0 < B) (ht : 0 ≤ t) (hu : t ≤ 1 - 1/B) :
    0 < 1-t ∧ -log (1-t) ≤ B*t := by
  have hmin : 1/B ≤ 1-t := by linarith
  have hpos : 0 < 1-t := lt_of_lt_of_le (by positivity) hmin
  have hinv : (1-t)⁻¹ ≤ B := by
    rw [← one_div, div_le_iff₀ hpos, mul_comm]
    exact (div_le_iff₀ hB).mp hmin
  refine ⟨hpos, ?_⟩
  calc
    -log (1-t) ≤ (1-t)⁻¹ - 1 := by linarith [one_sub_inv_le_log_of_pos hpos]
    _ = (1-t)⁻¹ * t := by field_simp; ring
    _ ≤ B*t := mul_le_mul_of_nonneg_right hinv ht

/-- A uniform lower bound for the sieve product from the upper log moment alone. -/
theorem v_lower (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (w : ℝ) (P : Finset ℕ) (g : ℕ → ℝ), 0 < w →
      (∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 - 1/B) →
      (∑ p ∈ P, g p * log p) ≤ 3 * log w + B →
      c * w ^ (-ε) ≤ ∏ p ∈ P, (1-g p) := by
  let N := ⌈exp (3*B/ε)⌉₊
  refine ⟨exp (-(N*B + ε/3 * B)), exp_pos _, ?_⟩
  intro w P g hw hg hmoment
  have hfactor (p : ℕ) (hp : p ∈ P) := log_factor_bound hB (hg p hp).1 (hg p hp).2
  have hsmall : #{p ∈ P | p < N} ≤ N := by
    refine le_trans ?_ (card_range N).le
    exact card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have hpoint (p : ℕ) (hp : p ∈ P) :
      -log (1-g p) ≤ (if p < N then B else 0) + ε/3 * (g p * log p) := by
    refine (hfactor p hp).2.trans ?_
    have hg0 := (hg p hp).1
    split
    · have hg1 : g p ≤ 1 := (hg p hp).2.trans (sub_le_self _ (by positivity))
      exact (mul_le_of_le_one_right hB.le hg1).trans (le_add_of_nonneg_right (by positivity))
    · rename_i h
      have hcut : exp (3*B/ε) ≤ p := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_of_not_gt h))
      have hlog := log_le_log (exp_pos _) hcut
      rw [log_exp, div_le_iff₀ hε] at hlog
      linarith only [mul_le_mul_of_nonneg_right hlog hg0]
  have hsum := sum_le_sum hpoint
  rw [sum_neg_distrib, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_sum] at hsum
  have hcard := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hsmall) hB.le
  have hprod := prod_pos (s := P) (f := fun p => 1-g p) (fun p hp => (hfactor p hp).1)
  rw [← log_le_log_iff (by positivity) hprod, log_mul (exp_pos _).ne' (rpow_pos_of_pos hw _).ne',
    log_exp, log_rpow hw, log_prod (fun p hp => (hfactor p hp).1.ne')]
  linarith only [hsum, hcard, mul_le_mul_of_nonneg_left hmoment (by positivity : 0 ≤ ε/3)]

end ThreeSieve
