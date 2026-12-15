import Square
import CRTCount
import DivisorBound

namespace ThreeSieve
open Finset

theorem interval_remainder (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ D : Finset Factors,
      (∀ d ∈ D, ∀ p ∈ d, p.Prime) → (∀ d ∈ D, (∏ p ∈ d, (p : ℝ)) < Y) →
      ∀ (a : ℤ) (m : ℕ) (bad : ℕ → Finset ℤ), (∀ d ∈ D, ∀ p ∈ d, (bad p).card ≤ 3) →
      remainder D (fun d =>
        (#{n ∈ Ico a (a + m) | ∀ p ∈ d, ∃ b ∈ bad p, n ≡ b [ZMOD (p : ℤ)]} : ℝ) -
          (m : ℝ) * ∏ p ∈ d, (((bad p).image (· % (p : ℤ))).card : ℝ) / p) ≤
        C * Y ^ (1 + ε) := by
  obtain ⟨C, hC, bound⟩ := sum_twelve_pow_card_bound ε hε
  refine ⟨C, hC, ?_⟩
  intro Y hY D hD hprod a m bad hcard
  refine le_trans (Finset.sum_le_sum ?_) (bound Y hY D hD hprod)
  intro d hd
  apply le_trans (mul_le_mul_of_nonneg_left
    (crt_count_modEq a m d (hD d hd) bad (hcard d hd)) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) d.card))
  rw [← mul_pow]
  norm_num

end ThreeSieve
