import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.Nat

/-! Bounds for the product of the CRT and sieve remainder weights. -/

open Finset

namespace ThreeSieve

/-- Each prime at least `12^(1/ε)` pays for its own factor of twelve. -/
theorem twelve_pow_card_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Finset ℕ, (∀ p ∈ d, p.Prime) →
      (12 : ℝ) ^ d.card ≤ C * (∏ p ∈ d, (p : ℝ)) ^ ε := by
  let N := ⌈(12 : ℝ) ^ ε⁻¹⌉₊
  refine ⟨12 ^ N, by positivity, ?_⟩
  intro d hd
  have hsmall : #{p ∈ d | p < N} ≤ N := by
    refine le_trans ?_ (card_range N).le
    exact card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
  calc
    (12 : ℝ) ^ d.card = ∏ _p ∈ d, (12 : ℝ) := (prod_const _).symm
    _ ≤ ∏ p ∈ d, (if p < N then (12 : ℝ) else 1) * (p : ℝ) ^ ε := by
      refine prod_le_prod₀ (fun _ _ => by norm_num) ?_
      intro p hp
      split
      · have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (hd p hp).one_le
        exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hp' hε.le)
      · rename_i h
        have ht : (12 : ℝ) ^ ε⁻¹ ≤ p :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_of_not_gt h))
        rw [one_mul]
        simpa only [Real.rpow_inv_rpow (show (0 : ℝ) ≤ 12 by norm_num) hε.ne'] using
          Real.rpow_le_rpow (by positivity) ht hε.le
    _ = (12 : ℝ) ^ #{p ∈ d | p < N} * (∏ p ∈ d, (p : ℝ)) ^ ε := by
      rw [prod_mul_distrib, ← prod_filter, prod_const,
        Real.finsetProd_rpow d (fun p => (p : ℝ)) (fun _ _ => Nat.cast_nonneg _) ε]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hsmall)
      (Real.rpow_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _) _)

/-- Distinct finite prime sets give distinct positive integers. -/
theorem prime_family_card_le (Y : ℝ) (hY : 1 ≤ Y) (D : Finset (Finset ℕ))
    (hD : ∀ d ∈ D, ∀ p ∈ d, p.Prime)
    (hprod : ∀ d ∈ D, (∏ p ∈ d, (p : ℝ)) < Y) : (D.card : ℝ) ≤ Y := by
  let f := fun d : Finset ℕ => ∏ p ∈ d, p
  have hmap : Set.MapsTo f (D : Set (Finset ℕ)) (Ioc 0 ⌊Y⌋₊ : Finset ℕ) := by
    intro d hd
    refine mem_Ioc.mpr ⟨prod_pos fun p hp => (hD d hd p hp).pos, Nat.le_floor ?_⟩
    simpa only [f, Nat.cast_prod] using (hprod d hd).le
  have hinj : Set.InjOn f (D : Set (Finset ℕ)) := by
    intro d hd e he h
    exact (Nat.primeFactors_prod (hD d hd)).symm.trans
      ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod (hD e he)))
  have hc := card_le_card_of_injOn f hmap hinj
  rw [Nat.card_Ioc, Nat.sub_zero] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (zero_le_one.trans hY))

/-- The strict loss in the sieve level can absorb `Y^ε` in the total remainder. -/
theorem sum_twelve_pow_card_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ D : Finset (Finset ℕ),
      (∀ d ∈ D, ∀ p ∈ d, p.Prime) → (∀ d ∈ D, (∏ p ∈ d, (p : ℝ)) < Y) →
      (∑ d ∈ D, (12 : ℝ) ^ d.card) ≤ C * Y ^ (1 + ε) := by
  obtain ⟨C, hC, hc⟩ := twelve_pow_card_bound ε hε
  refine ⟨C, hC, ?_⟩
  intro Y hY D hD hprod
  have hYpos := zero_lt_one.trans_le hY
  calc
    _ ≤ ∑ _d ∈ D, C * Y ^ ε := by
      refine sum_le_sum fun d hd => (hc d (hD d hd)).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (prod_nonneg fun _ _ => Nat.cast_nonneg _) (hprod d hd).le hε.le) hC.le
    _ = (D.card : ℝ) * (C * Y ^ ε) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Y * (C * Y ^ ε) := mul_le_mul_of_nonneg_right
      (prime_family_card_le Y hY D hD hprod) (by positivity)
    _ = _ := by rw [Real.rpow_add hYpos, Real.rpow_one, mul_left_comm]

end ThreeSieve
