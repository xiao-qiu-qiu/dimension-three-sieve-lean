import Conjectures.Goldbach.Landau1900Selberg1954KPrimeFactorsAsymptotic.Mertens

/-! The log moment for the maximal admissible number of forbidden classes. -/

namespace ThreeSieve
open Real Finset

noncomputable def localDensity (p : ℕ) : ℝ := (min 3 (p - 1) : ℕ) / (p : ℝ)

theorem three_density_bounds {p : ℕ} (hp : p.Prime) :
    0 ≤ localDensity p ∧ localDensity p ≤ min (4 / (p : ℝ)) (1 - 1/4) := by
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold localDensity
  refine ⟨by positivity, le_min ?_ ?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast (show min 3 (p - 1) ≤ 4 by omega))
      hpos.le
  · rw [div_le_iff₀ hpos]
    have h : 4 * min 3 (p - 1) ≤ 3 * p := by omega
    have hc : 4 * ((min 3 (p - 1) : ℕ) : ℝ) ≤ 3 * (p : ℝ) := by exact_mod_cast h
    linarith

private theorem sum_weighted (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    (∑ p ∈ s, localDensity p * log p) =
    3 * (∑ p ∈ s, log p / p) - (if 2 ∈ s then log 2 else 0) -
      (if 3 ∈ s then log 3 / 3 else 0) := by
  rw [mul_sum, ← sum_ite_eq' s 2 (fun _ => log 2), ← sum_ite_eq' s 3 (fun _ => log 3 / 3),
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun p h => ?_
  by_cases h₂ : p = 2
  · norm_num [localDensity, h₂, min_def]
    ring
  by_cases h₃ : p = 3
  · norm_num [localDensity, h₃, min_def]
    ring
  have hmin : min 3 (p - 1) = 3 := by
    have := (hp p h).two_le
    omega
  simp only [localDensity, hmin, Nat.cast_ofNat, ite_eq_right h₂, ite_eq_right h₃, sub_zero]
  ring

/-- The cutoff excludes `w` itself, even for integral prime `w`. -/
theorem mertens_three : ∃ B : ℝ, ∀ w : ℝ, 2 ≤ w →
    |(∑ p ∈ (range ⌈w⌉₊).filter Nat.Prime, localDensity p * log p) - 3 * log w| ≤ B := by
  obtain ⟨C, _, hc⟩ := WeightedTorusJets.Mertens.prime_log_div_bounded_error
  refine ⟨3*C + 4*log 2 + log 3 / 3, fun w hw => ?_⟩
  let n := ⌈w⌉₊ - 1
  have hw0 : 0 < w := by linarith
  have heq : (n : ℝ) = (⌈w⌉₊ : ℝ) - 1 := by
    rw [show n = ⌈w⌉₊ - 1 from rfl, Nat.cast_sub (Nat.one_le_ceil_iff.mpr hw0), Nat.cast_one]
  have hn : 1 ≤ (n : ℝ) := by linarith [Nat.le_ceil w]
  have hn0 : 0 < (n : ℝ) := by linarith
  have h₁ : log n ≤ log w := log_le_log hn0 (by linarith [Nat.ceil_lt_add_one hw0.le])
  have h₂ : log w ≤ log 2 + log n := by
    rw [← log_mul (by norm_num) hn0.ne']
    exact log_le_log hw0 (by linarith [Nat.le_ceil w])
  have hb := hc n hn
  rw [Nat.floor_natCast, abs_le] at hb
  have hl₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hl₃ : 0 ≤ log 3 := log_nonneg (by norm_num)
  rw [sum_weighted _ (fun _ h => (mem_filter.mp h).2), ← Nat.primesBelow_eq_filter_range,
    Nat.primesBelow_eq_primesLE_sub_one, show ⌈w⌉₊ - 1 = n from rfl, abs_le]
  split_ifs <;> constructor <;> linarith only [hb.1, hb.2, h₁, h₂, hl₂, hl₃]

end ThreeSieve
