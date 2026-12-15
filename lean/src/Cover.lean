import Ideal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open NumberField

namespace ThreeSieve

/-- Uniform bound on the length of any completely covered block. -/
def CoverBound (C : ℝ) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → P.card ≤ k →
    ∀ (bad : ℕ → Finset ℤ), (∀ p ∈ P, (bad p).card ≤ min 3 (p - 1)) →
    ∀ (a : ℤ) (m : ℕ),
      (∀ n : ℤ, a ≤ n → n < a + m → ∃ p ∈ P, ∃ b ∈ bad p, n ≡ b [ZMOD (p : ℤ)]) →
      (m : ℝ) ≤ C * (k : ℝ) ^ (639 / 100 : ℝ)

namespace Martin

theorem closed_interval_of_cover {C : ℝ} (hc : CoverBound C)
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 3)
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (α : 𝓞 K) (hα : Admissible a α)
    (x y : ℝ) (hlen : (C + 1) * (1 + (a.absNorm.primeFactors.card : ℝ)) ^
      (639 / 100 : ℝ) ≤ y - x) :
    ∃ n : ℤ, x ≤ n ∧ (n : ℝ) ≤ y ∧ a ⊔ Ideal.span {α + (n : 𝓞 K)} = ⊤ := by
  obtain ⟨bad, hb, good⟩ := exists_bad hK a ha α hα
  let P := a.absNorm.primeFactors
  let k := 1 + P.card
  have hk : 1 ≤ k := by unfold k; omega
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hpow := Real.one_le_rpow hk' (show (0 : ℝ) ≤ 639 / 100 by norm_num)
  have hlen' : (C + 1) * (k : ℝ) ^ (639 / 100 : ℝ) ≤ y - x := by
    simpa [k, P] using hlen
  have bound := hc k hk P (fun _ hp => (Nat.mem_primeFactors.mp hp).1)
    (by unfold k; omega) bad hb
  let m := ⌊C * (k : ℝ) ^ (639 / 100 : ℝ)⌋₊ + 1
  have hm : (m : ℝ) ≤ y - x := by
    have hC := bound 0 0 (by intro n hn hn'; omega)
    simp only [Nat.cast_zero] at hC
    unfold m
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hC]
  by_contra! hn
  have impossible := bound ⌈x⌉ m (by
    intro n hlo hhi
    by_contra! hav
    apply hn n ((Int.le_ceil x).trans (Int.cast_le.mpr hlo)) _ (good n hav)
    have hle : (n : ℝ) + 1 ≤ (⌈x⌉ : ℝ) + m := by exact_mod_cast hhi
    linarith [Int.ceil_lt_add_one x])
  unfold m at impossible
  rw [Nat.cast_add, Nat.cast_one] at impossible
  exact (Nat.lt_floor_add_one _).not_ge impossible

/-- A single interval constant works for all cubic number fields. -/
theorem martin_of_cover (hc : ∃ C, CoverBound C) :
    ∃ D : ℝ, ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 3 →
      ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ α : 𝓞 K,
      (∀ p : ℕ, p.Prime → ∃ n : ℤ, ∀ P : Ideal (𝓞 K), P.IsPrime → a ≤ P →
        (P.under ℤ).absNorm = p → α + (n : 𝓞 K) ∉ P) →
      ∀ x y : ℝ, D * (1 + (a.absNorm.primeFactors.card : ℝ)) ^ (639 / 100 : ℝ) ≤ y - x →
        ∃ n : ℤ, x ≤ n ∧ (n : ℝ) ≤ y ∧ a ⊔ Ideal.span {α + (n : 𝓞 K)} = ⊤ := by
  obtain ⟨C, hC⟩ := hc
  exact ⟨C + 1, fun hK a ha α hα x y => closed_interval_of_cover hC hK a ha α hα x y⟩

end Martin

end ThreeSieve
