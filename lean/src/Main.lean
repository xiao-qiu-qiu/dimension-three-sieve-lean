import Sifting
import ApplySieve

/-! A strict three-dimensional lower sieve and two uniform covering bounds. -/

namespace ThreeSieve
open NumberField

/-- Balanced dimension three. The thresholds are uniform in all the finite data. -/
theorem lower_sieve_6390 :
    ∃ s : ℝ, 1 < s ∧ s < 639/100 ∧
    ∀ B : ℝ, 2 ≤ B → ∀ ε : ℝ, 0 < ε → ∃ Z η : ℝ, 0 < η ∧
    ∀ z : ℝ, Z ≤ z → ∀ g : ℕ → ℝ, Balanced B z g →
    ∀ (Ω : Type) (t : Finset Ω) (wt : Ω → ℝ) (hits : Ω → Factors) (X : ℝ),
    (∀ x ∈ t, 0 ≤ wt x) → 0 < X →
    remainder (moduli (primes z) (z ^ s))
      (fun e => intersectionMass t wt hits e - X * density g e) ≤ η * (X * V (primes z) g) →
    (1/10000 - ε) * Real.exp (-3 * Real.eulerMascheroniConstant) * X * V (primes z) g ≤
      survivors t wt hits (primes z) := by
  obtain ⟨s,hs,hlt,hsieve⟩ := strict_cloud
  exact ⟨s,hs,hlt,lower_of_cloud hsieve⟩

/-- The upper product condition alone suffices. The same proof retains the
divisor weight `4^ω` and a fixed positive tolerance for each `B`. -/
theorem one_sided_lower_sieve_6390 :
    ∃ s : ℝ, 1 < s ∧ s < 639/100 ∧
    ∀ B : ℝ, 0 ≤ B → ∃ Z η : ℝ, 2 ≤ Z ∧ 0 < η ∧
    ∀ z : ℝ, Z ≤ z → ∀ g : ℕ → ℝ,
    (∀ p ∈ primes z, 0 ≤ g p ∧ g p < 1) →
    (∀ w y : ℝ, 2 ≤ w → w ≤ y → y ≤ z →
      (∏ p ∈ (primes y).filter (fun p : ℕ => w ≤ (p:ℝ)), (1-g p)⁻¹) ≤
        (Real.log y / Real.log w)^3 * (1+B/Real.log w)) →
    ∀ (Ω : Type) (t : Finset Ω) (wt : Ω → ℝ) (hits : Ω → Factors) (X : ℝ),
    (∀ x ∈ t, 0 ≤ wt x) → 0 < X →
    remainder (moduli (primes z) (z ^ s))
      (fun e => intersectionMass t wt hits e - X * density g e) ≤ η * (X * V (primes z) g) →
    (1/10000) * Real.exp (-3 * Real.eulerMascheroniConstant) * X * V (primes z) g ≤
      survivors t wt hits (primes z) := by
  obtain ⟨s,hs,hlt,hsieve⟩ := strict_cloud
  refine ⟨s,hs,hlt,?_⟩
  intro B hB
  obtain ⟨Z,η,hZ,hη,hg⟩ := one_sided_of_cloud hsieve B hB
  exact ⟨Z,η,hZ,hη,fun z hz g h₁ h₂ => hg z hz g ⟨h₁,h₂⟩⟩

/-- At most k primes, at most three classes per prime, with no local cover. -/
theorem three_class_cover_6390 :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → P.card ≤ k →
    ∀ bad : ℕ → Finset ℤ, (∀ p ∈ P, (bad p).card ≤ min 3 (p-1)) →
    ∀ (a : ℤ) (m : ℕ),
      (∀ n : ℤ, a ≤ n → n < a + m → ∃ p ∈ P, ∃ b ∈ bad p, n ≡ b [ZMOD (p : ℤ)]) →
      (m : ℝ) ≤ C * (k : ℝ) ^ (639/100 : ℝ) := by
  obtain ⟨s,hs,hlt,hl⟩ := lower_sieve_6390
  exact cover_of_strict hs.le hlt hl

/-- An absolute interval constant for all cubic fields. The local avoidance
condition ranges over prime ideals above each rational prime dividing the ideal. -/
theorem cubic_ideal_cover_6390 :
    ∃ D : ℝ, ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 3 →
    ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ α : 𝓞 K,
    (∀ p : ℕ, p.Prime → ∃ n : ℤ, ∀ P : Ideal (𝓞 K), P.IsPrime → a ≤ P →
      (P.under ℤ).absNorm = p → α + (n : 𝓞 K) ∉ P) →
    ∀ x y : ℝ, D * (1 + (a.absNorm.primeFactors.card : ℝ)) ^ (639/100 : ℝ) ≤ y - x →
      ∃ n : ℤ, x ≤ n ∧ (n : ℝ) ≤ y ∧ a ⊔ Ideal.span {α + (n : 𝓞 K)} = ⊤ :=
  Martin.martin_of_cover three_class_cover_6390

end ThreeSieve
