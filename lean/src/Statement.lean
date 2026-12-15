import Buchstab
import Orthogonal
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ThreeSieve
open Finset Real
noncomputable section

def primes (z : ℝ) : Factors := (range ⌈z⌉₊).filter Nat.Prime

def moduli (P : Factors) (Y : ℝ) : Finset Factors :=
  P.powerset.filter fun d : Factors => (∏ p ∈ d, (p : ℝ)) < Y

def V (P : Factors) (g : ℕ → ℝ) := ∏ p ∈ P, (1 - g p)

def A : ℝ := exp (-3 * eulerMascheroniConstant)

def Balanced (B z : ℝ) (g : ℕ → ℝ) : Prop :=
  (∀ p ∈ primes z, 0 ≤ g p ∧ g p ≤ min (B / p) (1 - 1 / B)) ∧
  ∀ u : ℝ, 2 ≤ u → u ≤ z → |(∑ p ∈ primes u, g p * log p) - 3 * log u| ≤ B

/-- The threshold and the relative error tolerance are uniform in the finite sample,
    its scale, the local weights and the events. The two bounds can share a larger B. -/
def LowerSieve (c ρ : ℝ) : Prop :=
  ∀ B : ℝ, 2 ≤ B → ∀ ε : ℝ, 0 < ε → ∃ Z η : ℝ, 0 < η ∧
  ∀ z : ℝ, Z ≤ z → ∀ g : ℕ → ℝ, Balanced B z g →
  ∀ (Ω : Type) (s : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors) (X : ℝ),
  (∀ x ∈ s, 0 ≤ w x) → 0 < X →
  remainder (moduli (primes z) (z ^ c)) (fun d => intersectionMass s w hits d - X * density g d)
    ≤ η * (X * V (primes z) g) →
  (ρ - ε) * A * X * V (primes z) g ≤ survivors s w hits (primes z)

end
end ThreeSieve
