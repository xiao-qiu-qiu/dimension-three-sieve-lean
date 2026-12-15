import Weights

namespace ThreeSieve

/-- Uniform finite sieve for clouds with controlled growth and prefix discrepancy. -/
def CloudSieve (s : ℝ) : Prop :=
  ∀ B : ℝ, 3 ≤ B → ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
  ∀ c : Cloud, c.Growth B → c.Close δ →
  ∀ (Ω : Type) (t : Finset Ω) (wt : Ω → ℝ) (hits : Ω → Factors) (X : ℝ),
  (∀ x ∈ t, 0 ≤ wt x) → 0 < X →
  remainder (c.P.powerset.filter fun e => shift c.t e < s)
    (fun e => intersectionMass t wt hits e - X * density c.g e) ≤ η * (X * V c.P c.g) →
  (1/10000) * A * X * V c.P c.g ≤ survivors t wt hits c.P

end ThreeSieve
