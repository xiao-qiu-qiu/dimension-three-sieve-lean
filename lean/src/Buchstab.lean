import Square

namespace ThreeSieve
open Finset

noncomputable def survivors {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ)
    (hits : Ω → Factors) (P : Factors) : ℝ := by
  classical
  exact ∑ x ∈ s, if Disjoint P (hits x) then w x else 0

end ThreeSieve
