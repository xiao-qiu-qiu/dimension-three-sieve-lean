import Weights

namespace ThreeSieve
open Finset

/-- Split an index uniquely into its unmarked and marked parts. -/
lemma sum_split_marks {P M : Factors} (hM : M ⊆ P) (f : Factors → ℝ) :
    ∑ d ∈ P.powerset, f d =
      ∑ e ∈ (P \ M).powerset, ∑ j ∈ M.powerset, f (e ∪ j) := by
  rw [← sum_product']
  refine sum_bij' (fun d _ => (d \ M, d ∩ M)) (fun x _ => x.1 ∪ x.2) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    exact mem_product.mpr ⟨mem_powerset.mpr
      (sdiff_subset_sdiff (mem_powerset.mp hd) (Subset.refl M)),
      mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨e, j⟩ hx
    obtain ⟨he, hj⟩ := mem_product.mp hx
    exact mem_powerset.mpr (union_subset ((mem_powerset.mp he).trans sdiff_subset)
      ((mem_powerset.mp hj).trans hM))
  · exact fun d _ => sdiff_union_inter d M
  · rintro ⟨e, j⟩ hx
    simp only [mem_product, mem_powerset] at hx
    have hout {p : ℕ} (hp : p ∈ e) := (mem_sdiff.mp (hx.1 hp)).2
    have hin : j ⊆ M := hx.2
    apply Prod.ext <;> ext p <;> simp only [mem_sdiff, mem_union, mem_inter] <;> grind
  · exact fun d _ => congrArg f (sdiff_union_inter d M).symm

end ThreeSieve
