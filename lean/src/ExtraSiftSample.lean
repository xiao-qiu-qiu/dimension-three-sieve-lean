import Weights

namespace ThreeSieve.ExtraSift
open Finset
noncomputable section

variable {Ω : Type} (t : Finset Ω) (wt : Ω → ℝ) (hits : Ω → Factors) (p : ℕ) (v : ℝ)

def weight (z : Ω × Bool) : ℝ := (if z.2 then v else 1-v) * wt z.1

/-- The old sample can contain `p` outside the original sieving set. -/
def events (z : Ω × Bool) : Factors :=
  if z.2 then insert p (hits z.1) else (hits z.1).erase p

private lemma subset_erase_iff {e H : Factors} (hp : p ∉ e) :
    e ⊆ H.erase p ↔ e ⊆ H := by
  refine ⟨fun h => h.trans (erase_subset _ _), fun h q hq => ?_⟩
  exact mem_erase.mpr ⟨fun he => hp (he ▸ hq), h hq⟩

private lemma subset_insert_iff {e H : Factors} (hp : p ∉ e) :
    e ⊆ insert p H ↔ e ⊆ H := by
  refine ⟨fun h q hq => ?_, fun h => h.trans (subset_insert _ _)⟩
  exact (mem_insert.mp (h hq)).resolve_left (fun he => hp (he ▸ hq))

theorem mass {e : Factors} (hp : p ∉ e) :
    intersectionMass (t ×ˢ {false, true}) (weight wt v) (events hits p) e =
      intersectionMass t wt hits e := by
  rw [intersectionMass, sum_product, intersectionMass]
  refine sum_congr rfl fun x _ => ?_
  simp only [sum_insert (by decide : false ∉ ({true} : Finset Bool)), sum_singleton,
    events, weight, Bool.false_eq_true, ↓reduceIte, subset_erase_iff p hp, subset_insert_iff p hp]
  split <;> ring

theorem mass_insert {e : Factors} (hp : p ∉ e) :
    intersectionMass (t ×ˢ {false, true}) (weight wt v) (events hits p) (insert p e) =
      v * intersectionMass t wt hits e := by
  rw [intersectionMass, sum_product, intersectionMass, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp [events, weight, insert_subset_iff, subset_insert_iff p hp, mul_ite]

theorem survive {P : Factors} (hp : p ∉ P) :
    survivors (t ×ˢ {false, true}) (weight wt v) (events hits p) (insert p P) =
      (1-v) * survivors t wt hits P := by
  rw [survivors, sum_product, survivors, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hd : Disjoint P ((hits x).erase p) ↔ Disjoint P (hits x) := by
    rw [disjoint_left, disjoint_left]
    exact ⟨fun h q hq hmem => h hq (mem_erase.mpr ⟨fun he => hp (he ▸ hq), hmem⟩),
      fun h _ hq hmem => h hq (mem_erase.mp hmem).2⟩
  simp [events, weight, disjoint_insert_left, hd, mul_ite]

end
end ThreeSieve.ExtraSift
