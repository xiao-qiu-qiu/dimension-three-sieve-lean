import Marks
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace ThreeSieve.Cloud
open Finset

/-- Telescope the increments of `B` as points enter in increasing coordinate order. -/
lemma sum_prefix_delta (c : Cloud) (s : Factors) (hs : s ⊆ c.P)
    (B : Factors → ℝ) (D : ℕ → Factors → ℝ)
    (step : ∀ p S, p ∉ S → B (insert p S) = B S + D p S) :
    B s = B ∅ + ∑ p ∈ s, D p (s.filter fun q => c.t q < c.t p) := by
  induction s using Finset.induction_on_max_value c.t with
  | empty => simp
  | insert p s hp hmax ih =>
    obtain ⟨hpP, hsP⟩ := insert_subset_iff.mp hs
    have top : (insert p s).filter (fun q => c.t q < c.t p) = s := by
      rw [filter_insert, ite_eq_right (lt_irrefl _)]
      exact filter_true_of_mem fun q hq => (hmax q hq).lt_of_ne fun he =>
        hp (c.inj (hsP hq) hpP he ▸ hq)
    have rest : ∑ q ∈ s, D q ((insert p s).filter fun r => c.t r < c.t q) =
        ∑ q ∈ s, D q (s.filter fun r => c.t r < c.t q) := by
      refine sum_congr rfl fun q hq => ?_
      rw [filter_insert, ite_eq_right (not_lt.mpr (hmax q hq))]
    rw [step p s hp, ih hsP, sum_insert hp, top, rest]
    ring

lemma edge_bounds (u : ℝ) :
    edge u ≤ u ∧ edge u ≤ 1/3 ∧ u + 2 * edge u ≤ 1 := by
  unfold edge
  split
  · next h => exact ⟨le_rfl, h.le, by linarith⟩
  · have h₁ := min_le_left u (1 - u)
    have h₂ := min_le_right u (1 - u)
    exact ⟨by linarith, by linarith, by linarith⟩

lemma marked_by_top (c : Cloud) (f : Factors → ℝ) :
    c.marked f = f ∅ + ∑ p ∈ c.P, (-f {p} +
      pairCost (c.t p) * (∑ q ∈ c.below (edge (c.t p)), f {p,q}) -
      tripleCost (c.t p) * (∑ q ∈ c.below (edge (c.t p)),
        ∑ l ∈ c.below (c.t q), f {p,q,l})) := by
  rw [marked, sum_sub_distrib, sum_add_distrib, sum_neg_distrib]
  ring

end ThreeSieve.Cloud
