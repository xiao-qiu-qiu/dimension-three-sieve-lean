import PrimeMoments
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace ThreeSieve.Cross
open Finset

lemma weight (c : Cloud) {p : ℕ} (hp : p ∈ c.P) :
    0 ≤ hitWeight c.g p ∧ hitWeight c.g p ≤ c.g p := by
  obtain ⟨h, h'⟩ := c.prob p hp
  exact ⟨mul_nonneg h (sub_nonneg.mpr h'.le), mul_le_of_le_one_right h (by linarith)⟩

/-- Discrete upper quadrature for a nondecreasing integrand with a supporting
    primitive. The discrepancy is charged at the upper endpoint only. -/
lemma prefix_le (c : Cloud) {δ u : ℝ} (hc : c.Close δ) (hu : u ≤ 1)
    (f F : ℝ → ℝ) (hf : ∀ x, 0 < x → x ≤ u → 0 ≤ f x)
    (hF : ∀ x, 0 < x → x ≤ u → 0 ≤ F x)
    (step : ∀ x y, 0 < x → x < y → y ≤ u →
      f x ≤ f y ∧ F x + (y-x) * f x ≤ F y) (hu0 : 0 < u) :
    c.sumTo u (fun x => x * f x) ≤ 3 * F u + 2 * δ * f u := by
  have aux (s : Factors) : ∀ y, 0 < y → y ≤ u → s = c.below y →
      (∑ p ∈ s, c.g p * c.t p * f (c.t p)) ≤
        3 * F y + ((∑ p ∈ s, c.g p * c.t p) - 3*y + δ) * f y := by
    induction s using Finset.induction_on_max_value c.t with
    | empty =>
      intro y hy hyu he
      have hd := (abs_le.mp (hc y ⟨hy.le, hyu.trans hu⟩)).1
      change -δ ≤ (∑ p ∈ c.below y, c.g p * c.t p) - 3*y at hd
      rw [← he, sum_empty] at hd
      rw [sum_empty, sum_empty]
      exact add_nonneg (mul_nonneg (by norm_num) (hF y hy hyu))
        (mul_nonneg (by linarith) (hf y hy hyu))
    | insert p s hp hmax ih =>
      intro y hy hyu he
      have hpy : p ∈ c.below y := he ▸ mem_insert_self _ _
      obtain ⟨hpP, hlt⟩ := mem_filter.mp hpy
      have ht := (c.loc p hpP).1
      have hs : s = c.below (c.t p) := by
        ext q
        constructor
        · intro hq
          have hq' : q ∈ c.below y := he ▸ mem_insert_of_mem hq
          have hqP := (mem_filter.mp hq').1
          exact mem_filter.mpr ⟨hqP, (hmax q hq).lt_of_ne fun h =>
            hp (c.inj hqP hpP h ▸ hq)⟩
        · intro hq
          obtain ⟨hqP, hqp⟩ := mem_filter.mp hq
          have hq' : q ∈ c.below y := mem_filter.mpr ⟨hqP, hqp.trans hlt⟩
          rw [← he, mem_insert] at hq'
          exact hq'.resolve_left fun h => hqp.ne (congrArg c.t h)
      obtain ⟨hm, hd⟩ := step _ _ ht hlt hyu
      have herr := (abs_le.mp (hc y ⟨hy.le, hyu.trans hu⟩)).1
      change -δ ≤ (∑ p ∈ c.below y, c.g p * c.t p) - 3*y at herr
      rw [← he, sum_insert hp] at herr
      rw [sum_insert hp, sum_insert hp]
      refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by linarith)))
      linarith only [ih _ ht (hlt.le.trans hyu) hs, hd]
  have h := aux (c.below u) u hu0 le_rfl rfl
  have hd := (abs_le.mp (hc u ⟨hu0.le, hu⟩)).2
  change (∑ p ∈ c.below u, c.g p * c.t p) - 3*u ≤ δ at hd
  refine le_trans ?_ (h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by linarith only [hd]) (hf u hu0 le_rfl))))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hpP, ht⟩ := mem_filter.mp hp
  rw [mul_assoc]
  have htp := (c.loc p hpP).1
  exact mul_le_mul_of_nonneg_right (weight c hpP).2 (mul_nonneg htp.le (hf _ htp ht.le))

end ThreeSieve.Cross
