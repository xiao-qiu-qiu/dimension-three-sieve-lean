import ForcedSplit
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace ThreeSieve
open Finset

/-- For a fixed hit monomial the remaining factors have their original product law. -/
private lemma rowCoeff_eq (c : Cloud) (r : ℝ) {e : Factors} (he : e ⊆ c.P) :
    rowCoeff c.P c.g c.t r e = (-1 : ℝ) ^ e.card *
      ∑ d ∈ (c.P \ e).powerset, atom (c.P \ e) c.g d * F (r - shift c.t (d ∪ e)) := by
  have hv : V c.P c.g = V (c.P \ e) c.g * V e c.g := (prod_sdiff he).symm
  have hsign : V e c.g * (∏ p ∈ e, (-1 : ℝ) / (1 - c.g p)) = (-1 : ℝ) ^ e.card := by
    rw [V, ← prod_mul_distrib, ← prod_const]
    exact prod_congr rfl fun p hp => mul_div_cancel₀ _ (sub_pos.mpr (c.prob p (he hp)).2).ne'
  rw [rowCoeff, rowSum, sum_split_marks he, mul_sum, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hout {p : ℕ} (hp : p ∈ d) := (mem_sdiff.mp (mem_powerset.mp hd hp)).2
  rw [sum_eq_single_of_mem e (mem_powerset.mpr Subset.rfl)]
  · have hde : (d ∪ e) \ e = d := by
      ext p
      simp only [mem_sdiff, mem_union]
      grind
    rw [ite_eq_left subset_union_right, row, hde, hv, ← hsign, atom, density]
    ring
  · intro j hj hne
    refine ite_eq_right fun hs => hne (Subset.antisymm (mem_powerset.mp hj) ?_)
    intro p hp
    exact (mem_union.mp (hs hp)).resolve_left fun h => hout h hp

private lemma atom_sum (c : Cloud) {Q : Factors} (hQ : Q ⊆ c.P) :
    ∑ d ∈ Q.powerset, atom Q c.g d = 1 := by
  unfold atom V density
  rw [← mul_sum, ← prod_one_add, ← prod_mul_distrib]
  refine prod_eq_one fun p hp => ?_
  rw [odds, mul_add, mul_one, mul_div_cancel₀ _ (sub_pos.mpr (c.prob p (hQ hp)).2).ne']
  ring

theorem rowCoeff_bound (c : Cloud) {r : ℝ} (hr : r ≤ h) {e : Factors} (he : e ⊆ c.P) :
    |rowCoeff c.P c.g c.t r e| ≤ d₀ + h := by
  rw [rowCoeff_eq c r he, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ (c.P \ e).powerset, atom (c.P \ e) c.g d * (d₀ + h) := by
      refine sum_le_sum fun d hd => ?_
      have hdP := (mem_powerset.mp hd).trans sdiff_subset
      have ha : 0 ≤ atom (c.P \ e) c.g d := by
        refine mul_nonneg (prod_nonneg fun p hp =>
          sub_nonneg.mpr (c.prob p (mem_sdiff.mp hp).1).2.le) (prod_nonneg fun p hp => ?_)
        obtain ⟨hg, hg'⟩ := c.prob p (hdP hp)
        exact div_nonneg hg (sub_nonneg.mpr hg'.le)
      have hs : 0 ≤ shift c.t (d ∪ e) :=
        sum_nonneg fun p hp => (c.loc p (union_subset hdP he hp)).1.le
      rw [abs_mul, abs_of_nonneg ha]
      apply mul_le_mul_of_nonneg_left _ ha
      unfold F
      split
      next hy =>
        rw [abs_of_nonneg (add_nonneg (by norm_num [d₀]) hy.le)]
        exact add_le_add_right ((sub_le_self _ hs).trans hr) _
      next => norm_num [d₀, h]
    _ = _ := by rw [← sum_mul, atom_sum c sdiff_subset, one_mul]

theorem rowCoeff_zero (c : Cloud) {r : ℝ} {e : Factors} (he : e ⊆ c.P)
    (hr : r ≤ shift c.t e) : rowCoeff c.P c.g c.t r e = 0 := by
  rw [rowCoeff_eq c r he]
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun d hd => ?_
  have hde := union_subset ((mem_powerset.mp hd).trans sdiff_subset) he
  have hs : shift c.t e ≤ shift c.t (d ∪ e) :=
    sum_le_sum_of_subset_of_nonneg subset_union_right fun p hp _ => (c.loc p (hde hp)).1.le
  rw [F, ite_eq_right (not_lt.mpr (sub_nonpos.mpr (hr.trans hs))), mul_zero]

end ThreeSieve
