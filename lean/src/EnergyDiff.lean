import ShortForms
import Mathlib.Tactic.Linarith

namespace ThreeSieve
open Finset

lemma diff_insert (t : ℕ → ℝ) {M : Factors} {p : ℕ} (hp : p ∉ M) (y : ℝ) :
    diff t (insert p M) y = diff t M y - diff t M (y - t p) := by
  unfold diff
  rw [sum_powerset_insert hp, sub_eq_add_neg, ← sum_neg_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun e he => ?_)
  have hpe : p ∉ e := fun h => hp (mem_powerset.mp he h)
  rw [card_insert_of_notMem hpe, pow_succ, shift, sum_insert hpe, ← sub_sub, shift]
  ring

lemma diff_singleton (t : ℕ → ℝ) (p : ℕ) (y : ℝ) :
    diff t {p} y = F y - F (y - t p) := by
  rw [show ({p} : Factors) = insert p ∅ by simp, diff_insert t (notMem_empty p)]
  simp [diff, shift]

lemma diff_pair (t : ℕ → ℝ) {p q : ℕ} (hpq : p ≠ q) (y : ℝ) :
    diff t {p,q} y = pairDiff (t p) (t q) y := by
  rw [diff_insert t (by simp [hpq] : p ∉ ({q} : Factors)),
    diff_singleton, diff_singleton, sub_sub y (t p) (t q), pairDiff]
  ring

lemma diff_triple (t : ℕ → ℝ) {p q l : ℕ} (hpq : p ≠ q) (hpl : p ≠ l) (hql : q ≠ l)
    (y : ℝ) : diff t {p,q,l} y = tripleDiff (t p) (t q) (t l) y := by
  rw [diff_insert t (by simp [hpq, hpl] : p ∉ ({q,l} : Factors)),
    diff_pair t hql, diff_pair t hql]
  simp only [pairDiff, tripleDiff, sub_sub y, add_assoc]
  ring

/-- Beyond the sum of the shifts, all four values are on the affine branch. -/
lemma pairDiff_vanish {u v y : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : u + v < y) :
    pairDiff u v y = 0 := by
  have hp : 0 < y := (add_nonneg hu hv).trans_lt hy
  have h₁ : 0 < y - u := by linarith
  have h₂ : 0 < y - v := by linarith
  simp only [pairDiff, F, ite_eq_left hp, ite_eq_left h₁, ite_eq_left h₂,
    ite_eq_left (sub_pos.mpr hy)]
  ring

lemma tripleDiff_vanish {u v l y : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : 0 ≤ l)
    (hy : u + v + l < y) : tripleDiff u v l y = 0 := by
  have he : tripleDiff u v l y = pairDiff v l y - pairDiff v l (y - u) := by
    simp only [pairDiff, tripleDiff, sub_sub y, add_assoc]
    ring
  rw [he, pairDiff_vanish hv hl (by linarith : v + l < y),
    pairDiff_vanish hv hl (by linarith : v + l < y - u), sub_zero]

end ThreeSieve
