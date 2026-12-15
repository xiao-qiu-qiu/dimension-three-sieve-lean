import CrossPrefix

namespace ThreeSieve.Cross
open Finset
noncomputable section

def series (n : ℕ) (x : ℝ) := ∑ k ∈ range n, x^(k+1) / (k+1 : ℝ)

def poly (n : ℕ) (x : ℝ) :=
  (∑ k ∈ range n, x^(k+1) / ((k+1 : ℝ) * (k+2 : ℝ))) + x^(n+1) / (n+1 : ℝ)

def primitive (n : ℕ) (x : ℝ) :=
  (∑ k ∈ range n, x^(k+2) / (k+2 : ℝ) / ((k+1 : ℝ) * (k+2 : ℝ))) +
    x^(n+2) / (n+2 : ℝ) / (n+1 : ℝ)

lemma poly_eq (n : ℕ) (x : ℝ) :
    x * poly n x = x - (1-x) * series (n+1) x := by
  induction n with
  | zero => simp [poly, series]; ring
  | succ n ih =>
    have hs : series (n+1+1) x = series (n+1) x + x^(n+2) / (n+2 : ℝ) := by
      rw [series, sum_range_succ, series, Nat.cast_add, Nat.cast_one]
      ring
    rw [hs, mul_add, ← sub_sub, ← ih]
    unfold poly
    rw [sum_range_succ, Nat.cast_add, Nat.cast_one, pow_succ x (n+1)]
    field_simp
    ring

lemma poly_one (n : ℕ) : poly n 1 = 1 := by simpa using poly_eq n 1

lemma poly_pos (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ poly n x := by
  unfold poly
  exact add_nonneg (sum_nonneg fun _ _ => by positivity) (by positivity)

lemma primitive_pos (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ primitive n x := by
  unfold primitive
  exact add_nonneg (sum_nonneg fun _ _ => by positivity) (by positivity)

private lemma pow_bounds (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    (y-x) * x^k ≤ (y^(k+1) - x^(k+1)) / (k+1 : ℝ) ∧
    (y^(k+1) - x^(k+1)) / (k+1 : ℝ) ≤ (y-x) * y^k := by
  have hy := hx.trans h
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 < (k+1 : ℝ) := by positivity
    have hl := mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mp ih.1) hx
    have hr := mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp ih.2) hy
    have hd := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h (k+1)) (sub_nonneg.mpr h)
    rw [Nat.cast_succ, pow_succ y (k+1), pow_succ x (k+1),
      le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    rw [pow_succ, pow_succ] at hd
    rw [pow_succ, pow_succ] at hl hr
    rw [pow_succ, pow_succ]
    constructor <;> linarith only [hl, hr, hd]

lemma series_step (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    (1-y) * (series n y - series n x) ≤ y-x := by
  have hsum : series n y - series n x ≤ ∑ k ∈ range n, (y-x) * y^k := by
    rw [series, series, ← sum_sub_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [← sub_div]
    exact (pow_bounds k hx h).2
  refine (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hy)).trans ?_
  rw [← mul_sum, mul_left_comm, mul_neg_geom_sum]
  exact mul_le_of_le_one_right (sub_nonneg.mpr h) (sub_le_self _ (pow_nonneg (hx.trans h) _))

lemma poly_step (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    poly n x ≤ poly n y ∧ (y-x) * poly n x ≤ primitive n y - primitive n x := by
  constructor
  · unfold poly
    exact add_le_add (sum_le_sum fun _ _ =>
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hx h _) (by positivity))
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx h _) (by positivity))
  · unfold poly primitive
    rw [mul_add, mul_sum, add_sub_add_comm, ← sum_sub_distrib]
    have term (k : ℕ) (a : ℝ) (ha : 0 ≤ a) :
        (y-x) * (x^(k+1) / a) ≤ y^(k+2) / (k+2 : ℝ) / a - x^(k+2) / (k+2 : ℝ) / a := by
      rw [← sub_div, ← sub_div, ← mul_div_assoc]
      have ht := (pow_bounds (k+1) hx h).1
      rw [Nat.cast_add, Nat.cast_one, add_assoc (k : ℝ), one_add_one_eq_two] at ht
      exact div_le_div_of_nonneg_right ht ha
    exact add_le_add (sum_le_sum fun k _ => term k _ (by positivity)) (term n _ (by positivity))

lemma primitive_bound : primitive 15 1 ≤ 357/1000 := by
  norm_num [primitive, sum_range_succ]

end
end ThreeSieve.Cross
