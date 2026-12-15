import CrossPoly

namespace ThreeSieve.Cross
open Finset
noncomputable section

private def ratio (u v x : ℝ) := cross u v x / x

private lemma ratio_pos (u v : ℝ) {x : ℝ} (hx : 0 < x) : 0 ≤ ratio u v x :=
  div_nonneg (le_max_left _ _) hx.le

private lemma support {x y r s : ℝ} (hy : 0 < y) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hs : s ≤ 1) (he : x * (1-r) = y * (1-s)) :
    x * (r * poly 15 r) + (y-x) * r ≤ y * (s * poly 15 s) := by
  rw [poly_eq, poly_eq, mul_sub x, mul_sub y, ← mul_assoc x (1-r), he, ← mul_assoc y (1-s)]
  have h := mul_le_mul_of_nonneg_left (series_step 16 hr hrs hs) hy.le
  linarith only [h, he]

private lemma ratio_step {u v x y : ℝ} (hv : v < u) (hx : 0 < x) (h : x < y) :
    ratio u v x ≤ ratio u v y ∧
    cross u v x * poly 15 (ratio u v x) + (y-x) * ratio u v x ≤
      cross u v y * poly 15 (ratio u v y) := by
  have hy := hx.trans h
  have hr := ratio_pos u v hx
  have hs := ratio_pos u v hy
  by_cases hz : v + x - u ≤ 0
  · have he : cross u v x = 0 := max_eq_left hz
    have hr0 : ratio u v x = 0 := by simp [ratio, he]
    rw [hr0, he, zero_mul, mul_zero, add_zero]
    exact ⟨hs, mul_nonneg (le_max_left _ _) (poly_pos _ hs)⟩
  have hx' : x * ratio u v x = cross u v x := mul_div_cancel₀ _ hx.ne'
  have hy' : y * ratio u v y = cross u v y := mul_div_cancel₀ _ hy.ne'
  rw [cross, max_eq_right (by linarith)] at hx' hy'
  have hs1 : ratio u v y ≤ 1 := by
    apply le_of_mul_le_mul_left _ hy
    linarith
  have hrs : ratio u v x ≤ ratio u v y := by
    unfold ratio cross
    rw [max_eq_right (by linarith : 0 ≤ v+x-u), max_eq_right (by linarith : 0 ≤ v+y-u),
      div_le_div_iff₀ hx hy]
    nlinarith [mul_nonneg (sub_nonneg.mpr hv.le) (sub_nonneg.mpr h.le)]
  refine ⟨hrs, ?_⟩
  have hp := support hy hr hrs hs1 (x := x) (by linarith)
  rw [← mul_assoc x, ← mul_assoc y, hx', hy'] at hp
  rw [cross, cross, max_eq_right (by linarith : 0 ≤ v+x-u),
    max_eq_right (by linarith : 0 ≤ v+y-u)]
  exact hp

lemma inner_le (c : Cloud) {δ u v : ℝ} (hc : c.Close δ) (hu : u ≤ 1)
    (hv : 0 < v) (hvu : v < u) :
    c.sumTo u (cross u v) ≤ 3 * (v * poly 15 (v/u)) + 2 * δ * (v/u) := by
  have h := prefix_le c hc hu (ratio u v) (fun x => cross u v x * poly 15 (ratio u v x))
    (fun _ hx _ => ratio_pos _ _ hx)
    (fun _ hx _ => mul_nonneg (le_max_left _ _) (poly_pos _ (ratio_pos _ _ hx)))
    (fun _ _ hx hxy _ => ratio_step hvu hx hxy) (hv.trans hvu)
  have he : cross u v u = v := by simp [cross, hv.le]
  have hr : ratio u v u = v/u := by rw [ratio, he]
  rw [hr, he] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun p hp => ?_
  exact congrArg (hitWeight c.g p * ·)
    (mul_div_cancel₀ (cross u v (c.t p)) (c.loc p (mem_filter.mp hp).1).1.ne').symm

lemma middle_le (c : Cloud) {δ u : ℝ} (hc : c.Close δ) (hu : u ≤ 1) (hu0 : 0 < u) :
    c.sumTo u (fun v => v * poly 15 (v/u)) ≤ 3 * (u * (357/1000)) + 2 * δ := by
  have h := prefix_le c hc hu (fun x => poly 15 (x/u)) (fun x => u * primitive 15 (x/u))
    (fun _ hx _ => poly_pos _ (by positivity))
    (fun _ hx _ => mul_nonneg hu0.le (primitive_pos _ (by positivity))) (by
      intro x y hx hxy _
      obtain ⟨hm, hs⟩ := poly_step 15 (div_nonneg hx.le hu0.le)
        (div_le_div_of_nonneg_right hxy.le hu0.le)
      refine ⟨hm, ?_⟩
      have ht := mul_le_mul_of_nonneg_left hs hu0.le
      rw [← mul_assoc, ← sub_div, mul_div_cancel₀ _ hu0.ne', mul_sub] at ht
      linarith only [ht]) hu0
  rw [div_self hu0.ne', poly_one, mul_one] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left primitive_bound hu0.le) (by norm_num)) le_rfl)

end
end ThreeSieve.Cross
