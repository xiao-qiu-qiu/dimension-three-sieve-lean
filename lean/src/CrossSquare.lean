import CrossInner

namespace ThreeSieve.Cross
open Finset
noncomputable section

def triangle (c : Cloud) (u : ℝ) :=
  c.sumTo u fun v => c.sumTo v (cross u v)

lemma large_zero (c : Cloud) {u : ℝ} (hu : ¬u < 1/3) :
    c.sumTo (edge u) (fun v => c.sumTo v (cross u v)) = 0 := by
  have he : edge u ≤ u/2 := by
    rw [edge, ite_eq_right hu]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  refine sum_eq_zero fun p hp => mul_eq_zero_of_right _ ?_
  refine sum_eq_zero fun q hq => mul_eq_zero_of_right _ ?_
  exact max_eq_left (by linarith [(mem_filter.mp hp).2, (mem_filter.mp hq).2])

private lemma symm_le (c : Cloud) (u : ℝ) :
    2 * triangle c u ≤ c.sumTo u (fun v => c.sumTo u (cross u v)) := by
  let s := c.below u
  let w := fun p q => hitWeight c.g p * (hitWeight c.g q * cross u (c.t p) (c.t q))
  let a := fun p q => if c.t q < c.t p then w p q else 0
  have he : triangle c u = ∑ p ∈ s, ∑ q ∈ s, a p q := by
    refine sum_congr rfl fun p hp => ?_
    have hs : c.below (c.t p) = s.filter (fun q => c.t q < c.t p) := by
      ext q
      simp only [s, Cloud.below, mem_filter]
      exact ⟨fun h => ⟨⟨h.1, h.2.trans (mem_filter.mp hp).2⟩, h.2⟩,
        fun h => ⟨h.1.1, h.2⟩⟩
    simp only [Cloud.sumTo, hs, mul_sum, sum_filter, a, w, mul_ite, mul_zero]
  have ht : triangle c u = ∑ p ∈ s, ∑ q ∈ s, a q p := he.trans sum_comm
  rw [two_mul, he]
  conv_lhs => rhs; rw [← he, ht]
  rw [← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  change _ ≤ hitWeight c.g p * ∑ q ∈ s, hitWeight c.g q * cross u (c.t p) (c.t q)
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun q hq => ?_
  have hw : w q p = w p q := by
    unfold w cross
    rw [add_comm (c.t q), mul_left_comm]
  have hw0 : 0 ≤ w p q := mul_nonneg (weight c (mem_filter.mp hp).1).1
    (mul_nonneg (weight c (mem_filter.mp hq).1).1 (le_max_left _ _))
  change a p q + a q p ≤ w p q
  unfold a
  rw [hw]
  split_ifs <;> linarith

lemma mass_le (c : Cloud) (u : ℝ) :
    c.sumTo u id ≤ c.prefixMass u := by
  refine sum_le_sum fun p hp => ?_
  have hpP := (mem_filter.mp hp).1
  exact mul_le_mul_of_nonneg_right (weight c hpP).2 (c.loc p hpP).1.le

lemma rough (c : Cloud) {B u : ℝ} (hg : c.Growth B) (hB : 0 ≤ B)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : triangle c u ≤ B^2 * u := by
  calc
    _ ≤ B * c.sumTo u id := by
      rw [triangle, Cloud.sumTo, Cloud.sumTo, mul_sum]
      refine sum_le_sum fun p hp => ?_
      rw [mul_left_comm B]
      obtain ⟨hpP, ht⟩ := mem_filter.mp hp
      refine mul_le_mul_of_nonneg_left (le_trans ?_ ((mass_le c (c.t p)).trans
        (hg _ ⟨(c.loc p hpP).1.le, ht.le.trans hu.2⟩))) (weight c hpP).1
      refine sum_le_sum fun q hq => ?_
      have hqP := (mem_filter.mp hq).1
      exact mul_le_mul_of_nonneg_left (max_le (c.loc q hqP).1.le
        (show c.t p + c.t q - u ≤ c.t q by linarith)) (weight c hqP).1
    _ ≤ B * (B*u) := mul_le_mul_of_nonneg_left ((mass_le c u).trans (hg _ hu)) hB
    _ = _ := by ring

lemma sharp (c : Cloud) {B δ u : ℝ} (hg : c.Growth B) (hc : c.Close δ)
    (hd : 0 ≤ δ) (hu : u ≤ 1) (hu0 : 0 < u) :
    2 * triangle c u ≤ 9 * (357/1000) * u + (6+2*B) * δ := by
  have hv : c.sumTo u id / u ≤ B :=
    (div_le_iff₀ hu0).mpr ((mass_le c u).trans (hg _ ⟨hu0.le, hu⟩))
  refine (symm_le c u).trans ?_
  calc
    _ ≤ 3 * c.sumTo u (fun v => v * poly 15 (v/u)) + 2 * δ * (c.sumTo u id / u) := by
      unfold Cloud.sumTo
      rw [div_eq_mul_inv (∑ p ∈ c.below u, hitWeight c.g p * id (c.t p)), sum_mul,
        mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpP, ht⟩ := mem_filter.mp hp
      have h := mul_le_mul_of_nonneg_left (inner_le c hc hu (c.loc p hpP).1 ht)
        (weight c hpP).1
      change hitWeight c.g p * c.sumTo u (cross u (c.t p)) ≤
        3 * (hitWeight c.g p * (c.t p * poly 15 (c.t p / u))) +
        2 * δ * (hitWeight c.g p * c.t p * u⁻¹)
      exact h.trans_eq (by ring)
    _ ≤ 3 * (3 * (u * (357/1000)) + 2 * δ) + 2 * δ * B :=
      add_le_add (mul_le_mul_of_nonneg_left (middle_le c hc hu hu0) (by norm_num))
        (mul_le_mul_of_nonneg_left hv (by positivity))
    _ = _ := by ring

end
end ThreeSieve.Cross
