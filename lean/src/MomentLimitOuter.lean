import MomentLimitBounds

namespace ThreeSieve.MomentEstimates
open Finset Filter
open scoped Topology

variable {c : ℕ → Cloud} {B : ℝ}

private theorem at_power (est : MomentEstimates c B) (k : ℕ) (hk : 0 < k)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => (c n).sumTo x (fun u => u^k)) atTop (𝓝 (3 / k * x^k)) :=
  (est.power k hk).tendsto hx tendsto_const_nhds

private theorem at_band (est : MomentEstimates c B) (k : ℕ) :
    Tendsto (fun n => (c n).sumTo 1 (fun u => u^k) -
      (c n).sumTo (1/2) (fun u => u^k)) atTop (𝓝 (3 * H k)) := by
  by_cases hk : k = 0
  · subst k
    simpa [H] using est.half_band
  have ht := est.at_power k (Nat.pos_of_ne_zero hk)
  convert (ht 1 (by norm_num)).sub (ht (1/2) (by norm_num)) using 2
  simp only [H, ite_eq_right hk, one_pow]
  ring

private theorem binomial (a : Cloud) (x : ℝ) (i m : ℕ) :
    a.sumTo x (fun u => u^i * (1-u)^m) =
      ∑ j ∈ range (m+1), (-1:ℝ)^j * m.choose j * a.sumTo x (fun u => u^(i+j)) := by
  unfold Cloud.sumTo
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [show 1 - a.t p = (-1) * a.t p + 1 by ring, add_pow, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow, one_pow, pow_add]
  ring

private theorem at_high (est : MomentEstimates c B) (i m : ℕ) :
    Tendsto (fun n => (c n).sumTo 1 (fun u => u^i * (1-u)^m) -
      (c n).sumTo (1/2) (fun u => u^i * (1-u)^m)) atTop
      (𝓝 (∑ j ∈ range (m+1), (-1:ℝ)^j * m.choose j * (3 * H (i+j)))) := by
  simp only [binomial, ← sum_sub_distrib, ← mul_sub]
  exact tendsto_finsetSum _ fun j _ => (est.at_band (i+j)).const_mul _

/-- Strict prefix differences assign the breakpoints to the intervals on their right. -/
private theorem split_outer (a : Cloud) (A D : ℝ) (i m : ℕ) :
    a.sumTo 1 (fun u => (if u < 1/3 then A else D) * u^i * (edge u)^m) =
      A * a.sumTo (1/3) (fun u => u^(i+m)) + D * ((1/2:ℝ)^m *
        ((a.sumTo (1/2) (fun u => u^(i+m)) - a.sumTo (1/3) (fun u => u^(i+m))) +
        (a.sumTo 1 (fun u => u^i * (1-u)^m) - a.sumTo (1/2) (fun u => u^i * (1-u)^m)))) := by
  simp only [Cloud.sumTo, Cloud.below, sum_filter, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have ht := (a.loc p hp).2
  by_cases hl : a.t p < 1/3
  · have hm : a.t p < 1/2 := by linarith
    simp only [edge, ite_eq_left ht, ite_eq_left hl, ite_eq_left hm, pow_add]
    ring
  by_cases hm : a.t p < 1/2
  · have he : min (a.t p) (1-a.t p) = a.t p := min_eq_left (by linarith)
    simp only [edge, ite_eq_left ht, ite_eq_right hl, ite_eq_left hm, he, pow_add, div_pow, one_pow]
    ring
  have he : min (a.t p) (1-a.t p) = 1-a.t p := min_eq_right (by linarith)
  simp only [edge, ite_eq_left ht, ite_eq_right hl, ite_eq_right hm, he, div_pow, one_pow]
  ring

theorem outer (est : MomentEstimates c B) (A D : ℝ) (i m : ℕ) (hm : 0 < m) :
    Tendsto (fun n => (c n).sumTo 1
      (fun u => (if u < 1/3 then A else D) * u^i * (edge u)^m)) atTop
      (𝓝 (3 * (A * innerMoment i m + D * outerMoment i m))) := by
  have hpow := est.at_power (i+m) (by omega)
  have hthird := hpow (1/3) (by norm_num)
  have hmid := (hpow (1/2) (by norm_num)).sub hthird
  have ht := (hthird.const_mul A).add
    (((hmid.add (est.at_high i m)).const_mul ((1/2:ℝ)^m)).const_mul D)
  simp only [split_outer]
  convert ht using 2
  have hd : (∑ j ∈ range (m+1), (-1:ℝ)^j * m.choose j * (3 * H (i+j))) =
      3 * ∑ j ∈ range (m+1), (-1:ℝ)^j * m.choose j * H (i+j) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hd, innerMoment, outerMoment, Nat.cast_add]
  ring

end ThreeSieve.MomentEstimates
