import MomentLimitOuter

namespace ThreeSieve.MomentEstimates
open Finset Filter
open scoped Topology

variable {c : ℕ → Cloud} {B : ℝ}

private theorem scale_sum (a : Cloud) (x K : ℝ) (f : ℝ → ℝ) :
    a.sumTo x (fun u => K * f u) = K * a.sumTo x f := by
  unfold Cloud.sumTo
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem edge_range (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    edge u ∈ Set.Icc (0 : ℝ) u := by
  unfold edge
  split
  · exact ⟨hu.1, le_rfl⟩
  exact ⟨div_nonneg (le_min hu.1 (sub_nonneg.mpr hu.2)) (by norm_num),
    by linarith [min_le_left u (1-u), hu.1]⟩

private theorem marked_limit (est : MomentEstimates c B) (A D K : ℝ)
    (hA : |A| ≤ 1) (hD : |D| ≤ 1) (i m : ℕ) (hm : 0 < m)
    (f : ℕ → ℝ → ℝ) (hf : MomentClose f (fun _ x => K * x^m)) :
    Tendsto (fun n => (c n).sumTo 1
      (fun u => (if u < 1/3 then A else D) * u^i * f n (edge u))) atTop
      (𝓝 (K * (3 * (A * innerMoment i m + D * outerMoment i m)))) := by
  have hw (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      |(if u < 1/3 then A else D) * u^i| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hu.1 i)]
    exact (mul_le_of_le_one_left (pow_nonneg hu.1 i) (by split <;> assumption)).trans
      (pow_le_one₀ hu.1 hu.2)
  refine (hf.sumTo est _ edge hw edge_range).tendsto (x := 1) (by norm_num) ?_
  refine ((est.outer A D i m hm).const_mul K).congr' (Eventually.of_forall fun n => ?_)
  rw [← scale_sum]
  unfold Cloud.sumTo
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (mul_left_comm _ _ _)

private theorem middle (est : MomentEstimates c B) (j l : ℕ) (hl : 0 < l) :
    MomentClose (fun n x => (c n).sumTo x
      (fun v => v^j * (c n).sumTo v (fun w => w^l)))
      (fun _ x => (3 / l * (3 / (↑(j+l) : ℝ))) * x^(j+l)) := by
  have hw (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : |v^j| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hv.1 j)]
    exact pow_le_one₀ hv.1 hv.2
  refine ((est.power l hl).sumTo est _ id hw (fun _ hv => ⟨hv.1, le_rfl⟩)).trans ?_
  have he (n : ℕ) (x : ℝ) :
      (c n).sumTo x (fun v => v^j * (3 / l * v^l)) =
      3 / l * (c n).sumTo x (fun v => v^(j+l)) := by
    rw [← scale_sum]
    simp only [pow_add, mul_left_comm (3 / l : ℝ)]
  simp only [id_eq, he, mul_assoc]
  exact (est.power (j+l) (by omega)).const_mul (3 / l)

theorem pair_limit (est : MomentEstimates c B) (i j : ℕ) (hj : 0 < j) :
    Tendsto (fun n => (c n).pairs (fun u v => u^i * v^j)) atTop (𝓝 (pairMoment i j)) := by
  have ht := est.marked_limit (78/420) (2/12) (3/j) (by norm_num) (by norm_num)
    i j hj _ (est.power j hj)
  simp only [Cloud.pairs, pairCost, scale_sum, ← mul_assoc]
  convert ht using 2
  unfold pairMoment
  ring

theorem triple_limit (est : MomentEstimates c B) (i j l : ℕ) (hl : 0 < l) :
    Tendsto (fun n => (c n).triples (fun u v w => u^i * v^j * w^l)) atTop
      (𝓝 (tripleMoment i j l)) := by
  have ht := est.marked_limit (6/420) (2/132) (3 / l * (3 / (↑(j+l) : ℝ)))
    (by norm_num) (by norm_num) i (j+l) (by omega) _ (est.middle j l hl)
  simp only [Cloud.triples, tripleCost, mul_assoc, scale_sum]
  simp only [mul_assoc] at ht
  convert ht using 2
  rw [tripleMoment, Nat.cast_add]
  ring

end ThreeSieve.MomentEstimates
