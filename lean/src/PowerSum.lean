import PowerSumBand
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace ThreeSieve
open Real Finset Filter
open scoped Topology

theorem Regular.power {c : ℕ → Cloud} {B : ℝ} (hc : Regular c B) (n : ℕ) (hn : 0 < n)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ x ∈ Set.Icc (0 : ℝ) 1,
    |(c i).sumTo x (fun t => t^n) - 3/n*x^n| ≤ ε*Real.sqrt x := by
  obtain _ | n := n
  · exact (Nat.lt_irrefl _ hn).elim
  have ht := hc.band_test (a := 0) ⟨le_rfl, zero_le_one⟩
    (f := fun t => t^n) (g := fun t => (n : ℝ) * t^(n-1))
    (fun x _ => hasDerivAt_pow n x) (by fun_prop) ε hε
  filter_upwards [ht] with i hi
  intro x hx
  have hz : (c i).below 0 = ∅ := eq_empty_of_forall_notMem fun p hp =>
    ((c i).loc p (mem_filter.mp hp).1).1.not_gt (mem_filter.mp hp).2
  have he : 3 * (∫ t in (0 : ℝ)..x, t^n) = 3 / (↑(n+1 : ℕ) : ℝ) * x^(n+1) := by
    rw [integral_pow, zero_pow (by omega : n+1 ≠ 0), sub_zero, Nat.cast_succ]
    ring
  have hb := hi x hx
  rw [he, show (fun t : ℝ => t * t^n) = (fun t => t^(n+1)) by
    funext t; exact (pow_succ' t n).symm] at hb
  simpa only [Cloud.sumTo, hz, sum_empty, sub_zero] using hb

theorem Regular.half_band {c : ℕ → Cloud} {B : ℝ} (hc : Regular c B) :
    Tendsto (fun i => (c i).sumTo 1 (fun _ => 1) - (c i).sumTo (1/2) (fun _ => 1))
      atTop (𝓝 (3 * Real.log 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ha : (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hn (x : ℝ) (hx : x ∈ Set.Icc (1/2 : ℝ) 1) : x ≠ 0 := by linarith [hx.1]
  have ht := hc.band_test ha (f := fun t => t⁻¹) (g := fun t => -(t^2)⁻¹)
    (fun x hx => hasDerivAt_inv (hn x hx))
    (((continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero _ (hn x hx))).neg)
    (ε/2) (by positivity)
  filter_upwards [ht] with i hi
  have he (x : ℝ) : (c i).sumTo x (fun t => t * t⁻¹) = (c i).sumTo x (fun _ => 1) := by
    refine sum_congr rfl fun p hp => ?_
    exact congrArg (hitWeight (c i).g p * ·)
      (mul_inv_cancel₀ ((c i).loc p (mem_filter.mp hp).1).1.ne')
  have hb := hi 1 ⟨by norm_num, le_rfl⟩
  rw [he, he, integral_inv (by rw [Set.uIcc_of_le ha.2]; norm_num), show (1 : ℝ)/(1/2) = 2 by norm_num,
    sqrt_one, mul_one] at hb
  rw [Real.dist_eq]
  exact hb.trans_lt (by linarith)

end ThreeSieve
