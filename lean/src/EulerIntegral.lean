import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Real MeasureTheory Filter Set
open scoped Topology

namespace ThreeSieve

private theorem integrable_log_exp :
    IntegrableOn (fun u : ℝ => log u * exp (-u)) (Ioi 0) := by
  -- The Gamma derivative formula gives a nonzero integral, hence integrability.
  by_contra h
  have he := eulerMascheroniConstant_eq_neg_integral_log
  rw [integral_undef h, neg_zero] at he
  linarith [one_half_lt_eulerMascheroniConstant]

private theorem log_exp_boundary :
    Tendsto (fun x : ℝ => log x * (exp (-x) - 1)) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ => -(x * log x)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto.neg.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
    exact mul_nonneg_of_nonpos_of_nonpos (log_nonpos hx.1.le hx.2.le)
      (sub_nonpos.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hx.1.le)))
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
    have h : -x ≤ exp (-x) - 1 := by linarith [add_one_le_exp (-x)]
    linarith only [mul_le_mul_of_nonpos_left h (log_nonpos hx.1.le hx.2.le)]

theorem euler_integral_identity (T : ℝ) (hT : 0 < T) :
    (∫ u in (0 : ℝ)..T, (exp (-u) - 1) / u) + log T =
    (∫ u in (0 : ℝ)..T, log u * exp (-u)) + log T * exp (-T) := by
  have hker : IntervalIntegrable (fun u : ℝ => (exp (-u) - 1) / u) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 T) :=
      integrableOn_const (by simp)
    have hm : Measurable (fun u : ℝ => (exp (-u) - 1) / u) := by fun_prop
    refine hconst.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    rw [norm_eq_abs, abs_div, abs_of_pos hx0, div_le_iff₀ hx0, abs_le]
    constructor <;> linarith [add_one_le_exp (-x), exp_le_one_iff.mpr (neg_nonpos.mpr hx0.le)]
  have hint : IntervalIntegrable (fun u : ℝ => log u * exp (-u)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
      (integrable_log_exp.mono_set Ioc_subset_Ioi_self)
  have hd (u : ℝ) (hu : 0 < u) : HasDerivAt (fun x : ℝ => log x * (exp (-x) - 1))
      ((exp (-u) - 1) / u - log u * exp (-u)) u := by
    have he : HasDerivAt (fun x : ℝ => exp (-x) - 1) (-exp (-u)) u := by
      simpa using ((hasDerivAt_id u).neg.exp).sub_const 1
    convert (hasDerivAt_log hu.ne').mul he using 1
    rw [div_eq_mul_inv]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT
    (fun u hu => hd u hu.1) (hker.sub hint) log_exp_boundary
    ((hd T hT).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_sub hker hint] at h
  linarith only [h]

private theorem integral_scale (t : ℝ) (ht : 0 < t) :
    (∫ y in (0 : ℝ)..1, (exp (-t*y) - 1) / y) =
    ∫ u in (0 : ℝ)..t, (exp (-u) - 1) / u := by
  have h := intervalIntegral.smul_integral_comp_mul_right
    (a := (0 : ℝ)) (b := (1 : ℝ)) (fun u : ℝ => (exp (-u) - 1) / u) t
  rw [zero_mul, one_mul, smul_eq_mul, ← intervalIntegral.integral_const_mul] at h
  rw [← h]
  refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun y hy => ?_
  have hy0 : 0 < y := hy.1
  rw [neg_mul, mul_comm t y]
  field_simp

theorem euler_integral_limit :
    Tendsto (fun t : ℝ => (∫ y in (0 : ℝ)..1, (exp (-t*y) - 1) / y) + log t)
      atTop (𝓝 (-eulerMascheroniConstant)) := by
  have hb : Tendsto (fun T : ℝ => log T * exp (-T)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun T : ℝ => T * exp (-T)) atTop (𝓝 0) := by
      simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      exact mul_nonneg (log_nonneg hT) (exp_pos _).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      exact mul_le_mul_of_nonneg_right (log_le_self (by linarith)) (exp_pos _).le
  have h := (intervalIntegral_tendsto_integral_Ioi 0 integrable_log_exp tendsto_id).add hb
  rw [add_zero, neg_eq_iff_eq_neg.mp eulerMascheroniConstant_eq_neg_integral_log.symm] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [integral_scale t ht]
  exact (euler_integral_identity t ht).symm

theorem laplace_normalization_limit :
    Tendsto (fun t : ℝ => t^3 * exp (3 * ∫ y in (0 : ℝ)..1, (exp (-t*y) - 1) / y))
      atTop (𝓝 (exp (-3 * eulerMascheroniConstant))) := by
  have h := (euler_integral_limit.const_mul 3).rexp
  rw [mul_neg, ← neg_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [mul_add, exp_add, show 3 * log t = log t + log t + log t by ring,
    exp_add, exp_add, exp_log ht]
  ring

end ThreeSieve
