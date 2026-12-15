import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ThreeSieve

private theorem kernel_integrable (s : ℝ) :
    IntegrableOn (fun y : ℝ => (exp (s*y)-1)/y) (Ioc 0 1) := by
  have hconst : IntegrableOn (fun _ : ℝ => |s| * exp |s|) (Ioc 0 1) :=
    integrableOn_const (by simp)
  have hm : Measurable (fun y : ℝ => (exp (s*y)-1)/y) := by fun_prop
  refine hconst.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have hy0 : 0 < y := hy.1
  have hxy : s*y ≤ |s| := (mul_le_mul_of_nonneg_right (le_abs_self s) hy0.le).trans
    (mul_le_of_le_one_right (abs_nonneg _) hy.2)
  rw [norm_eq_abs, abs_div, abs_of_pos hy0, div_le_iff₀ hy0, abs_le]
  constructor
  · have h := mul_le_mul_of_nonneg_right
      ((neg_le_abs s).trans (le_mul_of_one_le_right (abs_nonneg s)
        (one_le_exp_iff.mpr (abs_nonneg s)))) hy0.le
    linarith [add_one_le_exp (s*y)]
  · have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-(s*y))) (exp_pos (s*y)).le
    rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at h
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul (le_abs_self s) (exp_le_exp.mpr hxy) (exp_pos _).le (abs_nonneg s)) hy0.le
    linarith only [h, hh]

private theorem kernel_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ y in (0 : ℝ)..1, (exp (s*y)-1)/y)
      (∫ y in (0 : ℝ)..1, exp (t*y)) t := by
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hconst : IntegrableOn (fun _ : ℝ => exp (|t|+1)) (Ioc 0 1) :=
    integrableOn_const (by simp)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y : ℝ => (exp (s*y)-1)/y) (F' := fun s y : ℝ => exp (s*y))
    (Iio_mem_nhds (show t < |t|+1 by linarith [le_abs_self t]))
    (Eventually.of_forall fun s => (kernel_integrable s).aestronglyMeasurable)
    (kernel_integrable t) (by fun_prop) ?_ hconst ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy s hs
    rw [norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    exact (mul_le_mul_of_nonneg_right (le_of_lt hs) hy.1.le).trans
      (mul_le_of_le_one_right (by positivity) hy.2)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy s _
    have hy0 : 0 < y := hy.1
    simpa [hy0.ne'] using ((((hasDerivAt_id s).mul_const y).exp.sub_const 1).div_const y)

variable {μ : Measure ℝ}

private theorem all_exp_interior (hi : ∀ t : ℝ, Integrable (fun x => exp (-t*x)) μ) (s : ℝ) :
    s ∈ interior (integrableExpSet id μ) := by
  have he : integrableExpSet id μ = univ := by
    exact eq_univ_of_forall fun t => by simpa [integrableExpSet] using hi (-t)
  simp [he]

theorem laplace_derivative (hi : ∀ t : ℝ, Integrable (fun x => exp (-t*x)) μ)
    (he : ∀ t : ℝ, (∫ x, exp (-t*x) ∂μ) = exp (3 * ∫ y in (0 : ℝ)..1, (exp (-t*y)-1)/y))
    (t : ℝ) : Integrable (fun x => x * exp (-t*x)) μ ∧
    (∫ x, x * exp (-t*x) ∂μ) = 3 * (∫ x, exp (-t*x) ∂μ) * ∫ y in (0 : ℝ)..1, exp (-t*y) := by
  have hmem := all_exp_interior hi (-t)
  refine ⟨by simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hmem 1, ?_⟩
  have hm : mgf id μ = fun s => exp (3 * ∫ y in (0 : ℝ)..1, (exp (s*y)-1)/y) := by
    funext s
    simpa [mgf] using he (-s)
  have h := hasDerivAt_mgf hmem
  rw [hm] at h
  refine (h.unique ((kernel_deriv (-t)).const_mul 3).exp).trans ?_
  rw [he]
  ring

theorem laplace_ae_nonneg (hi : ∀ t : ℝ, Integrable (fun x => exp (-t*x)) μ)
    (he : ∀ t : ℝ, (∫ x, exp (-t*x) ∂μ) = exp (3 * ∫ y in (0 : ℝ)..1, (exp (-t*y)-1)/y)) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  let f := fun x : ℝ => max (-x) 0
  have hf : Integrable f μ := by
    refine (hi 1).mono' (by unfold f; fun_prop) ?_
    filter_upwards with x
    rw [norm_eq_abs, abs_of_nonneg (show 0 ≤ f x from le_max_right _ _)]
    exact max_le (by linarith [add_one_le_exp (-1*x)]) (exp_pos _).le
  have hbound (t : ℝ) (ht : 0 < t) : t * (∫ x, f x ∂μ) ≤ 1 := by
    rw [← integral_const_mul]
    refine le_trans (integral_mono (hf.const_mul t) (hi t) ?_) ?_
    · intro x
      simp only [f, mul_max_of_nonneg _ _ ht.le, mul_zero]
      exact max_le (by linarith [add_one_le_exp (-t*x)]) (exp_pos _).le
    · rw [he, exp_le_one_iff, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) (integral_nonpos_of_ae ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr ht.le) hy.1.le))) hy.1.le
  have hzero : (∫ x, f x ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ => le_max_right _ _)
    by_contra! hpos
    have hh := hbound (2 / (∫ x, f x ∂μ)) (by positivity)
    rw [div_mul_cancel₀ _ hpos.ne'] at hh
    norm_num at hh
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _) hf).mp hzero]
    with x hx
  exact neg_nonpos.mp ((le_max_left (-x) 0).trans_eq hx)

private theorem eq_of_real_mgf {ν ρ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (hint : ∀ t : ℝ, Integrable (fun x => exp (-t*x)) ν)
    (heq : mgf id ν = mgf id ρ) (hne : mgf id ν 0 ≠ 0) : ν = ρ := by
  have hzero : ν = 0 ↔ ρ = 0 := by
    constructor
    · intro h
      exact (hne (by rw [h]; simp)).elim
    · intro h
      exact (hne (by rw [heq, h]; simp)).elim
  apply Measure.ext_of_complexMGF_id_eq
  funext z
  exact eqOn_complexMGF_of_mgf' heq hzero (all_exp_interior hint z.re)

/-- The size-biased measure is three times the convolution with Lebesgue measure on `(0,1]`. -/
theorem laplace_convolution [IsProbabilityMeasure μ]
    (hi : ∀ t : ℝ, Integrable (fun x => exp (-t*x)) μ)
    (he : ∀ t : ℝ, (∫ x, exp (-t*x) ∂μ) = exp (3 * ∫ y in (0 : ℝ)..1, (exp (-t*y)-1)/y)) :
    μ.withDensity ENNReal.ofReal = (3 : ℝ≥0∞) • (μ.conv (volume.restrict (Ioc 0 1))) := by
  have hnn := laplace_ae_nonneg hi he
  have hx : Integrable (fun x : ℝ => x) μ := by simpa using (laplace_derivative hi he 0).1
  have : IsFiniteMeasure (μ.withDensity ENNReal.ofReal) := isFiniteMeasure_withDensity_ofReal hx.2
  have : IsFiniteMeasure ((3 : ℝ≥0∞) • (μ.conv (volume.restrict (Ioc 0 1)))) := by
    constructor
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)
  have hiw (t : ℝ) : Integrable (fun x => exp (-t*x)) (μ.withDensity ENNReal.ofReal) := by
    rw [integrable_withDensity_iff_integrable_smul₀' (by fun_prop) (by simp)]
    refine (laplace_derivative hi he t).1.congr ?_
    filter_upwards [hnn] with x hx0
    rw [ENNReal.toReal_ofReal hx0, smul_eq_mul]
  have hmgf (t : ℝ) : mgf id (μ.withDensity ENNReal.ofReal) t =
      3 * (∫ x, exp (t*x) ∂μ) * ∫ y in (0 : ℝ)..1, exp (t*y) := by
    have h := (laplace_derivative hi he (-t)).2
    simp only [neg_neg] at h
    rw [mgf, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [hnn] with x hx0
    rw [ENNReal.toReal_ofReal hx0, smul_eq_mul, id_eq]
  refine eq_of_real_mgf hiw ?_ ?_
  · funext t
    rw [hmgf, mgf, integral_smul_measure, Measure.conv,
      integral_map (by fun_prop) (by fun_prop), intervalIntegral.integral_of_le (by norm_num)]
    simp only [id_eq, mul_add, exp_add, ENNReal.toReal_ofNat, smul_eq_mul]
    rw [integral_prod_mul (fun x => exp (t*x)) (fun y => exp (t*y))]
    ring
  · rw [hmgf]
    norm_num

end ThreeSieve
