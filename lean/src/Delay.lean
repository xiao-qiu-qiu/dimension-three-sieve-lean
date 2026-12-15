import LawInitial
import LawDensity

namespace ThreeSieve
open Real MeasureTheory Set DimensionThreeSieve

noncomputable def q (μ : Measure ℝ) (v : ℝ) := (6 / A) * μ.real (Iio v)

variable {μ : Measure ℝ}

theorem Law.diffuse (h : Law μ) : NullSingletonClass μ := by
  let _ := h.prob
  exact law_null_singletons h.support h.zero_mass h.convolution

theorem Law.cdf_deriv (h : Law μ) (v : ℝ) (hv : 0 < v) :
    HasDerivAt (fun x => μ.real (Iio x)) (3 * (μ.real (Iio v) - μ.real (Iio (v-1))) / v) v := by
  let _ := h.prob
  exact law_strict_cdf_deriv h.support h.zero_mass h.convolution hv

theorem Law.q_continuous (h : Law μ) : Continuous (q μ) := by
  let _ := h.prob
  let _ := h.diffuse
  exact continuous_const.mul (continuous_strict_cdf μ)

theorem Law.q_deriv (h : Law μ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (q μ) (3 * (q μ v - q μ (v-1)) / v) v := by
  unfold q
  convert (h.cdf_deriv v hv).const_mul (6 / A) using 1
  ring

theorem Law.delay (h : Law μ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun x => q μ x / x^3) (-3 * q μ (v-1) / v^4) v := by
  convert (h.q_deriv hv).div ((hasDerivAt_id' v).pow 3) (pow_ne_zero _ hv.ne') using 1
  norm_num
  field_simp
  ring

theorem Law.q_initial (h : Law μ) {v : ℝ} (hv : 0 ≤ v) (h1 : v ≤ 1) : q μ v = v^3 :=
  h.initial h.cdf_deriv v hv h1

end ThreeSieve
