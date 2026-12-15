import LaplaceDerivative
import EulerIntegral

namespace ThreeSieve
open Real MeasureTheory Filter Set
open scoped Topology ENNReal

structure Law (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  support : ∀ᵐ x ∂μ, 0 ≤ x
  integrable : ∀ t : ℝ, Integrable (fun x => exp (-t*x)) μ
  transform : ∀ t : ℝ, (∫ x, exp (-t*x) ∂μ) = exp (3 * ∫ y in (0 : ℝ)..1, (exp (-t*y)-1)/y)

variable {μ : Measure ℝ}

theorem Law.zero_mass (h : Law μ) : μ {0} = 0 := by
  let _ := h.prob
  have ht : Tendsto (fun t : ℝ => ∫ x, exp (-t*x) ∂μ) atTop (𝓝 0) := by
    refine (laplace_normalization_limit.div_atTop (tendsto_pow_atTop (by decide : 3 ≠ 0))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [h.transform, mul_div_cancel_left₀ _ (pow_ne_zero _ ht.ne')]
  have hle : μ.real {0} ≤ 0 := by
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun t => ?_
    have hi := setIntegral_le_integral (μ := μ) (s := ({0} : Set ℝ)) (h.integrable t)
      (Eventually.of_forall fun x => (exp_pos _).le)
    simpa [measureReal_def] using hi
  exact (ENNReal.toReal_eq_zero_iff (μ {0})).mp (le_antisymm hle ENNReal.toReal_nonneg) |>.resolve_right
    (measure_ne_top μ _)

theorem Law.convolution (h : Law μ) :
    μ.withDensity ENNReal.ofReal = (3 : ℝ≥0∞) • (μ.conv (volume.restrict (Ioc 0 1))) := by
  let _ := h.prob
  exact laplace_convolution h.integrable h.transform

end ThreeSieve
