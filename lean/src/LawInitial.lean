import Law
import Statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace ThreeSieve
open Real MeasureTheory Filter Set
open scoped Topology

variable {μ : Measure ℝ}

private theorem initial_ratio (h : Law μ)
    (hd : ∀ v : ℝ, 0 < v → HasDerivAt (fun x => μ.real (Iio x))
      (3 * (μ.real (Iio v) - μ.real (Iio (v-1))) / v) v) :
    ∃ c : ℝ, ∀ v : ℝ, 0 ≤ v → v ≤ 1 → μ.real (Iio v) = c * v^3 := by
  have hz (u : ℝ) (hu : u ≤ 0) : μ.real (Iio u) = 0 := by
    have hn : μ (Iio u) = 0 := measure_mono_null (fun _ hx => not_le.mpr (lt_of_lt_of_le hx hu))
      (ae_iff.mp h.support)
    simp [measureReal_def, hn]
  let F := fun x : ℝ => μ.real (Iio x) / x^3
  have hf (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) : HasDerivAt F 0 x := by
    have hh := (hd x hx).div ((hasDerivAt_id' x).pow 3) (pow_ne_zero _ hx.ne')
    rw [hz _ (by linarith : x - 1 ≤ 0)] at hh
    convert hh using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  refine ⟨F 1, fun v hv hv1 => ?_⟩
  rcases hv.eq_or_lt with rfl | hv
  · simp [hz _ le_rfl]
  have heq : F 1 = F v := by
    rcases hv1.eq_or_lt with rfl | hv1
    · rfl
    have hcont : ContinuousOn F (Icc v 1) :=
      fun x hx => (hf x (hv.trans_le hx.1) hx.2).continuousAt.continuousWithinAt
    obtain ⟨x, _, hs⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) hv1 hcont
      (fun x hx => hf x (hv.trans hx.1) hx.2.le)
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hs.symm).resolve_right (sub_pos.mpr hv1).ne')
  rw [heq]
  exact (div_mul_cancel₀ _ (pow_ne_zero _ hv.ne')).symm

private theorem scaled_laplace (h : Law μ) (t : ℝ) (ht : 0 < t) :
    t^3 * (∫ x, exp (-t*x) ∂μ) =
      ∫ u in Ioi (0 : ℝ), exp (-u) * (t^3 * μ.real (Iio (u/t))) := by
  let _ := h.prob
  let K := fun x u : ℝ => if t*x < u then exp (-u) else 0
  have hint : Integrable (Function.uncurry K) (μ.prod (volume.restrict (Ioi 0))) := by
    have hs : MeasurableSet {z : ℝ × ℝ | t*z.1 < z.2} := measurableSet_lt (by fun_prop) (by fun_prop)
    exact ((integrableOn_exp_neg_Ioi 0).comp_snd μ).indicator hs
  have hrow : ∀ᵐ x ∂μ, exp (-t*x) = ∫ u in Ioi (0 : ℝ), K x u := by
    filter_upwards [h.support] with x hx
    have heq : K x = (Ioi (t*x)).indicator (fun u => exp (-u)) := rfl
    rw [heq, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi (mul_nonneg ht.le hx)), integral_exp_neg_Ioi, neg_mul]
  rw [integral_congr_ae hrow, integral_integral_swap hint, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have heq : (fun x => K x u) = (Iio (u/t)).indicator (fun _ => exp (-u)) := by
    funext x
    simp [K, Set.indicator, lt_div_iff₀ ht, mul_comm x t]
  dsimp only
  rw [heq, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul]
  ring

private theorem scaled_laplace_limit (h : Law μ) (c : ℝ)
    (hc : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → μ.real (Iio v) = c * v^3) :
    Tendsto (fun t : ℝ => t^3 * (∫ x, exp (-t*x) ∂μ)) atTop (𝓝 (c*6)) := by
  let _ := h.prob
  let G := fun u : ℝ => exp (-u) * u^3
  let K := fun t u : ℝ => exp (-u) * (t^3 * μ.real (Iio (u/t)))
  have hg : IntegrableOn G (Ioi 0) := by
    simpa [G, show (4 : ℝ)-1=3 by norm_num] using GammaIntegral_convergent (by norm_num : (0 : ℝ) < 4)
  have hval : (∫ u in Ioi 0, G u) = 6 := by
    have hgamma : Gamma (4 : ℝ) = 6 := by
      simp only [Gamma_ofNat_eq_factorial]
      norm_num [Nat.factorial]
    rw [Gamma_eq_integral (by norm_num)] at hgamma
    simpa [G, show (4 : ℝ)-1=3 by norm_num] using hgamma
  have heq (t u : ℝ) (ht : 0 < t) (hu : 0 < u) (htu : u ≤ t) : K t u = c * G u := by
    unfold K G
    rw [hc _ (by positivity) ((div_le_iff₀ ht).mpr (by linarith))]
    field_simp
  have hc1 : c ≤ 1 := by
    have hle : μ.real (Iio 1) ≤ 1 := measureReal_le_one
    simpa [hc 1 (by norm_num) (by norm_num)] using hle
  have hmeas : Monotone (fun x : ℝ => μ.real (Iio x)) :=
    fun _ _ hxy => measureReal_mono (Iio_subset_Iio hxy)
  have hlim : Tendsto (fun t : ℝ => ∫ u in Ioi 0, K t u) atTop (𝓝 (∫ u in Ioi 0, c * G u)) := by
    refine tendsto_integral_filter_of_dominated_convergence G ?_ ?_ hg ?_
    · refine Eventually.of_forall fun t => Measurable.aestronglyMeasurable ?_
      exact (by fun_prop : Measurable (fun u : ℝ => exp (-u))).mul
        (measurable_const.mul (hmeas.measurable.comp (measurable_id.div_const t)))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      rw [norm_eq_abs, abs_of_nonneg (show 0 ≤ K t u by unfold K; positivity)]
      rcases le_total u t with hle | hle
      · rw [heq t u ht hu0 hle]
        exact mul_le_of_le_one_left (by unfold G; positivity) hc1
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (pow_nonneg ht.le 3) measureReal_le_one).trans
        (pow_le_pow_left₀ ht.le hle 3)) (exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop u] with t ht
      exact (heq t u (lt_of_lt_of_le hu ht) hu ht).symm
  rw [integral_const_mul, hval] at hlim
  exact hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => (scaled_laplace h t ht).symm)

theorem Law.initial (h : Law μ)
    (hd : ∀ v : ℝ, 0 < v → HasDerivAt (fun x => μ.real (Iio x))
      (3 * (μ.real (Iio v) - μ.real (Iio (v-1))) / v) v) :
    ∀ v : ℝ, 0 ≤ v → v ≤ 1 → (6 / A) * μ.real (Iio v) = v^3 := by
  obtain ⟨c, hc⟩ := initial_ratio h hd
  have hl := scaled_laplace_limit h c hc
  simp_rw [h.transform] at hl
  have he := tendsto_nhds_unique hl laplace_normalization_limit
  have hconst : (6 / A) * c = 1 := by
    have hA : 0 < A := exp_pos _
    rw [div_mul_eq_mul_div, mul_comm, show c * 6 = A from he, div_self hA.ne']
  intro v hv hv1
  rw [hc v hv hv1, ← mul_assoc, hconst, one_mul]

end ThreeSieve
