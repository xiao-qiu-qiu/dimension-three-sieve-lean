import DensityData
import Delay
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace ThreeSieve.Density
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

variable {μ : Measure ℝ}

def w (μ : Measure ℝ) (x : ℝ) : ℝ := (q μ x - q μ (x-1)) / x

theorem w_initial (hm : Law μ) {x : ℝ} (hx : x ≤ 1) :
    w μ x = max 0 x ^ 2 := by
  have hz (y : ℝ) (hy : y ≤ 0) : q μ y = 0 := by
    have he : μ (Iio y) = 0 := measure_mono_null
      (fun _ ht => not_le.mpr (lt_of_lt_of_le ht hy)) (ae_iff.mp hm.support)
    simp [q, measureReal_def, he]
  rw [w, hz (x-1) (by linarith), sub_zero]
  rcases le_or_gt x 0 with hx0 | hx0
  · simp [hz x hx0, max_eq_left hx0]
  rw [hm.q_initial hx0.le hx, max_eq_right hx0.le]
  field_simp

theorem w_continuous (hm : Law μ) : Continuous (w μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (show ContinuousAt (fun t : ℝ => max 0 t ^ 2) 0 by fun_prop).congr
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with y hy
    exact (w_initial hm hy.le).symm
  have := hm.q_continuous
  unfold w
  fun_prop

theorem q_slope (hm : Law μ) (x : ℝ) : HasDerivAt (q μ) (3*w μ x) x := by
  have hzero (y : ℝ) (hy : y ≤ 0) : q μ y = 0 := by
    have he : μ (Iio y) = 0 := measure_mono_null
      (fun _ ht => not_le.mpr (lt_of_lt_of_le ht hy)) (ae_iff.mp hm.support)
    simp [q, measureReal_def, he]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [w_initial hm (by linarith), max_eq_left hx.le]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    exact hzero _ hy.le
  · rw [w_initial hm (by norm_num), max_self, zero_pow (by decide : 2 ≠ 0), mul_zero,
      hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp [slope_def_field, hzero _ (le_of_lt (show y < 0 from hy)), hzero 0 le_rfl]
    · have ht : Tendsto (fun y : ℝ => y^2) (𝓝[>] 0) (𝓝 0) := by
        simpa using (show ContinuousAt (fun y : ℝ => y^2) 0 by fun_prop).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with y hy hy1
      have hy0 : 0 < y := hy
      rw [slope_def_field, hm.q_initial hy0.le (le_of_lt hy1), hzero 0 le_rfl]
      field_simp
      ring
  simpa only [w, mul_div_assoc] using hm.q_deriv hx

set_option maxHeartbeats 800000

private theorem step_error (hm : Law μ) {a b E R : ℝ} {p p' : ℝ → ℝ}
    (ha : 1 ≤ a) (hb : a ≤ b) (hR : 0 ≤ R)
    (hp : ∀ t, HasDerivAt p (p' t) t)
    (hi : |q μ a - p 0| ≤ E)
    (he : ∀ x ∈ Icc a b, |x*p' (x-a) - 3*(p (x-a) - q μ (x-1))| ≤ R)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |q μ x - p (x-a)| ≤ (E/a^3 + (b-a)*(R/a^4)) * b^3 := by
  let f := fun t : ℝ => (q μ t - p (t-a))/t^3
  let D := fun t : ℝ => -(t*p' (t-a) - 3*(p (t-a) - q μ (t-1)))/t^4
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt f (D t) t := by
    have ht0 : 0 < t := by linarith [ht.1]
    have hP : HasDerivAt (fun u => p (u-a)) (p' (t-a)) t := by
      simpa only [Function.comp_def, mul_one] using
        (hp (t-a)).comp t ((hasDerivAt_id' t).sub_const a)
    unfold f D
    convert ((hm.q_deriv ht0).sub hP).div ((hasDerivAt_id' t).pow 3)
      (pow_ne_zero _ ht0.ne') using 1
    norm_num
    field_simp
    ring
  have ha0 : 0 < a := by linarith
  have hx0 := ha0.trans_le hx.1
  have hf : |f x - f a| ≤ (b-a)*(R/a^4) := by
    rcases hx.1.eq_or_lt with rfl | hax
    · rw [sub_self, abs_zero]
      exact mul_nonneg (sub_nonneg.mpr hb) (by positivity)
    have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
    obtain ⟨u,hu,hu'⟩ := exists_hasDerivAt_eq_slope f D hax
      (fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => hd t (hsub (Ioo_subset_Icc_self ht)))
    have hD : |D u| ≤ R/a^4 := by
      unfold D
      rw [abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ u^4)]
      exact div_le_div₀ hR (he u (hsub (Ioo_subset_Icc_self hu))) (by positivity)
        (pow_le_pow_left₀ ha0.le hu.1.le 4)
    rw [(div_eq_iff (sub_pos.mpr hax).ne').mp hu'.symm, abs_mul, abs_of_pos (sub_pos.mpr hax),
      mul_comm]
    exact mul_le_mul (by linarith [hx.2]) hD (abs_nonneg _) (sub_nonneg.mpr hb)
  have hinit : |f a| ≤ E/a^3 := by
    simp only [f, sub_self, abs_div, abs_of_pos (pow_pos ha0 3)]
    exact div_le_div_of_nonneg_right hi (by positivity)
  have hfx : |f x| ≤ E/a^3 + (b-a)*(R/a^4) := by
    linarith only [hf, hinit, abs_sub_abs_le_abs_sub (f x) (f a)]
  have hmul := mul_le_mul hfx (pow_le_pow_left₀ hx0.le hx.2 3) (pow_pos hx0 3).le
    ((abs_nonneg _).trans hfx)
  rw [← abs_of_pos (pow_pos hx0 3), ← abs_mul, show f x * x^3 = q μ x - p (x-a) from
    div_mul_cancel₀ _ (pow_ne_zero _ hx0.ne')] at hmul
  exact hmul

private theorem first_error (hm : Law μ) {x : ℝ} (hx : x ∈ Icc (1:ℝ) 2) :
    |q μ x - p1 (x-1)| ≤ 8/100000000 := by
  refine (step_error hm (E := 0) le_rfl (by norm_num : (1:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) ≤ 1/100000000) p1_deriv ?_ ?_ hx).trans (by norm_num)
  · rw [hm.q_initial (by norm_num) le_rfl, p1_start]
    norm_num
  intro t ht
  have hlo : 0 ≤ t-1 := by linarith [ht.1]
  have hhi : t-1 ≤ 1 := by linarith [ht.2]
  rw [hm.q_initial hlo hhi]
  simpa only [add_sub_cancel] using residual1 (t-1) hlo hhi

private theorem second_error (hm : Law μ) {x : ℝ} (hx : x ∈ Icc (2:ℝ) h) :
    |q μ x - p2 (x-2)| ≤ 5/10000000 := by
  refine (step_error hm (E := 8/100000000) (by norm_num) (by norm_num [h] : (2:ℝ) ≤ h)
    (by norm_num : (0:ℝ) ≤ 25/100000000)
    p2_deriv ?_ ?_ hx).trans (by norm_num [h])
  · rw [p2_start]
    simpa only [show (2:ℝ)-1 = 1 by norm_num] using first_error hm (x := 2) (by norm_num)
  intro t ht
  obtain ⟨hl,hr⟩ := ht
  unfold h at hr
  have hq := abs_le.mp (first_error hm (x := t-1) ⟨by linarith,by linarith⟩)
  rw [show t-1-1 = t-2 by ring] at hq
  have he := abs_le.mp (residual2 (t-2) (by linarith) (by linarith))
  rw [show 2+(t-2) = t by ring] at he
  rw [abs_le]
  constructor <;> linarith only [hq.1,hq.2,he.1,he.2]

private theorem slope_error {x u v p d p₀ : ℝ} (hx : 1 ≤ x)
    (h1 : |u-p| ≤ 5/10000000) (h2 : |v-p₀| ≤ 8/100000000)
    (he : |x*d - 3*(p-p₀)| ≤ 1/100000000) :
    |(u-v)/x - d/3| ≤ 1/1000000 := by
  rw [abs_le] at h1 h2 he ⊢
  have hx0 : 0 < x := by linarith
  constructor
  · apply le_of_mul_le_mul_left _ hx0
    rw [mul_sub, mul_div_cancel₀ _ hx0.ne']
    linarith
  apply le_of_mul_le_mul_left _ hx0
  rw [mul_sub, mul_div_cancel₀ _ hx0.ne']
  linarith

theorem first_slope (hm : Law μ) {x : ℝ} (hx : x ∈ Icc (1:ℝ) 2) :
    |w μ x - dp1 (x-1)/3| ≤ 1/1000000 := by
  have hl : 0 ≤ x-1 := by linarith [hx.1]
  have hr : x-1 ≤ 1 := by linarith [hx.2]
  apply slope_error (p₀ := (x-1)^3) hx.1 ((first_error hm hx).trans (by norm_num))
  · rw [hm.q_initial hl hr]
    norm_num
  simpa only [show 1 + (x-1) = x by ring] using residual1 (x-1) hl hr

theorem second_slope (hm : Law μ) {x : ℝ} (hx : x ∈ Icc (2:ℝ) h) :
    |w μ x - dp2 (x-2)/3| ≤ 1/1000000 := by
  obtain ⟨hl, hr⟩ := hx
  have hq := second_error hm ⟨hl,hr⟩
  unfold h at hr
  have he := first_error hm (x := x-1) ⟨by linarith,by linarith⟩
  rw [show x-1-1 = x-2 by ring] at he
  apply slope_error (by linarith) hq he
  simpa only [show 2+(x-2) = x by ring] using residual2 (x-2) (by linarith) (by linarith)

theorem short_error (hm : Law μ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    |w μ (h-y) - W y| ≤ 56/1000000 := by
  obtain ⟨hl,hr⟩ := hy
  rcases le_total y (139/200) with hs | hs
  · refine (abs_sub_le _ (dp2 (h-y-2)/3) _).trans ?_
    exact (add_le_add (second_slope hm ⟨by unfold h; linarith, by linarith⟩)
      (short2 y hl hs)).trans (by norm_num)
  refine (abs_sub_le _ (dp1 (h-y-1)/3) _).trans ?_
  exact (add_le_add (first_slope hm ⟨by unfold h; linarith, by unfold h; linarith⟩)
    (short1 y hs hr)).trans (by norm_num)

end
end ThreeSieve.Density
