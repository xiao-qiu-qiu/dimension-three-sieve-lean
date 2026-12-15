import AverageIntegrable

namespace ThreeSieve
open Finset MeasureTheory
noncomputable section

private def window (c : Cloud) (M e : Factors) (a b : ℝ) : ℝ → ℝ :=
  (Set.Ico (a - shift c.t e) (b - shift c.t e)).indicator
    (fun y => atom (c.P \ M) c.g e * diff c.t M y ^ 2)

/-- The strict CDF cutoff includes the left endpoint of each translated interval. -/
private lemma profile_windows (c : Cloud) (M : Factors) {a b : ℝ} (hab : a < b) (y : ℝ) :
    (b - a) * (A / 2) * (diff c.t M y ^ 2 * profile c M a b y) =
      ∑ e ∈ (c.P \ M).powerset, window c M e a b y := by
  calc
    _ = diff c.t M y ^ 2 * (c.cdf M (b - y) - c.cdf M (a - y)) := by
      have hA : A ≠ 0 := (Real.exp_pos _).ne'
      have hw := (sub_pos.mpr hab).ne'
      rw [profile]
      field_simp
    _ = _ := by
      rw [Cloud.cdf, Cloud.cdf, sum_filter, sum_filter, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      have hshift (z : ℝ) : shift c.t e < z - y ↔ y < z - shift c.t e := by
        rw [lt_sub_iff_add_lt, lt_sub_iff_add_lt, add_comm]
      simp only [hshift, window, Set.indicator, Set.mem_Ico]
      by_cases hl : y < a - shift c.t e
      · have hu := hl.trans (sub_lt_sub_right hab (shift c.t e))
        simp [hl, hu, not_le.mpr hl]
      · simp only [ite_eq_right hl, sub_zero, and_iff_right (le_of_not_gt hl)]
        split <;> ring

private lemma diff_zero_nonpos (c : Cloud) {M : Factors} (hM : M ⊆ c.P)
    {y : ℝ} (hy : y ≤ 0) : diff c.t M y = 0 := by
  refine sum_eq_zero fun e he => ?_
  have hs : 0 ≤ shift c.t e :=
    sum_nonneg fun p hp => (c.loc p (hM (mem_powerset.mp he hp))).1.le
  rw [F, ite_eq_right (not_lt.mpr (sub_nonpos.mpr (hy.trans hs))), mul_zero]

private lemma window_integrable (c : Cloud) (M e : Factors) (a b : ℝ) :
    IntervalIntegrable (window c M e a b) volume 0 h :=
  intervalIntegrable_iff.mpr
    (((diff_sq_integrable c.t M 0 h).const_mul (atom (c.P \ M) c.g e)).def'.indicator
      measurableSet_Ico)

private lemma window_integral (c : Cloud) {M e : Factors} (hM : M ⊆ c.P)
    (he : e ∈ (c.P \ M).powerset) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ h) :
    (∫ r in a..b, atom (c.P \ M) c.g e * diff c.t M (r - shift c.t e) ^ 2) =
      ∫ y in (0 : ℝ)..h, window c M e a b y := by
  have hs : 0 ≤ shift c.t e :=
    sum_nonneg fun p hp => (c.loc p (mem_sdiff.mp (mem_powerset.mp he hp)).1).1.le
  have outside (y : ℝ) (hy : y ∉ Set.Ioc (0 : ℝ) h) : window c M e a b y = 0 := by
    by_cases hy0 : y ≤ 0
    · simp [window, Set.indicator, diff_zero_nonpos c hM hy0]
    · apply Set.indicator_of_notMem
      exact fun hwin => hy ⟨lt_of_not_ge hy0, hwin.2.le.trans ((sub_le_self _ hs).trans hb)⟩
  rw [intervalIntegral.integral_of_le ((ha.trans hab).le.trans hb),
    setIntegral_eq_integral_of_forall_compl_eq_zero outside, window,
    MeasureTheory.integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (sub_le_sub_right hab.le (shift c.t e))]
  exact intervalIntegral.integral_comp_sub_right
    (fun y => atom (c.P \ M) c.g e * diff c.t M y ^ 2) (shift c.t e)

theorem model_average (c : Cloud) (M : Factors) (hM : M ⊆ c.P)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ h) :
    (∫ r in a..b, model c.P c.g c.t M r) = (b - a) * (A / 2) * energy c a b M := by
  rw [energy, ← intervalIntegral.integral_const_mul]
  simp_rw [profile_windows c M hab]
  unfold model
  rw [intervalIntegral.integral_finsetSum (fun e _ => model_atom_integrable c M e a b),
    intervalIntegral.integral_finsetSum (fun e _ => window_integrable c M e a b)]
  exact sum_congr rfl fun _ he => window_integral c hM he ha hab hb

end
end ThreeSieve
