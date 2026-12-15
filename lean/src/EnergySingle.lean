import EnergyDiff
import AverageIntegrable

namespace ThreeSieve
open Finset MeasureTheory

private lemma single_error {u y z : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : |z - W y| ≤ tol) :
    ((d₀ + y)^2 - u^2) * z ≤
      ((d₀ + y)^2 - u^2) * W y + tol * ((d₀ + 1)^2 + 1) := by
  have hsq : (d₀ + y)^2 ≤ (d₀ + 1)^2 :=
    pow_le_pow_left₀ (add_nonneg (by norm_num [d₀]) hy.1) (by linarith [hy.2]) _
  have hu2 : u^2 ≤ 1 := by simpa using pow_le_pow_left₀ hu.1 hu.2 2
  have hbound : |(d₀ + y)^2 - u^2| ≤ (d₀ + 1)^2 + 1 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    exact add_le_add hsq hu2
  have he := mul_le_mul hz hbound (abs_nonneg _) ((abs_nonneg _).trans hz)
  rw [← abs_mul] at he
  linarith only [(le_abs_self _).trans he]

private lemma single_correction (c : Cloud) {a b : ℝ} (hs : shortOK c a b)
    {p : ℕ} (hp : p ∈ c.P) :
    (∫ y in (0 : ℝ)..c.t p, ((d₀ + y)^2 - c.t p ^ 2) * profile c {p} a b y)
      ≤ singleInt (c.t p) := by
  obtain ⟨hu, hu'⟩ := c.loc p hp
  let K := tol * ((d₀ + 1)^2 + 1)
  have hc : Continuous (fun y : ℝ => (d₀ + y)^2 - c.t p ^ 2) := by fun_prop
  have hw : Continuous (fun y : ℝ => ((d₀ + y)^2 - c.t p ^ 2) * W y) :=
    hc.mul (by unfold W; fun_prop)
  have hi := hw.intervalIntegrable (μ := volume) 0 (c.t p)
  have hk : IntervalIntegrable (fun _ => K) volume 0 (c.t p) := intervalIntegrable_const
  calc
    _ ≤ ∫ y in (0 : ℝ)..c.t p, (((d₀ + y)^2 - c.t p ^ 2) * W y + K) := by
      refine intervalIntegral.integral_mono_on hu.le
        ((profile_integrable c {p} a b 0 (c.t p)).continuousOn_mul hc.continuousOn)
        (hi.add hk) fun y hy => ?_
      have hy' : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hu'.le⟩
      exact single_error ⟨hu.le, hu'.le⟩ hy' (hs {p} (by simp) y hy')
    _ = _ := by
      rw [intervalIntegral.integral_add hi hk, intervalIntegral.integral_const,
        smul_eq_mul, sub_zero, mul_comm (c.t p) K]
      rfl

/-- Subtract the constant square on the tail before estimating the short interval. -/
lemma energy_single (c : Cloud) {a b J : ℝ} (hs : shortOK c a b) (hm : massOK c a b J)
    {p : ℕ} (hp : p ∈ c.P) :
    energy c a b {p} ≤ c.t p ^ 2 * J + singleInt (c.t p) := by
  obtain ⟨hu, hu'⟩ := c.loc p hp
  have huh := hu'.le.trans (by norm_num [h] : (1 : ℝ) ≤ h)
  let R := fun y => diff c.t {p} y ^ 2 * profile c {p} a b y -
    c.t p ^ 2 * profile c {p} a b y
  have hR (u v : ℝ) : IntervalIntegrable R volume u v :=
    (energy_integrable c {p} a b u v).sub ((profile_integrable c {p} a b u v).const_mul _)
  have htail : (∫ y in c.t p..h, R y) = 0 := by
    rw [← intervalIntegral.integral_zero (a := c.t p) (b := h) (μ := volume)]
    refine intervalIntegral.integral_congr_Ioo_of_le huh fun y hy => ?_
    have he : diff c.t {p} y = c.t p := by
      rw [diff_singleton, F, F, ite_eq_left (hu.trans hy.1), ite_eq_left (sub_pos.mpr hy.1)]
      ring
    simp only [R, he, sub_self]
  have hshort : (∫ y in (0 : ℝ)..c.t p, R y) ≤ singleInt (c.t p) := by
    apply le_trans _ (single_correction c hs hp)
    apply le_of_eq
    refine intervalIntegral.integral_congr_Ioo_of_le hu.le fun y hy => ?_
    have he : diff c.t {p} y = d₀ + y := by
      rw [diff_singleton, F, F, ite_eq_left hy.1,
        ite_eq_right (not_lt.mpr (sub_nonpos.mpr hy.2.le)), sub_zero]
    simp only [R, he, sub_mul]
  have hr : (∫ y in (0 : ℝ)..h, R y) ≤ singleInt (c.t p) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hR 0 (c.t p)) (hR (c.t p) h),
      htail, add_zero]
    exact hshort
  unfold R at hr
  rw [intervalIntegral.integral_sub (energy_integrable c {p} a b 0 h)
    ((profile_integrable c {p} a b 0 h).const_mul _), intervalIntegral.integral_const_mul] at hr
  rw [energy, add_comm]
  exact (sub_le_iff_le_add.mp hr).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm {p} (by simp)) (sq_nonneg _)))

end ThreeSieve
