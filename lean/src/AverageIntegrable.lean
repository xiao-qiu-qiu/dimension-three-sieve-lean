import Profile

namespace ThreeSieve
open Finset MeasureTheory

private lemma interval_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {u v : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume u v) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume u v :=
  intervalIntegrable_iff.mpr (integrable_finsetSum s fun i hi => (hf i hi).def')

private lemma interval_indicator {s : Set ℝ} {f : ℝ → ℝ} {u v : ℝ}
    (hs : MeasurableSet s) (hf : IntervalIntegrable f volume u v) :
    IntervalIntegrable (s.indicator f) volume u v :=
  intervalIntegrable_iff.mpr (hf.def'.indicator hs)

/-- Each summand of the difference is affine on an open half-line and zero elsewhere. -/
private lemma diff_mul_integrable (t : ℕ → ℝ) (M : Factors) {f : ℝ → ℝ} {u v : ℝ}
    (hf : IntervalIntegrable f volume u v) :
    IntervalIntegrable (fun y => diff t M y * f y) volume u v := by
  simp only [diff, sum_mul, mul_assoc]
  refine interval_sum fun e _ => IntervalIntegrable.const_mul ?_ _
  have he : (fun y => F (y - shift t e) * f y) =
      (Set.Ioi (shift t e)).indicator (fun y => (d₀ + (y - shift t e)) * f y) := by
    ext y
    simp only [F, Set.indicator, Set.mem_Ioi, sub_pos, ite_mul, zero_mul]
  rw [he]
  exact interval_indicator measurableSet_Ioi (hf.continuousOn_mul
    (continuous_const.add (continuous_id.sub continuous_const)).continuousOn)

private lemma sq_mul_integrable (t : ℕ → ℝ) (M : Factors) {f : ℝ → ℝ} {u v : ℝ}
    (hf : IntervalIntegrable f volume u v) :
    IntervalIntegrable (fun y => diff t M y ^ 2 * f y) volume u v := by
  simp only [sq, mul_assoc]
  exact diff_mul_integrable t M (diff_mul_integrable t M hf)

lemma diff_sq_integrable (t : ℕ → ℝ) (M : Factors) (u v : ℝ) :
    IntervalIntegrable (fun y => diff t M y ^ 2) volume u v := by
  simpa only [mul_one] using sq_mul_integrable t M
    (intervalIntegrable_const (a := u) (b := v) (c := (1 : ℝ)))

lemma model_atom_integrable (c : Cloud) (M e : Factors) (a b : ℝ) :
    IntervalIntegrable (fun r =>
      atom (c.P \ M) c.g e * diff c.t M (r - shift c.t e) ^ 2) volume a b := by
  let x := shift c.t e
  simpa only [sub_add_cancel, x] using
    ((diff_sq_integrable c.t M (a - x) (b - x)).comp_sub_right x).const_mul
      (atom (c.P \ M) c.g e)

theorem model_integrable (c : Cloud) (M : Factors) (a b : ℝ) :
    IntervalIntegrable (model c.P c.g c.t M) volume a b :=
  interval_sum (s := (c.P \ M).powerset) fun e _ => model_atom_integrable c M e a b

private lemma shifted_cdf_integrable (c : Cloud) (M : Factors) (a u v : ℝ) :
    IntervalIntegrable (fun y => c.cdf M (a - y)) volume u v := by
  simp only [Cloud.cdf, sum_filter]
  refine interval_sum fun e _ => ?_
  have he : (fun y => if shift c.t e < a - y then atom (c.P \ M) c.g e else 0) =
      (Set.Iio (a - shift c.t e)).indicator (fun _ => atom (c.P \ M) c.g e) := by
    ext y
    simp only [Set.indicator, Set.mem_Iio, lt_sub_iff_add_lt, add_comm (shift c.t e)]
  rw [he]
  exact interval_indicator measurableSet_Iio intervalIntegrable_const

theorem profile_integrable (c : Cloud) (M : Factors) (a b u v : ℝ) :
    IntervalIntegrable (profile c M a b) volume u v :=
  (((shifted_cdf_integrable c M b u v).sub (shifted_cdf_integrable c M a u v)).const_mul
    (2 / A)).div_const (b - a)

theorem energy_integrable (c : Cloud) (M : Factors) (a b u v : ℝ) :
    IntervalIntegrable (fun y => diff c.t M y ^ 2 * profile c M a b y) volume u v :=
  sq_mul_integrable c.t M (profile_integrable c M a b u v)

end ThreeSieve
