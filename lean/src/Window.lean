import Concentration
import LongIntegral
import AverageIntegrable
import ShortForms
import Mathlib.Topology.UniformSpace.HeineCantor

namespace ThreeSieve
open MeasureTheory Set Density

variable {μ : Measure ℝ}

private lemma window_cdf_error {a b : ℝ} (hab : a < b) {s t S T : ℝ}
    (hs : |s-S| ≤ A*(b-a)/8000000) (ht : |t-T| ≤ A*(b-a)/8000000) :
    |(2/A)*(t-s)/(b-a) - (2/A)*(T-S)/(b-a)| ≤ 1/2000000 := by
  have hA : 0 < A := Real.exp_pos _
  have hw := sub_pos.mpr hab
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hw,
    abs_of_pos (by positivity : 0 < 2/A), div_le_iff₀ hw]
  have hd : |t-s-(T-S)| ≤ A*(b-a)/4000000 := by
    rw [abs_le] at hs ht ⊢
    constructor <;> linarith
  refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2/A)).trans_eq ?_
  field_simp
  ring

/-- Choose the interval before the CDF tolerance so that division by its
    length still leaves half of the uniform profile error budget. -/
private lemma window_profile (hm : Law μ) :
    ∃ a b δ : ℝ, 0 < a ∧ a < b ∧ b < h ∧ 0 < δ ∧
      ∀ c : Cloud, c.Close δ → ∀ M : Factors, M.card ≤ 3 → ∀ y ∈ Icc (0:ℝ) h,
        |profile c M a b y - w μ (h-y)| ≤ 1/1000000 := by
  have hc : UniformContinuousOn (w μ) (Icc (-4:ℝ) 4) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (w_continuous hm).continuousOn
  obtain ⟨r,hr,hrw⟩ := Metric.uniformContinuousOn_iff.mp hc (1/2000000) (by norm_num)
  let d := min 1 (r/2)
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdr : d < r := (min_le_right _ _).trans_lt (by linarith)
  let a := h-d
  let b := h-d/2
  have ha : 0 < a := by unfold a h; linarith
  have hab : a < b := by unfold a b; linarith
  have hb : b < h := by unfold b; linarith
  have hA : 0 < A := Real.exp_pos _
  obtain ⟨δ,hδ,hu⟩ := cdf_uniform hm (A*(b-a)/8000000)
    (div_pos (mul_pos hA (sub_pos.mpr hab)) (by norm_num))
  refine ⟨a,b,δ,ha,hab,hb,hδ,?_⟩
  intro c hclose M hM y hy
  have h4 : h < 4 := by norm_num [h]
  have hmem : Icc (a-y) (h-y) ⊆ Icc (-4:ℝ) 4 :=
    Icc_subset_Icc (by linarith [hy.2]) (by linarith [hy.1])
  have hleft : a-y ∈ Icc (-4:ℝ) 4 := hmem ⟨le_rfl, by linarith⟩
  have hright : b-y ∈ Icc (-4:ℝ) 4 := hmem ⟨by linarith, by linarith⟩
  obtain ⟨x,hx,hs⟩ := exists_hasDerivAt_eq_slope (q μ) (fun z => 3*w μ z)
    (sub_lt_sub_right hab y) hm.q_continuous.continuousOn (fun z _ => q_slope hm z)
  have hxy : x ∈ Icc (a-y) (h-y) := ⟨hx.1.le, by linarith [hx.2]⟩
  have hw := hrw x (hmem hxy) (h-y) (hmem ⟨by linarith, le_rfl⟩) (by
    rw [Real.dist_eq, abs_lt]
    have hl := hx.1
    unfold a at hl
    constructor <;> linarith [hxy.2])
  rw [Real.dist_eq] at hw
  have he : w μ x = (2/A)*(μ.real (Iio (b-y)) - μ.real (Iio (a-y)))/(b-a) := by
    rw [show b-y-(a-y) = b-a by ring, q, q] at hs
    apply mul_left_cancel₀ (by norm_num : (3:ℝ) ≠ 0)
    rw [hs]
    ring
  refine (abs_sub_le _ (w μ x) _).trans ?_
  have hp := window_cdf_error hab (hu c hclose M hM _ hleft) (hu c hclose M hM _ hright)
  rw [← he] at hp
  exact (add_le_add hp hw.le).trans (by norm_num)

private lemma window_mass (hm : Law μ) {c : Cloud} {a b : ℝ}
    (hp : ∀ M : Factors, M.card ≤ 3 → ∀ y ∈ Icc (0:ℝ) h,
      |profile c M a b y - w μ (h-y)| ≤ 1/1000000) :
    massOK c a b ((∫ y in (0:ℝ)..h, w μ (h-y)) + 3/1000000) := by
  intro M hM
  have hw : Continuous (fun y : ℝ => w μ (h-y)) :=
    (w_continuous hm).comp (continuous_const.sub continuous_id)
  have hi := hw.intervalIntegrable (μ := volume) 0 h
  calc
    _ ≤ ∫ y in (0:ℝ)..h, (w μ (h-y) + 1/1000000) := by
      refine intervalIntegral.integral_mono_on (by norm_num [h])
        (profile_integrable c M a b 0 h) (hi.add intervalIntegrable_const) fun y hy => ?_
      linarith [(abs_le.mp (hp M hM y hy)).2]
    _ ≤ _ := by
      rw [intervalIntegral.integral_add hi intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      exact add_le_add le_rfl (by norm_num [h])

private lemma window_energy (hm : Law μ) {c : Cloud} {a b : ℝ}
    (hp : ∀ y ∈ Icc (0:ℝ) h, |profile c ∅ a b y - w μ (h-y)| ≤ 1/1000000) :
    110298/100000 + (3/2)*((∫ y in (0:ℝ)..h, w μ (h-y)) + 3/1000000) ≤ energy c a b ∅ := by
  have hw : Continuous (fun y : ℝ => w μ (h-y)) :=
    (w_continuous hm).comp (continuous_const.sub continuous_id)
  have hl : Continuous longCost := by unfold longCost; fun_prop
  have hi : IntervalIntegrable (fun y => longCost y * w μ (h-y)) volume 0 h :=
    (hl.mul hw).intervalIntegrable _ _
  have hj := (hw.intervalIntegrable (μ := volume) 0 h).const_mul (3/2:ℝ)
  have he : (∫ y in (0:ℝ)..h, (longCost y * w μ (h-y) + (3/2)*w μ (h-y) -
      10/1000000)) ≤ energy c a b ∅ := by
    have hh : 0 ≤ h := by norm_num [h]
    rw [energy, intervalIntegral.integral_of_le hh, intervalIntegral.integral_of_le hh]
    refine setIntegral_mono_on ((hi.add hj).sub intervalIntegrable_const).1
      (energy_integrable c ∅ a b 0 h).1 measurableSet_Ioc fun y hy => ?_
    have hy0 := hy.1
    have hyh := hy.2
    have hb : (d₀+y)^2 ≤ 10 := by
      unfold h at hyh
      unfold d₀
      nlinarith
    have hd := mul_le_mul_of_nonneg_left (abs_le.mp (hp y ⟨hy0.le,hyh⟩)).1 (sq_nonneg (d₀+y))
    have hf : diff c.t ∅ y = d₀+y := by simp [diff, shift, F, hy0]
    change longCost y * w μ (h-y) + 3/2 * w μ (h-y) - 10/1000000 ≤
      diff c.t ∅ y ^ 2 * profile c ∅ a b y
    rw [hf, longCost]
    linarith only [hb, hd]
  rw [intervalIntegral.integral_sub (hi.add hj) intervalIntegrable_const,
    intervalIntegral.integral_add hi hj, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at he
  have hh : h = 539/200 := rfl
  linarith only [he, long_estimate hm, hh]

theorem window_exists {μ : Measure ℝ} (hm : Law μ) :
    ∃ a b J δ : ℝ, 0 < a ∧ a < b ∧ b < h ∧ 0 < δ ∧
      ∀ c : Cloud, c.Close δ → shortOK c a b ∧ massOK c a b J ∧
        110298/100000 + (3/2)*J ≤ energy c a b ∅ := by
  obtain ⟨a,b,δ,ha,hab,hb,hδ,hp⟩ := window_profile hm
  refine ⟨a,b,(∫ y in (0:ℝ)..h, w μ (h-y)) + 3/1000000,δ,ha,hab,hb,hδ,?_⟩
  intro c hc
  have he := hp c hc
  refine ⟨?_, window_mass hm he, window_energy hm (he ∅ (by simp))⟩
  intro M hM y hy
  have hyh : y ∈ Icc (0:ℝ) h := ⟨hy.1, hy.2.trans (by norm_num [h])⟩
  exact (abs_sub_le _ (w μ (h-y)) _).trans
    ((add_le_add (he M hM y hyh) (short_error hm hy)).trans (by norm_num [tol]))

end ThreeSieve
