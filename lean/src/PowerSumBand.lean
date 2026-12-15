import PowerSumPrefix

namespace ThreeSieve
open Real Finset Filter MeasureTheory

private theorem band_integral (P : Factors) (w t : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (ht : ∀ p ∈ P, t p ∈ Set.Icc a b) {f g : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x) (hg : ContinuousOn g (Set.Icc a b)) :
    let F := fun x => (∑ p ∈ P with t p < x, w p) * g x
    IntervalIntegrable F volume a b ∧
      (∫ x in a..b, F x) = (∑ p ∈ P, w p) * f b - ∑ p ∈ P, w p * f (t p) := by
  let q := fun p x => w p * (g x - Set.indicator {z | z ≤ t p} g x)
  have hi := hg.intervalIntegrable_of_Icc (μ := volume) hab
  have hi' (p : ℕ) : IntervalIntegrable (Set.indicator {z | z ≤ t p} g) volume a b :=
    intervalIntegrable_iff.mpr (hi.def'.indicator measurableSet_Iic)
  have hq (p : ℕ) (_ : p ∈ P) : IntervalIntegrable (q p) volume a b :=
    (hi.sub (hi' p)).const_mul _
  have eq : (fun x => (∑ p ∈ P with t p < x, w p) * g x) =
      (fun x => ∑ p ∈ P, q p x) := by
    funext x
    rw [sum_filter, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : t p < x
    · simp [q, Set.indicator, h, not_le.mpr h]
    · simp [q, Set.indicator, h, le_of_not_gt h]
  dsimp only
  rw [eq]
  constructor
  · rw [show (fun x => ∑ p ∈ P, q p x) = ∑ p ∈ P, q p by ext x; simp]
    exact IntervalIntegrable.sum P hq
  have ftc (y : ℝ) (hy : y ∈ Set.Icc a b) : (∫ x in a..y, g x) = f y - f a := by
    have hs : Set.Icc a y ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl hy.2
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ((hg.mono hs).intervalIntegrable_of_Icc hy.1)
    rw [Set.uIcc_of_le hy.1]
    exact fun x hx => hf x (hs hx)
  rw [intervalIntegral.integral_finsetSum hq, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  dsimp only [q]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi (hi' p),
    intervalIntegral.integral_indicator (ht p hp), ftc b ⟨hab, le_rfl⟩, ftc _ (ht p hp)]
  ring

private theorem band_bound (P : Factors) (w t : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hlen : b - a ≤ 1) (ht : ∀ p ∈ P, t p ∈ Set.Ico a b) {f g : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x) (hg : ContinuousOn g (Set.Icc a b))
    {E D : ℝ} (hE : ∀ x ∈ Set.Icc a b, |(∑ p ∈ P with t p < x, w p) - 3*(x-a)| ≤ E)
    (hD : ∀ x ∈ Set.Icc a b, ‖g x‖ ≤ D) :
    |(∑ p ∈ P, w p * f (t p)) - 3 * ∫ x in a..b, f x| ≤ E * (|f b| + D) := by
  have htot := hE b ⟨hab, le_rfl⟩
  rw [filter_true_of_mem (fun p hp => (ht p hp).2)] at htot
  have he := (abs_nonneg _).trans htot
  obtain ⟨hF, hint⟩ := band_integral P w t hab (fun p hp =>
    ⟨(ht p hp).1, (ht p hp).2.le⟩) hf hg
  have hG : IntervalIntegrable (fun x => (x-a) * g x) volume a b :=
    ((continuous_id.sub continuous_const).continuousOn.mul hg).intervalIntegrable_of_Icc hab
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt f (g x) x := by rwa [Set.uIcc_of_le hab]
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x => x-a) (u' := fun _ => (1 : ℝ)) (v := f) (v' := g) (a := a) (b := b)
    (continuous_id.sub continuous_const).continuousOn (HasDerivAt.continuousOn hd)
    (fun x _ => (hasDerivAt_id x).sub_const a) (fun x hx => hd x (Set.mem_Icc_of_Ioo hx))
    intervalIntegrable_const (hg.intervalIntegrable_of_Icc hab)
  simp only [sub_self, zero_mul, sub_zero, one_mul] at hparts
  have hdiff : |∫ x in a..b, (∑ p ∈ P with t p < x, w p) * g x -
      3 * ((x-a) * g x)| ≤ E*D := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := E*D) ?_).trans ?_
    · intro x hx
      rw [Set.uIoc_of_le hab] at hx
      have hx' := Set.Ioc_subset_Icc_self hx
      rw [← mul_assoc, ← sub_mul, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (hE x hx') (hD x hx') (norm_nonneg _) he
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      exact mul_le_of_le_one_right (mul_nonneg he ((norm_nonneg _).trans
        (hD b ⟨hab, le_rfl⟩))) hlen
  rw [intervalIntegral.integral_sub hF (hG.const_mul 3), hint,
    intervalIntegral.integral_const_mul, hparts] at hdiff
  have hprod := mul_le_mul_of_nonneg_right htot (abs_nonneg (f b))
  rw [← abs_mul] at hprod
  rw [abs_le] at hprod hdiff ⊢
  constructor <;> linarith only [hprod.1, hprod.2, hdiff.1, hdiff.2]

private theorem band_sum (c : Cloud) {a b x : ℝ} (hx : x ∈ Set.Icc a b) (w : ℕ → ℝ) :
    (∑ p ∈ c.below b \ c.below a with c.t p < x, w p) =
      (∑ p ∈ c.below x, w p) - ∑ p ∈ c.below a, w p := by
  have sub : c.below a ⊆ c.below x := fun p hp =>
    mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.trans_le hx.1⟩
  rw [← sum_sdiff_eq_sub sub]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [Cloud.below, mem_filter, Finset.mem_sdiff]
  exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩,
    fun h => ⟨⟨⟨h.1.1, h.1.2.trans_le hx.2⟩, h.2⟩, h.1.2⟩⟩

/-- Partial summation on `[a,b)` for a fixed smooth test, uniformly in `b`. -/
theorem Regular.band_test {c : ℕ → Cloud} {B : ℝ} (hc : Regular c B)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {f g : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a 1, HasDerivAt f (g x) x) (hg : ContinuousOn g (Set.Icc a 1))
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ b ∈ Set.Icc a 1,
    |(c i).sumTo b (fun t => t * f t) - (c i).sumTo a (fun t => t * f t) -
      3 * ∫ x in a..b, f x| ≤ ε * √b := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (HasDerivAt.continuousOn hf)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hM0 := (norm_nonneg _).trans (hM a ⟨le_rfl, ha.2⟩)
  have hD0 := (norm_nonneg _).trans (hD a ⟨le_rfl, ha.2⟩)
  let δ := ε / (2 * (M + D + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hc.hit_prefix δ hδ] with i hi
  intro b hb
  let C := c i
  let P := C.below b \ C.below a
  let w := fun p => hitWeight C.g p * C.t p
  have hP (p) (hp : p ∈ P) : C.t p ∈ Set.Ico a b := by
    obtain ⟨hpb, hpa⟩ := mem_sdiff.mp hp
    obtain ⟨hpC, hlt⟩ := mem_filter.mp hpb
    exact ⟨le_of_not_gt fun h => hpa (mem_filter.mpr ⟨hpC, h⟩), hlt⟩
  have herr (x) (hx : x ∈ Set.Icc a b) :
      |(∑ p ∈ P with C.t p < x, w p) - 3 * (x-a)| ≤ 2 * δ * √b := by
    rw [band_sum C hx w]
    change |C.sumTo x id - C.sumTo a id - 3 * (x-a)| ≤ _
    have h₁ := (hi x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hx.2) hδ.le)
    have h₂ := (hi a ha).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hb.1) hδ.le)
    rw [abs_le] at h₁ h₂ ⊢
    dsimp only [C]
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]
  have sub : Set.Icc a b ⊆ Set.Icc a 1 := Set.Icc_subset_Icc le_rfl hb.2
  have bound := band_bound P w C.t hb.1 (by linarith [ha.1, hb.2]) hP
    (fun x hx => hf x (sub hx)) (hg.mono sub) herr (fun x hx => hD x (sub hx))
  have he : (∑ p ∈ P, w p * f (C.t p)) =
      C.sumTo b (fun t => t * f t) - C.sumTo a (fun t => t * f t) := by
    have hsub : C.below a ⊆ C.below b := fun p hp =>
      mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.trans_le hb.1⟩
    simp only [P, w, mul_assoc, sum_sdiff_eq_sub hsub, Cloud.sumTo]
  rw [he] at bound
  refine bound.trans ?_
  have hfb : |f b| ≤ M := by simpa only [Real.norm_eq_abs] using hM b hb
  calc
    _ ≤ 2 * δ * √b * (M + D + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ε * √b := by
      have heq : δ * (2 * (M + D + 1)) = ε := div_mul_cancel₀ _ (by positivity)
      linarith only [congrArg (fun z => z * √b) heq]

end ThreeSieve
