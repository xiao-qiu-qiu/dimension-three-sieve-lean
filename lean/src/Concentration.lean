import CdfAtoms
import WeakLaplace
import Delay

namespace ThreeSieve
open Real Finset Filter MeasureTheory DimensionThreeSieve
open scoped Topology

private def Cloud.without (c : Cloud) (M : Factors) : Cloud where
  P := c.P \ M
  t := c.t
  g := c.g
  loc := fun p hp => c.loc p (mem_sdiff.mp hp).1
  prob := fun p hp => c.prob p (mem_sdiff.mp hp).1
  inj := c.inj.mono (fun _ hp => (mem_sdiff.mp hp).1)

private theorem Cloud.close_without {c : Cloud} {δ : ℝ} (hc : c.Close δ)
    {M : Factors} (hM : M.card ≤ 3) : (c.without M).Close (7*δ) := by
  intro x hx
  let S := c.P.filter fun p => c.t p < x
  let R := S.filter fun p => p ∈ M
  let a := fun p => c.g p * c.t p
  have ha (p) (hp : p ∈ c.P) : 0 ≤ a p := mul_nonneg (c.prob p hp).1 (c.loc p hp).1.le
  have hj := strict_prefix_jump_le c.P a c.t
    (fun p hp => ⟨(c.loc p hp).1.le, (c.loc p hp).2⟩) ha hc
  have hr (p) (hp : p ∈ R) : p ∈ c.P := (mem_filter.mp (mem_filter.mp hp).1).1
  have hcard : (R.card : ℝ) ≤ 3 := by
    exact_mod_cast (card_le_card (show R ⊆ M from fun _ hp => (mem_filter.mp hp).2)).trans hM
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hc x hx)
  have hlo : 0 ≤ ∑ p ∈ R, a p := sum_nonneg fun p hp => ha p (hr p hp)
  have hhi : (∑ p ∈ R, a p) ≤ 6*δ := by
    calc
      _ ≤ ∑ _p ∈ R, 2*δ := sum_le_sum fun p hp => hj p (hr p hp)
      _ ≤ 6*δ := by
        rw [sum_const, nsmul_eq_mul]
        linarith [mul_le_mul_of_nonneg_right hcard hδ]
  have hf : (c.P \ M).filter (fun p => c.t p < x) = S.filter (fun p => p ∉ M) := by
    ext p
    rw [mem_filter, mem_filter]
    constructor
    · rintro ⟨hp, ht⟩
      obtain ⟨hpP, hpM⟩ := Finset.mem_sdiff.mp hp
      exact ⟨mem_filter.mpr ⟨hpP, ht⟩, hpM⟩
    · rintro ⟨hp, hpM⟩
      obtain ⟨hpP, ht⟩ := mem_filter.mp hp
      exact ⟨Finset.mem_sdiff.mpr ⟨hpP, hpM⟩, ht⟩
  have he : (∑ p ∈ R, a p) + (c.without M).prefixMass x = c.prefixMass x := by
    change (∑ p ∈ R, a p) + (∑ p ∈ (c.P \ M).filter (fun p => c.t p < x), a p) = _
    rw [hf]
    exact sum_filter_add_sum_filter_not S (fun p => p ∈ M) a
  rw [abs_le]
  constructor <;> linarith only [he, hlo, hhi, hδ, (abs_le.mp (hc x hx)).1, (abs_le.mp (hc x hx)).2]

theorem cdf_tendsto {μ : Measure ℝ} (hμ : Law μ) {ι : Type*} {l : Filter ι}
    {δ x : ι → ℝ} {b : ℝ} (c : ι → Cloud) (M : ι → Factors)
    (hδ : Tendsto δ l (𝓝 0)) (hc : ∀ i, (c i).Close (δ i)) (hM : ∀ i, (M i).card ≤ 3)
    (hx : Tendsto x l (𝓝 b)) :
    Tendsto (fun i => (c i).cdf (M i) (x i)) l (𝓝 (μ.real (Set.Iio b))) := by
  let _ := hμ.prob
  let _ := hμ.diffuse
  let d := fun i => (c i).without (M i)
  have hd : Tendsto (fun i => 7*δ i) l (𝓝 0) := by simpa using hδ.const_mul 7
  refine laplace_strict_cdf_tendsto (fun i => (d i).P.powerset) (fun i => atom (d i).P (d i).g)
    (fun i => shift (d i).t) hμ.support
    (Eventually.of_forall fun i => ⟨(d i).atom_total, (d i).atom_support⟩) ?_ (μ.ae_ne b) hx
  intro n
  rw [hμ.transform]
  exact Cloud.laplace_tendsto d hd (fun i => Cloud.close_without (hc i) (hM i)) n

theorem cdf_uniform {μ : Measure ℝ} (hμ : Law μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : Cloud, c.Close δ → ∀ M : Factors, M.card ≤ 3 →
      ∀ x ∈ Set.Icc (-4 : ℝ) 4, |c.cdf M x - μ.real (Set.Iio x)| ≤ ε := by
  let _ := hμ.prob
  let _ := hμ.diffuse
  by_contra! h
  let δ := fun n : ℕ => 1 / (n + 1 : ℝ)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  choose c hc M hM x hx herr using fun n => h (δ n) (by unfold δ; positivity)
  obtain ⟨b, _, φ, hφ, hb⟩ := isCompact_Icc.tendsto_subseq hx
  have ht := cdf_tendsto hμ (c ∘ φ) (M ∘ φ) (hd.comp hφ.tendsto_atTop)
    (fun n => hc (φ n)) (fun n => hM (φ n)) hb
  have hz := (ht.sub (((continuous_strict_cdf μ).tendsto b).comp hb)).abs
  simp only [sub_self, abs_zero] at hz
  obtain ⟨n, hn⟩ := (hz.eventually (gt_mem_nhds hε)).exists
  exact (herr (φ n)).not_ge (le_of_lt hn)

end ThreeSieve
