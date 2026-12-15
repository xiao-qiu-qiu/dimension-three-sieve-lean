import Block
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace ThreeSieve
open MeasureTheory

private theorem piece_integral {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable ((Set.Ioc a b).indicator f) volume 0 1 ∧
      (∫ y in (0 : ℝ)..1, (Set.Ioc a b).indicator f y) = ∫ y in a..b, f y := by
  refine ⟨intervalIntegrable_iff.mpr
    ((hf.intervalIntegrable (μ := volume) 0 1).def'.indicator measurableSet_Ioc), ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc ha hb), intervalIntegral.integral_of_le hab]

private theorem pair_left {v l z : ℝ} (hl : 0 < l) (hlv : l < v) (hz : z ≤ 0) :
    pairDiff v l z = 0 := by
  unfold pairDiff F
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
  ring

private theorem pair_head {v l z : ℝ} (hlv : l < v) (hz : 0 < z) (hzl : z ≤ l) :
    pairDiff v l z = d₀ + z := by
  unfold pairDiff F
  rw [ite_eq_left hz, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
  ring

private theorem pair_middle {v l z : ℝ} (hl : 0 < l) (hz : l < z) (hzv : z ≤ v) :
    pairDiff v l z = l := by
  unfold pairDiff F
  rw [ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith), ite_eq_right (by linarith)]
  ring

private theorem pair_tail {v l z : ℝ} (hl : 0 < l) (hlv : l < v)
    (hz : v < z) (hzv : z ≤ v+l) :
    pairDiff v l z = -(d₀ + z - (v+l)) := by
  unfold pairDiff F
  rw [ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_right (by linarith)]
  ring

private theorem pair_right {v l z : ℝ} (hl : 0 < l) (hlv : l < v) (hz : v+l < z) :
    pairDiff v l z = 0 := by
  unfold pairDiff F
  rw [ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_left (by linarith)]
  ring

/-- The three half-open pieces use the strict cutoff in `F`, including at the jumps. -/
private theorem shifted_block (e : ℝ) {a v l : ℝ} (ha : 0 ≤ a) (hl : 0 < l)
    (hlv : l < v) (ht : a+v+l ≤ 1) :
    IntervalIntegrable (fun y => pairDiff v l (y-a) ^ 2 * (W y+e)) volume 0 1 ∧
    (∫ y in (0 : ℝ)..1, pairDiff v l (y-a) ^ 2 * (W y+e)) = block e a v l := by
  let f := fun y => (d₀+y-a)^2 * (W y+e)
  let g := fun y => l^2 * (W y+e)
  let k := fun y => (d₀+y-(a+v+l))^2 * (W y+e)
  have hw : Continuous W := by unfold W; fun_prop
  obtain ⟨hf, ef⟩ := piece_integral (f := f) ha (show a ≤ a+l by linarith)
    (by linarith) (by unfold f; fun_prop)
  obtain ⟨hg, eg⟩ := piece_integral (f := g) (show 0 ≤ a+l by linarith)
    (show a+l ≤ a+v by linarith) (by linarith) (by unfold g; fun_prop)
  obtain ⟨hk, ek⟩ := piece_integral (f := k) (show 0 ≤ a+v by linarith)
    (by linarith) ht (by unfold k; fun_prop)
  have he : (fun y => pairDiff v l (y-a) ^ 2 * (W y+e)) =
      (fun y => (Set.Ioc a (a+l)).indicator f y + (Set.Ioc (a+l) (a+v)).indicator g y +
        (Set.Ioc (a+v) (a+v+l)).indicator k y) := by
    funext y
    simp only [Set.indicator, Set.mem_Ioc, f, g, k]
    rcases le_or_gt y a with h | h
    · rw [pair_left hl hlv (by linarith), ite_eq_right (by grind), ite_eq_right (by grind), ite_eq_right (by grind)]
      ring
    rcases le_or_gt y (a+l) with h₁ | h₁
    · rw [pair_head hlv (by linarith) (by linarith), ite_eq_left ⟨h, h₁⟩,
        ite_eq_right (by grind), ite_eq_right (by grind)]
      ring
    rcases le_or_gt y (a+v) with h₂ | h₂
    · rw [pair_middle hl (by linarith) (by linarith), ite_eq_right (by grind), ite_eq_left ⟨h₁, h₂⟩,
        ite_eq_right (by grind)]
      ring
    rcases le_or_gt y (a+v+l) with h₃ | h₃
    · rw [pair_tail hl hlv (by linarith) (by linarith), ite_eq_right (by grind), ite_eq_right (by grind),
        ite_eq_left ⟨h₂, h₃⟩]
      ring
    rw [pair_right hl hlv (by linarith), ite_eq_right (by grind), ite_eq_right (by grind), ite_eq_right (by grind)]
    ring
  rw [he]
  refine ⟨(hf.add hg).add hk, ?_⟩
  rw [intervalIntegral.integral_add (hf.add hg) hk, intervalIntegral.integral_add hf hg, ef, eg, ek]
  rfl

theorem pair_block {u v : ℝ} (hv : 0 < v) (hvu : v < u) (hu : u+v ≤ 1) :
    pairInt u v = pairPoly u v := by
  simpa only [pairInt, pairPoly, Wlo, sub_zero, sub_eq_add_neg _ tol] using
    (shifted_block (-tol) (a := 0) le_rfl hv hvu (by linarith)).2

private noncomputable def overlapTerm (u b y : ℝ) : ℝ :=
  2 * (d₀+y-b) * (d₀+y-u) * Whi y

private theorem triple_split {u v l : ℝ} (hl : 0 < l) (hlv : l < v) (hvu : v < u) (y : ℝ) :
    tripleDiff u v l y ^ 2 * Whi y =
      pairDiff v l y ^ 2 * Whi y + pairDiff v l (y-u) ^ 2 * Whi y +
        (Set.Ioc u (v+l)).indicator (overlapTerm u (v+l)) y := by
  have he : tripleDiff u v l y = pairDiff v l y - pairDiff v l (y-u) := by
    unfold tripleDiff pairDiff
    rw [sub_sub y u v, sub_sub y u l, sub_sub y u (v+l), ← add_assoc u v l]
    ring
  rw [he]
  rcases le_or_gt y u with hy | hy
  · rw [Set.indicator_of_notMem (by exact fun h => hy.not_gt h.1),
      pair_left hl hlv (sub_nonpos.mpr hy)]
    ring
  rcases le_or_gt y (v+l) with hb | hb
  · rw [Set.indicator_of_mem (show y ∈ Set.Ioc u (v+l) from ⟨hy, hb⟩),
      pair_tail hl hlv (hvu.trans hy) hb, pair_head hlv (sub_pos.mpr hy) (by linarith)]
    unfold overlapTerm
    ring
  rw [Set.indicator_of_notMem (by exact fun h => hb.not_ge h.2), pair_right hl hlv hb]
  ring

/-- The discarded quadratic term `(y-u)*(y-b)` is nonpositive on the overlap.
The affine upper bound has mean `2 * (15/4) * d₀^2` there. -/
private theorem overlap_bound (hw : ∀ y ∈ Set.Icc (0 : ℝ) 1, Whi y ≤ 15/4)
    {u b : ℝ} (hu : 0 ≤ u) (hb : b ≤ 1) (hlen : b-u ≤ d₀) :
    (∫ y in (0 : ℝ)..1, (Set.Ioc u b).indicator (overlapTerm u b) y) ≤
      1323/1000 * max 0 (b-u) := by
  rcases le_total b u with h | h
  · simp [Set.Ioc_eq_empty_of_le h, max_eq_left (sub_nonpos.mpr h)]
  have hf : Continuous (overlapTerm u b) := by unfold overlapTerm Whi W; fun_prop
  rw [(piece_integral hu h hb hf).2, max_eq_right (sub_nonneg.mpr h)]
  let m := 15*d₀
  let c := 15/2 * (d₀^2 - d₀*(b+u))
  have hm : IntervalIntegrable (fun y => m*y) volume u b :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  calc
    _ ≤ ∫ y in u..b, m*y+c := by
      apply intervalIntegral.integral_mono_on h (hf.intervalIntegrable _ _)
        (hm.add intervalIntegrable_const)
      intro y hy
      have h₁ : 0 ≤ d₀+y-b := by linarith [hy.1]
      have h₂ : 0 ≤ d₀+y-u := by linarith [hy.1, h]
      refine (mul_le_mul_of_nonneg_left (hw y ⟨hu.trans hy.1, hy.2.trans hb⟩)
        (show 0 ≤ 2 * (d₀+y-b) * (d₀+y-u) by positivity)).trans ?_
      dsimp only [m, c]
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.1) (sub_nonpos.mpr hy.2)]
    _ = 1323/1000 * (b-u) := by
      rw [intervalIntegral.integral_add hm intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_id,
        intervalIntegral.integral_const, smul_eq_mul]
      unfold m c d₀
      ring

theorem triple_block (hw : ∀ y ∈ Set.Icc (0 : ℝ) 1, Whi y ≤ 15/4)
    {u v l : ℝ} (hl : 0 < l) (hlv : l < v) (hvu : v < u) (ht : u+v+l ≤ 1) :
    tripleInt u v l ≤ triplePoly u v l + 1323/1000 * cross u v l := by
  have hu : 0 ≤ u := by linarith
  obtain ⟨hf, ef⟩ := shifted_block tol (a := 0) le_rfl hl hlv (by linarith)
  simp only [sub_zero] at hf ef
  obtain ⟨hg, eg⟩ := shifted_block tol hu hl hlv ht
  have hk : IntervalIntegrable ((Set.Ioc u (v+l)).indicator (overlapTerm u (v+l))) volume 0 1 := by
    have hc : Continuous (overlapTerm u (v+l)) := by unfold overlapTerm Whi W; fun_prop
    exact intervalIntegrable_iff.mpr
      ((hc.intervalIntegrable (μ := volume) 0 1).def'.indicator measurableSet_Ioc)
  unfold tripleInt triplePoly cross
  simp_rw [triple_split hl hlv hvu, Whi]
  rw [intervalIntegral.integral_add (hf.add hg) hk, intervalIntegral.integral_add hf hg, ef, eg]
  exact add_le_add_right (overlap_bound hw hu (by linarith : v+l ≤ 1) (by unfold d₀; linarith)) _

end ThreeSieve
