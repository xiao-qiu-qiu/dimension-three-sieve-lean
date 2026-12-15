import CdfAtoms
import LimitLawCompact
import Law

namespace ThreeSieve
open Real Finset Filter MeasureTheory DimensionThreeSieve
open scoped Topology

/-- Start at grid point four, so that all Bernoulli probabilities are strictly below one. -/
private noncomputable def grid (n : ℕ) : Cloud where
  P := range n
  t := fun p => (p + 4 : ℝ) / (n + 4)
  g := fun p => 3 / (p + 4 : ℝ)
  loc := by
    intro p hp
    have hpn : (p : ℝ) < n := Nat.cast_lt.mpr (mem_range.mp hp)
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  prob := by
    intro p _
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) p])⟩
  inj := by
    intro p _ q _ he
    exact Nat.cast_injective (R := ℝ) (add_right_cancel
      ((div_left_inj₀ (by positivity : (n + 4 : ℝ) ≠ 0)).mp he))

private theorem grid_close (n : ℕ) : (grid n).Close (12 / (n + 4 : ℝ)) := by
  intro x hx
  let d := (n + 4 : ℝ)
  have hd : 0 < d := by unfold d; positivity
  let u := x*d - 4
  have hu : u ≤ n := by
    have h := mul_le_mul_of_nonneg_right hx.2 hd.le
    dsimp only [u, d] at *
    linarith
  have hf : (range n).filter (fun p : ℕ => (p + 4 : ℝ) / d < x) = range ⌈u⌉₊ := by
    ext p
    rw [mem_filter, mem_range, mem_range, Nat.lt_ceil, div_lt_iff₀ hd]
    change p < n ∧ (p : ℝ) + 4 < x*d ↔ (p : ℝ) < x*d - 4
    rw [lt_sub_iff_add_lt]
    exact ⟨And.right, fun hp => ⟨Nat.cast_lt.mp ((lt_sub_iff_add_lt.mpr hp).trans_le hu), hp⟩⟩
  have hm (p : ℕ) : 3 / (p + 4 : ℝ) * ((p + 4 : ℝ) / d) = 3 / d := by
    have hp : (p + 4 : ℝ) ≠ 0 := by positivity
    field_simp
  change |(∑ p ∈ (range n).filter (fun p : ℕ => (p + 4 : ℝ) / d < x),
    3 / (p + 4 : ℝ) * ((p + 4 : ℝ) / d)) - 3*x| ≤ 12 / d
  rw [hf]
  simp only [hm, sum_const, card_range, nsmul_eq_mul]
  have hlow : x*d - 4 ≤ (⌈u⌉₊ : ℝ) := Nat.le_ceil u
  have hhigh : (⌈u⌉₊ : ℝ) ≤ x*d := by
    rcases le_total 0 u with h | h
    · have h' := Nat.ceil_lt_add_one h
      unfold u at *
      linarith
    · rw [Nat.ceil_eq_zero.mpr h, Nat.cast_zero]
      exact mul_nonneg hx.1 hd.le
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem law_exists : ∃ μ, Law μ := by
  have hn : Tendsto (fun n : ℕ => (n + 4 : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hδ : Tendsto (fun n : ℕ => 12 / (n + 4 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  obtain ⟨μ, hμ, hs, ht⟩ := exists_law_of_atomic_laplace (l := atTop)
    (fun n => (grid n).P.powerset) (fun n => atom (grid n).P (grid n).g)
    (fun n => shift (grid n).t) (fun n => (grid n).atom_support) (fun n => (grid n).atom_total)
    (fun s => exp (3 * ∫ y in (0 : ℝ)..1, (exp (-s*y)-1)/y))
    (Cloud.laplace_tendsto grid hδ grid_close)
  exact ⟨μ, hμ, hs, fun t => (ht t).1, fun t => (ht t).2⟩

end ThreeSieve
