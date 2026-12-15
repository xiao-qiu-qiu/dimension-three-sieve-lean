import OneSidedDef
import Mathlib.Order.Interval.Set.Infinite

namespace ThreeSieve.Fill
open Finset
noncomputable section

def point (N j : ℕ) : ℝ := j / (N : ℝ)

def cell (c : Cloud) (N j : ℕ) : ℝ :=
  c.prefixMass (point N (j+1)) - c.prefixMass (point N j)

theorem point_mono (N : ℕ) : Monotone (point N) :=
  fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg N)

theorem point_succ (N j : ℕ) : point N (j+1) = point N j + 1 / N := by
  simp only [point, Nat.cast_add, Nat.cast_one, add_div]

theorem point_last {N : ℕ} (hN : 0 < N) : point N N = 1 :=
  div_self (by positivity)

theorem mass_nonneg (c : Cloud) (x : ℝ) : 0 ≤ c.prefixMass x := by
  refine sum_nonneg fun p hp => ?_
  have h := (mem_filter.mp hp).1
  exact mul_nonneg (c.prob p h).1 (c.loc p h).1.le

theorem mass_mono (c : Cloud) : Monotone c.prefixMass := by
  intro x y hxy
  unfold Cloud.prefixMass
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.trans_le hxy⟩
  intro p hp _
  have h := (mem_filter.mp hp).1
  exact mul_nonneg (c.prob p h).1 (c.loc p h).1.le

private theorem extra_mass (c : Cloud) (p : ℕ) (u v : ℝ) (hp : p ∉ c.P)
    (hu : 0 < u ∧ u < 1) (hv : 0 ≤ v ∧ v ≤ 1/2) (hf : ∀ q ∈ c.P, c.t q ≠ u) (x : ℝ) :
    (c.extra p u v hp hu hv hf).prefixMass x =
      (if u < x then v*u else 0) + c.prefixMass x := by
  simp only [Cloud.prefixMass, sum_filter]
  dsimp only [Cloud.extra]
  rw [sum_insert hp]
  simp only [ite_true]
  refine congrArg (fun z : ℝ => (if u < x then v*u else 0) + z) (sum_congr rfl fun q hq => ?_)
  have hne : q ≠ p := by rintro rfl; contradiction
  simp only [ite_eq_right hne]

def Removal : Prop :=
  ∀ (c : Cloud) (p : ℕ) (u v : ℝ) (hp : p ∉ c.P)
    (hu : 0 < u ∧ u < 1) (hv : 0 ≤ v ∧ v ≤ 1/2) (hf : ∀ q ∈ c.P, c.t q ≠ u)
    {s η : ℝ}, 0 < η → (c.extra p u v hp hu hv hf).Sift s η → c.Sift s (η/6)

/-- Insert a fresh point even for a full cell, so the number of removals is fixed. -/
theorem step (remove : Removal) (c : Cloud) {N j : ℕ} (hj : 6 ≤ j) (hjN : j < N) :
    ∃ d : Cloud, (∀ x ≤ point N j, d.prefixMass x = c.prefixMass x) ∧
      cell d N j = max (3 / (N : ℝ)) (cell c N j) ∧
      (∀ k, k ≠ j → cell d N k = cell c N k) ∧
      ∀ s η : ℝ, 0 < η → d.Sift s η → c.Sift s (η/6) := by
  classical
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by positivity
  have hgap : point N j < point N (j+1) := by
    rw [point_succ]
    exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨u, hu, hf⟩ := (Set.Ioo_infinite hgap).exists_notMem_finset (c.P.image c.t)
  have hf' : ∀ q ∈ c.P, c.t q ≠ u := fun q hq he => hf (mem_image.mpr ⟨q, hq, he⟩)
  have hu' : 0 < u ∧ u < 1 := by
    refine ⟨lt_of_le_of_lt (by unfold point; positivity) hu.1, hu.2.trans_le ?_⟩
    exact (point_mono N hjN).trans_eq (point_last hN)
  have hmass : 0 ≤ cell c N j :=
    sub_nonneg.mpr (mass_mono c hgap.le)
  let v := max 0 (3 / (N : ℝ) - cell c N j) / u
  have hv : 0 ≤ v ∧ v ≤ 1/2 := by
    refine ⟨div_nonneg (le_max_left _ _) hu'.1.le, (div_le_iff₀ hu'.1).mpr ?_⟩
    have h6 : (6 : ℝ) / N ≤ point N j :=
      div_le_div_of_nonneg_right (by exact_mod_cast hj) hNr.le
    refine max_le (by linarith [hu'.1]) ?_
    rw [div_eq_mul_inv] at h6 ⊢
    linarith [h6.trans hu.1.le]
  obtain ⟨p, hp⟩ := c.P.exists_notMem
  let d := c.extra p u v hp hu' hv hf'
  have hleft (x : ℝ) (hx : x ≤ point N j) : d.prefixMass x = c.prefixMass x := by
    exact (extra_mass c p u v hp hu' hv hf' x).trans
      (by rw [ite_eq_right (not_lt.mpr (hx.trans hu.1.le)), zero_add])
  have hright (x : ℝ) (hx : point N (j+1) ≤ x) : d.prefixMass x = v*u + c.prefixMass x := by
    exact (extra_mass c p u v hp hu' hv hf' x).trans (by rw [ite_eq_left (hu.2.trans_le hx)])
  refine ⟨d, hleft, ?_, ?_, fun _ _ hη hs => remove c p u v hp hu' hv hf' hη hs⟩
  · unfold cell
    rw [hright _ le_rfl, hleft _ le_rfl, add_sub_assoc, show v*u = _ from div_mul_cancel₀ _ hu'.1.ne']
    unfold cell
    rw [← max_add_add_right, zero_add, sub_add_cancel, max_comm]
  · intro k hk
    unfold cell
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hleft _ (point_mono N h), hleft _ (point_mono N h.le)]
    rw [hright _ (point_mono N (Nat.succ_le_succ h.le)), hright _ (point_mono N h),
      add_sub_add_left_eq_sub]

end
end ThreeSieve.Fill
