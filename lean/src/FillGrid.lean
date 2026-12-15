import FillStep

namespace ThreeSieve.Fill

variable {L N : ℕ}

theorem complete (remove : Removal) (c : Cloud) (hL : 6 ≤ L) (r : ℕ) (hr : L+r ≤ N) :
    ∃ d : Cloud, (∀ x ≤ point N L, d.prefixMass x = c.prefixMass x) ∧
      (∀ k, cell d N k = if L ≤ k ∧ k < L+r then max (3 / (N : ℝ)) (cell c N k)
        else cell c N k) ∧
      ∀ s η : ℝ, 0 < η → d.Sift s η → c.Sift s (η/6^r) := by
  induction r with
  | zero =>
    refine ⟨c, fun _ _ => rfl, ?_, fun _ _ _ hs => by simpa using hs⟩
    intro k
    rw [ite_eq_right (by omega)]
  | succ r ih =>
    obtain ⟨d, hearly, hcell, hback⟩ := ih (by omega)
    obtain ⟨e, hleft, hnew, hrest, hremove⟩ := step remove d
      (j := L+r) (N := N) (by omega) (by omega)
    refine ⟨e, ?_, ?_, ?_⟩
    · intro x hx
      exact (hleft x (hx.trans (point_mono N (by omega : L ≤ L+r)))).trans (hearly x hx)
    · intro k
      by_cases hk : k = L+r
      · subst k
        rw [hnew, hcell, ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hrest k hk, hcell]
      congr 1
      exact propext (by omega)
    · intro s η hη hs
      rw [pow_succ', ← div_div]
      exact hback s (η/6) (by positivity) (hremove s η hη hs)

private theorem bracket {x : ℝ} (hLx : point N L < x) (k : ℕ) (hk : L ≤ k)
    (hxk : x ≤ point N k) :
    ∃ j : ℕ, L ≤ j ∧ j < k ∧ point N j ≤ x ∧ x ≤ point N (j+1) := by
  induction k, hk using Nat.le_induction with
  | base => exact (hLx.not_ge hxk).elim
  | succ k hk ih =>
    rcases le_total (point N k) x with hx | hx
    · exact ⟨k, hk, Nat.lt_succ_self k, hx, hxk⟩
    obtain ⟨j, hj, hjk, h₁, h₂⟩ := ih hx
    exact ⟨j, hj, Nat.lt_succ_of_lt hjk, h₁, h₂⟩

private theorem endpoints {d : Cloud} {a : ℝ}
    (hcell : ∀ j, L ≤ j → j < N → 3 / (N : ℝ) ≤ cell d N j ∧ cell d N j ≤ a/N)
    (k : ℕ) (hk : L ≤ k) (hkN : k ≤ N) :
    3 * (point N k - point N L) ≤ d.prefixMass (point N k) - d.prefixMass (point N L) ∧
    d.prefixMass (point N k) - d.prefixMass (point N L) ≤ a * (point N k - point N L) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    obtain ⟨hl, hu⟩ := hcell k hk hkN
    obtain ⟨hl', hu'⟩ := ih (by omega)
    unfold cell at hl hu
    rw [point_succ] at hl hu ⊢
    simp only [div_eq_mul_inv, one_mul] at hl hu ⊢
    constructor <;> linarith only [hl, hu, hl', hu']

/-- One cell of rounding error fits inside the initial segment `[0,L/N]`. -/
theorem control {B δ a : ℝ} {d : Cloud}
    (hB : 3 ≤ B) (hL : 6 ≤ L) (hLN : L < N)
    (ha : 3 ≤ a) (ha' : a ≤ 4) (haδ : a ≤ 3 + δ/3)
    (hsmall : (B+6) * point N (L+1) ≤ δ/3)
    (hstart : ∀ x ∈ Set.Icc (0 : ℝ) (point N L), d.prefixMass x ≤ B*x)
    (hcell : ∀ j, L ≤ j → j < N → 3 / (N : ℝ) ≤ cell d N j ∧ cell d N j ≤ a/N) :
    d.Growth (B+6) ∧ d.Close δ := by
  have hN : 0 < N := by omega
  have h0 : 0 ≤ point N L := by unfold point; positivity
  have hstep : 1 / (N : ℝ) ≤ point N L :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ L)) (by positivity)
  have hnext := point_mono N (Nat.le_succ L)
  have hB0 : 0 ≤ B := by linarith
  have hδ : 0 ≤ δ := by
    linarith only [hsmall, mul_nonneg (by linarith : 0 ≤ B+6) (h0.trans hnext)]
  have hinit : B * point N L ≤ δ/3 := by
    exact (mul_le_mul (by linarith) hnext h0 (by linarith : 0 ≤ B+6)).trans hsmall
  have hlow : 3 * point N (L+1) ≤ δ/3 :=
    (mul_le_mul_of_nonneg_right (by linarith : 3 ≤ B+6) (h0.trans hnext)).trans hsmall
  have bounds (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      d.prefixMass x ≤ (B+6)*x ∧ |d.prefixMass x - 3*x| ≤ δ := by
    rw [abs_le]
    rcases le_or_gt x (point N L) with h | h
    · have hu := hstart x ⟨hx.1, h⟩
      have hu' := (mul_le_mul_of_nonneg_left h hB0).trans hinit
      have hl := (mul_le_mul_of_nonneg_left (h.trans hnext) (by norm_num : (0:ℝ) ≤ 3)).trans hlow
      exact ⟨by linarith [hx.1], by linarith [mass_nonneg d x], by linarith [hx.1]⟩
    obtain ⟨j, hj, hjN, hleft, hright⟩ :=
      bracket h N hLN.le (hx.2.trans_eq (point_last hN).symm)
    have hl := (endpoints hcell j hj hjN.le).1
    have hu := (endpoints hcell (j+1) (by omega) hjN).2
    have hwidth : point N (j+1) - point N L ≤ x := by
      rw [point_succ]
      linarith only [hleft, hstep]
    have htop : d.prefixMass x ≤ B * point N L + a*x := by
      linarith only [hu, mass_mono d hright, hstart _ ⟨h0, le_rfl⟩,
        mul_le_mul_of_nonneg_left hwidth (by linarith : 0 ≤ a)]
    refine ⟨?_, ?_, ?_⟩
    · linarith only [htop, mul_le_mul_of_nonneg_left h.le hB0,
        mul_le_mul_of_nonneg_right ha' hx.1, hx.1]
    · have herr : x - (point N j - point N L) ≤ point N (L+1) := by
        rw [point_succ] at hright ⊢
        linarith only [hright]
      linarith only [hl, mass_mono d hleft, mass_nonneg d (point N L), herr, hlow, hδ]
    · linarith only [htop, hinit, mul_le_mul_of_nonneg_right haδ hx.1,
        mul_le_of_le_one_right hδ hx.2, hδ]
  exact ⟨fun x hx => (bounds x hx).1, fun x hx => (bounds x hx).2⟩

end ThreeSieve.Fill
