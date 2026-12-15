import FillGrid
import ExtraSift

namespace ThreeSieve
open Fill

private theorem fill_parameters {B δ : ℝ} (hδ : 0 < δ) :
    ∃ L N : ℕ, 6 ≤ L ∧ L < N ∧ 5 / (L : ℝ) ≤ δ/3 ∧
      (B+6) * point N (L+1) ≤ δ/3 := by
  have he : 0 < δ/3 := by positivity
  obtain ⟨L, hL⟩ := exists_nat_gt (max 6 (5 / (δ/3)))
  obtain ⟨h6, hLδ⟩ := max_lt_iff.mp hL
  have hL0 : (0 : ℝ) < L := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (L : ℝ) ((B+6) * (↑L+1) / (δ/3)))
  obtain ⟨hLN, hNδ⟩ := max_lt_iff.mp hN
  refine ⟨L, N, by exact_mod_cast h6.le, by exact_mod_cast hLN, ?_, ?_⟩
  · rw [div_le_iff₀ hL0, mul_comm]
    exact ((div_lt_iff₀ he).mp hLδ).le
  rw [point, Nat.cast_add, Nat.cast_one, ← mul_div_assoc, div_le_iff₀ (hL0.trans hLN),
    mul_comm (δ/3)]
  exact ((div_lt_iff₀ he).mp hNδ).le

theorem fill_cloud {s B : ℝ} (hs : CloudSieve s) (hB : 3 ≤ B) :
    ∃ L N : ℕ, 6 ≤ L ∧ L < N ∧ ∃ η : ℝ, 0 < η ∧ ∀ c : Cloud, c.Growth B →
      (∀ j : ℕ, L ≤ j → j < N →
        c.prefixMass (((j:ℝ)+1)/N) - c.prefixMass (j/N) ≤ (3+5/(L:ℝ))/N) →
      c.Sift s η := by
  obtain ⟨δ, η, hδ, hη, sieve⟩ := hs (B+6) (by linarith)
  obtain ⟨L, N, hL, hLN, he, hsmall⟩ := fill_parameters (B := B) hδ
  have hN : 0 < N := by omega
  have hL' : (6 : ℝ) ≤ L := by exact_mod_cast hL
  have ha : 3 ≤ 3 + 5 / (L : ℝ) := le_add_of_nonneg_right (by positivity)
  have ha' : 3 + 5 / (L : ℝ) ≤ 4 := by
    have : 5 / (L : ℝ) ≤ 1 := (div_le_one (by linarith : (0 : ℝ) < L)).mpr (by linarith)
    linarith
  refine ⟨L, N, hL, hLN, η / 6^(N-L), by positivity, ?_⟩
  intro c hg hc
  obtain ⟨d, hearly, hcell, hback⟩ :=
    complete Cloud.sift_of_extra c hL (N-L) (N := N) (by omega)
  have hstart (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (point N L)) : d.prefixMass x ≤ B*x := by
    rw [hearly x hx.2]
    exact hg x ⟨hx.1, hx.2.trans ((point_mono N hLN.le).trans_eq (point_last hN))⟩
  have hfull (j : ℕ) (hj : L ≤ j) (hjN : j < N) :
      3 / (N : ℝ) ≤ cell d N j ∧ cell d N j ≤ (3+5/(L:ℝ))/N := by
    rw [hcell, ite_eq_left (by omega)]
    refine ⟨le_max_left _ _, max_le (div_le_div_of_nonneg_right ha (by positivity)) ?_⟩
    simpa only [cell, point, Nat.cast_add, Nat.cast_one] using hc j hj hjN
  obtain ⟨hg', hclose⟩ := control hB hL hLN ha ha' (by linarith) hsmall hstart hfull
  exact hback s η hη (sieve d hg' hclose)

end ThreeSieve
