import Statement
import SmallToCover
import MertensThree
import VLower
import IntervalRemainder

/-! The strict lower sieve gives a uniform count in every translated interval. -/

namespace ThreeSieve
open Finset Real
noncomputable section

private theorem local_balanced : ∃ B : ℝ, 2 ≤ B ∧ ∀ z : ℝ, Balanced B z localDensity := by
  obtain ⟨B, hb⟩ := mertens_three
  refine ⟨max 4 B, (by norm_num : (2 : ℝ) ≤ 4).trans (le_max_left _ _), fun z => ⟨?_, ?_⟩⟩
  · intro p hp
    have hprime : p.Prime := (mem_filter.mp hp).2
    obtain ⟨hl, hu⟩ := three_density_bounds hprime
    refine ⟨hl, hu.trans (min_le_min ?_ ?_)⟩
    · exact div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    · exact sub_le_sub_left (one_div_le_one_div_of_le (by norm_num) (le_max_left _ _)) _
  · intro u hu _
    exact (hb u hu).trans (le_max_right _ _)

private def intervalHits (z : ℝ) (bad : ℕ → Finset ℤ) (n : ℤ) : Factors :=
  (primes z).filter fun p => n % (p : ℤ) ∈ bad p

private theorem interval_survivors_eq (z : ℝ) (a : ℤ) (m : ℕ) (bad : ℕ → Finset ℤ) :
    survivors (Ico a (a + m)) (fun _ => 1) (intervalHits z bad) (primes z) =
      ((intervalSurvivors a m z bad).card : ℝ) := by
  classical
  have heq (n : ℤ) : Disjoint (primes z) (intervalHits z bad n) ↔
      ∀ p ∈ primes z, n % (p : ℤ) ∉ bad p := by
    rw [disjoint_left]
    exact ⟨fun h p hp hbad => h hp (mem_filter.mpr ⟨hp, hbad⟩),
      fun h p hp hhit => h p hp (mem_filter.mp hhit).2⟩
  unfold survivors
  simp_rw [heq]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

private theorem full_image (bad : ℕ → Finset ℤ) (hb : FullClasses bad) (p : ℕ) (hp : p.Prime) :
    (bad p).image (· % (p : ℤ)) = bad p := by
  refine (Finset.image_congr (g := id) ?_).trans Finset.image_id
  intro b hb'
  exact Int.emod_eq_of_lt ((hb p hp).2 b hb').1 ((hb p hp).2 b hb').2

private theorem interval_error_eq (z : ℝ) (a : ℤ) (m : ℕ) (bad : ℕ → Finset ℤ)
    (hb : FullClasses bad) (d : Factors) (hd : d ⊆ primes z) :
    intersectionMass (Ico a (a + m)) (fun _ => 1) (intervalHits z bad) d -
      (m : ℝ) * density localDensity d =
    (#{n ∈ Ico a (a + m) | ∀ p ∈ d, ∃ b ∈ bad p, n ≡ b [ZMOD (p : ℤ)]} : ℝ) -
      (m : ℝ) * ∏ p ∈ d, (((bad p).image (· % (p : ℤ))).card : ℝ) / p := by
  have hp (p : ℕ) (h : p ∈ d) : p.Prime := (mem_filter.mp (hd h)).2
  have heq (n : ℤ) : d ⊆ intervalHits z bad n ↔
      ∀ p ∈ d, ∃ b ∈ bad p, n ≡ b [ZMOD (p : ℤ)] := by
    constructor
    · intro h p hpd
      exact ⟨n % (p : ℤ), (mem_filter.mp (h hpd)).2, (Int.emod_emod _ _).symm⟩
    · intro h p hpd
      obtain ⟨b, hb', hmod⟩ := h p hpd
      have hn := (hb p (hp p hpd)).2 b hb'
      rw [Int.ModEq, Int.emod_eq_of_lt hn.1 hn.2] at hmod
      exact mem_filter.mpr ⟨hd hpd, hmod.symm ▸ hb'⟩
  congr 1
  · unfold intersectionMass
    simp_rw [heq]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  · refine congrArg ((m : ℝ) * ·) (prod_congr rfl ?_)
    intro p hpd
    rw [full_image bad hb p (hp p hpd), (hb p (hp p hpd)).1, localDensity]

private theorem interval_budget (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z Y : ℝ), 1 ≤ Y → ∀ (a : ℤ) (m : ℕ) (bad : ℕ → Finset ℤ),
      FullClasses bad →
      remainder (moduli (primes z) Y) (fun d =>
        intersectionMass (Ico a (a + m)) (fun _ => 1) (intervalHits z bad) d -
          (m : ℝ) * density localDensity d) ≤ C * Y ^ (1 + δ) := by
  obtain ⟨C, hC, hc⟩ := interval_remainder δ hδ
  refine ⟨C, hC, ?_⟩
  intro z Y hY a m bad hb
  have hsub (d : Factors) (hd : d ∈ moduli (primes z) Y) : d ⊆ primes z :=
    mem_powerset.mp (mem_filter.mp hd).1
  have hp (d : Factors) (hd : d ∈ moduli (primes z) Y) (p : ℕ) (h : p ∈ d) : p.Prime :=
    (mem_filter.mp (hsub d hd h)).2
  refine le_trans ?_ (hc Y hY _ hp (fun _ hd => (mem_filter.mp hd).2) a m bad ?_)
  · refine sum_le_sum fun d hd => ?_
    dsimp only
    rw [interval_error_eq z a m bad hb d (hsub d hd)]
  · intro d hd p hpd
    exact (hb p (hp d hd p hpd)).1.le.trans (min_le_left _ _)

private theorem absorb_budget {s δ x C η c M V₀ : ℝ} (hδ : 0 < δ)
    (hgap : δ + (1 + 2 * δ) * s * (1 + δ) ≤ 639/100 + -δ)
    (hx : 1 ≤ x) (hC : 0 < C) (hη : 0 < η) (hc : 0 < c)
    (hM : x ^ (639/100 : ℝ) ≤ M) (hV : c * x ^ (-δ) ≤ V₀)
    (hlarge : (C / (η * c)) ^ δ⁻¹ ≤ x) :
    C * ((x ^ (1 + 2 * δ)) ^ s) ^ (1 + δ) ≤ η * (M * V₀) := by
  have hx0 := zero_lt_one.trans_le hx
  have hpow := Real.rpow_le_rpow (by positivity) hlarge hδ.le
  rw [Real.rpow_inv_rpow (by positivity) hδ.ne', div_le_iff₀ (by positivity)] at hpow
  let r := (1 + 2 * δ) * s * (1 + δ)
  rw [← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]
  calc
    C * x ^ r ≤ (x ^ δ * (η * c)) * x ^ r :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = η * c * x ^ (δ + r) := by rw [Real.rpow_add hx0]; ring
    _ ≤ η * c * x ^ (639/100 + -δ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hgap) (by positivity)
    _ = η * (x ^ (639/100 : ℝ) * (c * x ^ (-δ))) := by
      rw [Real.rpow_add hx0]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hM hV (by positivity)
      ((by positivity : 0 ≤ x ^ (639/100 : ℝ)).trans hM)) hη.le

/-- The exponent margin covers the CRT remainder and the lower bound for `V`,
uniformly over the starting point and over all normalized classes. -/
theorem small_of_strict {s : ℝ} (hs : 1 ≤ s) (hlt : s < 639/100)
    (hl : LowerSieve s (1/10000)) : SmallLower := by
  let δ := (639/100 - s) / 40
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (by norm_num)
  have hδu : δ ≤ 1/2 := by unfold δ; linarith
  -- The two extra powers of x^δ pay for the constant and the loss in V.
  have hgap : δ + (1 + 2 * δ) * s * (1 + δ) ≤ 639/100 + -δ := by
    have hcut : (1 + 2 * δ) * (1 + δ) ≤ 1 + 4 * δ := by
      linarith only [mul_le_mul_of_nonneg_right hδu hδ.le]
    have hcost := mul_le_mul_of_nonneg_right hcut (zero_le_one.trans hs)
    have hsδ := mul_le_mul_of_nonneg_right hlt.le hδ.le
    have heq : 40 * δ = 639/100 - s := by unfold δ; ring
    linarith only [hcost, hsδ, heq, hδ]
  obtain ⟨B, hB, hg⟩ := local_balanced
  obtain ⟨Z, η, hη, sieve⟩ := hl B hB (1/20000) (by norm_num)
  obtain ⟨C, hC, budget⟩ := interval_budget δ hδ
  obtain ⟨c, hc, hv⟩ := v_lower B (δ/2) (by linarith) (by positivity)
  let H := max (max 2 Z) ((C / (η * c)) ^ δ⁻¹)
  have hA : 0 < A := by unfold A; positivity
  have hρ : (0 : ℝ) < 1/10000 - 1/20000 := by norm_num
  refine ⟨δ, hδ, hδu, (1/10000 - 1/20000) * A * c, by positivity, ⌈H⌉₊, ?_⟩
  intro k hk a bad hb
  let x := (k : ℝ)
  let m := ⌈x ^ (639/100 : ℝ)⌉₊
  let z := x ^ (1 + 2 * δ)
  let Y := z ^ s
  have hxH : H ≤ x := (Nat.le_ceil H).trans (Nat.cast_le.mpr hk)
  have hx2 : 2 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hxH)
  have hx : 1 ≤ x := by linarith
  have hx0 := zero_lt_one.trans_le hx
  have hxz : x ≤ z := Real.self_le_rpow_of_one_le hx (by linarith)
  have hz := hx2.trans hxz
  have hz0 := hx0.trans_le hxz
  have hZ : Z ≤ z := (le_max_right _ _).trans ((le_max_left _ _).trans (hxH.trans hxz))
  have hY : 1 ≤ Y := Real.one_le_rpow (hx.trans hxz) (zero_le_one.trans hs)
  have hm : x ^ (639/100 : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm0 : (0 : ℝ) < m := (by positivity : 0 < x ^ (639/100 : ℝ)).trans_le hm
  have hV : c * x ^ (-δ) ≤ V (primes z) localDensity := by
    refine le_trans ?_ (hv z (primes z) localDensity hz0 (fun p hp =>
      ⟨((hg z).1 p hp).1, le_trans ((hg z).1 p hp).2 (min_le_right _ _)⟩) ?_)
    · unfold z
      rw [← Real.rpow_mul hx0.le]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ?_) hc.le
      linarith only [mul_le_mul_of_nonneg_right hδu hδ.le]
    · linarith only [(abs_le.mp ((hg z).2 z hz le_rfl)).2]
  have hrem := (budget z Y hY a m bad hb).trans
    (absorb_budget hδ hgap hx hC hη hc hm hV ((le_max_right _ _).trans hxH))
  have h := sieve z hZ localDensity (hg z) ℤ (Ico a (a + m)) (fun _ => 1)
    (intervalHits z bad) m (fun _ _ => zero_le_one) hm0 hrem
  rw [interval_survivors_eq] at h
  apply le_trans _ h
  calc
    _ = (1/10000 - 1/20000) * A * (m : ℝ) * (c * x ^ (-δ)) := by
      rw [Real.rpow_neg hx0.le]
      dsimp [x, m]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hV (by positivity)

/-- Any strict level below 6.39 suffices for the three-class covering bound. -/
theorem cover_of_strict {s : ℝ} (hs : 1 ≤ s) (hlt : s < 639/100)
    (hl : LowerSieve s (1/10000)) : ∃ C : ℝ, CoverBound C :=
  cover_of_smallLower (small_of_strict hs hlt hl)

end
end ThreeSieve
