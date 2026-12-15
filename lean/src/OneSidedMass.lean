import OneSidedDef

namespace ThreeSieve
open Finset Real

namespace OneSided

variable {B z : ℝ} {g : ℕ → ℝ}

private lemma mem_prime {p : ℕ} {y : ℝ} :
    p ∈ primes y ↔ (p : ℝ) < y ∧ p.Prime := by
  simp only [primes, mem_filter, mem_range, Nat.lt_ceil]

private lemma prime_pos {p : ℕ} {y : ℝ} (hp : p ∈ primes y) : 0 < (p : ℝ) :=
  Nat.cast_pos.mpr (mem_prime.mp hp).2.pos

private noncomputable def cloud (hg : OneSided B z g) (hz : 1 < z) : Cloud where
  P := primes z
  g := g
  t p := log p / log z
  loc p hp := by
    obtain ⟨hlt, hp'⟩ := mem_prime.mp hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
    exact ⟨div_pos (log_pos hp1) (log_pos hz),
      (div_lt_one (log_pos hz)).mpr (log_lt_log (prime_pos hp) hlt)⟩
  prob := hg.1
  inj := by
    intro p hp q hq he
    have he' : log p = log q := (div_left_inj₀ (log_pos hz).ne').mp he
    exact Nat.cast_injective (R := ℝ) (log_injOn_pos (prime_pos hp) (prime_pos hq) he')

/-- Taking logs turns the product bound on `[w,y)` into an additive estimate. -/
private lemma band_sum (hg : OneSided B z g) (hB : 0 ≤ B)
    {w y : ℝ} (hw : 2 ≤ w) (hwy : w ≤ y) (hy : y ≤ z) :
    (∑ p ∈ (primes y).filter (fun p : ℕ => w ≤ (p : ℝ)), g p) ≤
      3 * (log y / log w - 1) + B / log w := by
  let S := (primes y).filter (fun p : ℕ => w ≤ (p : ℝ))
  have hp (p : ℕ) (h : p ∈ S) : 0 < 1 - g p := by
    obtain ⟨hlt, hp'⟩ := mem_prime.mp (mem_filter.mp h).1
    exact sub_pos.mpr (hg.1 p (mem_prime.mpr ⟨hlt.trans_le hy, hp'⟩)).2
  have hlw : 0 < log w := log_pos (by linarith)
  have hly : 0 < log y := log_pos (by linarith)
  have hr : 0 < log y / log w := div_pos hly hlw
  have he : 0 < 1 + B / log w := by positivity
  have hlog := log_le_log (prod_pos (s := S) (fun p h => inv_pos.mpr (hp p h)))
    (hg.2 w y hw hwy hy)
  rw [log_prod (fun p h => (inv_pos.mpr (hp p h)).ne'), log_mul (pow_ne_zero _ hr.ne') he.ne',
    log_pow] at hlog
  refine le_trans (b := ∑ p ∈ S, log (1-g p)⁻¹) (sum_le_sum fun p h => ?_) ?_
  · rw [log_inv]
    linarith only [log_le_sub_one_of_pos (hp p h)]
  · norm_num only [Nat.cast_ofNat] at hlog
    linarith only [hlog, log_le_sub_one_of_pos hr, log_le_sub_one_of_pos he]

private lemma empty_prefix (hg : OneSided B z g) (hz : 1 < z) {x : ℝ}
    (hx : x * log z ≤ log 2) : (hg.cloud hz).prefixMass x = 0 := by
  unfold Cloud.prefixMass
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨hp, hlt⟩ := mem_filter.mp hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_prime.mp hp).2.two_le
  have hlog : log p < x * log z := (div_lt_iff₀ (log_pos hz)).mp hlt
  exact ((log_le_log (by norm_num) hp2).not_gt (hlog.trans_le hx)).elim

/-- In logarithmic coordinates the left endpoint is truncated at the smallest prime. -/
private lemma band_mass (hg : OneSided B z g) (hB : 0 ≤ B) (hz : 1 < z)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    (hg.cloud hz).prefixMass b - (hg.cloud hz).prefixMass a ≤
      b * (3 * (b/a - 1) + B / max (log 2) (a * log z)) := by
  have hl := log_pos hz
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hab' := mul_le_mul_of_nonneg_right hab hl.le
  have hmax : 0 < max (log 2) (a * log z) := h₂.trans_le (le_max_left _ _)
  by_cases hsmall : b * log z ≤ log 2
  · rw [hg.empty_prefix hz hsmall, hg.empty_prefix hz (hab'.trans hsmall), sub_self]
    have hr := sub_nonneg.mpr ((one_le_div ha).mpr hab)
    exact mul_nonneg (ha.le.trans hab) (by positivity)
  let w := exp (max (log 2) (a * log z))
  let y := exp (b * log z)
  have hw : 2 ≤ w := (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mp (le_max_left _ _)
  have hwy : w ≤ y := exp_le_exp.mpr (max_le (le_of_not_ge hsmall) hab')
  have hy : y ≤ z := (le_log_iff_exp_le (zero_lt_one.trans hz)).mp
    (by simpa using mul_le_mul_of_nonneg_right hb hl.le)
  let P := fun x => (primes z).filter (fun p : ℕ => log p / log z < x)
  have hsub : P a ⊆ P b := by
    intro p hp
    obtain ⟨hpz, hlt⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpz, hlt.trans_le hab⟩
  have heq : P b \ P a = (primes y).filter (fun p : ℕ => w ≤ (p : ℝ)) := by
    ext p
    by_cases hp : p.Prime
    · have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hu : log p / log z < b ↔ (p : ℝ) < y := by
        rw [div_lt_iff₀ hl, log_lt_iff_lt_exp hp0]
      have hd : w ≤ (p : ℝ) ↔ a ≤ log p / log z := by
        rw [le_div_iff₀ hl, ← le_log_iff_exp_le hp0, max_le_iff]
        exact and_iff_right (log_le_log (by norm_num) hp2)
      simp only [P, mem_sdiff, mem_filter, mem_prime, hp, and_true, hu, hd]
      constructor
      · rintro ⟨⟨hpz, hpy⟩, h⟩
        exact ⟨hpy, le_of_not_gt fun hlt => h ⟨hpz, hlt⟩⟩
      · rintro ⟨hpy, hpa⟩
        exact ⟨⟨hpy.trans_le hy, hpy⟩, fun h => hpa.not_gt h.2⟩
    · simp [P, mem_prime, hp]
  have hs := hg.band_sum hB hw hwy hy
  rw [← heq, show log y = b * log z from log_exp _, show log w = max (log 2) (a * log z)
    from log_exp _] at hs
  have hr : b * log z / max (log 2) (a * log z) ≤ b/a := by
    rw [div_le_div_iff₀ hmax ha]
    have hb0 := ha.trans_le hab
    linarith only [mul_le_mul_of_nonneg_left (le_max_right (log 2) (a * log z)) hb0.le]
  change (∑ p ∈ P b, g p * (log p / log z)) - (∑ p ∈ P a, g p * (log p / log z)) ≤ _
  rw [← sum_sdiff_eq_sub hsub]
  calc
    _ ≤ ∑ p ∈ P b \ P a, b * g p := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpz, hlt⟩ := mem_filter.mp (mem_sdiff.mp hp).1
      rw [mul_comm b]
      exact mul_le_mul_of_nonneg_left hlt.le (hg.1 p hpz).1
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (by linarith only [hr, hs]) (ha.le.trans hab)

private lemma growth (hg : OneSided B z g) (hB : 0 ≤ B) (hz : 1 < z) :
    (hg.cloud hz).Growth (2 * (3 + B / log 2)) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have step (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hn : x * log z ≤ 2^n * log 2) :
      (hg.cloud hz).prefixMass x ≤ 2 * (3 + B / log 2) * x := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero, one_mul] at hn
      rw [hg.empty_prefix hz hn]
      positivity
    | succ n ih =>
      rcases hx.eq_or_lt with he | hx'
      · rw [← he, hg.empty_prefix hz (by simpa using h₂.le), mul_zero]
      rw [pow_succ] at hn
      have hhalf := ih (x/2) (by positivity) (by linarith) (by linarith)
      have hband := hg.band_mass hB hz (half_pos hx') (by linarith : x/2 ≤ x) hx1
      rw [show x / (x/2) = 2 by field_simp] at hband
      have hcost := div_le_div_of_nonneg_left hB h₂ (le_max_left (log 2) (x/2 * log z))
      linarith only [hhalf, hband, mul_le_mul_of_nonneg_left hcost hx]
  intro x hx
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x * log z / log 2) (by norm_num : (1 : ℝ) < 2)
  exact step n x hx.1 hx.2 ((div_lt_iff₀ h₂).mp hn).le

private lemma grid_mass (hg : OneSided B z g) (hB : 0 ≤ B) (hz : 1 < z)
    {L N j : ℝ} (hL : 6 ≤ L) (hj : L ≤ j) (hjN : j+1 ≤ N) (hzN : B*N*L ≤ log z) :
    (hg.cloud hz).prefixMass ((j+1)/N) - (hg.cloud hz).prefixMass (j/N) ≤
      (3 + 5/L)/N := by
  have hL0 : 0 < L := by linarith
  have hj0 : 0 < j := hL0.trans_le hj
  have hN0 : 0 < N := by linarith
  have hband := hg.band_mass hB hz (div_pos hj0 hN0)
    (div_le_div_of_nonneg_right (by linarith : j ≤ j+1) hN0.le) ((div_le_one hN0).mpr hjN)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hcost : B / max (log 2) (j/N * log z) ≤ 1 / (j*L) := by
    rw [div_le_div_iff₀ (h₂.trans_le (le_max_left _ _)) (by positivity), one_mul]
    refine le_trans ?_ (le_max_right _ _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hN0]
    linarith only [mul_le_mul_of_nonneg_left hzN hj0.le]
  refine hband.trans (le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_right hcost (3 * ((j+1)/N / (j/N) - 1))) (by positivity)) ?_)
  field_simp
  linarith

end OneSided

theorem one_sided_mass (B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 3 ≤ K ∧ ∀ L N : ℕ, 6 ≤ L → L < N → ∃ Z : ℝ, 2 ≤ Z ∧
      ∀ z : ℝ, Z ≤ z → ∀ g : ℕ → ℝ, OneSided B z g →
        ∃ c : Cloud, c.P = primes z ∧ c.g = g ∧
          c.t = (fun p : ℕ => Real.log p / Real.log z) ∧ c.Growth K ∧
          ∀ j : ℕ, L ≤ j → j < N →
            c.prefixMass (((j : ℝ)+1)/N) - c.prefixMass (j/N) ≤ (3+5/(L : ℝ))/N := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  refine ⟨2 * (3 + B / log 2), by linarith [div_nonneg hB h₂.le], ?_⟩
  intro L N hL _
  refine ⟨max 2 (exp (B*N*L)), le_max_left _ _, ?_⟩
  intro z hz g hg
  have hz1 : 1 < z := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ((le_max_left _ _).trans hz)
  have hzN := (le_log_iff_exp_le (zero_lt_one.trans hz1)).mpr ((le_max_right _ _).trans hz)
  refine ⟨hg.cloud hz1, rfl, rfl, rfl, hg.growth hB hz1, ?_⟩
  intro j hj hjN
  exact hg.grid_mass hB hz1 (by exact_mod_cast hL) (by exact_mod_cast hj)
    (by exact_mod_cast Nat.succ_le_of_lt hjN) hzN

end ThreeSieve
