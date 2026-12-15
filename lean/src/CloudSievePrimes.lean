import CloudSieveDef
import Mathlib.Algebra.BigOperators.Field

namespace ThreeSieve
open Finset Real
noncomputable section

private lemma prime_mem_iff {p : ℕ} {z : ℝ} :
    p ∈ primes z ↔ (p : ℝ) < z ∧ p.Prime := by
  simp only [primes, mem_filter, mem_range, Nat.lt_ceil]

private lemma prime_pos {p : ℕ} {z : ℝ} (hp : p ∈ primes z) : (0 : ℝ) < p :=
  Nat.cast_pos.mpr (prime_mem_iff.mp hp).2.pos

private lemma coord_lt {z y : ℝ} (hz : 1 < z) (hy : 0 < y) (x : ℝ) :
    log y / log z < x ↔ y < z ^ x := by
  rw [div_lt_iff₀ (log_pos hz), ← log_lt_log_iff hy (rpow_pos_of_pos (zero_lt_one.trans hz) x),
    log_rpow (zero_lt_one.trans hz)]

private def primeCloud {B z : ℝ} {g : ℕ → ℝ} (hB : 2 ≤ B) (hz : 1 < z)
    (hg : Balanced B z g) : Cloud where
  P := primes z
  t p := log p / log z
  g := g
  loc p hp := by
    obtain ⟨hlt, hp'⟩ := prime_mem_iff.mp hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
    exact ⟨div_pos (log_pos hp1) (log_pos hz),
      (div_lt_one (log_pos hz)).mpr (log_lt_log (prime_pos hp) hlt)⟩
  prob p hp := by
    have hB0 : 0 < B := by linarith
    exact ⟨(hg.1 p hp).1, lt_of_le_of_lt ((hg.1 p hp).2.trans (min_le_right _ _))
      (sub_lt_self _ (by positivity))⟩
  inj := by
    intro p hp q hq heq
    have he : log p = log q := (div_left_inj₀ (log_pos hz).ne').mp heq
    exact Nat.cast_injective (R := ℝ) (log_injOn_pos (prime_pos hp) (prime_pos hq) he)

private lemma prefix_eq {B z : ℝ} {g : ℕ → ℝ} (hB : 2 ≤ B) (hz : 1 < z)
    (hg : Balanced B z g) {x : ℝ} (hx : x ≤ 1) :
    (primeCloud hB hz hg).prefixMass x =
      (∑ p ∈ primes (z ^ x), g p * log p) / log z := by
  have heq : (primes z).filter (fun p : ℕ => log p / log z < x) = primes (z ^ x) := by
    ext p
    rw [mem_filter]
    constructor
    · rintro ⟨hp, ht⟩
      exact prime_mem_iff.mpr ⟨(coord_lt hz (prime_pos hp) x).mp ht, (prime_mem_iff.mp hp).2⟩
    · intro hp
      obtain ⟨hlt, hp'⟩ := prime_mem_iff.mp hp
      exact ⟨prime_mem_iff.mpr ⟨hlt.trans_le (rpow_le_self_of_one_le hz.le hx), hp'⟩,
        (coord_lt hz (prime_pos hp) x).mpr hlt⟩
  rw [sum_div]
  simp only [mul_div_assoc]
  exact congrArg (fun S : Factors => ∑ p ∈ S, g p * (log p / log z)) heq

private lemma prime_estimates {B z δ : ℝ} {g : ℕ → ℝ} (hB : 2 ≤ B) (hz : 1 < z)
    (hg : Balanced B z g) (hd : max B (3 * log 2) ≤ δ * log z) :
    (primeCloud hB hz hg).Growth (3 + B / log 2) ∧ (primeCloud hB hz hg).Close δ := by
  have hl := log_pos hz
  have hl₂ : 0 < log 2 := log_pos (by norm_num)
  have hB0 : 0 < B := by linarith
  suffices ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (primeCloud hB hz hg).prefixMass x ≤ (3 + B / log 2) * x ∧
      |(primeCloud hB hz hg).prefixMass x - 3*x| ≤ δ from
    ⟨fun x hx => (this x hx).1, fun x hx => (this x hx).2⟩
  intro x hx
  rw [prefix_eq hB hz hg hx.2]
  have hx0 := hx.1
  have hz0 := zero_lt_one.trans hz
  by_cases hu : 2 ≤ z ^ x
  · have hm := hg.2 _ hu (rpow_le_self_of_one_le hz.le hx.2)
    have hu' := log_le_log (by norm_num : (0 : ℝ) < 2) hu
    rw [log_rpow hz0] at hm hu'
    constructor
    · have hcost := mul_le_mul_of_nonneg_left hu' (div_nonneg hB0.le hl₂.le)
      rw [div_mul_cancel₀ _ hl₂.ne'] at hcost
      rw [div_le_iff₀ hl]
      linarith only [hcost, (abs_le.mp hm).2]
    · have heq (u : ℝ) : u / log z - 3*x = (u - 3*(x*log z)) / log z := by
        field_simp
      rw [heq, abs_div, abs_of_pos hl, div_le_iff₀ hl]
      exact hm.trans ((le_max_left _ _).trans hd)
  · have hempty : primes (z ^ x) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      obtain ⟨hlt, hp'⟩ := prime_mem_iff.mp hp
      exact hu ((show (2 : ℝ) ≤ p by exact_mod_cast hp'.two_le).trans hlt.le)
    rw [hempty, sum_empty, zero_div, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have hu' := log_le_log (rpow_pos_of_pos hz0 x) (le_of_not_ge hu)
    rw [log_rpow hz0] at hu'
    refine ⟨by positivity, (mul_le_mul_iff_left₀ hl).mp ?_⟩
    linarith only [hu', (le_max_right _ _).trans hd]

lemma prime_moduli {z : ℝ} (hz : 1 < z) (s : ℝ) :
    ((primes z).powerset.filter fun e => shift (fun p => log p / log z) e < s) =
      moduli (primes z) (z ^ s) := by
  refine filter_congr fun e he => ?_
  have hp (p : ℕ) (h : p ∈ e) := prime_pos (mem_powerset.mp he h)
  rw [shift, ← sum_div, ← log_prod (fun p h => (hp p h).ne'), coord_lt hz (prod_pos hp)]

theorem lower_of_cloud {s : ℝ} (hc : CloudSieve s) : LowerSieve s (1/10000) := by
  intro B hB ε hε
  have hB0 : 0 < B := by linarith
  have hl₂ : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨δ, η, hδ, hη, sieve⟩ := hc (3 + B / log 2) (le_add_of_nonneg_right (by positivity))
  refine ⟨max 2 (exp (max B (3 * log 2) / δ)), η, hη, ?_⟩
  intro z hZ g hg Ω t wt hits X hw hX hrem
  obtain ⟨hz2, hcut⟩ := max_le_iff.mp hZ
  have hz : 1 < z := by linarith
  have hd := (le_log_iff_exp_le (zero_lt_one.trans hz)).mpr hcut
  rw [div_le_iff₀ hδ, mul_comm (log z) δ] at hd
  obtain ⟨hgrowth, hclose⟩ := prime_estimates hB hz hg hd
  have hV : 0 < V (primes z) g := prod_pos fun p hp =>
    sub_pos.mpr ((primeCloud hB hz hg).prob p hp).2
  have hA : 0 < A := exp_pos _
  rw [← prime_moduli hz s] at hrem
  refine le_trans ?_ (sieve _ hgrowth hclose Ω t wt hits X hw hX hrem)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_self _ hε.le) hA.le) hX.le) hV.le

end
end ThreeSieve
