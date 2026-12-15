import EnergyDiff
import AverageIntegrable

namespace ThreeSieve
open Finset MeasureTheory

private lemma energy_short (c : Cloud) (a b : ℝ) (M : Factors)
    (hz : ∀ y : ℝ, 1 < y → diff c.t M y = 0) :
    energy c a b M = ∫ y in (0 : ℝ)..1, diff c.t M y ^ 2 * profile c M a b y := by
  have htail : (∫ y in (1 : ℝ)..h, diff c.t M y ^ 2 * profile c M a b y) = 0 := by
    apply intervalIntegral.integral_zero_ae
    exact Filter.Eventually.of_forall fun y hy => by
      rw [Set.uIoc_of_le (by norm_num [h] : (1 : ℝ) ≤ h)] at hy
      simp [hz y hy.1]
  rw [energy, ← intervalIntegral.integral_add_adjacent_intervals
    (energy_integrable c M a b 0 1) (energy_integrable c M a b 1 h), htail, add_zero]

lemma energy_pair (c : Cloud) {a b : ℝ} (hs : shortOK c a b)
    {p q : ℕ} (hp : p ∈ c.P) (hq : q ∈ c.P) (hpq : p ≠ q)
    (hsum : c.t p + c.t q ≤ 1) :
    pairInt (c.t p) (c.t q) ≤ energy c a b {p,q} := by
  have hz (y : ℝ) (hy : 1 < y) : diff c.t {p,q} y = 0 := by
    rw [diff_pair c.t hpq]
    exact pairDiff_vanish (c.loc p hp).1.le (c.loc q hq).1.le (hsum.trans_lt hy)
  rw [energy_short c a b _ hz, pairInt]
  simp_rw [← diff_pair c.t hpq]
  have hw : Continuous Wlo := by unfold Wlo W; fun_prop
  refine intervalIntegral.integral_mono_on zero_le_one
    ((diff_sq_integrable c.t {p,q} 0 1).mul_continuousOn hw.continuousOn)
    (energy_integrable c {p,q} a b 0 1) fun y hy => ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hlow := (abs_le.mp (hs {p,q} (by simp [hpq]) y hy)).1
  unfold Wlo
  linarith only [hlow]

lemma energy_triple (c : Cloud) {a b : ℝ} (hs : shortOK c a b)
    {p q l : ℕ} (hp : p ∈ c.P) (hq : q ∈ c.P) (hl : l ∈ c.P)
    (hpq : p ≠ q) (hpl : p ≠ l) (hql : q ≠ l) (hsum : c.t p + c.t q + c.t l ≤ 1) :
    energy c a b {p,q,l} ≤ tripleInt (c.t p) (c.t q) (c.t l) := by
  have hz (y : ℝ) (hy : 1 < y) : diff c.t {p,q,l} y = 0 := by
    rw [diff_triple c.t hpq hpl hql]
    exact tripleDiff_vanish (c.loc p hp).1.le (c.loc q hq).1.le (c.loc l hl).1.le
      (hsum.trans_lt hy)
  rw [energy_short c a b _ hz, tripleInt]
  simp_rw [← diff_triple c.t hpq hpl hql]
  have hw : Continuous Whi := by unfold Whi W; fun_prop
  refine intervalIntegral.integral_mono_on zero_le_one
    (energy_integrable c {p,q,l} a b 0 1)
    ((diff_sq_integrable c.t {p,q,l} 0 1).mul_continuousOn hw.continuousOn) fun y hy => ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hcard : ({p,q,l} : Factors).card ≤ 3 := by
    rw [card_insert_of_notMem (by simp [hpq, hpl])]
    simp [hql]
  have hhigh := (abs_le.mp (hs {p,q,l} hcard y hy)).2
  unfold Whi
  linarith only [hhigh]

end ThreeSieve
