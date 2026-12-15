import SingleLimit
import PairLimit
import TripleLimit
import Price
import Cross
import Overlap
import EnergyBound

namespace ThreeSieve.Certificate
open Finset Filter
open scoped Topology

private lemma nn (c : Cloud) {x : ℝ} {p : ℕ} (hp : p ∈ c.below x) :
    0 ≤ hitWeight c.g p :=
  let h := c.prob p (mem_filter.mp hp).1
  mul_nonneg h.1 (sub_nonneg.mpr h.2.le)

theorem pair_eq (c : Cloud) : c.pairs pairInt = c.pairs pairPoly := by
  unfold Cloud.pairs Cloud.sumTo
  refine sum_congr rfl fun p _ => congrArg (hitWeight c.g p * ·)
    (congrArg (pairCost (c.t p) * ·) ?_)
  refine sum_congr rfl fun q hq => congrArg (hitWeight c.g q * ·) ?_
  obtain ⟨hq, hqe⟩ := mem_filter.mp hq
  obtain ⟨he, _, hsum⟩ := Cloud.edge_bounds (c.t p)
  have hpos := (c.loc q hq).1
  exact pair_block hpos (hqe.trans_le he) (by linarith)

theorem triple_le (c : Cloud) :
    c.triples tripleInt ≤ c.triples triplePoly + 1323/1000 * c.triples cross := by
  let seq := fun _ : ℕ => c
  have hlin := triple_linear seq
  have he := hlin.1 0 triplePoly ((1323/1000 : ℝ) • cross)
  rw [hlin.2 0 (1323/1000) cross] at he
  change c.triples _ = c.triples triplePoly + 1323/1000 * c.triples cross at he
  rw [← he]
  unfold Cloud.triples Cloud.sumTo
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (nn c hp)
  have hc : 0 ≤ tripleCost (c.t p) := by unfold tripleCost; split <;> norm_num
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun q hq =>
    mul_le_mul_of_nonneg_left (sum_le_sum fun l hl =>
      mul_le_mul_of_nonneg_left ?_ (nn c hl)) (nn c hq)) hc
  obtain ⟨he', _, hsum⟩ := Cloud.edge_bounds (c.t p)
  have hv := (mem_filter.mp hq).2
  have hlv := (mem_filter.mp hl).2
  exact triple_block whi_upper (c.loc l (mem_filter.mp hl).1).1 hlv
    (hv.trans_le he') (by linarith)

variable {c : ℕ → Cloud} {B : ℝ}

private theorem single_with_mass (hc : Regular c B) (J : ℝ) :
    Tendsto (fun n => (c n).sumTo 1 (fun u => u^2 * J + singleInt u)) atTop
      (𝓝 ((3/2)*J + singleForm singleMoment)) := by
  have ht := (power_one hc 2 (by decide)).mul_const J
  norm_num only [Nat.cast_ofNat] at ht
  refine (ht.add (single_limit hc)).congr' (Eventually.of_forall fun n => ?_)
  simp only [Cloud.sumTo, mul_add, sum_add_distrib, sum_mul, mul_assoc]

/-- The same window works for every regular sequence, with no prescribed
rate of convergence in the local density hypothesis. -/
theorem eventual_positive (hc : Regular c B) {a b J δ : ℝ} (hd : 0 < δ)
    (hw : ∀ d : Cloud, d.Close δ → shortOK d a b ∧ massOK d a b J ∧
      110298/100000 + (3/2)*J ≤ energy d a b ∅) :
    ∀ᶠ n in atTop, (21 : ℝ)/10000 ≤ (c n).marked (fun M =>
      density (hitWeight (c n).g) M * energy (c n) a b M) := by
  have ht := ((((single_with_mass hc J).const_sub (110298/100000 + (3/2)*J)).add
    (pair_limit hc)).sub (triple_limit hc)).sub_const ((1323/1000)*(23/1000))
  have hpos := ht.eventually (lt_mem_nhds (a := (21:ℝ)/10000) (by linarith only [positive]))
  filter_upwards [hc.2.2 δ hd, hc.cross_bound, hpos] with n hn hx ht'
  obtain ⟨hs, hm, h0⟩ := hw _ hn
  refine le_trans ?_ (energy_bound (c n) hs hm)
  rw [pair_eq]
  change (21:ℝ)/10000 < _ at ht'
  linarith only [ht', hx, h0, triple_le (c n)]

end ThreeSieve.Certificate
