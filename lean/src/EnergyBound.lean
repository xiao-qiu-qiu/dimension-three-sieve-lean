import EnergySingle
import EnergyCompare
import MinorantOrder

namespace ThreeSieve
open Finset

private lemma hit_nonneg (c : Cloud) {p : ℕ} (hp : p ∈ c.P) : 0 ≤ hitWeight c.g p :=
  mul_nonneg (c.prob p hp).1 (sub_nonneg.mpr (c.prob p hp).2.le)

private lemma pair_sum_le (c : Cloud) {a b : ℝ} (hs : shortOK c a b) :
    c.pairs pairInt ≤ ∑ p ∈ c.P, pairCost (c.t p) * ∑ q ∈ c.below (edge (c.t p)),
      density (hitWeight c.g) {p,q} * energy c a b {p,q} := by
  have hall : c.below 1 = c.P := filter_true_of_mem fun p hp => (c.loc p hp).2
  simp only [Cloud.pairs, Cloud.sumTo, hall, mul_sum]
  refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
  obtain ⟨hq, hqe⟩ := mem_filter.mp hq
  obtain ⟨he, _, hsum⟩ := Cloud.edge_bounds (c.t p)
  have hpq := (c.inj.ne_iff hp hq).mp (hqe.trans_le he).ne'
  have htot : c.t p + c.t q ≤ 1 := by linarith [(c.loc q hq).1]
  have hc : 0 ≤ pairCost (c.t p) := by unfold pairCost; split <;> norm_num
  rw [density, prod_pair hpq, mul_left_comm (hitWeight c.g p) (pairCost _), ← mul_assoc
    (hitWeight c.g p)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (energy_pair c hs hp hq hpq htot) (mul_nonneg (hit_nonneg c hp) (hit_nonneg c hq))) hc

private lemma triple_sum_le (c : Cloud) {a b : ℝ} (hs : shortOK c a b) :
    (∑ p ∈ c.P, tripleCost (c.t p) * ∑ q ∈ c.below (edge (c.t p)),
      ∑ l ∈ c.below (c.t q), density (hitWeight c.g) {p,q,l} * energy c a b {p,q,l}) ≤
      c.triples tripleInt := by
  have hall : c.below 1 = c.P := filter_true_of_mem fun p hp => (c.loc p hp).2
  simp only [Cloud.triples, Cloud.sumTo, hall, mul_sum]
  refine sum_le_sum fun p hp => sum_le_sum fun q hq => sum_le_sum fun l hl => ?_
  obtain ⟨hq, hqe⟩ := mem_filter.mp hq
  obtain ⟨hl, hlq⟩ := mem_filter.mp hl
  obtain ⟨he, _, hsum⟩ := Cloud.edge_bounds (c.t p)
  have hpq := (c.inj.ne_iff hp hq).mp (hqe.trans_le he).ne'
  have hpl := (c.inj.ne_iff hp hl).mp (hlq.trans (hqe.trans_le he)).ne'
  have hql := (c.inj.ne_iff hq hl).mp hlq.ne'
  have htot : c.t p + c.t q + c.t l ≤ 1 := by linarith
  have hc : 0 ≤ tripleCost (c.t p) := by unfold tripleCost; split <;> norm_num
  rw [density, prod_insert (by simp [hpq, hpl]), prod_pair hql,
    mul_left_comm (hitWeight c.g p) (tripleCost _), mul_assoc (hitWeight c.g p),
    mul_assoc (hitWeight c.g q)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hit_nonneg c hl))
      (hit_nonneg c hq)) (hit_nonneg c hp)) hc
  exact energy_triple c hs hp hq hl hpq hpl hql htot

theorem energy_bound (c : Cloud) {a b J : ℝ} (hs : shortOK c a b) (hm : massOK c a b J) :
    energy c a b ∅ - c.sumTo 1 (fun u => u^2 * J + singleInt u) +
      c.pairs pairInt - c.triples tripleInt ≤
    c.marked (fun M => density (hitWeight c.g) M * energy c a b M) := by
  rw [Cloud.marked, show density (hitWeight c.g) ∅ = 1 from prod_empty, one_mul]
  refine sub_le_sub (add_le_add (sub_le_sub le_rfl ?_) (pair_sum_le c hs)) (triple_sum_le c hs)
  have hall : c.below 1 = c.P := filter_true_of_mem fun p hp => (c.loc p hp).2
  rw [Cloud.sumTo, hall]
  refine sum_le_sum fun p hp => ?_
  rw [density, prod_singleton]
  exact mul_le_mul_of_nonneg_left (energy_single c hs hm hp) (hit_nonneg c hp)

end ThreeSieve
