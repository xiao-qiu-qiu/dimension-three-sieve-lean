import CloudSieveDef
import CloudSieveAverage
import CloudSievePrimes
import PrimeMoments

namespace ThreeSieve
open Finset Filter
open scoped Topology

private lemma uniform_of_regular {B : ℝ} (hB : 3 ≤ B) (P : Cloud → Prop)
    (hp : ∀ c : ℕ → Cloud, Regular c B → ∀ᶠ n in atTop, P (c n)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : Cloud, c.Growth B → c.Close δ → P c := by
  by_contra! hbad
  let δ := fun n : ℕ => 1 / (n + 1 : ℝ)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose c hg hc hfail using fun n => hbad (δ n) (by unfold δ; positivity)
  have hreg : Regular c B := by
    refine ⟨hB, hg, fun ε hε => ?_⟩
    filter_upwards [hd.eventually (gt_mem_nhds hε)] with n hn
    exact fun x hx => (hc n x hx).trans (le_of_lt hn)
  obtain ⟨n, hn⟩ := (hp c hreg).exists
  exact hfail n hn

theorem cloud_sieve_of_energy {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < h)
    (he : ∀ B : ℝ, 3 ≤ B → ∀ c : ℕ → Cloud, Regular c B → ∀ᶠ n in atTop,
      (21 : ℝ)/10000 ≤ (c n).marked (fun M =>
        density (hitWeight (c n).g) M * energy (c n) a b M)) :
    CloudSieve (1 + 2*b) := by
  intro B hB
  obtain ⟨δ, hδ, henergy⟩ := uniform_of_regular hB
    (fun c => (21 : ℝ)/10000 ≤ c.marked (fun M =>
      density (hitWeight c.g) M * energy c a b M)) (he B hB)
  have hA : 0 < A := Real.exp_pos _
  refine ⟨δ, A / 200000000, hδ, by positivity, ?_⟩
  intro c hg hc Ω t wt hits X hw hX hrem
  have hV : 0 < V c.P c.g := prod_pos fun p hp => sub_pos.mpr (c.prob p hp).2
  have hav := cloud_average_transfer ha hab hb.le c t wt hits X hw
  have hlo := mul_le_mul_of_nonneg_left (henergy c hg hc)
    (by positivity : 0 ≤ X * V c.P c.g * (A / 2))
  linarith only [hlo, hav, hrem]

end ThreeSieve
