import Weights
import Laplace

namespace ThreeSieve.Cloud
open Finset Real Filter DimensionThreeSieve
open scoped Topology

theorem laplace_eq (c : Cloud) (s : ℝ) :
    (∏ p ∈ c.P, (1 - c.g p + c.g p * exp (-s * c.t p))) =
      ∑ e ∈ c.P.powerset, atom c.P c.g e * exp (-s * shift c.t e) :=
  bernoulli_laplace_eq c.P c.g c.t (fun p hp => (c.prob p hp).2) s

theorem atom_total (c : Cloud) : (∑ e ∈ c.P.powerset, atom c.P c.g e) = 1 := by
  simpa using (c.laplace_eq 0).symm

theorem atom_support (c : Cloud) (e : Factors) (he : e ∈ c.P.powerset) :
    0 ≤ atom c.P c.g e ∧ 0 ≤ shift c.t e := by
  have hs := mem_powerset.mp he
  constructor
  · refine mul_nonneg (prod_nonneg fun p hp => sub_nonneg.mpr (c.prob p hp).2.le)
      (prod_nonneg fun p hp => ?_)
    obtain ⟨hg, hg'⟩ := c.prob p (hs hp)
    exact div_nonneg hg (sub_nonneg.mpr hg'.le)
  · exact sum_nonneg fun p hp => (c.loc p (hs hp)).1.le

theorem laplace_tendsto {ι : Type*} {l : Filter ι} {δ : ι → ℝ}
    (c : ι → Cloud) (hδ : Tendsto δ l (𝓝 0)) (hc : ∀ i, (c i).Close (δ i)) (s : ℝ) :
    Tendsto (fun i => ∑ e ∈ (c i).P.powerset,
      atom (c i).P (c i).g e * exp (-s * shift (c i).t e)) l
      (𝓝 (exp (3 * ∫ y in (0 : ℝ)..1, (exp (-s*y)-1)/y))) := by
  refine (bernoulli_laplace_tendsto (fun i => (c i).P) (fun i => (c i).g)
    (fun i => (c i).t) hδ ?_ (fun i p hp => ((c i).prob p hp).1) hc s).congr
      (fun i => (c i).laplace_eq s)
  exact fun i p hp => ⟨((c i).loc p hp).1.le, ((c i).loc p hp).2⟩

end ThreeSieve.Cloud
