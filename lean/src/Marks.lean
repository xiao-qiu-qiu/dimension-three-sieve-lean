import Weights

namespace ThreeSieve
open Finset
noncomputable section

def edge (u : ℝ) : ℝ :=
  if u < 1/3 then u else min u (1-u) / 2

def pairCost (u : ℝ) : ℝ := if u < 1/3 then 78/420 else 2/12

def tripleCost (u : ℝ) : ℝ := if u < 1/3 then 6/420 else 2/132

namespace Cloud

def below (c : Cloud) (b : ℝ) : Factors := c.P.filter fun p => c.t p < b

def marked (c : Cloud) (f : Factors → ℝ) : ℝ :=
  f ∅ - (∑ p ∈ c.P, f {p}) +
    (∑ p ∈ c.P, pairCost (c.t p) * ∑ q ∈ c.below (edge (c.t p)), f {p,q}) -
    (∑ p ∈ c.P, tripleCost (c.t p) * ∑ q ∈ c.below (edge (c.t p)),
      ∑ l ∈ c.below (c.t q), f {p,q,l})

def minorant (c : Cloud) (H : Factors) : ℝ :=
  c.marked fun M => if M ⊆ H then 1 else 0

def allowed (c : Cloud) (M : Factors) : Prop :=
  M ⊆ c.P ∧ M.card ≤ 3 ∧ shift c.t M ≤ 1

end Cloud
end
end ThreeSieve
