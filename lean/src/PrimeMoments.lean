import Marks
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ThreeSieve
open Finset Filter
open scoped Topology
noncomputable section

def Regular (c : ℕ → Cloud) (B : ℝ) : Prop :=
  3 ≤ B ∧ (∀ i, (c i).Growth B) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, (c i).Close ε

def Cloud.sumTo (c : Cloud) (x : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ c.below x, hitWeight c.g p * f (c.t p)

def Cloud.pairs (c : Cloud) (f : ℝ → ℝ → ℝ) : ℝ :=
  c.sumTo 1 fun u => pairCost u * c.sumTo (edge u) (f u)

def Cloud.triples (c : Cloud) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  c.sumTo 1 fun u => tripleCost u * c.sumTo (edge u) fun v => c.sumTo v (f u v)

def cross (u v l : ℝ) : ℝ := max 0 (v+l-u)

def H (i : ℕ) : ℝ := if i = 0 then Real.log 2 else (1 - (1/2:ℝ)^i) / i

def outerMoment (i m : ℕ) : ℝ :=
  (1/2:ℝ)^m * (((1/2:ℝ)^(i+m) - (1/3:ℝ)^(i+m))/(i+m:ℝ) +
    ∑ j ∈ range (m+1), (-1:ℝ)^j * m.choose j * H (i+j))

def innerMoment (i m : ℕ) : ℝ := (1/3:ℝ)^(i+m)/(i+m:ℝ)

def pairMoment (i j : ℕ) : ℝ :=
  (9/j : ℝ) * (78/420 * innerMoment i j + 2/12 * outerMoment i j)

def tripleMoment (i j l : ℕ) : ℝ :=
  (27/l/(j+l:ℝ)) * (6/420 * innerMoment i (j+l) + 2/132 * outerMoment i (j+l))

end
end ThreeSieve
