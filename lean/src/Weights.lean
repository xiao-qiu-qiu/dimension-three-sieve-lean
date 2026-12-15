import Statement

namespace ThreeSieve
open Finset
noncomputable section

def h : ℝ := 539 / 200
def d₀ : ℝ := 21 / 50

def F (y : ℝ) : ℝ := if 0 < y then d₀ + y else 0

def shift (t : ℕ → ℝ) (e : Factors) : ℝ := ∑ p ∈ e, t p

def diff (t : ℕ → ℝ) (M : Factors) (y : ℝ) : ℝ :=
  ∑ e ∈ M.powerset, (-1 : ℝ) ^ e.card * F (y - shift t e)

def atom (P : Factors) (g : ℕ → ℝ) (e : Factors) : ℝ := V P g * density (odds g) e

def rowCoeff (P : Factors) (g t : ℕ → ℝ) (r : ℝ) (e : Factors) : ℝ :=
  V P g * rowSum P.powerset g (fun d => F (r - shift t d)) e

def G (P : Factors) (g t : ℕ → ℝ) (r : ℝ) (H : Factors) : ℝ :=
  indicatorSum P.powerset (rowCoeff P g t r) H

def model (P : Factors) (g t : ℕ → ℝ) (M : Factors) (r : ℝ) : ℝ :=
  ∑ e ∈ (P \ M).powerset, atom (P \ M) g e * diff t M (r - shift t e) ^ 2

def hitWeight (g : ℕ → ℝ) (p : ℕ) : ℝ := g p * (1 - g p)

/-- Positive, distinct locations in units of the logarithm of the cutoff. -/
structure Cloud where
  P : Factors
  t : ℕ → ℝ
  g : ℕ → ℝ
  loc : ∀ p ∈ P, 0 < t p ∧ t p < 1
  prob : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1
  inj : Set.InjOn t P

namespace Cloud

def prefixMass (c : Cloud) (x : ℝ) : ℝ :=
  ∑ p ∈ c.P with c.t p < x, c.g p * c.t p

def Close (c : Cloud) (δ : ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) 1, |c.prefixMass x - 3*x| ≤ δ

def Growth (c : Cloud) (B : ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) 1, c.prefixMass x ≤ B*x

def cdf (c : Cloud) (M : Factors) (x : ℝ) : ℝ :=
  ∑ e ∈ (c.P \ M).powerset with shift c.t e < x, atom (c.P \ M) c.g e

end Cloud
end
end ThreeSieve
