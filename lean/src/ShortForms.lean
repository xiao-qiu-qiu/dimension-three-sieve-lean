import Profile
import PrimeMoments

namespace ThreeSieve
open MeasureTheory
noncomputable section

def pairDiff (u v y : ℝ) : ℝ :=
  F y - F (y-u) - F (y-v) + F (y-(u+v))

def tripleDiff (u v l y : ℝ) : ℝ :=
  F y - F (y-u) - F (y-v) - F (y-l) + F (y-(u+v)) + F (y-(u+l)) +
    F (y-(v+l)) - F (y-(u+v+l))

def pairInt (u v : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..1, pairDiff u v y ^ 2 * Wlo y

def tripleInt (u v l : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..1, tripleDiff u v l y ^ 2 * Whi y

def singleInt (u : ℝ) : ℝ :=
  (∫ y in (0:ℝ)..u, ((d₀+y)^2 - u^2)*W y) + tol * ((d₀+1)^2+1) * u

def shortOK (c : Cloud) (a b : ℝ) : Prop :=
  ∀ M : Factors, M.card ≤ 3 → ∀ y ∈ Set.Icc (0:ℝ) 1,
    |profile c M a b y - W y| ≤ tol

def massOK (c : Cloud) (a b J : ℝ) : Prop :=
  ∀ M : Factors, M.card ≤ 3 → (∫ y in (0:ℝ)..h, profile c M a b y) ≤ J

end
end ThreeSieve
