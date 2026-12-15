import Marks
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace ThreeSieve
open Finset MeasureTheory
noncomputable section

/-- Polynomial for the short range of the shifted density. -/
def W (y : ℝ) : ℝ :=
  (374348276 + y*(10032319 + y*(-127123457 + y*(-5633817 +
    y*(-22446885 + y*(43416440 - y*14240327)))))) / 100000000

def tol : ℝ := 6/100000

def Wlo (y : ℝ) : ℝ := W y - tol
def Whi (y : ℝ) : ℝ := W y + tol

def longCost (y : ℝ) : ℝ := (d₀ + y)^2 - 3/2

def profile (c : Cloud) (M : Factors) (a b y : ℝ) : ℝ :=
  (2/A) * (c.cdf M (b-y) - c.cdf M (a-y)) / (b-a)

def energy (c : Cloud) (a b : ℝ) (M : Factors) : ℝ :=
  ∫ y in (0 : ℝ)..h, diff c.t M y ^ 2 * profile c M a b y

end
end ThreeSieve
