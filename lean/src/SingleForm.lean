import ShortPrimitive

/-! Exact homogeneous pieces. Coefficients are checked against the antiderivatives. -/

namespace ThreeSieve.Certificate
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

def singleMoment (i : ℕ) : ℝ := 3/i

def single1_0 (f : ℕ → ℝ) : ℝ :=
  (41283208929/62500000000) * f 1

def single2_0 (f : ℕ → ℝ) : ℝ :=
  (790555632279/500000000000) * f 2

def single3_0 (f : ℕ → ℝ) : ℝ :=
  (-1906734954637/750000000000) * f 3

def single4_0 (f : ℕ → ℝ) : ℝ :=
  (-294524570497/1000000000000) * f 4

def single5_0 (f : ℕ → ℝ) : ℝ :=
  (114085401809/750000000000) * f 5

def single6_0 (f : ℕ → ℝ) : ℝ :=
  (-698317907/50000000000) * f 6

def single7_0 (f : ℕ → ℝ) : ℝ :=
  (107341424793/1750000000000) * f 7

def single8_0 (f : ℕ → ℝ) : ℝ :=
  (-1982551601/60000000000) * f 8

def single9_0 (f : ℕ → ℝ) : ℝ :=
  (14240327/3150000000) * f 9

def singleForm (f : ℕ → ℝ) : ℝ :=
  single1_0 f +
  single2_0 f +
  single3_0 f +
  single4_0 f +
  single5_0 f +
  single6_0 f +
  single7_0 f +
  single8_0 f +
  single9_0 f

theorem single_identity (u : ℝ) :
    singleInt u = singleForm (fun i => u^i) := by
  rw [single_eval]
  unfold squarePrim ant0 ant1 ant2 d₀ tol
  unfold singleForm single1_0 single2_0 single3_0 single4_0 single5_0 single6_0 single7_0 single8_0 single9_0
  ring

end
end ThreeSieve.Certificate
