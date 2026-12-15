import Average
import Transfer

namespace ThreeSieve
open Finset MeasureTheory
noncomputable section

private def markCoeff (c : Cloud) (M : Factors) : ℝ :=
  c.marked fun N => if N = M then 1 else 0

private lemma marked_expansion (c : Cloud) (f : Factors → ℝ) :
    c.marked f = ∑ M ∈ c.P.powerset, f M * markCoeff c M := by
  unfold markCoeff
  rw [← c.marked_linear_combination c.P.powerset f
    (fun M N => if N = M then (1 : ℝ) else 0)]
  exact c.marked_congr fun N hN => by simp [mem_powerset.mpr hN.1]

/-- Average the finite transfer before using the lower bound on the marked energy. -/
theorem cloud_average_transfer {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ h)
    (c : Cloud) {Ω : Type} (s : Finset Ω) (wt : Ω → ℝ) (hits : Ω → Factors)
    (X : ℝ) (hw : ∀ x ∈ s, 0 ≤ wt x) :
    X * V c.P c.g * (A / 2) *
      c.marked (fun M => density (hitWeight c.g) M * energy c a b M) ≤
    10 * survivors s wt hits c.P +
      10000 * remainder (c.P.powerset.filter fun e => shift c.t e < 1 + 2*b)
        (fun e => intersectionMass s wt hits e - X * density c.g e) := by
  let K := 10 * survivors s wt hits c.P +
    10000 * remainder (c.P.powerset.filter fun e => shift c.t e < 1 + 2*b)
      (fun e => intersectionMass s wt hits e - X * density c.g e)
  let w := fun M => X * V c.P c.g * density (hitWeight c.g) M * markCoeff c M
  let f := fun M r => w M * model c.P c.g c.t M r
  have hi (M : Factors) : IntervalIntegrable (f M) volume a b :=
    (model_integrable c M a b).const_mul _
  have hs : IntervalIntegrable (fun r => ∑ M ∈ c.P.powerset, f M r) volume a b :=
    intervalIntegrable_iff.mpr (integrable_finsetSum _ fun M _ => (hi M).def')
  have hpoint (r : ℝ) (hr : r ∈ Set.Icc a b) : (∑ M ∈ c.P.powerset, f M r) ≤ K := by
    refine le_trans (le_of_eq ?_) (cloud_transfer c s wt hits X hw hr.2 hb)
    rw [marked_expansion, mul_sum]
    refine sum_congr rfl fun M _ => ?_
    unfold f w
    ring
  have hav := intervalIntegral.integral_mono_on hab.le hs intervalIntegrable_const hpoint
  rw [intervalIntegral.integral_finsetSum (fun M _ => hi M), intervalIntegral.integral_const,
    smul_eq_mul] at hav
  refine (mul_le_mul_iff_right₀ (sub_pos.mpr hab)).mp (le_trans (le_of_eq ?_) hav)
  rw [marked_expansion, mul_sum, mul_sum]
  refine sum_congr rfl fun M hM => ?_
  unfold f w
  rw [intervalIntegral.integral_const_mul, model_average c M (mem_powerset.mp hM) ha hab hb]
  ring

end
end ThreeSieve
