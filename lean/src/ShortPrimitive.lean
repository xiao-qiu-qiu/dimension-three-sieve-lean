import Block
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace ThreeSieve
open MeasureTheory
noncomputable section
set_option maxHeartbeats 2000000

private theorem polyStep {x b : ℝ} {f : ℝ → ℝ} (a : ℝ) (hf : HasDerivAt f b x) :
    HasDerivAt (fun z => a + z * f z) (0 + (1 * f x + x * b)) x :=
  (hasDerivAt_const x a).add ((hasDerivAt_id' x).mul hf)

def ant0 (x : ℝ) : ℝ := (0 + x * ((93587069/25000000) + x *
    ((10032319/200000000) + x * ((-127123457/300000000) + x * ((-5633817/400000000) + x *
    ((-4489377/100000000) + x * ((1085411/15000000) + x * (-14240327/700000000))))))))

theorem ant0_deriv (x : ℝ) : HasDerivAt ant0 (x^0*W x) x := by
  unfold ant0 W
  convert (polyStep 0
    (polyStep (93587069/25000000)
    (polyStep (10032319/200000000)
    (polyStep (-127123457/300000000)
    (polyStep (-5633817/400000000)
    (polyStep (-4489377/100000000)
    (polyStep (1085411/15000000)
    (hasDerivAt_const x ((-14240327/700000000) : ℝ))))))))) using 1
  ring

def ant1 (x : ℝ) : ℝ :=
    (0 + x * (0 + x * ((93587069/50000000) + x *
    ((10032319/300000000) + x * ((-127123457/400000000) + x * ((-5633817/500000000) + x *
    ((-1496459/40000000) + x * ((1085411/17500000) + x * (-14240327/800000000)))))))))

theorem ant1_deriv (x : ℝ) : HasDerivAt ant1 (x^1*W x) x := by
  unfold ant1 W
  convert (polyStep 0
    (polyStep 0
    (polyStep (93587069/50000000)
    (polyStep (10032319/300000000)
    (polyStep (-127123457/400000000)
    (polyStep (-5633817/500000000)
    (polyStep (-1496459/40000000)
    (polyStep (1085411/17500000)
    (hasDerivAt_const x ((-14240327/800000000) : ℝ)))))))))) using 1
  ring

def ant2 (x : ℝ) : ℝ := (0 + x *
    (0 + x * (0 + x * ((93587069/75000000) + x *
    ((10032319/400000000) + x * ((-127123457/500000000) + x * ((-1877939/200000000) + x *
    ((-4489377/140000000) + x * ((1085411/20000000) + x * (-14240327/900000000))))))))))

theorem ant2_deriv (x : ℝ) : HasDerivAt ant2 (x^2*W x) x := by
  unfold ant2 W
  convert (polyStep 0
    (polyStep 0
    (polyStep 0
    (polyStep (93587069/75000000)
    (polyStep (10032319/400000000)
    (polyStep (-127123457/500000000)
    (polyStep (-1877939/200000000)
    (polyStep (-4489377/140000000)
    (polyStep (1085411/20000000)
    (hasDerivAt_const x ((-14240327/900000000) : ℝ))))))))))) using 1
  ring

private theorem whi0 (x : ℝ) (hl : 0 ≤ x) (hr : x ≤ (1/4)) :
    Whi x ≤ 15/4 := by
  have hu := sub_nonneg.mpr hl
  have hv := sub_nonneg.mpr hr
  have he : 15/4 - Whi x =
      (10331584/390625) * (x - 0)^0 * ((1/4) - x)^6 +
      (21860228/390625) * (x - 0)^1 * ((1/4) - x)^5 +
      (81450837/390625) * (x - 0)^2 * ((1/4) - x)^4 +
      (1260964809/1562500) * (x - 0)^3 * ((1/4) - x)^3 +
      (8352800561/6250000) * (x - 0)^4 * ((1/4) - x)^2 +
      (752379587/781250) * (x - 0)^5 * ((1/4) - x)^1 +
      (5095136971/20000000) * (x - 0)^6 * ((1/4) - x)^0 := by
        unfold Whi W tol
        ring
  rw [← sub_nonneg, he]
  positivity

private theorem whi1 (x : ℝ) (hl : (1/4) ≤ x) (hr : x ≤ (1/2)) :
    Whi x ≤ 15/4 := by
  have hu := sub_nonneg.mpr hl
  have hv := sub_nonneg.mpr hr
  have he : 15/4 - Whi x =
      (5095136971/20000000) * (x - (1/4))^0 * ((1/2) - x)^6 +
      (52350907781/25000000) * (x - (1/4))^1 * ((1/2) - x)^5 +
      (174785007229/25000000) * (x - (1/4))^2 * ((1/2) - x)^4 +
      (37886962981/3125000) * (x - (1/4))^3 * ((1/2) - x)^3 +
      (14423921717/1250000) * (x - (1/4))^4 * ((1/2) - x)^2 +
      (1790583981/312500) * (x - (1/4))^5 * ((1/2) - x)^1 +
      (1816532963/1562500) * (x - (1/4))^6 * ((1/2) - x)^0 := by
        unfold Whi W tol
        ring
  rw [← sub_nonneg, he]
  positivity

private theorem whi2 (x : ℝ) (hl : (1/2) ≤ x) (hr : x ≤ 1) :
    Whi x ≤ 15/4 := by
  have hu := sub_nonneg.mpr hl
  have hv := sub_nonneg.mpr hr
  have he : 15/4 - Whi x =
      (1816532963/100000000) * (x - (1/2))^0 * (1 - x)^6 +
      (3697938381/25000000) * (x - (1/2))^1 * (1 - x)^5 +
      (304774759/625000) * (x - (1/2))^2 * (1 - x)^4 +
      (10411208527/12500000) * (x - (1/2))^3 * (1 - x)^3 +
      (4864000303/6250000) * (x - (1/2))^4 * (1 - x)^2 +
      (147554258/390625) * (x - (1/2))^5 * (1 - x)^1 +
      (116641451/1562500) * (x - (1/2))^6 * (1 - x)^0 := by
        unfold Whi W tol
        ring
  rw [← sub_nonneg, he]
  positivity

theorem whi_upper (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : Whi x ≤ 15/4 := by
  rcases le_total x ((1/4) : ℝ) with he | hx0
  · exact whi0 x hx.1 he
  rcases le_total x ((1/2) : ℝ) with he | hx1
  · exact whi1 x hx0 he
  exact whi2 x hx1 hx.2

def scalarPrim (e x : ℝ) := ant0 x + e*x

def squarePrim (e z x : ℝ) :=
  ant2 x + (2*z)*ant1 x + z^2*ant0 x + (e/3)*(x+z)^3

theorem scalarPrim_deriv (e x : ℝ) : HasDerivAt (scalarPrim e) (W x+e) x := by
  unfold scalarPrim
  convert (ant0_deriv x).add ((hasDerivAt_id' x).const_mul e) using 1
  ring

theorem squarePrim_deriv (e z x : ℝ) :
    HasDerivAt (squarePrim e z) ((x+z)^2*(W x+e)) x := by
  unfold squarePrim
  convert (((ant2_deriv x).add ((ant1_deriv x).const_mul (2*z))).add
    ((ant0_deriv x).const_mul (z^2))).add
      ((((hasDerivAt_id' x).add_const z).pow 3).const_mul (e/3)) using 1
  norm_num
  ring

theorem square_eval (a b e t : ℝ) :
    (∫ y in a..b, (d₀+y-t)^2 * (W y+e)) =
      squarePrim e (d₀-t) b - squarePrim e (d₀-t) a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    rw [show d₀+x-t = x+(d₀-t) by ring]
    exact squarePrim_deriv e (d₀-t) x
  · exact Continuous.intervalIntegrable (by unfold W; fun_prop) _ _

theorem block_eval (e a v l : ℝ) :
    block e a v l =
      (squarePrim e (d₀-a) (a+l) - squarePrim e (d₀-a) a) +
      l^2 * (scalarPrim e (a+v) - scalarPrim e (a+l)) +
      (squarePrim e (d₀-(a+v+l)) (a+v+l) - squarePrim e (d₀-(a+v+l)) (a+v)) := by
  unfold block
  rw [square_eval, square_eval, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => scalarPrim_deriv e x)
      (Continuous.intervalIntegrable (by unfold W; fun_prop) _ _)]

theorem single_eval (u : ℝ) : singleInt u =
    squarePrim 0 d₀ u - squarePrim 0 d₀ 0 - u^2*(ant0 u - ant0 0) +
      tol * ((d₀+1)^2+1) * u := by
  have he (x : ℝ) : HasDerivAt (fun y => squarePrim 0 d₀ y - (u^2)*ant0 y)
      (((d₀+x)^2 - u^2) * W x) x := by
    convert (squarePrim_deriv 0 d₀ x).sub ((ant0_deriv x).const_mul (u^2)) using 1
    ring
  rw [singleInt, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => he x)
    (Continuous.intervalIntegrable (by unfold W; fun_prop) _ _)]
  ring

end
end ThreeSieve
