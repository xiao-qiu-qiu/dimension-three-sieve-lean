import DensityError
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace ThreeSieve.Density
open MeasureTheory Set
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 2048

private theorem primStep {x b : ℝ} {f : ℝ → ℝ} (a : ℝ) (hf : HasDerivAt f b x) :
    HasDerivAt (fun z => a + z * f z) (0 + (1 * f x + x * b)) x :=
  (hasDerivAt_const x a).add ((hasDerivAt_id' x).mul hf)

private theorem long_bound_on {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (ha : 0 ≤ a) (hb : b ≤ h) (hf : Continuous f) (hg : Continuous g)
    (herr : ∀ y ∈ Icc a b, |f y - g y| ≤ 1/1000000) :
    (∫ y in a..b, longCost y * g y) - (b-a)*(12/1000000) ≤
      ∫ y in a..b, longCost y * f y := by
  have hc : Continuous longCost := by unfold longCost; fun_prop
  have hi : (∫ _y in a..b, (12/1000000:ℝ)) = (b-a)*(12/1000000) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hg' : IntervalIntegrable (fun y => longCost y * g y) volume a b :=
    (hc.mul hg).intervalIntegrable _ _
  have hf' : IntervalIntegrable (fun y => longCost y * f y) volume a b :=
    (hc.mul hf).intervalIntegrable _ _
  rw [← hi, ← intervalIntegral.integral_sub hg'
    intervalIntegrable_const]
  apply intervalIntegral.integral_mono_on hab (hg'.sub intervalIntegrable_const) hf'
  intro y hy
  have h₀ := ha.trans hy.1
  have h₁ := hy.2.trans hb
  have hc' : |longCost y| ≤ 12 := by
    unfold longCost d₀
    unfold h at h₁
    rw [abs_le]
    constructor <;> nlinarith
  have he := mul_le_mul hc' (herr y hy) (abs_nonneg _) (by norm_num)
  rw [← abs_mul, abs_le] at he
  linarith only [he.1]

private def prim0 (y : ℝ) :=
    (0 + y * ((-961333989/100000000) + y * ((2647029/400000) + y *
    ((56473/120000) + y * ((-91/80) + y * (1/5))))))

private theorem long0 {μ : Measure ℝ} (hm : Law μ) :
    (165229/120000) - ((539/200)-(339/200))*(12/1000000) ≤
      ∫ y in (339/200)..(539/200), longCost y * w μ (h-y) := by
  let g := fun y : ℝ => (h-y)^2
  have hg : Continuous g := by unfold g ; fun_prop
  have hc : Continuous longCost := by unfold longCost; fun_prop
  have he (x : ℝ) : HasDerivAt prim0 (longCost x * g x) x := by
    unfold prim0 longCost d₀ g h
    convert (primStep 0
    (primStep (-961333989/100000000)
    (primStep (2647029/400000)
    (primStep (56473/120000)
    (primStep (-91/80)
    (hasDerivAt_const x ((1/5) : ℝ))))))) using 1
    ring
  have hi : (∫ y in (339/200)..(539/200), longCost y * g y) = (165229/120000) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t)
      ((hc.mul hg).intervalIntegrable _ _)]
    norm_num [prim0]
  rw [← hi]
  apply long_bound_on (by norm_num) (by norm_num) (by norm_num [h])
    ((w_continuous hm).comp (by fun_prop : Continuous (fun y : ℝ => h-y))) hg
  intro y hy
  obtain ⟨hl,hr⟩ := hy
  change |w μ (h-y) - (h-y)^2| ≤ _
  rw [w_initial hm (by unfold h; linarith), max_eq_right (by unfold h; linarith)]
  norm_num

private def prim1 (y : ℝ) :=
    (0 + y * ((-199222431671839508982593019202636558684889/40960000000000000000000000000000000000000) + y * ((5036682928865876249612998549941083783759/4096000000000000000000000000000000000000) + y *
    ((1648061697937746946332399930982312736363/737280000000000000000000000000000000000) + y * ((-715248984785004225035677129419238753/1638400000000000000000000000000000000) + y * ((-645053824227238336130117238788469/2048000000000000000000000000000000) + y *
    ((148106322724833145416755888111/4096000000000000000000000000000) + y * ((14621131190223718202677619591/537600000000000000000000000000) + y * ((-26395296709617505049663887/3072000000000000000000000000) + y *
    ((1975316019509240482541/17280000000000000000000000) + y * ((56511101075885576219/19200000000000000000000) + y * ((-144831379194229383/70400000000000000000) + y *
    ((4348382023037041/5760000000000000000) + y * ((-4740712544287/31200000000000000) + y * (769741597/56000000000000)))))))))))))))

private theorem long1 {μ : Measure ℝ} (hm : Law μ) :
    (8307822077408639754605113/4324320000000000000000000) - ((339/200)-(139/200))*(12/1000000) ≤
      ∫ y in (139/200)..(339/200), longCost y * w μ (h-y) := by
  let g := fun y : ℝ => dp1 (h-y-1)/3
  have hg : Continuous g := by unfold g dp1; fun_prop
  have hc : Continuous longCost := by unfold longCost; fun_prop
  have he (x : ℝ) : HasDerivAt prim1 (longCost x * g x) x := by
    unfold prim1 longCost d₀ g dp1 h
    convert (primStep 0
    (primStep (-199222431671839508982593019202636558684889/40960000000000000000000000000000000000000)
    (primStep (5036682928865876249612998549941083783759/4096000000000000000000000000000000000000)
    (primStep (1648061697937746946332399930982312736363/737280000000000000000000000000000000000)
    (primStep (-715248984785004225035677129419238753/1638400000000000000000000000000000000)
    (primStep (-645053824227238336130117238788469/2048000000000000000000000000000000)
    (primStep (148106322724833145416755888111/4096000000000000000000000000000)
    (primStep (14621131190223718202677619591/537600000000000000000000000000)
    (primStep (-26395296709617505049663887/3072000000000000000000000000)
    (primStep (1975316019509240482541/17280000000000000000000000)
    (primStep (56511101075885576219/19200000000000000000000)
    (primStep (-144831379194229383/70400000000000000000)
    (primStep (4348382023037041/5760000000000000000)
    (primStep (-4740712544287/31200000000000000)
    (hasDerivAt_const x ((769741597/56000000000000) : ℝ)))))))))))))))) using 1
    ring
  have hi : (∫ y in (139/200)..(339/200), longCost y * g y) = (8307822077408639754605113/4324320000000000000000000) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t)
      ((hc.mul hg).intervalIntegrable _ _)]
    norm_num [prim1]
  rw [← hi]
  apply long_bound_on (by norm_num) (by norm_num) (by norm_num [h])
    ((w_continuous hm).comp (by fun_prop : Continuous (fun y : ℝ => h-y))) hg
  intro y hy
  obtain ⟨hl,hr⟩ := hy
  exact first_slope hm ⟨by unfold h; linarith, by unfold h; linarith⟩

private def prim2 (y : ℝ) := (0 + y * ((-126846399829657152194929285247157866084841/25600000000000000000000000000000000000000) + y *
    ((771886727804920492233820305397665695709/512000000000000000000000000000000000000) + y * ((55967412708567658379143425906052378349/30720000000000000000000000000000000000) + y * ((-3362021337034614869337613816002039/20480000000000000000000000000000000) + y *
    ((-247524153523010618916777487930369/768000000000000000000000000000000) + y * ((-7953923219848829011067131913/320000000000000000000000000000) + y * ((223355782952567140610539913/9600000000000000000000000000) + y *
    ((1128464522659948054276061/192000000000000000000000000) + y * ((521751074649155511803/432000000000000000000000) + y * ((83191849719518363/150000000000000000000) + y *
    ((831607356763537/12000000000000000000) + y * ((-6785749539017/360000000000000000) + y * (194331615847/3900000000000000))))))))))))))

private theorem long2 {μ : Measure ℝ} (hm : Law μ) :
    (-126231746016457918139293305106390388388154804907/57507840000000000000000000000000000000000000000) - ((139/200)-0)*(12/1000000) ≤
      ∫ y in 0..(139/200), longCost y * w μ (h-y) := by
  let g := fun y : ℝ => dp2 (h-y-2)/3
  have hg : Continuous g := by unfold g dp2; fun_prop
  have hc : Continuous longCost := by unfold longCost; fun_prop
  have he (x : ℝ) : HasDerivAt prim2 (longCost x * g x) x := by
    unfold prim2 longCost d₀ g dp2 h
    convert (primStep 0
    (primStep (-126846399829657152194929285247157866084841/25600000000000000000000000000000000000000)
    (primStep (771886727804920492233820305397665695709/512000000000000000000000000000000000000)
    (primStep (55967412708567658379143425906052378349/30720000000000000000000000000000000000)
    (primStep (-3362021337034614869337613816002039/20480000000000000000000000000000000)
    (primStep (-247524153523010618916777487930369/768000000000000000000000000000000)
    (primStep (-7953923219848829011067131913/320000000000000000000000000000)
    (primStep (223355782952567140610539913/9600000000000000000000000000)
    (primStep (1128464522659948054276061/192000000000000000000000000)
    (primStep (521751074649155511803/432000000000000000000000)
    (primStep (83191849719518363/150000000000000000000)
    (primStep (831607356763537/12000000000000000000)
    (primStep (-6785749539017/360000000000000000)
    (hasDerivAt_const x ((194331615847/3900000000000000) : ℝ))))))))))))))) using 1
    ring
  have hi : (∫ y in 0..(139/200), longCost y * g y) = (-126231746016457918139293305106390388388154804907/57507840000000000000000000000000000000000000000) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t)
      ((hc.mul hg).intervalIntegrable _ _)]
    norm_num [prim2]
  rw [← hi]
  apply long_bound_on (by norm_num) (by norm_num) (by norm_num [h])
    ((w_continuous hm).comp (by fun_prop : Continuous (fun y : ℝ => h-y))) hg
  intro y hy
  obtain ⟨hl,hr⟩ := hy
  exact second_slope hm ⟨by unfold h; linarith, by unfold h; linarith⟩

theorem long_estimate {μ : Measure ℝ} (hm : Law μ) :
    (110302:ℝ)/100000 ≤ ∫ y in (0:ℝ)..h, longCost y * w μ (h-y) := by
  have hc : Continuous (fun y => longCost y * w μ (h-y)) := by
    have := w_continuous hm
    unfold longCost
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 139/200)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := 139/200) (b := 339/200)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have ht := add_le_add (long2 hm) (add_le_add (long1 hm) (long0 hm))
  exact le_trans (by norm_num) ht

end
end ThreeSieve.Density
