import TransferLinear
import Forced
import CoeffBound
import MarkedError
import Minorant
import MarkBound

/-! Finite transfer from the marked product model to a weighted sample. -/

namespace ThreeSieve
open Finset
open scoped Classical

variable {Ω : Type}

private lemma survivor_square (c : Cloud) {r : ℝ} (hr : r ≤ h) (H : Factors)
    (hd : Disjoint c.P H) : G c.P c.g c.t r H ^ 2 ≤ 10 := by
  have he : G c.P c.g c.t r H = rowCoeff c.P c.g c.t r ∅ := by
    unfold G indicatorSum
    rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _)), ite_eq_left (empty_subset _)]
    intro e he hne
    refine ite_eq_right fun hsub => hne (subset_empty.mp ?_)
    intro p hp
    exact (disjoint_left.mp hd (mem_powerset.mp he hp) (hsub hp)).elim
  rw [he, ← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (rowCoeff_bound c hr (empty_subset _)) 2).trans
    (by norm_num [d₀, h])

private lemma sample_bound (c : Cloud) (s : Finset Ω) (wt : Ω → ℝ) (hits : Ω → Factors)
    (hw : ∀ x ∈ s, 0 ≤ wt x) {r : ℝ} (hr : r ≤ h) :
    (∑ x ∈ s, wt x * G c.P c.g c.t r (hits x) ^ 2 * c.minorant (hits x)) ≤
      10 * survivors s wt hits c.P := by
  rw [survivors, mul_sum]
  refine sum_le_sum fun x hx => ?_
  refine (mul_le_mul_of_nonneg_left (c.minorant_le (hits x))
    (mul_nonneg (hw x hx) (sq_nonneg _))).trans ?_
  by_cases hd : Disjoint c.P (hits x)
  · rw [ite_eq_left hd, ite_eq_left hd, mul_one, mul_comm 10]
    exact mul_le_mul_of_nonneg_left (survivor_square c hr _ hd) (hw x hx)
  · simp [hd]

private lemma shift_union_le (c : Cloud) {e : Factors} (he : e ⊆ c.P) (f : Factors) :
    shift c.t (e ∪ f) ≤ shift c.t e + shift c.t f := by
  unfold shift
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun p hp => (c.loc p (he (mem_inter.mp hp).1)).1.le)

private lemma error_support (c : Cloud) {b r : ℝ} (hr : r ≤ b)
    (M : Factors) (hM : c.allowed M)
    (e : Factors) (he : e ∈ c.P.powerset) (ae : rowCoeff c.P c.g c.t r e ≠ 0)
    (f : Factors) (hf : f ∈ c.P.powerset) (af : rowCoeff c.P c.g c.t r f ≠ 0) :
    e ∪ f ∪ M ∈ c.P.powerset.filter fun d => shift c.t d < 1 + 2*b := by
  have heP := mem_powerset.mp he
  have hfP := mem_powerset.mp hf
  have hef := union_subset heP hfP
  refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hef hM.1), ?_⟩
  have h₁ : shift c.t e < r := lt_of_not_ge fun h => ae (rowCoeff_zero c heP h)
  have h₂ : shift c.t f < r := lt_of_not_ge fun h => af (rowCoeff_zero c hfP h)
  linarith only [shift_union_le c hef M, shift_union_le c heP f, h₁, h₂, hM.2.2, hr]

/-- Expanding with the sample restricted to hits of `M` appends `M` to each union. -/
private lemma restricted_square (s : Finset Ω) (wt : Ω → ℝ) (hits : Ω → Factors)
    (I : Finset Factors) (a : Factors → ℝ) (M : Factors) :
    (∑ e ∈ I, ∑ f ∈ I, a e * a f * intersectionMass s wt hits (e ∪ f ∪ M)) =
      ∑ x ∈ s, wt x * indicatorSum I a (hits x) ^ 2 * (if M ⊆ hits x then 1 else 0) := by
  let w := fun x => if M ⊆ hits x then wt x else 0
  have hm (d : Factors) : intersectionMass s wt hits (d ∪ M) = intersectionMass s w hits d := by
    unfold intersectionMass
    refine sum_congr rfl fun x _ => ?_
    by_cases hd : d ⊆ hits x <;> simp [union_subset_iff, hd, w]
  simp_rw [hm]
  rw [← square_expansion]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : M ⊆ hits x <;> simp [w, hx]

private lemma square_difference (c : Cloud) (s : Finset Ω) (wt : Ω → ℝ)
    (hits : Ω → Factors) (X r : ℝ) (M : Factors) (hM : M ⊆ c.P) :
    (∑ e ∈ c.P.powerset, ∑ f ∈ c.P.powerset,
      rowCoeff c.P c.g c.t r e * rowCoeff c.P c.g c.t r f *
        (intersectionMass s wt hits (e ∪ f ∪ M) - X * density c.g (e ∪ f ∪ M))) =
    (∑ x ∈ s, wt x * G c.P c.g c.t r (hits x) ^ 2 * (if M ⊆ hits x then 1 else 0)) -
      X * V c.P c.g * (density (hitWeight c.g) M * model c.P c.g c.t M r) := by
  simp only [mul_sub, sum_sub_distrib]
  refine congrArg₂ (· - ·) (restricted_square s wt hits _ _ M) ?_
  calc
    _ = X * (∑ e ∈ c.P.powerset, ∑ f ∈ c.P.powerset,
        rowCoeff c.P c.g c.t r e * rowCoeff c.P c.g c.t r f * density c.g (e ∪ f ∪ M)) := by
      simp only [mul_sum]
      exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => mul_left_comm _ X _
    _ = _ := by rw [forced_square c r M hM]; ring

/-- The marked model transfers uniformly to any finite weighted sample. -/
theorem cloud_transfer (c : Cloud) (s : Finset Ω) (wt : Ω → ℝ) (hits : Ω → Factors)
    (X : ℝ) (hw : ∀ x ∈ s, 0 ≤ wt x) {b r : ℝ} (hr : r ≤ b) (hb : b ≤ h) :
    X * V c.P c.g * c.marked (fun M => density (hitWeight c.g) M * model c.P c.g c.t M r) ≤
      10 * survivors s wt hits c.P +
      10000 * remainder (c.P.powerset.filter fun e => shift c.t e < 1 + 2*b)
        (fun e => intersectionMass s wt hits e - X * density c.g e) := by
  let a := rowCoeff c.P c.g c.t r
  let err := fun e => intersectionMass s wt hits e - X * density c.g e
  let D := c.P.powerset.filter fun e => shift c.t e < 1 + 2*b
  let E := fun M => ∑ e ∈ c.P.powerset, ∑ f ∈ c.P.powerset, a e * a f * err (e ∪ f ∪ M)
  have herror : |c.marked E| ≤ 10000 * remainder D err :=
    (c.marked_bound E).trans (marked_error c D a err
      (fun _ he => rowCoeff_bound c (hr.trans hb) (mem_powerset.mp he)) (error_support c hr))
  let w := fun x => wt x * G c.P c.g c.t r (hits x) ^ 2
  let hit := fun x (M : Factors) => if M ⊆ hits x then (1 : ℝ) else 0
  let main := fun M => density (hitWeight c.g) M * model c.P c.g c.t M r
  have heq : c.marked E = (∑ x ∈ s, w x * c.minorant (hits x)) - X * V c.P c.g * c.marked main := by
    calc
      _ = c.marked (fun M => (∑ x ∈ s, w x * hit x M) - X * V c.P c.g * main M) :=
        c.marked_congr fun M hM => square_difference c s wt hits X r M hM.1
      _ = _ := by
        rw [c.marked_sub, c.marked_linear_combination s w hit, c.marked_mul]
        rfl
  rw [heq, abs_le] at herror
  have hsample : (∑ x ∈ s, w x * c.minorant (hits x)) ≤ 10 * survivors s wt hits c.P :=
    sample_bound c s wt hits hw (hr.trans hb)
  change X * V c.P c.g * c.marked main ≤ 10 * survivors s wt hits c.P + 10000 * remainder D err
  linarith only [herror.1, hsample]

end ThreeSieve
