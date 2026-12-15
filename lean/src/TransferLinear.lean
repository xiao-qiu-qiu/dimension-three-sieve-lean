import Marks

namespace ThreeSieve.Cloud
open Finset

theorem marked_add (c : Cloud) (f g : Factors → ℝ) :
    c.marked (fun M => f M + g M) = c.marked f + c.marked g := by
  simp only [marked, sum_add_distrib, mul_add]
  ring

theorem marked_sub (c : Cloud) (f g : Factors → ℝ) :
    c.marked (fun M => f M - g M) = c.marked f - c.marked g := by
  simp only [marked, sum_sub_distrib, mul_sub]
  ring

theorem marked_mul (c : Cloud) (a : ℝ) (f : Factors → ℝ) :
    c.marked (fun M => a * f M) = a * c.marked f := by
  simp only [marked, mul_sub, mul_add, mul_sum, mul_assoc, mul_comm]

theorem marked_sum {ι : Type*} (c : Cloud) (s : Finset ι) (f : ι → Factors → ℝ) :
    c.marked (fun M => ∑ i ∈ s, f i M) = ∑ i ∈ s, c.marked (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [marked]
  | @insert i s hi ih => simp only [sum_insert hi, marked_add, ih]

theorem marked_linear_combination {ι : Type*} (c : Cloud) (s : Finset ι)
    (a : ι → ℝ) (f : ι → Factors → ℝ) :
    c.marked (fun M => ∑ i ∈ s, a i * f i M) = ∑ i ∈ s, a i * c.marked (f i) := by
  rw [marked_sum c s (fun i M => a i * f i M)]
  exact sum_congr rfl fun i _ => marked_mul c (a i) (f i)

end ThreeSieve.Cloud
