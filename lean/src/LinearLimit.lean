import MomentLimit

namespace ThreeSieve.Certificate
open Finset Filter
open scoped Topology
noncomputable section

variable {c : ℕ → Cloud} {B : ℝ}

theorem power_one (hc : Regular c B) (i : ℕ) (hi : 0 < i) :
    Tendsto (fun n => (c n).sumTo 1 (fun u => u^i)) atTop (𝓝 (3/(i:ℝ))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hc.power i hi (ε/2) (half_pos hε)] with n hn
  have h := hn 1 ⟨zero_le_one, le_rfl⟩
  rw [one_pow, mul_one, Real.sqrt_one, mul_one] at h
  rw [Real.dist_eq]
  exact h.trans_lt (half_lt_self hε)

def LimitValue {α : Type} (op : ℕ → α → ℝ) (f : α) (x : ℝ) : Prop :=
  Tendsto (fun n => op n f) atTop (𝓝 x)

def linear {α : Type} [Add α] [SMul ℝ α] (op : ℕ → α → ℝ) : Prop :=
  (∀ n f g, op n (f+g) = op n f + op n g) ∧
  (∀ n (a:ℝ) f, op n (a • f) = a * op n f)

theorem LimitValue.add {α : Type} [Add α] [SMul ℝ α] {op : ℕ → α → ℝ}
    {f g : α} {x y : ℝ} (hf : LimitValue op f x) (hg : LimitValue op g y)
    (hl : linear op) : LimitValue op (f+g) (x+y) :=
  (Tendsto.add hf hg).congr' (Eventually.of_forall fun n => (hl.1 n f g).symm)

theorem LimitValue.scale {α : Type} [Add α] [SMul ℝ α] {op : ℕ → α → ℝ}
    {f : α} {x : ℝ} (hf : LimitValue op f x) (hl : linear op) (a : ℝ) :
    LimitValue op (a • f) (a*x) :=
  (Tendsto.const_mul a hf).congr' (Eventually.of_forall fun n => (hl.2 n a f).symm)

theorem single_linear (c : ℕ → Cloud) : linear (fun n => (c n).sumTo 1) := by
  constructor
  · intro n f g
    simp only [Cloud.sumTo, Pi.add_apply, mul_add, sum_add_distrib]
  intro n a f
  simp only [Cloud.sumTo, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm a]

theorem pair_linear (c : ℕ → Cloud) : linear (fun n => (c n).pairs) := by
  constructor
  · intro n f g
    simp only [Cloud.pairs, Cloud.sumTo, Pi.add_apply, mul_add, sum_add_distrib]
  intro n a f
  simp only [Cloud.pairs, Cloud.sumTo, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm a]

theorem triple_linear (c : ℕ → Cloud) : linear (fun n => (c n).triples) := by
  constructor
  · intro n f g
    simp only [Cloud.triples, Cloud.sumTo, Pi.add_apply, mul_add, sum_add_distrib]
  intro n a f
  simp only [Cloud.triples, Cloud.sumTo, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm a]

end
end ThreeSieve.Certificate
