import ForcedSplit

namespace ThreeSieve
open Finset

private lemma powerset_down (P : Factors) :
    ∀ d ∈ P.powerset, ∀ e : Factors, e ⊆ d → e ∈ P.powerset :=
  fun _ hd _ he => mem_powerset.mpr (he.trans (mem_powerset.mp hd))

/-- Against an intersection containing `M`, every marked factor contributes `-1`.
    Keep the intersection density on both sides, including when it is zero. -/
private lemma forced_linear (c : Cloud) (r : ℝ) {M : Factors} (hM : M ⊆ c.P)
    (b : Factors) (hb : M ⊆ b) :
    (∑ a ∈ c.P.powerset, rowSum c.P.powerset c.g (fun d => F (r - shift c.t d)) a *
      density c.g (a ∪ b)) =
    ∑ a ∈ (c.P \ M).powerset, rowSum (c.P \ M).powerset c.g
      (fun e => diff c.t M (r - shift c.t e)) a * density c.g (a ∪ b) := by
  rw [rowSum_apply _ _ _ _ (powerset_down c.P),
    rowSum_apply _ _ _ _ (powerset_down (c.P \ M)), sum_split_marks hM]
  refine sum_congr rfl fun e he => ?_
  have heP := (mem_powerset.mp he).trans sdiff_subset
  have hg (d : Factors) (hd : d ⊆ c.P) (p : ℕ) (hp : p ∈ d) := (c.prob p (hd hp)).2
  rw [row_inner _ e b (hg e heP), diff, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hjM := mem_powerset.mp hj
  have hd : Disjoint e j := disjoint_left.mpr fun _ hp h =>
    (mem_sdiff.mp (mem_powerset.mp he hp)).2 (hjM h)
  have hs : shift c.t (e ∪ j) = shift c.t e + shift c.t j := sum_union hd
  rw [row_inner _ _ b (hg _ (union_subset heP (hjM.trans hM))), hs, ← sub_sub,
    card_union_of_disjoint hd, pow_add]
  simp only [union_subset_iff, and_iff_left (hjM.trans hb)]
  split <;> ring

theorem forced_square (c : Cloud) (r : ℝ) (M : Factors) (hM : M ⊆ c.P) :
    (∑ a ∈ c.P.powerset, ∑ b ∈ c.P.powerset,
      rowCoeff c.P c.g c.t r a * rowCoeff c.P c.g c.t r b * density c.g (a ∪ b ∪ M)) =
    V c.P c.g * density (hitWeight c.g) M * model c.P c.g c.t M r := by
  let Q := c.P \ M
  let f := rowSum c.P.powerset c.g (fun d => F (r - shift c.t d))
  let D := fun e => diff c.t M (r - shift c.t e)
  let k := rowSum Q.powerset c.g D
  -- Transpose after reducing one factor so that the same identity applies twice.
  have step (I : Finset Factors) (w : Factors → ℝ) :
      (∑ a ∈ I, ∑ b ∈ c.P.powerset, w a * f b * density c.g (a ∪ b ∪ M)) =
      ∑ b ∈ Q.powerset, ∑ a ∈ I, k b * w a * density c.g (b ∪ a ∪ M) := by
    rw [sum_comm (s := Q.powerset)]
    refine sum_congr rfl fun a _ => ?_
    simp_rw [mul_comm (k _) (w a), mul_assoc, ← mul_sum, union_comm a, union_assoc]
    exact congrArg (w a * ·) (forced_linear c r hM (a ∪ M) subset_union_right)
  calc
    _ = V c.P c.g ^ 2 * (∑ a ∈ c.P.powerset, ∑ b ∈ c.P.powerset,
        f a * f b * density c.g (a ∪ b ∪ M)) := by
      simp only [mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      unfold rowCoeff f
      ring
    _ = V c.P c.g ^ 2 * (density c.g M * (∑ a ∈ Q.powerset, ∑ b ∈ Q.powerset,
        k a * k b * density c.g (a ∪ b))) := by
      rw [step _ f, step _ k]
      congr 1
      simp only [mul_sum]
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      have hd : Disjoint (a ∪ b) M := disjoint_left.mpr fun _ hp =>
        (mem_sdiff.mp (union_subset (mem_powerset.mp ha) (mem_powerset.mp hb) hp)).2
      rw [density, prod_union hd, density, density]
      ring
    _ = _ := by
      have hg : ∀ e ∈ Q.powerset, ∀ p ∈ e, c.g p < 1 :=
        fun _ he p hp => (c.prob p (mem_sdiff.mp (mem_powerset.mp he hp)).1).2
      have hv : V c.P c.g = V Q c.g * V M c.g := (prod_sdiff hM).symm
      have hw : density (hitWeight c.g) M = density c.g M * V M c.g := prod_mul_distrib
      unfold k
      rw [rowSum_square _ _ D (powerset_down Q) hg, hw, hv]
      simp only [model, atom, mul_sum, Q, D]
      exact sum_congr rfl fun _ _ => by ring

end ThreeSieve
