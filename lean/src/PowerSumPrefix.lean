import PrimeMoments
import Laplace

namespace ThreeSieve
open Real Finset Filter DimensionThreeSieve

private theorem Cloud.sqrt_weight (c : Cloud) {B : ℝ} (hB : 3 ≤ B) (hg : c.Growth B)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∑ p ∈ c.below x, c.g p * √(c.t p)) ≤ 8 * B * √x := by
  let bound := fun n : ℕ => ∀ y ∈ Set.Icc (0 : ℝ) 1,
    (∑ p ∈ c.below y, c.g p * √(c.t p)) ≤ (8 * B + n) * √y
  -- Splitting at y/4 halves the old coefficient and adds at most 2B.
  have reduce (n : ℕ) (hn : bound (n+1)) : bound n := by
    intro y hy
    have hy0 := hy.1
    have hq : y / 4 ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by linarith [hy.2]⟩
    have he : √(y / 4) = √y / 2 := by
      rw [sqrt_div hy0, show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have small := hn _ hq
    rw [he, Nat.cast_add, Nat.cast_one] at small
    have large : (∑ p ∈ c.below y with ¬ c.t p < y/4, c.g p * √(c.t p)) ≤
        2 * B * √y := by
      rcases hy0.eq_or_lt with h | h
      · subst y
        have hz : c.below 0 = ∅ := eq_empty_of_forall_notMem fun p hp =>
          (c.loc p (mem_filter.mp hp).1).1.not_gt (mem_filter.mp hp).2
        simp [hz]
      apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 h)
      rw [sum_mul, mul_assoc (2 * B), Real.mul_self_sqrt h.le]
      calc
        _ ≤ ∑ p ∈ c.below y with ¬ c.t p < y/4, 2 * (c.g p * c.t p) := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hp', htp⟩ := mem_filter.mp hp
          have hpP := (mem_filter.mp hp').1
          have hroot := sqrt_le_sqrt (le_of_not_gt htp)
          rw [he] at hroot
          have hu := mul_le_mul_of_nonneg_left (show √y ≤ 2 * √(c.t p) by linarith)
            (mul_nonneg (c.prob p hpP).1 (sqrt_nonneg (c.t p)))
          convert hu using 1
          rw [show c.g p * √(c.t p) * (2 * √(c.t p)) =
            2 * (c.g p * (√(c.t p) * √(c.t p))) by ring, mul_self_sqrt (c.loc p hpP).1.le]
        _ ≤ 2 * (B * y) := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left (le_trans ?_ (hg y hy)) (by norm_num)
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ =>
            mul_nonneg (c.prob p (mem_filter.mp hp).1).1 (c.loc p (mem_filter.mp hp).1).1.le
        _ = _ := by ring
    have split : (c.below y).filter (fun p => c.t p < y/4) = c.below (y/4) := by
      ext p
      simp only [Cloud.below, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by linarith [h.2]⟩, h.2⟩⟩
    rw [← sum_filter_add_sum_filter_not (c.below y) (fun p => c.t p < y/4), split]
    refine (add_le_add small large).trans ?_
    ring_nf
    nlinarith [sqrt_nonneg y, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sqrt_nonneg y)]
  have drop (n : ℕ) (hn : bound n) : bound 0 := by
    induction n with
    | zero => exact hn
    | succ n ih => exact ih (reduce n hn)
  have start : bound c.P.card := by
    intro y hy
    calc
      _ ≤ ∑ _p ∈ c.below y, √y := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hpP, ht⟩ := mem_filter.mp hp
        exact (mul_le_of_le_one_left (sqrt_nonneg _) (c.prob p hpP).2.le).trans
          (sqrt_le_sqrt ht.le)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
        have hcard : (c.below y).card ≤ c.P.card := card_le_card (filter_subset _ _)
        linarith [Nat.cast_le (α := ℝ) |>.mpr hcard]
  simpa using drop _ start x hx

theorem Cloud.sum_sqrt (c : Cloud) {B : ℝ} (hB : 3 ≤ B) (hg : c.Growth B)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : c.sumTo x Real.sqrt ≤ 8 * B * Real.sqrt x := by
  refine le_trans ?_ (c.sqrt_weight hB hg hx)
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
  have hg0 := (c.prob p (mem_filter.mp hp).1).1
  exact mul_le_of_le_one_right hg0 (sub_le_self _ hg0)

/-- The jump bound controls `g * √t`, so the quadratic correction is
bounded by a small multiple of the square-root moment. -/
theorem Regular.hit_prefix {c : ℕ → Cloud} {B : ℝ} (hc : Regular c B)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ x ∈ Set.Icc (0 : ℝ) 1,
    |(c i).sumTo x id - 3*x| ≤ ε * √x := by
  have hB := hc.1
  have hB0 : 0 < B := by linarith
  let u := ε / (9 * B)
  have hu : 0 < u := by unfold u; positivity
  have he : 9 * B * u = ε := mul_div_cancel₀ _ (by positivity)
  filter_upwards [hc.2.2 (u^2/2) (by positivity)] with i hi
  let C := c i
  have ha (p) (hp : p ∈ C.P) : 0 ≤ C.g p * C.t p :=
    mul_nonneg (C.prob p hp).1 (C.loc p hp).1.le
  have jump := strict_prefix_jump_le C.P (fun p => C.g p * C.t p) C.t
    (fun p hp => ⟨(C.loc p hp).1.le, (C.loc p hp).2⟩) ha hi
  intro x hx
  have hs := sqrt_nonneg x
  have base : |C.prefixMass x - 3*x| ≤ B * u * √x := by
    by_cases h : √x ≤ u
    · have h₁ : B*x ≤ B*u*√x := by
        have ht := mul_le_mul_of_nonneg_right h hs
        rw [mul_self_sqrt hx.1] at ht
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ht hB0.le
      have h₂ : 0 ≤ C.prefixMass x := sum_nonneg fun p hp => ha p (mem_filter.mp hp).1
      rw [abs_le]
      constructor <;> linarith [hc.2.1 i x hx, mul_le_mul_of_nonneg_right hB hx.1,
        show C.prefixMass x ≤ B*x from hc.2.1 i x hx, hx.1]
    refine (hi x hx).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) hu.le,
      mul_le_mul_of_nonneg_right hB (mul_nonneg hu.le hs)]
  have err : |C.prefixMass x - C.sumTo x id| ≤ u * (8 * B * √x) := by
    unfold Cloud.prefixMass Cloud.sumTo Cloud.below
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (C.sqrt_weight hB (hc.2.1 i) hx) hu.le))
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hpP := (mem_filter.mp hp).1
    obtain ⟨hg, hg'⟩ := C.prob p hpP
    have ht := (C.loc p hpP).1.le
    have hsq : (C.g p * √(C.t p)) ^ 2 ≤ u^2 := by
      rw [mul_pow, sq_sqrt ht]
      nlinarith only [jump p hpP, mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hg hg'.le) ht]
    have hle : C.g p * √(C.t p) ≤ u := le_of_sq_le_sq hsq hu.le
    rw [id_eq, show C.g p * C.t p - hitWeight C.g p * C.t p =
      (C.g p * √(C.t p)) ^ 2 by rw [mul_pow, sq_sqrt ht]; unfold hitWeight; ring,
      abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hle (mul_nonneg hg (sqrt_nonneg _))
  refine (abs_sub_le _ (C.prefixMass x) _).trans ?_
  rw [abs_sub_comm (C.sumTo x id)]
  exact (add_le_add err base).trans_eq (by rw [← he]; ring)

end ThreeSieve
