import Marks

namespace ThreeSieve
open Finset
open scoped Classical

private abbrev MarkedPair := Factors × Factors × Factors

private def output (x : MarkedPair) := x.2.1 ∪ x.2.2 ∪ x.1

private def outside (x : MarkedPair) := (x.2.1 \ x.1, x.2.2 \ x.1)

private def inside (x : MarkedPair) := (x.2.1 ∩ x.1, x.2.2 ∩ x.1)

private lemma recover_mark (x : MarkedPair) :
    output x \ ((outside x).1 ∪ (outside x).2) = x.1 := by
  unfold output outside
  rw [← union_sdiff_distrib, ← union_sdiff_self (x.2.1 ∪ x.2.2) x.1]
  exact Finset.sdiff_sdiff_eq_self subset_union_right

private lemma pair_count (s : Factors) :
    (s.powerset ×ˢ s.powerset).card = 4 ^ s.card := by
  rw [card_product, card_powerset, ← mul_pow]
  rfl

/-- The pair of outside subsets has four states per factor of `d`.
Its missing factors are exactly the marks, leaving at most three more pairs of bits. -/
private lemma marked_multiplicity (T : Finset MarkedPair) (d : Factors)
    (hd : ∀ x ∈ T, output x = d) (hm : ∀ x ∈ T, x.1.card ≤ 3) :
    T.card ≤ 64 * 4 ^ d.card := by
  have hsize : (T.image outside).card ≤ 4 ^ d.card := by
    rw [← pair_count]
    apply card_le_card
    intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    rw [← hd x hx]
    exact mem_product.mpr ⟨mem_powerset.mpr (sdiff_subset.trans
      (subset_union_left.trans subset_union_left)), mem_powerset.mpr (sdiff_subset.trans
      (subset_union_right.trans subset_union_left))⟩
  rw [card_eq_sum_card_image outside T]
  calc
    _ ≤ ∑ _b ∈ T.image outside, 64 := by
      refine sum_le_sum fun b hb => ?_
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hb
      let S := T.filter fun x => outside x = outside z
      have same (x : MarkedPair) (hx : x ∈ S) : x.1 = z.1 := by
        obtain ⟨hxT, he⟩ := mem_filter.mp hx
        exact (recover_mark x).symm.trans (by rw [hd x hxT, he, ← hd z hz, recover_mark])
      have hinj : Set.InjOn inside (S : Set MarkedPair) := by
        intro x hx y hy he
        have ho := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
        refine Prod.ext ((same x hx).trans (same y hy).symm) (Prod.ext ?_ ?_)
        · simpa only [outside, inside, sdiff_union_inter] using
            congrArg₂ (· ∪ ·) (congrArg Prod.fst ho) (congrArg Prod.fst he)
        · simpa only [outside, inside, sdiff_union_inter] using
            congrArg₂ (· ∪ ·) (congrArg Prod.snd ho) (congrArg Prod.snd he)
      have hmap : Set.MapsTo inside (S : Set MarkedPair)
          (↑(z.1.powerset ×ˢ z.1.powerset) : Set (Factors × Factors)) := by
        intro x hx
        rw [← same x hx]
        exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
          mem_powerset.mpr inter_subset_right⟩
      refine (card_le_card_of_injOn inside hmap hinj).trans ?_
      rw [pair_count]
      exact Nat.pow_le_pow_right (by decide : 0 < 4) (hm z hz)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ hsize

/-- Total absolute error of all allowed marked squares, with the same divisor
weight as the unmarked remainder. Only pairs with nonzero coefficients need support. -/
theorem marked_error (c : Cloud) (D : Finset Factors) (a r : Factors → ℝ)
    (ha : ∀ e ∈ c.P.powerset, |a e| ≤ d₀ + h)
    (hd : ∀ M, c.allowed M → ∀ e ∈ c.P.powerset, a e ≠ 0 →
      ∀ f ∈ c.P.powerset, a f ≠ 0 → e ∪ f ∪ M ∈ D) :
    (∑ M ∈ c.P.powerset with c.allowed M,
      |∑ e ∈ c.P.powerset, ∑ f ∈ c.P.powerset, a e * a f * r (e ∪ f ∪ M)|) ≤
        10000 * remainder D r := by
  let T := (c.P.powerset.filter c.allowed) ×ˢ (c.P.powerset ×ˢ c.P.powerset)
  let term := fun x : MarkedPair => |a x.2.1 * a x.2.2 * r (output x)|
  have data (x : MarkedPair) (hx : x ∈ T) :
      c.allowed x.1 ∧ x.2.1 ∈ c.P.powerset ∧ x.2.2 ∈ c.P.powerset := by
    obtain ⟨hm, hef⟩ := mem_product.mp hx
    exact ⟨(mem_filter.mp hm).2, mem_product.mp hef⟩
  have support : ∀ x ∈ T, term x ≠ 0 → output x ∈ D := by
    intro x hx hne
    obtain ⟨hm, he, hf⟩ := data x hx
    apply hd x.1 hm x.2.1 he _ x.2.2 hf
    · exact fun hz => hne (by simp [term, hz])
    · exact fun hz => hne (by simp [term, hz])
  refine le_trans (b := ∑ x ∈ T, term x) ?_ ?_
  · simp only [T, sum_product, term, output]
    refine sum_le_sum fun M _ => (abs_sum_le_sum_abs _ _).trans ?_
    exact sum_le_sum fun e _ => abs_sum_le_sum_abs _ _
  rw [← sum_filter_of_ne support, ← sum_fiberwise_eq_sum_filter, remainder, mul_sum]
  refine sum_le_sum fun d _ => ?_
  let S := T.filter fun x => output x = d
  have hc : (S.card : ℝ) ≤ 64 * (4 : ℝ) ^ d.card := by
    exact_mod_cast marked_multiplicity S d (fun _ hx => (mem_filter.mp hx).2)
      (fun x hx => (data x (mem_filter.mp hx).1).1.2.1)
  calc
    _ ≤ ∑ _x ∈ S, (d₀ + h) ^ 2 * |r d| := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨hxT, heq⟩ := mem_filter.mp hx
      obtain ⟨_, he, hf⟩ := data x hxT
      unfold term
      rw [heq, abs_mul, abs_mul, sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (ha _ he) (ha _ hf) (abs_nonneg _)
        ((abs_nonneg _).trans (ha _ he))) (abs_nonneg _)
    _ ≤ 64 * (4 : ℝ) ^ d.card * ((d₀ + h) ^ 2 * |r d|) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg _) (abs_nonneg _))
    _ = 64 * (d₀ + h) ^ 2 * (4 ^ d.card * |r d|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [d₀, h])
      (mul_nonneg (by positivity) (abs_nonneg _))

end ThreeSieve
