import MinorantOrder

namespace ThreeSieve.Cloud
open Finset
noncomputable section

private def changeAt (u m : ℝ) : ℝ :=
  -1 + pairCost u * m - tripleCost u * (m * (m - 1) / 2)

private def cubic (b : ℝ) : ℝ := (1 - b) * ((b - 20) * (b - 21)) / 420

private lemma count_pairs (c : Cloud) (s : Factors) (hs : s ⊆ c.P) :
    (∑ q ∈ s, ((s.filter fun l => c.t l < c.t q).card : ℝ)) =
      s.card * ((s.card : ℝ) - 1) / 2 := by
  have h := c.sum_prefix_delta s hs (fun a => a.card * ((a.card : ℝ) - 1) / 2)
    (fun _ a => (a.card : ℝ)) (by
      intro p a hp
      rw [card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one]
      ring)
  simpa using h.symm

private lemma hit_count (c : Cloud) (H : Factors) (b : ℝ) :
    (∑ q ∈ c.below b, if q ∈ H then (1 : ℝ) else 0) =
      ((c.below b ∩ H).card : ℝ) := by
  rw [← sum_filter, show (c.below b).filter (· ∈ H) = c.below b ∩ H by ext; simp]
  simp

private lemma hit_prefix (c : Cloud) (H : Factors) {b : ℝ} {q : ℕ} (hq : q ∈ c.below b) :
    (c.below b ∩ H).filter (fun l => c.t l < c.t q) = c.below (c.t q) ∩ H := by
  have hqb := (mem_filter.mp hq).2
  ext l
  simp only [below, mem_filter, mem_inter]
  exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩,
    fun h => ⟨⟨⟨h.1.1, h.1.2.trans hqb⟩, h.2⟩, h.1.2⟩⟩

private lemma hit_pairs (c : Cloud) (H : Factors) (b : ℝ) :
    (∑ q ∈ c.below b, ∑ l ∈ c.below (c.t q), if q ∈ H ∧ l ∈ H then (1 : ℝ) else 0) =
      (c.below b ∩ H).card * (((c.below b ∩ H).card : ℝ) - 1) / 2 := by
  rw [← c.count_pairs (c.below b ∩ H) (fun _ h => (mem_filter.mp (mem_inter.mp h).1).1)]
  conv_rhs =>
    arg 1
    rw [show c.below b ∩ H = (c.below b).filter (· ∈ H) by ext; simp]
  rw [sum_filter]
  refine sum_congr rfl fun q hq => ?_
  by_cases h : q ∈ H
  · simp only [h, true_and, ↓reduceIte, c.hit_prefix H hq, hit_count]
  · simp [h]

private lemma minorant_hits (c : Cloud) (H : Factors) :
    c.minorant H = 1 + ∑ p ∈ c.P ∩ H,
      changeAt (c.t p) (c.below (edge (c.t p)) ∩ H).card := by
  rw [minorant, marked_by_top, show c.P ∩ H = c.P.filter (· ∈ H) by ext; simp, sum_filter,
    ite_eq_left (empty_subset H)]
  refine congrArg (1 + ·) (sum_congr rfl fun p _ => ?_)
  by_cases hp : p ∈ H
  · simp only [insert_subset_iff, singleton_subset_iff, hp, true_and, ↓reduceIte,
      hit_count, hit_pairs, changeAt]
  · simp only [insert_subset_iff, singleton_subset_iff, hp, false_and, ↓reduceIte,
      sum_const_zero, mul_zero, neg_zero, add_zero, sub_zero]

private lemma small_hits (c : Cloud) (H : Factors) :
    1 + (∑ p ∈ c.below (1/3) ∩ H, changeAt (c.t p) (c.below (edge (c.t p)) ∩ H).card) =
      cubic (c.below (1/3) ∩ H).card := by
  have hs : c.below (1/3) ∩ H ⊆ c.P := fun _ h => (mem_filter.mp (mem_inter.mp h).1).1
  refine Eq.trans ?_ (c.sum_prefix_delta _ hs (fun a => cubic a.card)
    (fun _ a => changeAt 0 a.card) (by
      intro p a hp
      rw [card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one]
      norm_num [cubic, changeAt, pairCost, tripleCost]
      ring)).symm
  congr 1
  · norm_num [cubic]
  refine sum_congr rfl fun p hp => ?_
  have h := (mem_filter.mp (mem_inter.mp hp).1).2
  rw [c.hit_prefix H (mem_inter.mp hp).1]
  norm_num [changeAt, pairCost, tripleCost, edge, h]

private lemma consecutive_nonneg (m k : ℕ) :
    0 ≤ ((m : ℝ) - k) * (m - ((k : ℝ) + 1)) := by
  rcases Nat.lt_or_ge k m with h | h
  · have h' : (k : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
    exact mul_nonneg (by linarith) (by linarith)
  · have h' : (m : ℝ) ≤ k := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

private lemma large_nonpos {u : ℝ} (hu : ¬ u < 1/3) (m : ℕ) :
    changeAt u m ≤ 0 := by
  have h := consecutive_nonneg m 11
  norm_num at h
  simp only [changeAt, pairCost, tripleCost, ite_eq_right hu]
  linarith

theorem minorant_le (c : Cloud) (H : Factors) :
    c.minorant H ≤ if Disjoint c.P H then (1 : ℝ) else 0 := by
  rw [minorant_hits]
  split
  next hd => simp [disjoint_iff_inter_eq_empty.mp hd]
  next hd =>
    have hn := mt disjoint_iff_inter_eq_empty.mpr hd
    by_cases h0 : c.below (1/3) ∩ H = ∅
    · have hzero (p : ℕ) : c.below (edge (c.t p)) ∩ H = ∅ := by
        apply subset_empty.mp
        rw [← h0]
        intro q hq
        obtain ⟨hq, hH⟩ := mem_inter.mp hq
        obtain ⟨hq, hlt⟩ := mem_filter.mp hq
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨hq, hlt.trans_le
          (edge_bounds (c.t p)).2.1⟩, hH⟩
      have hc : (1 : ℝ) ≤ (c.P ∩ H).card := by
        exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
      simpa [hzero, changeAt, sub_eq_add_neg] using (sub_nonpos.mpr hc)
    · have hs : (c.P ∩ H).filter (fun p => c.t p < 1/3) = c.below (1/3) ∩ H := by
        ext p
        simp [below, and_assoc, and_comm]
      rw [← sum_filter_add_sum_filter_not (c.P ∩ H) (fun p => c.t p < 1/3),
        hs, ← add_assoc, small_hits]
      apply add_nonpos
      · have hb : (1 : ℝ) ≤ (c.below (1/3) ∩ H).card := by
          exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
        have h := consecutive_nonneg (c.below (1/3) ∩ H).card 20
        norm_num at h
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) h) (by norm_num)
      · exact sum_nonpos fun _ hp => large_nonpos (mem_filter.mp hp).2 _

end
end ThreeSieve.Cloud
