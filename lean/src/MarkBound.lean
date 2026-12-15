import MinorantOrder

namespace ThreeSieve.Cloud
open Finset
open scoped Classical

private lemma allowed_pair (c : Cloud) {p q : ℕ} (hp : p ∈ c.P)
    (hq : q ∈ c.below (edge (c.t p))) : c.allowed {p,q} := by
  obtain ⟨hq, hqE⟩ := mem_filter.mp hq
  obtain ⟨he, _, hsum⟩ := edge_bounds (c.t p)
  have hpq : p ≠ q := fun h => (hqE.trans_le he).ne (congrArg c.t h.symm)
  refine ⟨insert_subset_iff.mpr ⟨hp, singleton_subset_iff.mpr hq⟩, by simp [hpq], ?_⟩
  simp only [shift, sum_pair hpq]
  linarith [(c.loc q hq).1]

private lemma allowed_triple (c : Cloud) {p q l : ℕ} (hp : p ∈ c.P)
    (hq : q ∈ c.below (edge (c.t p))) (hl : l ∈ c.below (c.t q)) :
    c.allowed {p,q,l} := by
  obtain ⟨hq, hqE⟩ := mem_filter.mp hq
  obtain ⟨hl, hlq⟩ := mem_filter.mp hl
  obtain ⟨he, _, hsum⟩ := edge_bounds (c.t p)
  have hpq : p ≠ q := fun h => (hqE.trans_le he).ne (congrArg c.t h.symm)
  have hpl : p ≠ l := fun h => (hlq.trans (hqE.trans_le he)).ne (congrArg c.t h.symm)
  have hql : q ≠ l := fun h => hlq.ne (congrArg c.t h.symm)
  have hn : p ∉ ({q,l} : Factors) := by simp [hpq, hpl]
  refine ⟨insert_subset_iff.mpr ⟨hp, insert_subset_iff.mpr ⟨hq, singleton_subset_iff.mpr hl⟩⟩,
    by simp [card_insert_of_notMem hn, hql], ?_⟩
  rw [shift, sum_insert hn, sum_pair hql]
  linarith

theorem marked_congr (c : Cloud) {f g : Factors → ℝ}
    (he : ∀ M, c.allowed M → f M = g M) : c.marked f = c.marked g := by
  rw [marked_by_top, marked_by_top, he ∅ (by simp [allowed, shift])]
  refine congrArg (g ∅ + ·) (sum_congr rfl fun p hp => ?_)
  have h₁ : c.allowed {p} := by simp [allowed, shift, hp, (c.loc p hp).2.le]
  have h₂ := sum_congr (s₁ := c.below (edge (c.t p))) rfl
    (fun q hq => he {p,q} (c.allowed_pair hp hq))
  have h₃ := sum_congr (s₁ := c.below (edge (c.t p))) rfl
    (fun q hq => sum_congr (s₁ := c.below (c.t q)) rfl
      (fun l hl => he {p,q,l} (c.allowed_triple hp hq hl)))
  rw [he _ h₁, h₂, h₃]

/-- Charge each nonempty subset to its greatest point. A branch may omit some
    of the smaller points without increasing the sum of nonnegative weights. -/
private lemma branch_le (c : Cloud) (s : Factors) (hs : s ⊆ c.P)
    (w : Factors → ℝ) (v : ℕ → ℝ)
    (hv : ∀ p ∈ s, v p ≤ ∑ M ∈ (s.filter fun q => c.t q < c.t p).powerset,
      w (insert p M)) :
    w ∅ + ∑ p ∈ s, v p ≤ ∑ M ∈ s.powerset, w M := by
  have he := c.sum_prefix_delta s hs (fun S => ∑ M ∈ S.powerset, w M)
    (fun p S => ∑ M ∈ S.powerset, w (insert p M))
    (fun _ _ hp => sum_powerset_insert hp w)
  rw [he, powerset_empty, sum_singleton]
  exact add_le_add le_rfl (sum_le_sum hv)

private lemma ordered_le (c : Cloud) (w : Factors → ℝ) (hw : ∀ M, 0 ≤ w M) :
    w ∅ + (∑ p ∈ c.P, (w {p} + ∑ q ∈ c.below (edge (c.t p)),
      (w {p,q} + ∑ l ∈ c.below (c.t q), w {p,q,l}))) ≤
      ∑ M ∈ c.P.powerset, w M := by
  refine c.branch_le _ (Subset.refl _) w _ fun p _ => ?_
  have hs : c.below (edge (c.t p)) ⊆ c.below (c.t p) := by
    intro q hq
    obtain ⟨hq, hlt⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hq, hlt.trans_le (edge_bounds (c.t p)).1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hs)
    (fun _ _ _ => hw _))
  refine c.branch_le (c.below (edge (c.t p))) (filter_subset _ _)
    (fun M => w (insert p M)) _ fun q hq => ?_
  have he : (c.below (edge (c.t p))).filter (fun l => c.t l < c.t q) = c.below (c.t q) := by
    ext l
    simp only [below, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (mem_filter.mp hq).2⟩, h.2⟩⟩
  rw [he]
  refine c.branch_le (c.below (c.t q)) (filter_subset _ _)
    (fun M => w (insert p (insert q M))) _ fun l _ => ?_
  exact single_le_sum (f := fun M => w (insert p (insert q (insert l M))))
    (fun _ _ => hw _) (mem_powerset.mpr (empty_subset _))

private lemma cost_sum_le (a : ℝ) (ha : |a| ≤ 1) (s : Factors) (v : ℕ → ℝ) :
    |a * ∑ q ∈ s, v q| ≤ ∑ q ∈ s, |v q| := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (abs_sum_le_sum_abs _ _)

private lemma abs_marked_le (c : Cloud) (f : Factors → ℝ) :
    |c.marked f| ≤ ∑ M ∈ c.P.powerset, |f M| := by
  rw [marked_by_top]
  refine le_trans (abs_add_le _ _) (le_trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _)) ?_)
  refine le_trans (add_le_add le_rfl (sum_le_sum ?_)) (c.ordered_le (fun M => |f M|)
    (fun _ => abs_nonneg _))
  intro p _
  have h₂ : |pairCost (c.t p)| ≤ 1 := by unfold pairCost; split <;> norm_num
  have h₃ : |tripleCost (c.t p)| ≤ 1 := by unfold tripleCost; split <;> norm_num
  rw [sum_add_distrib, ← add_assoc, sub_eq_add_neg]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_neg _).le (cost_sum_le _ h₂ _ _))) ?_)
  rw [abs_neg]
  exact (cost_sum_le _ h₃ _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)

theorem marked_bound (c : Cloud) (f : Factors → ℝ) :
    |c.marked f| ≤ ∑ M ∈ c.P.powerset with c.allowed M, |f M| := by
  let g := fun M => if c.allowed M then f M else 0
  rw [c.marked_congr (g := g) (fun _ h => (ite_eq_left h).symm), sum_filter]
  simpa only [g, apply_ite abs, abs_zero] using c.abs_marked_le g

end ThreeSieve.Cloud
