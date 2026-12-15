import CrossSquare

namespace ThreeSieve
open Finset Filter Cross

private lemma cross_reduce (c : Cloud) :
    c.triples cross = 6/420 * c.sumTo (1/3) (triangle c) := by
  have hs : c.below (1/3) = (c.below 1).filter fun p => c.t p < 1/3 := by
    ext p
    simp only [Cloud.below, mem_filter]
    exact ⟨fun h => ⟨⟨h.1, (c.loc p h.1).2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [Cloud.triples, Cloud.sumTo, Cloud.sumTo, hs, sum_filter, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : c.t p < 1/3
  · simp only [tripleCost, edge, h, ↓reduceIte, triangle]
    ring
  · rw [large_zero c h, ite_eq_right h, mul_zero, mul_zero, mul_zero]

private lemma cross_estimate (c : Cloud) {B η δ : ℝ} (hg : c.Growth B) (hc : c.Close δ)
    (hB : 0 ≤ B) (hη : 0 < η) (hη' : η ≤ 1/3) (hs : B^3 * η ≤ 1/1000)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/1000) (he : (6+2*B)*δ ≤ η/1000) :
    c.triples cross ≤ 23/1000 := by
  have hmass : c.sumTo (1/3) id ≤ 1 + δ := by
    refine (mass_le c _).trans ?_
    linarith [(abs_le.mp (hc (1/3) ⟨by norm_num, by norm_num⟩)).2]
  have hsmall : B^2 * c.sumTo η id ≤ 1/1000 := by
    have h := (mass_le c η).trans (hg _ ⟨hη.le, by linarith⟩)
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg B)).trans (by linarith only [hs])
  have hmain : 2 * c.sumTo (1/3) (triangle c) ≤
      3214/1000 * c.sumTo (1/3) id + 2 * (B^2 * c.sumTo η id) := by
    have hf : c.below η = (c.below (1/3)).filter fun p => c.t p < η := by
      ext p
      simp only [Cloud.below, mem_filter]
      exact ⟨fun h => ⟨⟨h.1, h.2.trans_le hη'⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    simp only [Cloud.sumTo, hf, sum_filter, mul_sum, ← sum_add_distrib, id_eq]
    refine sum_le_sum fun p hp => ?_
    have hpP := (mem_filter.mp hp).1
    obtain ⟨ht, ht'⟩ := c.loc p hpP
    have hw := (weight c hpP).1
    split
    next =>
      have hr := mul_le_mul_of_nonneg_left (rough c hg hB ⟨ht.le, ht'.le⟩) hw
      linarith only [hr, mul_nonneg hw ht.le]
    next h =>
      have ha := sharp c hg hc hd ht'.le ht
      have hb : 2 * triangle c (c.t p) ≤ 3214/1000 * c.t p := by
        linarith only [ha, he, le_of_not_gt h]
      linarith only [mul_le_mul_of_nonneg_left hb hw]
  rw [cross_reduce]
  linarith only [hmain, hmass, hsmall, hd']

theorem Regular.cross_bound {c : ℕ → Cloud} {B : ℝ} (hc : Regular c B) :
    ∀ᶠ n in atTop, (c n).triples cross ≤ 23/1000 := by
  have hB : 0 < B := by linarith [hc.1]
  let η := min (1/3 : ℝ) ((1/1000) / B^3)
  have hη : 0 < η := by unfold η; positivity
  have hs : B^3 * η ≤ 1/1000 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  let δ := min (1/1000 : ℝ) ((η/1000) / (6+2*B))
  have hd : 0 < δ := by unfold δ; positivity
  have he : (6+2*B)*δ ≤ η/1000 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  filter_upwards [hc.2.2 δ hd] with n hn
  exact cross_estimate (c n) (hc.2.1 n) hn hB.le hη (min_le_left _ _) hs hd.le
    (min_le_left _ _) he

end ThreeSieve
