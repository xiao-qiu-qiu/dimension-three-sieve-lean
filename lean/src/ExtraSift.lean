import OneSidedDef
import ExtraSiftSample

namespace ThreeSieve
open Finset ExtraSift

/-- Adding a factor costs `4v` in the divisor weight. The positive shift can
only shrink the set of old divisors that occur with the new factor. -/
private theorem extra_remainder (P : Factors) (p : ℕ) (hp : p ∉ P)
    (t t' : ℕ → ℝ) (s v : ℝ) (ht : ∀ q ∈ P, t' q = t q) (hu : 0 < t' p)
    (hv : 0 ≤ v ∧ v ≤ 1/2) (r r' : Factors → ℝ)
    (hr : ∀ e ⊆ P, r' e = r e ∧ r' (insert p e) = v * r e) :
    remainder ((insert p P).powerset.filter fun e => shift t' e < s) r' ≤
      3 * remainder (P.powerset.filter fun e => shift t e < s) r := by
  rw [remainder, remainder, sum_filter, sum_filter, sum_powerset_insert hp,
    ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun e he => ?_
  have heP := mem_powerset.mp he
  have hpe := notMem_mono heP hp
  have hshift : shift t' e = shift t e := sum_congr rfl fun q hq => ht q (heP hq)
  have hins : shift t' (insert p e) = t' p + shift t e := by
    unfold shift at *
    rw [sum_insert hpe, hshift]
  rw [hshift, hins, (hr e heP).1, (hr e heP).2, card_insert_of_notMem hpe,
    pow_succ, abs_mul, abs_of_nonneg hv.1]
  by_cases h : shift t e < s
  · rw [ite_eq_left h]
    have h0 : 0 ≤ (4 : ℝ)^e.card * |r e| := by positivity
    split
    · linarith only [mul_le_mul_of_nonneg_right hv.2 h0]
    · linarith only [h0]
  · have hn : ¬ t' p + shift t e < s := by linarith
    simp [h, hn]

theorem Cloud.sift_of_extra (c : Cloud) (p : ℕ) (u v : ℝ) (hp : p ∉ c.P)
    (hu : 0 < u ∧ u < 1) (hv : 0 ≤ v ∧ v ≤ 1/2) (hf : ∀ q ∈ c.P, c.t q ≠ u)
    {s η : ℝ} (hη : 0 < η) (hs : (c.extra p u v hp hu hv hf).Sift s η) :
    c.Sift s (η/6) := by
  intro Ω t wt hits X hwt hX hr
  let C := c.extra p u v hp hu hv hf
  have hne (q) (hq : q ∈ c.P) : q ≠ p := fun h => hp (h ▸ hq)
  have ht (q) (hq : q ∈ c.P) : C.t q = c.t q := ite_eq_right (hne q hq)
  have hg (q) (hq : q ∈ c.P) : C.g q = c.g q := ite_eq_right (hne q hq)
  have htp : 0 < C.t p := by simpa [C, extra] using hu.1
  have hgp : C.g p = v := ite_eq_left rfl
  have hV : V C.P C.g = (1-v) * V c.P c.g := by
    change (∏ q ∈ insert p c.P, (1 - C.g q)) = _
    rw [prod_insert hp, hgp]
    exact congrArg ((1-v) * ·) (prod_congr rfl fun q hq => by rw [hg q hq])
  have hv' : 0 < 1-v := by linarith [hv.2]
  have hw : ∀ z ∈ t ×ˢ ({false, true} : Finset Bool), 0 ≤ weight wt v z := by
    intro z hz
    refine mul_nonneg ?_ (hwt _ (mem_product.mp hz).1)
    split
    · exact hv.1
    · exact hv'.le
  have bound := hs (Ω × Bool) (t ×ˢ {false, true}) (weight wt v) (events hits p) X hw hX
  have hr' : remainder (C.P.powerset.filter fun e => shift C.t e < s)
      (fun e => intersectionMass (t ×ˢ {false, true}) (weight wt v) (events hits p) e -
        X * density C.g e) ≤ η * (X * V C.P C.g) := by
    refine le_trans (extra_remainder c.P p hp c.t C.t s v ht htp hv
      (fun e => intersectionMass t wt hits e - X * density c.g e) _ ?_) ?_
    · intro e he
      have hpe := notMem_mono he hp
      have hd : density C.g e = density c.g e := prod_congr rfl fun q hq => hg q (he hq)
      have hd' : density C.g (insert p e) = v * density c.g e := by
        unfold density at *
        rw [prod_insert hpe, hgp, hd]
      rw [mass t wt hits p v hpe, mass_insert t wt hits p v hpe, hd, hd']
      exact ⟨rfl, by ring⟩
    · refine (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 3)).trans ?_
      have hV0 : 0 ≤ V c.P c.g := prod_nonneg fun q hq => sub_nonneg.mpr (c.prob q hq).2.le
      rw [hV]
      linarith only [mul_le_mul_of_nonneg_right hv.2
        (mul_nonneg hη.le (mul_nonneg hX.le hV0))]
  have result := bound hr'
  change 1/10000 * A * X * V C.P C.g ≤
    survivors (t ×ˢ {false, true}) (weight wt v) (events hits p) (insert p c.P) at result
  rw [hV, survive t wt hits p v hp] at result
  apply le_of_mul_le_mul_left _ hv'
  linarith only [result]

end ThreeSieve
