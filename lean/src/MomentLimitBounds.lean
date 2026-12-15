import PrimeMoments

namespace ThreeSieve
open Finset Filter
open scoped Topology

/-- Uniform error at the scale preserved by one more summation over a cloud. -/
def MomentClose (f g : ℕ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Set.Icc (0 : ℝ) 1,
    |f n x - g n x| ≤ ε * Real.sqrt x

structure MomentEstimates (c : ℕ → Cloud) (B : ℝ) : Prop where
  bound : 3 ≤ B
  power : ∀ k : ℕ, 0 < k → MomentClose
    (fun n x => (c n).sumTo x (fun t => t^k)) (fun _ x => 3 / k * x^k)
  sum_sqrt : ∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, (c n).sumTo x Real.sqrt ≤ 8 * B * Real.sqrt x
  half_band : Tendsto (fun n => (c n).sumTo 1 (fun _ => 1) -
    (c n).sumTo (1/2) (fun _ => 1)) atTop (𝓝 (3 * Real.log 2))

namespace MomentClose

variable {f g h : ℕ → ℝ → ℝ} {c : ℕ → Cloud} {B : ℝ}

theorem trans (hf : MomentClose f g) (hg : MomentClose g h) : MomentClose f h := by
  intro ε hε
  filter_upwards [hf (ε/2) (half_pos hε), hg (ε/2) (half_pos hε)] with n hn hn' x hx
  exact (abs_sub_le (f n x) (g n x) (h n x)).trans (by linarith only [hn x hx, hn' x hx])

theorem const_mul (hf : MomentClose f g) (a : ℝ) :
    MomentClose (fun n x => a * f n x) (fun n x => a * g n x) := by
  intro ε hε
  have ha : 0 < |a| + 1 := by positivity
  filter_upwards [hf (ε / (|a| + 1)) (by positivity)] with n hn x hx
  rw [← mul_sub, abs_mul]
  calc
    _ ≤ (|a| + 1) * (ε / (|a| + 1) * Real.sqrt x) :=
      mul_le_mul (by linarith) (hn x hx) (abs_nonneg _) ha.le
    _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ ha.ne']

theorem tendsto {x L : ℝ} (hf : MomentClose f g) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hg : Tendsto (fun n => g n x) atTop (𝓝 L)) :
    Tendsto (fun n => f n x) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds] at hg ⊢
  intro ε hε
  filter_upwards [hf (ε/2) (half_pos hε), hg (ε/2) (half_pos hε)] with n hn hn'
  rw [Real.dist_eq] at hn' ⊢
  have hs : Real.sqrt x ≤ 1 := by simpa using Real.sqrt_le_sqrt hx.2
  have he := (hn x hx).trans (mul_le_of_le_one_right (half_pos hε).le hs)
  exact (abs_sub_le (f n x) (g n x) L).trans_lt (by linarith only [he, hn'])

/-- Both the middle sum (`d = id`) and the outer sum (`d = edge`) preserve the error. -/
theorem sumTo (hf : MomentClose f g) (est : MomentEstimates c B)
    (w d : ℝ → ℝ) (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, |w t| ≤ 1)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, d t ∈ Set.Icc (0 : ℝ) t) :
    MomentClose (fun n x => (c n).sumTo x (fun t => w t * f n (d t)))
      (fun n x => (c n).sumTo x (fun t => w t * g n (d t))) := by
  intro ε hε
  have hB : 0 < 8 * B := by linarith [est.bound]
  let δ := ε / (8 * B)
  have hδ : 0 < δ := div_pos hε hB
  filter_upwards [hf δ hδ] with n hn x hx
  calc
    _ ≤ δ * (c n).sumTo x Real.sqrt := by
      unfold Cloud.sumTo
      rw [← sum_sub_distrib, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
      have hp' := (mem_filter.mp hp).1
      obtain ⟨ht, ht'⟩ := (c n).loc p hp'
      obtain ⟨hg, hg'⟩ := (c n).prob p hp'
      have hwgt : 0 ≤ hitWeight (c n).g p := mul_nonneg hg (sub_nonneg.mpr hg'.le)
      have hdt := hd _ ⟨ht.le, ht'.le⟩
      rw [← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg hwgt, abs_mul, mul_left_comm δ]
      refine mul_le_mul_of_nonneg_left ?_ hwgt
      refine (mul_le_of_le_one_left (abs_nonneg _) (hw _ ⟨ht.le, ht'.le⟩)).trans ?_
      exact (hn _ ⟨hdt.1, hdt.2.trans ht'.le⟩).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdt.2) hδ.le)
    _ ≤ δ * (8 * B * Real.sqrt x) := mul_le_mul_of_nonneg_left (est.sum_sqrt n x hx) hδ.le
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hB.ne']

end MomentClose
end ThreeSieve
