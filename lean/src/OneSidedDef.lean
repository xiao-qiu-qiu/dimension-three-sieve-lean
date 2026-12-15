import CloudSieveDef

namespace ThreeSieve
open Finset Real
noncomputable section

def OneSided (B z : ℝ) (g : ℕ → ℝ) : Prop :=
  (∀ p ∈ primes z, 0 ≤ g p ∧ g p < 1) ∧
  ∀ w y : ℝ, 2 ≤ w → w ≤ y → y ≤ z →
    (∏ p ∈ (primes y).filter (fun p : ℕ => w ≤ (p:ℝ)), (1-g p)⁻¹) ≤
      (log y / log w)^3 * (1+B/log w)

def Cloud.Sift (c : Cloud) (s η : ℝ) : Prop :=
  ∀ (Ω : Type) (t : Finset Ω) (wt : Ω → ℝ) (hits : Ω → Factors) (X : ℝ),
  (∀ x ∈ t, 0 ≤ wt x) → 0 < X →
  remainder (c.P.powerset.filter fun e => shift c.t e < s)
    (fun e => intersectionMass t wt hits e - X * density c.g e) ≤ η * (X * V c.P c.g) →
  (1/10000) * A * X * V c.P c.g ≤ survivors t wt hits c.P

def Cloud.extra (c : Cloud) (p : ℕ) (u v : ℝ) (hp : p ∉ c.P)
    (hu : 0 < u ∧ u < 1) (hv : 0 ≤ v ∧ v ≤ 1/2) (hf : ∀ q ∈ c.P, c.t q ≠ u) :
    Cloud where
  P := insert p c.P
  t := fun q => if q = p then u else c.t q
  g := fun q => if q = p then v else c.g q
  loc := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simpa using hu
    have hn : q ≠ p := by rintro rfl; contradiction
    simpa [hn] using c.loc q hq
  prob := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp only [ite_true]
      exact ⟨hv.1, by linarith [hv.2]⟩
    have hn : q ≠ p := by rintro rfl; contradiction
    simpa [hn] using c.prob q hq
  inj := by
    intro q hq r hr he
    simp only [Finset.mem_coe, mem_insert] at hq hr
    dsimp only at he
    split_ifs at he with hq' hr' hr'
    · exact hq'.trans hr'.symm
    · exact (hf r (hr.resolve_left hr') he.symm).elim
    · exact (hf q (hq.resolve_left hq') he).elim
    exact c.inj (hq.resolve_left hq') (hr.resolve_left hr') he

end
end ThreeSieve
