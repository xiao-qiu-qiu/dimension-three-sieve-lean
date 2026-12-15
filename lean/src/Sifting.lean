import CloudSieve
import Positive
import Window
import LimitLaw
import OneSidedMass
import Fill

namespace ThreeSieve

/-- One absolute radius, chosen before the growth constant and all samples. -/
theorem strict_cloud : ∃ s : ℝ, 1 < s ∧ s < 639/100 ∧ CloudSieve s := by
  obtain ⟨μ,hμ⟩ := law_exists
  obtain ⟨a,b,J,δ,ha,hab,hb,hδ,hw⟩ := window_exists hμ
  refine ⟨1+2*b, by linarith, ?_, cloud_sieve_of_energy ha hab hb ?_⟩
  · unfold h at hb
    linarith
  exact fun _ _ _ hc => Certificate.eventual_positive hc hδ hw

theorem one_sided_of_cloud {s : ℝ} (hs : CloudSieve s) :
    ∀ B : ℝ, 0 ≤ B → ∃ Z η : ℝ, 2 ≤ Z ∧ 0 < η ∧
    ∀ z : ℝ, Z ≤ z → ∀ g : ℕ → ℝ, OneSided B z g →
    ∀ (Ω : Type) (t : Finset Ω) (wt : Ω → ℝ) (hits : Ω → Factors) (X : ℝ),
    (∀ x ∈ t, 0 ≤ wt x) → 0 < X →
    remainder (moduli (primes z) (z ^ s))
      (fun e => intersectionMass t wt hits e - X * density g e) ≤ η * (X * V (primes z) g) →
    (1/10000) * A * X * V (primes z) g ≤ survivors t wt hits (primes z) := by
  intro B hB
  obtain ⟨K,hK,hprimes⟩ := one_sided_mass B hB
  obtain ⟨L,N,hL,hN,η,hη,hfill⟩ := fill_cloud hs hK
  obtain ⟨Z,hZ,hp⟩ := hprimes L N hL hN
  refine ⟨Z,η,hZ,hη,?_⟩
  intro z hz g hg
  obtain ⟨c,hP,hg',ht,hgrowth,hcells⟩ := hp z hz g hg
  have hd := hfill c hgrowth hcells
  rw [Cloud.Sift, hP, hg', ht, prime_moduli (by linarith : 1 < z) s] at hd
  exact hd

end ThreeSieve
