import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Choose

/-! Reduction of Martin's ideal avoidance problem to forbidden integer residues. -/

open NumberField Ideal

namespace ThreeSieve.Martin

variable {K : Type*} [Field K] [NumberField K]

/-- For each rational prime, a single integer avoids all relevant primes above it. -/
def Admissible (a : Ideal (𝓞 K)) (α : 𝓞 K) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ n : ℤ, ∀ P : Ideal (𝓞 K), P.IsPrime → a ≤ P →
    (P.under ℤ).absNorm = p → α + (n : 𝓞 K) ∉ P

private structure Hit (a : Ideal (𝓞 K)) (α : 𝓞 K) (p : ℕ) (b : ℤ) (P : Ideal (𝓞 K)) : Prop where
  maximal : P.IsMaximal
  over : (P.under ℤ).absNorm = p
  contains : a ≤ P
  mem : α + (b : 𝓞 K) ∈ P

variable {a : Ideal (𝓞 K)} {α : 𝓞 K} {p : ℕ} {x y : ℤ} {P Q : Ideal (𝓞 K)}

omit [NumberField K] in
private lemma shift_mem (hp : (P.under ℤ).absNorm = p) (hx : α + (x : 𝓞 K) ∈ P)
    (hxy : x ≡ y [ZMOD (p : ℤ)]) : α + (y : 𝓞 K) ∈ P := by
  have hsub : ((y - x : ℤ) : 𝓞 K) ∈ P := by
    rw [Int.cast_mem_ideal_iff, hp]
    exact hxy.dvd
  rw [Int.cast_sub] at hsub
  simpa only [add_assoc, add_sub_cancel] using P.add_mem hx hsub

omit [NumberField K] in
private lemma Hit.distinct (hx : Hit a α p x P) (hy : Hit a α p y Q)
    (hxb : x ∈ Finset.Ico (0 : ℤ) (p : ℤ)) (hyb : y ∈ Finset.Ico (0 : ℤ) (p : ℤ))
    (hne : x ≠ y) : P ≠ Q := by
  rintro rfl
  obtain ⟨hx₀, hxp⟩ := Finset.mem_Ico.mp hxb
  obtain ⟨hy₀, hyp⟩ := Finset.mem_Ico.mp hyb
  have hm : ((y - x : ℤ) : 𝓞 K) ∈ P := by
    simpa only [Int.cast_sub, add_sub_add_left_eq_sub] using P.sub_mem hy.mem hx.mem
  rw [Int.cast_mem_ideal_iff, hx.over, ← Int.modEq_iff_dvd, Int.ModEq,
    Int.emod_eq_of_lt hx₀ hxp, Int.emod_eq_of_lt hy₀ hyp] at hm
  exact hne hm

/-- Distinct residues give pairwise coprime ideals whose product divides `(p)`.
Each factor contributes at least one power of `p` to the norm. -/
private lemma card_le_degree (hp : p.Prime) (s : Finset ℤ)
    (hb : s ⊆ Finset.Ico (0 : ℤ) (p : ℤ)) (hs : ∀ b ∈ s, ∃ M, Hit a α p b M) :
    s.card ≤ Module.finrank ℚ K := by
  choose! M hM using hs
  have hle : Ideal.span {(p : 𝓞 K)} ≤ ∏ b ∈ s, M b := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · refine le_iInf₂ fun b h => (Ideal.span_singleton_le_iff_mem _).mpr ?_
      exact (hM b h).over ▸ Int.absNorm_under_mem (M b)
    · intro x hx y hy hne
      exact Ideal.isCoprime_iff_sup_eq.mpr ((hM x hx).maximal.coprime_of_ne
        (hM y hy).maximal ((hM x hx).distinct (hM y hy) (hb hx) (hb hy) hne))
  have hnorm := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hnorm
  apply (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
  refine dvd_trans ?_ hnorm
  rw [← Finset.prod_const]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun b h =>
    (hM b h).over ▸ Int.absNorm_under_dvd_absNorm (M b)

omit [NumberField K] in
private lemma card_lt_prime (hp : p.Prime) (hα : Admissible a α) (s : Finset ℤ)
    (hb : s ⊆ Finset.Ico (0 : ℤ) (p : ℤ)) (hs : ∀ b ∈ s, ∃ M, Hit a α p b M) :
    s.card < p := by
  obtain ⟨n, hn⟩ := hα p hp
  have hpos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
  have hlt : s ⊂ Finset.Ico (0 : ℤ) (p : ℤ) := by
    refine ⟨hb, fun h => ?_⟩
    have hm : n % (p : ℤ) ∈ s := h (Finset.mem_Ico.mpr
      ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩)
    obtain ⟨M, hM⟩ := hs _ hm
    exact hn M hM.maximal.isPrime hM.contains hM.over
      (shift_mem hM.over hM.mem (Int.emod_emod _ _))
  simpa only [Int.card_Ico, sub_zero, Int.toNat_natCast] using Finset.card_lt_card hlt

/-- Avoiding the forbidden residue classes ensures coprimality with `a`. -/
theorem exists_bad (hK : Module.finrank ℚ K = 3) (a : Ideal (𝓞 K)) (ha : a ≠ ⊥)
    (α : 𝓞 K) (hα : Admissible a α) :
    ∃ bad : ℕ → Finset ℤ,
      (∀ p ∈ a.absNorm.primeFactors, (bad p).card ≤ min 3 (p - 1)) ∧
      ∀ n : ℤ, (∀ p ∈ a.absNorm.primeFactors, ∀ b ∈ bad p, ¬ (n ≡ b [ZMOD (p : ℤ)])) →
        a ⊔ Ideal.span {α + (n : 𝓞 K)} = ⊤ := by
  classical
  let bad := fun p : ℕ => (Finset.Ico (0 : ℤ) (p : ℤ)).filter (fun b => ∃ M, Hit a α p b M)
  refine ⟨bad, ?_, ?_⟩
  · intro p hp
    have hprime := (Nat.mem_primeFactors.mp hp).1
    have hb : bad p ⊆ Finset.Ico (0 : ℤ) (p : ℤ) := Finset.filter_subset _ _
    have hs : ∀ b ∈ bad p, ∃ M, Hit a α p b M := fun _ h => (Finset.mem_filter.mp h).2
    exact le_min ((card_le_degree hprime _ hb hs).trans_eq hK)
      (Nat.le_sub_one_of_lt (card_lt_prime hprime hα _ hb hs))
  intro n hn
  by_contra hnt
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hnt
  rw [sup_le_iff, Ideal.span_singleton_le_iff_mem] at hle
  let p := (M.under ℤ).absNorm
  have : NeZero M := ⟨Ideal.IsMaximal.ne_bot_of_isIntegral_int M⟩
  have hp : p.Prime := Nat.absNorm_under_prime M
  have hd : p ∣ a.absNorm := (Int.absNorm_under_dvd_absNorm M).trans
    (Ideal.absNorm_dvd_absNorm_of_le hle.1)
  have hp' : p ∈ a.absNorm.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, hd, Ideal.absNorm_eq_zero_iff.not.mpr ha⟩
  have hpos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
  have hmod : n ≡ n % (p : ℤ) [ZMOD (p : ℤ)] := (Int.emod_emod _ _).symm
  apply hn p hp' _ _ hmod
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
    ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩,
    M, hM, rfl, hle.1, shift_mem rfl hle.2 hmod⟩

end ThreeSieve.Martin
