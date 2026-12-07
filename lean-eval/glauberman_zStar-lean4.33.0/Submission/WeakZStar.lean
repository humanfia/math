import Submission.SecondInvolution
import Submission.BrauerSuzukiExt.BenderSuzuki.PFAppendixII.QuotientCentral

namespace Submission

theorem oddCore_eq_pPrimeCore_two
    (G : Type*) [Group G] : oddCore G = pPrimeCore 2 G := by
  apply le_antisymm
  · rw [oddCore]
    apply iSup_le
    intro H
    apply le_sSup
    exact ⟨H.2.1, by simpa using H.2.2⟩
  · rw [pPrimeCore]
    apply sSup_le
    intro H hH
    exact le_iSup (fun K : OddNormalSubgroup G ↦ K.1)
      ⟨H, hH.1, by simpa using hH.2⟩

theorem involution_commutator_mem_oddCore_of_equiv_quaternion_two_pow
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) {k : ℕ} (hk : 1 ≤ k)
    (hQ : Nonempty (P ≃* QuaternionGroup (2 ^ k)))
    (t : G) (ht1 : t ≠ 1) (ht2 : t * t = 1) :
    ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ oddCore G := by
  have hn : 3 ≤ k + 2 := by omega
  have hQ' : Nonempty (P ≃* QuaternionGroup (2 ^ ((k + 2) - 2))) := by
    have hkcalc : k + 2 - 2 = k := by omega
    rw [hkcalc]
    exact hQ
  have htI : BenderSuzuki.PFAppendixIII.IsInvolution t :=
    ⟨ht1, by simpa [pow_two] using ht2⟩
  have htcenter :=
    BenderSuzuki.PFAppendixII.quotient_involution_central_public
      P hn hQ' t htI
  intro g
  rw [oddCore_eq_pPrimeCore_two]
  apply (QuotientGroup.eq_one_iff
    (N := pPrimeCore 2 G) (g * t * g⁻¹ * t⁻¹)).mp
  change
    QuotientGroup.mk' (pPrimeCore 2 G) g *
        QuotientGroup.mk' (pPrimeCore 2 G) t *
        (QuotientGroup.mk' (pPrimeCore 2 G) g)⁻¹ *
        (QuotientGroup.mk' (pPrimeCore 2 G) t)⁻¹ = 1
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  exact Subgroup.mem_center_iff.mp htcenter
    (QuotientGroup.mk' (pPrimeCore 2 G) g)

theorem center_ne_bot_of_equiv_quaternion_two_pow
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (hcore : oddCore G = ⊥)
    {k : ℕ} (hk : 1 ≤ k)
    (hQ : Nonempty (P ≃* QuaternionGroup (2 ^ k))) :
    Subgroup.center G ≠ ⊥ := by
  obtain ⟨t, ht1, ht2, _, _⟩ :=
    exists_weaklyClosedIn_involution_of_equiv_quaternion P ⟨2 ^ k, hQ⟩
  have hcomm :=
    involution_commutator_mem_oddCore_of_equiv_quaternion_two_pow
      P hk hQ t ht1 ht2
  have htcenter : t ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hg := hcomm g
    rw [hcore] at hg
    have hcommEq : g * t * g⁻¹ * t⁻¹ = 1 := by
      simpa only [Subgroup.mem_bot] using hg
    have hconj : g * t * g⁻¹ = t := mul_inv_eq_one.mp hcommEq
    exact mul_inv_eq_iff_eq_mul.mp hconj
  intro hcenter
  rw [hcenter] at htcenter
  exact ht1 (by simpa using htcenter)

theorem not_equiv_quaternion_sylow_of_weakZStar_counterexample
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) :
    ¬ ∃ k : ℕ, 1 ≤ k ∧ Nonempty (P ≃* QuaternionGroup (2 ^ k)) := by
  rintro ⟨k, hk, hQ⟩
  exact center_ne_bot_of_equiv_quaternion_two_pow P hcore hk hQ
    (center_eq_bot_of_weakZStar_counterexample hsmaller t P hcounter hcore)

theorem not_hasUniqueInvolution_of_weakZStar_counterexample
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) : ¬ HasUniqueInvolution (P : Subgroup G) := by
  intro hunique
  rcases isCyclic_or_equiv_quaternion_of_unique_involution P hunique with
    hcyclic | hquaternion
  · exact not_isCyclic_sylow_of_weakZStar_counterexample
      hsmaller t P hcounter hcore hcyclic
  · exact not_equiv_quaternion_sylow_of_weakZStar_counterexample
      hsmaller t P hcounter hcore hquaternion

theorem exists_second_involution
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) :
    ∃ x : G, x ∈ P ∧ x ≠ 1 ∧ x * x = 1 ∧ x ≠ t := by
  have hnotunique :=
    not_hasUniqueInvolution_of_weakZStar_counterexample
      hsmaller t P hcounter hcore
  by_contra hsecond
  push Not at hsecond
  apply hnotunique
  let tP : P := ⟨t, hcounter.2.2.1.1⟩
  refine ⟨tP, ?_, ?_⟩
  · exact ⟨hcounter.1, hcounter.2.1⟩
  · intro x hx
    apply Subtype.ext
    exact hsecond x x.property hx.1 hx.2

def SecondInvolutionWitness
    {G : Type*} [Group G] (t : G) (P : Subgroup G) :=
  {x : G // x ∈ P ∧ x ≠ 1 ∧ x * x = 1 ∧ ¬ IsConj t x}

theorem nonempty_secondInvolutionWitness
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) : Nonempty (SecondInvolutionWitness t P) := by
  obtain ⟨x, hxP, hx1, hx2, hxt⟩ :=
    exists_second_involution hsmaller t P hcounter hcore
  exact ⟨⟨x, hxP, hx1, hx2,
    second_involution_not_isConj t x P hcounter.2.2.1 hxP hxt⟩⟩

end Submission
