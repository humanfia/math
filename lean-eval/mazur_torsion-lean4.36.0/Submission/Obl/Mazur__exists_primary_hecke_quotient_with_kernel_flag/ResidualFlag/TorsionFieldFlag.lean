import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag.EisensteinFlags
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag.FrobeniusTower
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
open NumberField
noncomputable section
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod ℓ) V]
private theorem pullback_flag {G H : Type*} [Group G] [Group H] (π : G →* H)
    (ρ : Representation (ZMod ℓ) G V) (ρ' : Representation (ZMod ℓ) H V)
    (χ : G →* (ZMod ℓ)ˣ) (χ' : H →* (ZMod ℓ)ˣ)
    (hρ : ∀ g, ρ' (π g) = ρ g) (hχ : ∀ g, χ' (π g) = χ g)
    (hf : Relation.ReflTransGen (EisensteinStep (ρ := ρ') χ') ⊥ ⊤) :
    Relation.ReflTransGen (EisensteinStep (ρ := ρ) χ) ⊥ ⊤ := by
  let r (S : Subrepresentation ρ') : Subrepresentation ρ :=
    ⟨S.toSubmodule,fun g _ hx ↦ hρ g ▸ S.apply_mem_toSubmodule (π g) hx⟩
  have hs : EisensteinStep (ρ := ρ') χ' ≤ Function.onFun (EisensteinStep (ρ := ρ) χ) r := by
    rintro S T ⟨v,hv,he,ha⟩
    refine ⟨v,hv,he,?_⟩
    rcases ha with h | h
    · exact Or.inl fun g ↦ hρ g ▸ h (π g)
    · exact Or.inr fun g ↦ hρ g ▸ hχ g ▸ h (π g)
  exact Relation.ReflTransGen.lift r hs ⊥ ⊤ hf
/-- Frobenius has the specified nilpotent Eisenstein polynomial on a residual
representation. Then the representation has a complete flag of the two
characters, for any finite Galois field through which the action factors. -/
theorem filtration_from_good_primes (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    [Module.Finite (ZMod ℓ) V] (ρ : Representation (ZMod ℓ) Gal(E/ℚ) V)
    (χ : Gal(E/ℚ) →* (ZMod ℓ)ˣ) (bad : Finset ℕ)
    (hχ : ∀ (Q : PrimeIdeal E), (rationalPrime E Q).val ∉ bad → ∀ g, IsArithFrobAt ℤ g Q.asIdeal →
      (χ g).val = ((rationalPrime E Q).val : ZMod ℓ))
    (hES : ∀ (Q : PrimeIdeal E), (rationalPrime E Q).val ∉ bad → ∀ g, IsArithFrobAt ℤ g Q.asIdeal →
      IsNilpotent ((ρ g-1)*(ρ g-((rationalPrime E Q).val : ZMod ℓ) • 1))) :
    Relation.ReflTransGen (EisensteinStep (ρ := ρ) χ) ⊥ ⊤ := by
  classical
  let N := χ.ker ⊓ ρ.ker
  let F := IntermediateField.fixedField N
  let π : Gal(E/ℚ) →* Gal(F/ℚ) := AlgEquiv.restrictNormalHom F
  let e := IsGalois.normalAutEquivQuotient N
  have he (g : Gal(E/ℚ)) : e.symm (π g) = (g : Gal(E/ℚ) ⧸ N) := by
    exact e.symm_apply_eq.mpr (IsGalois.normalAutEquivQuotient_apply N g).symm
  let ρ' : Representation (ZMod ℓ) Gal(F/ℚ) V :=
    (QuotientGroup.lift N ρ inf_le_right).comp e.symm.toMonoidHom
  let χ' : Gal(F/ℚ) →* (ZMod ℓ)ˣ := (QuotientGroup.lift N χ inf_le_left).comp e.symm.toMonoidHom
  have hr (g) : ρ' (π g) = ρ g := by
    change QuotientGroup.lift N ρ inf_le_right (e.symm (π g)) = _
    rw [he,QuotientGroup.lift_mk]
  have hc (g) : χ' (π g) = χ g := by
    change QuotientGroup.lift N χ inf_le_left (e.symm (π g)) = _
    rw [he,QuotientGroup.lift_mk]
  have hfaith (g) (h1 : χ' g = 1) (h2 : ρ' g = 1) : g = 1 := by
    obtain ⟨s,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := F) E g
    change χ' (π s) = 1 at h1
    change ρ' (π s) = 1 at h2
    rw [hr] at h2
    rw [hc] at h1
    have hsn : s ∈ N := ⟨h1,h2⟩
    change π s = 1
    apply e.symm.injective
    rw [he,map_one]
    exact (QuotientGroup.eq_one_iff s).mpr hsn
  let extra := (discr F).natAbs.primeFactors
  have lift (P : PrimeIdeal F) (hb : (rationalPrime F P).val ∉ bad ∪ extra) (g : Gal(F/ℚ))
      (hg : IsArithFrobAt ℤ g P.asIdeal) : ∃ (Q : PrimeIdeal E) (t : Gal(E/ℚ)),
      (rationalPrime E Q).val ∉ bad ∧ rationalPrime E Q = rationalPrime F P ∧
      π t = g ∧ IsArithFrobAt ℤ t Q.asIdeal := by
    obtain ⟨Q,t,_,hp,ht,hT⟩ := lift_frob E F P g
      (fun h ↦ hb (Finset.mem_union_right _ h)) hg
    exact ⟨Q,t,hp ▸ (fun h ↦ hb (Finset.mem_union_left _ h)),hp,ht,hT⟩
  apply pullback_flag π ρ ρ' χ χ' hr hc
  apply filtration_of_frobenius_character F ρ' χ' (bad ∪ extra) hfaith
  · intro P hb g hg
    obtain ⟨Q,t,hb',hp,rfl,hT⟩ := lift P hb g hg
    rw [hc,hχ Q hb' t hT,hp]
  · intro P hb g hg
    obtain ⟨Q,t,hb',hp,rfl,hT⟩ := lift P hb g hg
    rw [hr,← hp]
    exact hES Q hb' t hT
/-- At every good prime assume the residual arithmetic Frobenius satisfies
the Eisenstein polynomial up to nilpotence. The resulting full flag has
one-dimensional trivial or cyclotomic factors. -/
theorem torsion_field_eisenstein_flag (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    [Module.Finite (ZMod ℓ) V] (ρ : Representation (ZMod ℓ) Gal(E/ℚ) V)
    {ζ : E} (hζ : IsPrimitiveRoot ζ ℓ) (bad : Finset ℕ)
    (hES : ∀ (Q : PrimeIdeal E), (rationalPrime E Q).val ∉ bad → ∀ g, IsArithFrobAt ℤ g Q.asIdeal →
      IsNilpotent ((ρ g-1)*(ρ g-((rationalPrime E Q).val : ZMod ℓ) • 1))) :
    Relation.ReflTransGen (EisensteinStep (ρ := ρ) (hζ.autToPow ℚ)) ⊥ ⊤ := by
  apply filtration_from_good_primes E ρ (hζ.autToPow ℚ) (insert ℓ bad)
  · exact fun Q hb g hF ↦ cyclotomic_frob E ℓ hζ Q g hF (fun e ↦ hb (e ▸ Finset.mem_insert_self ..))
  · exact fun Q hb ↦ hES Q (fun h ↦ hb (Finset.mem_insert_of_mem h))
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
