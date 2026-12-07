import Submission.InvolutionCharacterKernel
import Submission.MinimalCounterexample

namespace Submission

open CategoryTheory

noncomputable section

private theorem ordinaryIrrep_rep_nontrivial_for_kernel
    {G : Type*} [Group G] (χ : OrdinaryIrrep G) : Nontrivial χ.rep := by
  letI : Representation.IsIrreducible (FDRep.ρ χ.rep) :=
    IrrepIndex.rep_isIrreducible χ
  apply not_subsingleton_iff_nontrivial.mp
  intro hsub
  letI : Subsingleton χ.rep := hsub
  apply bot_ne_top (α := Subrepresentation (FDRep.ρ χ.rep))
  apply le_antisymm bot_le
  intro v _
  exact Subsingleton.elim v 0

theorem ordinaryIrrep_eq_trivial_of_ker_eq_top
    {G : Type*} [Group G]
    (χ : OrdinaryIrrep G)
    (hker : MonoidHom.ker (FDRep.ρ χ.rep) = ⊤) :
    χ = trivialOrdinaryIrrep G := by
  letI : Nontrivial χ.rep := ordinaryIrrep_rep_nontrivial_for_kernel χ
  letI : Simple χ.rep := IrrepIndex.rep_simple χ
  obtain ⟨v, hv⟩ := exists_ne (0 : χ.rep)
  have hρ (g : G) : FDRep.ρ χ.rep g = 1 := by
    rw [← MonoidHom.mem_ker]
    rw [hker]
    exact Subgroup.mem_top g
  let T : FDRep ℂ G := FDRep.of (Representation.trivial ℂ G ℂ)
  let TS : SimpleFDRep ℂ G := trivialSimpleFDRep G
  have hT : T = TS.1 := rfl
  letI : Simple T := hT ▸ TS.2
  let F := forget₂ (FDRep ℂ G) (Rep ℂ G)
  let fRep : F.obj T ⟶ F.obj χ.rep := by
    change Rep.of (FDRep.ρ T) ⟶ Rep.of (FDRep.ρ χ.rep)
    exact Rep.ofHom
      { toLinearMap := LinearMap.toSpanSingleton ℂ χ.rep v
        isIntertwining' := by
          intro g
          apply LinearMap.ext
          intro c
          simp [T, LinearMap.toSpanSingleton_apply, hρ g,
            Representation.trivial] }
  let fFD : T ⟶ χ.rep := F.preimage fRep
  have hfRep : fRep ≠ 0 := by
    intro hf
    have hvalue := CategoryTheory.ConcreteCategory.congr_hom hf (1 : ℂ)
    apply hv
    change (LinearMap.toSpanSingleton ℂ χ.rep v) 1 = 0 at hvalue
    simpa only [LinearMap.toSpanSingleton_apply, one_smul] using hvalue
  have hfFD : fFD ≠ 0 := by
    intro hf
    apply hfRep
    rw [← F.map_preimage fRep]
    have : F.preimage fRep = 0 := by simpa [fFD] using hf
    rw [this]
    simp
  letI : IsIso fFD := (CategoryTheory.isIso_iff_nonzero fFD).2 hfFD
  let htrivial := (trivialOrdinaryIrrep_rep_iso G).some
  let hχtrivial : χ.rep ≅ (trivialOrdinaryIrrep G).rep :=
    (asIso fFD).symm.trans htrivial.symm
  rw [← IrrepIndex.mk_rep χ,
    ← IrrepIndex.mk_rep (trivialOrdinaryIrrep G)]
  apply Quotient.sound
  exact ⟨hχtrivial⟩

theorem nontrivial_character_involution_ne_degree
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥)
    (χ : PrincipalOrdinaryIrrep G)
    (hχ : χ.1 ≠ trivialOrdinaryIrrep G) :
    χ.1.character t ≠ χ.1.character 1 := by
  intro htχ
  let M := MonoidHom.ker (FDRep.ρ χ.1.rep)
  have htM : t ∈ M :=
    involution_mem_ker_of_character_eq_degree χ.1 t hcounter.2.1 htχ
  have hMtop : M = ⊤ := by
    by_contra hMproper
    exact involution_not_mem_proper_normal_of_weakZStar_counterexample
      hsmaller t P hcounter hcore M (ordinaryIrrep_ker_normal χ.1)
        hMproper htM
  exact hχ (ordinaryIrrep_eq_trivial_of_ker_eq_top χ.1 hMtop)

end

end Submission
