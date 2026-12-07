import Submission.BrauerComposition
import Submission.BrauerBlockTheory

set_option linter.style.haveILetI false

namespace Submission
open CategoryTheory
noncomputable section
noncomputable def modularRepresentationAction
    {G : Type*} [Group G] (V : FDRep BrauerField G) :
    MonoidAlgebra BrauerField G →ₐ[BrauerField] Module.End BrauerField V :=
  Representation.asAlgebraHom (FDRep.ρ V)

theorem brauerQuotientRepresentation_rho_mk
    {G : Type*} [Group G] (V : FDRep BrauerField G)
    (W : Subrepresentation (FDRep.ρ V)) (g : G) (x : V) :
    FDRep.ρ (brauerQuotientRepresentation V W) g
        (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (FDRep.ρ V g x) := by
  rfl

theorem brauerSubrepresentation_rho_val
    {G : Type*} [Group G] (V : FDRep BrauerField G)
    (W : Subrepresentation (FDRep.ρ V)) (g : G) (x : W) :
    (FDRep.ρ (brauerSubrepresentation V W) g x).1 =
      FDRep.ρ V g x.1 := by
  rfl

theorem modularRepresentationAction_subrepresentation_val
    {G : Type*} [Group G] (V : FDRep BrauerField G)
    (W : Subrepresentation (FDRep.ρ V))
    (e : MonoidAlgebra BrauerField G) (x : W) :
    (modularRepresentationAction (brauerSubrepresentation V W) e x).1 =
      modularRepresentationAction V e x.1 := by
  induction e using MonoidAlgebra.induction_on with
  | of g =>
      simp only [modularRepresentationAction, MonoidAlgebra.of_apply,
        Representation.asAlgebraHom_single, one_smul,
        brauerSubrepresentation_rho_val]
  | add left right hleft hright =>
      rw [map_add, map_add]
      change
        ((modularRepresentationAction (brauerSubrepresentation V W) left x).1 +
          (modularRepresentationAction (brauerSubrepresentation V W) right x).1) =
        modularRepresentationAction V left x.1 + modularRepresentationAction V right x.1
      exact congrArg₂ (· + ·) hleft hright
  | smul scalar element helement =>
      rw [map_smul, map_smul]
      change scalar • (modularRepresentationAction
        (brauerSubrepresentation V W) element x).1 =
          scalar • modularRepresentationAction V element x.1
      exact congrArg (scalar • ·) helement

theorem modularRepresentationAction_quotient_mk
    {G : Type*} [Group G] (V : FDRep BrauerField G)
    (W : Subrepresentation (FDRep.ρ V))
    (e : MonoidAlgebra BrauerField G) (x : V) :
    modularRepresentationAction (brauerQuotientRepresentation V W) e
        (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (modularRepresentationAction V e x) := by
  induction e using MonoidAlgebra.induction_on with
  | of g =>
      simp only [modularRepresentationAction, MonoidAlgebra.of_apply,
        Representation.asAlgebraHom_single, one_smul,
        brauerQuotientRepresentation_rho_mk]
      rfl
  | add left right hleft hright =>
      rw [map_add, map_add]
      change
        modularRepresentationAction (brauerQuotientRepresentation V W) left
            (Submodule.Quotient.mk x) +
          modularRepresentationAction (brauerQuotientRepresentation V W) right
            (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk
          (modularRepresentationAction V left x + modularRepresentationAction V right x)
      exact (congrArg₂ (· + ·) hleft hright).trans
        (Submodule.Quotient.mk_add W.toSubmodule).symm
  | smul scalar element helement =>
      rw [map_smul, map_smul]
      change scalar •
          modularRepresentationAction (brauerQuotientRepresentation V W) element
            (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk (scalar • modularRepresentationAction V element x)
      exact (congrArg (scalar • ·) helement).trans
        (Submodule.Quotient.mk_smul W.toSubmodule scalar _).symm

theorem modularRepresentationAction_subrepresentation_eq_one
    {G : Type*} [Group G] (V : FDRep BrauerField G)
    (W : Subrepresentation (FDRep.ρ V))
    (e : MonoidAlgebra BrauerField G)
    (haction : modularRepresentationAction V e = 1) :
    modularRepresentationAction (brauerSubrepresentation V W) e = 1 := by
  ext x
  apply Subtype.ext
  change (modularRepresentationAction (brauerSubrepresentation V W) e x).1 = x.1
  calc
    (modularRepresentationAction (brauerSubrepresentation V W) e x).1 =
        modularRepresentationAction V e x.1 :=
      modularRepresentationAction_subrepresentation_val V W e x
    _ = x.1 := by
      have happ := LinearMap.congr_fun haction x.1
      simpa using happ

theorem modularRepresentationAction_quotient_eq_one
    {G : Type*} [Group G] (V : FDRep BrauerField G)
    (W : Subrepresentation (FDRep.ρ V))
    (e : MonoidAlgebra BrauerField G)
    (haction : modularRepresentationAction V e = 1) :
    modularRepresentationAction (brauerQuotientRepresentation V W) e = 1 := by
  ext quotient
  induction quotient using Submodule.Quotient.induction_on W.toSubmodule with
  | _ x =>
      rw [modularRepresentationAction_quotient_mk]
      have happ := LinearMap.congr_fun haction x
      change Submodule.Quotient.mk
        (modularRepresentationAction V e x) = Submodule.Quotient.mk x
      simpa using congrArg
        (Submodule.Quotient.mk : V → V ⧸ W.toSubmodule) happ

theorem modularRepresentationAction_iso_conj
    {G : Type*} [Group G] {V W : FDRep BrauerField G}
    (isomorphism : V ≅ W) (e : MonoidAlgebra BrauerField G) :
    modularRepresentationAction W e =
      (FDRep.isoToLinearEquiv isomorphism).conj
        (modularRepresentationAction V e) := by
  induction e using MonoidAlgebra.induction_on with
  | of g =>
      simp only [modularRepresentationAction, MonoidAlgebra.of_apply,
        Representation.asAlgebraHom_single, one_smul]
      exact FDRep.Iso.conj_ρ isomorphism g
  | add left right hleft hright =>
      rw [map_add, map_add, map_add, hleft, hright]
  | smul scalar element helement =>
      rw [map_smul, map_smul, map_smul, helement]

theorem modularRepresentationAction_iso_eq_one
    {G : Type*} [Group G] {V W : FDRep BrauerField G}
    (isomorphism : V ≅ W) (e : MonoidAlgebra BrauerField G)
    (haction : modularRepresentationAction V e = 1) :
    modularRepresentationAction W e = 1 := by
  rw [modularRepresentationAction_iso_conj, haction]
  change (FDRep.isoToLinearEquiv isomorphism).conj LinearMap.id = LinearMap.id
  exact LinearEquiv.conj_id _

private theorem exists_nonzero_simpleSubrepresentation_for_action
    {G : Type*} [Group G] [Finite G]
    (V : FDRep BrauerField G) [Nontrivial V] :
    ∃ W : Subrepresentation (FDRep.ρ V),
      W.toSubmodule ≠ ⊥ ∧
        CategoryTheory.Simple (brauerSubrepresentation V W) := by
  let A := ModularGroupAlgebra G
  let R := (forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj V
  let M := R.ρ.asModule
  letI : Module.Finite BrauerField M := by
    change Module.Finite BrauerField V
    infer_instance
  letI : IsArtinian BrauerField M := inferInstance
  letI : IsArtinian A M := isArtinian_of_tower BrauerField inferInstance
  haveI : Nontrivial M := by
    change Nontrivial V
    infer_instance
  obtain ⟨S, hS⟩ := IsAtomic.exists_atom
    (α := Submodule A M)
  haveI hSsimple : IsSimpleModule A S :=
    isSimpleModule_iff_isAtom.mpr hS
  let W : Subrepresentation (FDRep.ρ V) :=
    Subrepresentation.ofSubmodule' S
  letI : Module.Finite BrauerField S :=
    Module.Finite.of_injective
      (S.subtype.restrictScalars BrauerField) S.injective_subtype
  have hWirreducible :
      Representation.IsIrreducible W.toRepresentation := by
    rw [Representation.irreducible_iff_isSimpleModule_asModule]
    let iRep : Rep.of W.toRepresentation ⟶ R :=
      Rep.ofHom
        { toLinearMap := W.toSubmodule.subtype
          isIntertwining' := by
            intro g
            ext x
            rfl }
    let iA : W.toRepresentation.asModule →ₗ[A] M :=
      (Rep.toModuleMonoidAlgebra.map iRep).hom
    let iS : W.toRepresentation.asModule →ₗ[A] S :=
      iA.codRestrict S fun x => x.property
    have hiS : Function.Bijective iS := by
      constructor
      · intro x y hxy
        apply W.toRepresentation.asModuleEquiv.injective
        apply Subtype.ext
        exact congrArg Subtype.val hxy
      · intro y
        refine ⟨W.toRepresentation.asModuleEquiv.symm
          ⟨y.1, y.2⟩, ?_⟩
        apply Subtype.ext
        rfl
    let equivalence : W.toRepresentation.asModule ≃ₗ[A] S :=
      LinearEquiv.ofBijective iS hiS
    exact IsSimpleModule.congr equivalence
  have hVsubSimple : CategoryTheory.Simple (brauerSubrepresentation V W) :=
    simple_fdRep_of_isIrreducible W.toRepresentation hWirreducible
  have hWne : W.toSubmodule ≠ ⊥ := by
    rw [← Submodule.nontrivial_iff_ne_bot]
    change Nontrivial S
    exact Submodule.nontrivial_iff_ne_bot.mpr hS.ne_bot
  exact ⟨W, hWne, hVsubSimple⟩

private theorem exists_brauerCompositionData_of_action_eq_one
    {G : Type*} [Group G] [Finite G]
    (V : FDRep BrauerField G) (e : MonoidAlgebra BrauerField G)
    (haction : modularRepresentationAction V e = 1) :
    ∃ multiplicity : BrauerIrrep G →₀ ℕ,
      brauerClassFunctionOfRep V = brauerCompositionSum multiplicity ∧
        ∀ φ, multiplicity φ ≠ 0 → modularGroupAlgebraAction φ e = 1 := by
  classical
  generalize hdimension : Module.finrank BrauerField V = dimension
  revert V
  induction dimension using Nat.strong_induction_on with
  | ind dimension inductionHypothesis =>
      intro V haction hdimension
      by_cases hzero : dimension = 0
      · have hfinrank : Module.finrank BrauerField V = 0 :=
          hdimension.trans hzero
        haveI : Subsingleton V := Module.finrank_zero_iff.mp hfinrank
        refine ⟨0, ?_, ?_⟩
        · rw [brauerCompositionSum_zero]
          apply Subtype.ext
          funext g
          have hrho : FDRep.ρ V (g : G) = 0 := Subsingleton.elim _ _
          simp [brauerClassFunctionOfRep, brauerCharacter,
            modularEigenvalues, hrho, hfinrank]
        · intro φ hnonzero
          exact (hnonzero rfl).elim
      · haveI : Nontrivial V := by
          rw [← not_subsingleton_iff_nontrivial]
          intro hsub
          haveI : Subsingleton V := hsub
          have hfinrank : Module.finrank BrauerField V = 0 :=
            Module.finrank_eq_zero_of_subsingleton BrauerField V
          exact hzero (hdimension ▸ hfinrank)
        obtain ⟨W, hWne, hWsimple⟩ :=
          exists_nonzero_simpleSubrepresentation_for_action V
        let Vsub : FDRep BrauerField G := brauerSubrepresentation V W
        let Vquot : FDRep BrauerField G := brauerQuotientRepresentation V W
        let φ : BrauerIrrep G :=
          IrrepIndex.mk (⟨Vsub, hWsimple⟩ : SimpleFDRep BrauerField G)
        have hsubIso : Nonempty (φ.rep ≅ Vsub) :=
          IrrepIndex.rep_mk_iso
            (⟨Vsub, hWsimple⟩ : SimpleFDRep BrauerField G)
        have hsubCharacter : brauerClassFunctionOfRep Vsub =
            brauerIrrepClassFunction φ := by
          apply Subtype.ext
          exact brauerCharacter_iso hsubIso.some |>.symm
        have hsubAction : modularRepresentationAction Vsub e = 1 :=
          modularRepresentationAction_subrepresentation_eq_one V W e haction
        have hφAction : modularGroupAlgebraAction φ e = 1 := by
          change modularRepresentationAction φ.rep e = 1
          exact modularRepresentationAction_iso_eq_one
            hsubIso.some.symm e hsubAction
        have hquotientAction : modularRepresentationAction Vquot e = 1 :=
          modularRepresentationAction_quotient_eq_one V W e haction
        have hWpos : 0 < Module.finrank BrauerField W.toSubmodule := by
          rw [Module.finrank_pos_iff_of_free]
          exact Submodule.nontrivial_iff_ne_bot.mpr hWne
        have hquotientLt : Module.finrank BrauerField Vquot < dimension := by
          change Module.finrank BrauerField (V ⧸ W.toSubmodule) < dimension
          have hsum := W.toSubmodule.finrank_quotient_add_finrank
          change Module.finrank BrauerField (V ⧸ W.toSubmodule) +
            Module.finrank BrauerField W.toSubmodule =
              Module.finrank BrauerField V at hsum
          rw [hdimension] at hsum
          omega
        obtain ⟨quotientMultiplicity, hquotientCharacter,
            hquotientSupport⟩ :=
          inductionHypothesis _ hquotientLt Vquot hquotientAction rfl
        refine ⟨Finsupp.single φ 1 + quotientMultiplicity, ?_, ?_⟩
        · calc
            brauerClassFunctionOfRep V =
                brauerClassFunctionOfRep Vsub +
                  brauerClassFunctionOfRep Vquot := by
              apply Subtype.ext
              funext g
              exact brauerCharacter_subrepresentation_add_quotient V W g
            _ = brauerIrrepClassFunction φ +
                  brauerCompositionSum quotientMultiplicity := by
              rw [hsubCharacter, hquotientCharacter]
            _ = brauerCompositionSum
                  (Finsupp.single φ 1 + quotientMultiplicity) := by
              rw [brauerCompositionSum_add, brauerCompositionSum_single]
              simp
        · intro ψ hψ
          by_cases hψφ : ψ = φ
          · subst ψ
            exact hφAction
          · apply hquotientSupport ψ
            simpa [Finsupp.single_apply, hψφ] using hψ

private theorem brauerCharacterBasis_repr_compositionSum_for_support
    {G : Type*} [Group G] [Finite G]
    (multiplicity : BrauerIrrep G →₀ ℕ) (φ : BrauerIrrep G) :
    (brauerCharacterBasis G).repr
        (brauerCompositionSum multiplicity) φ =
      (multiplicity φ : ℂ) := by
  classical
  induction multiplicity using Finsupp.induction with
  | zero => simp
  | single_add ψ n multiplicity hψ hn ih =>
      rw [brauerCompositionSum_add, brauerCompositionSum_single,
        map_add, LinearEquiv.map_smul]
      simp only [Finsupp.add_apply]
      rw [ih]
      have hbasis :
          ((brauerCharacterBasis G).repr
            (brauerIrrepClassFunction ψ)) φ =
            (Finsupp.single ψ (1 : ℂ)) φ := by
        rw [show brauerIrrepClassFunction ψ =
          brauerCharacterBasis G ψ by simp [brauerCharacterBasis]]
        exact congrArg (fun coefficients => coefficients φ)
          ((brauerCharacterBasis G).repr_self ψ)
      rw [Finsupp.smul_apply, hbasis]
      by_cases h : ψ = φ
      · subst φ
        simp
      · simp [h]

theorem modularGroupAlgebraAction_eq_one_of_compositionMultiplicity_ne_zero
    {G : Type*} [Group G] [Finite G]
    (V : FDRep BrauerField G) (e : MonoidAlgebra BrauerField G)
    (haction : modularRepresentationAction V e = 1)
    (φ : BrauerIrrep G)
    (hmultiplicity : brauerCompositionMultiplicity V φ ≠ 0) :
    modularGroupAlgebraAction φ e = 1 := by
  obtain ⟨multiplicity, hcharacter, hsupport⟩ :=
    exists_brauerCompositionData_of_action_eq_one V e haction
  have hchosen :
      (brauerCompositionMultiplicity V φ : ℂ) =
        (multiplicity φ : ℂ) := by
    rw [← brauerCharacterBasis_repr_eq_compositionMultiplicity]
    rw [hcharacter]
    exact brauerCharacterBasis_repr_compositionSum_for_support multiplicity φ
  have hchosenNat : brauerCompositionMultiplicity V φ = multiplicity φ := by
    exact_mod_cast hchosen
  apply hsupport φ
  rwa [← hchosenNat]
end
end Submission
