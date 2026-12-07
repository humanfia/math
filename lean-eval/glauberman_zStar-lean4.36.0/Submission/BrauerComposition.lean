import Submission.OrdinaryReductionBrauerCharacter

namespace Submission

open CategoryTheory

noncomputable section

attribute [local instance] Fintype.ofFinite

noncomputable def brauerCompositionSum
    {G : Type*} [Group G] [Finite G]
    (multiplicity : BrauerIrrep G →₀ ℕ) : BrauerClassFunctions G :=
  multiplicity.sum fun φ n =>
    (n : ℂ) • brauerIrrepClassFunction φ

@[simp]
theorem brauerCompositionSum_zero
    {G : Type*} [Group G] [Finite G] :
    brauerCompositionSum (0 : BrauerIrrep G →₀ ℕ) = 0 := by
  rfl

@[simp]
theorem brauerCompositionSum_single
    {G : Type*} [Group G] [Finite G]
    (φ : BrauerIrrep G) (n : ℕ) :
    brauerCompositionSum (Finsupp.single φ n) =
      (n : ℂ) • brauerIrrepClassFunction φ := by
  classical
  simp [brauerCompositionSum]

theorem brauerCompositionSum_add
    {G : Type*} [Group G] [Finite G]
    (left right : BrauerIrrep G →₀ ℕ) :
    brauerCompositionSum (left + right) =
      brauerCompositionSum left + brauerCompositionSum right := by
  classical
  rw [brauerCompositionSum, Finsupp.sum_add_index]
  · rfl
  · intro φ _
    simp
  · intro φ _ leftMultiplicity rightMultiplicity
    simp [Nat.cast_add, add_smul]

private theorem exists_nonzero_simpleSubrepresentation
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

theorem exists_nonzero_simpleSubrepresentation_public
    {G : Type*} [Group G] [Finite G]
    (V : FDRep BrauerField G) [Nontrivial V] :
    ∃ W : Subrepresentation (FDRep.ρ V),
      W.toSubmodule ≠ ⊥ ∧
        CategoryTheory.Simple (brauerSubrepresentation V W) :=
  exists_nonzero_simpleSubrepresentation V

private theorem exists_brauerCompositionData
    {G : Type*} [Group G] [Finite G]
    (V : FDRep BrauerField G) :
    ∃ multiplicity : BrauerIrrep G →₀ ℕ,
      brauerClassFunctionOfRep V =
        brauerCompositionSum multiplicity := by
  classical
  generalize hdimension : Module.finrank BrauerField V = dimension
  revert V
  induction dimension using Nat.strong_induction_on with
  | ind dimension inductionHypothesis =>
      intro V hdimension
      by_cases hzero : dimension = 0
      · have hfinrank : Module.finrank BrauerField V = 0 :=
          hdimension.trans hzero
        haveI : Subsingleton V := Module.finrank_zero_iff.mp hfinrank
        refine ⟨0, ?_⟩
        rw [brauerCompositionSum_zero]
        apply Subtype.ext
        funext g
        have hrho : FDRep.ρ V (g : G) = 0 := Subsingleton.elim _ _
        simp [brauerClassFunctionOfRep, brauerCharacter,
          modularEigenvalues, hrho, hfinrank]
      · haveI : Nontrivial V := by
          rw [← not_subsingleton_iff_nontrivial]
          intro hsub
          haveI : Subsingleton V := hsub
          have hfinrank : Module.finrank BrauerField V = 0 :=
            Module.finrank_eq_zero_of_subsingleton BrauerField V
          exact hzero (hdimension ▸ hfinrank)
        obtain ⟨W, hWne, hWsimple⟩ :=
          exists_nonzero_simpleSubrepresentation V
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
        obtain ⟨quotientMultiplicity, hquotientCharacter⟩ :=
          inductionHypothesis _ hquotientLt Vquot rfl
        refine ⟨Finsupp.single φ 1 + quotientMultiplicity, ?_⟩
        calc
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

noncomputable def brauerCompositionData
    {G : Type*} [Group G] [Finite G]
    (V : FDRep BrauerField G) : BrauerIrrep G →₀ ℕ :=
  Classical.choose (exists_brauerCompositionData V)

theorem brauerClassFunctionOfRep_eq_compositionSum
    {G : Type*} [Group G] [Finite G]
    (V : FDRep BrauerField G) :
    brauerClassFunctionOfRep V =
      brauerCompositionSum (brauerCompositionData V) :=
  Classical.choose_spec (exists_brauerCompositionData V)

noncomputable def brauerCompositionMultiplicity
    {G : Type*} [Group G] [Finite G]
    (V : FDRep BrauerField G) (φ : BrauerIrrep G) : ℕ :=
  brauerCompositionData V φ

private theorem brauerCharacterBasis_repr_compositionSum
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

theorem brauerCharacterBasis_repr_eq_compositionMultiplicity
    {G : Type*} [Group G] [Finite G]
    (V : FDRep BrauerField G) (φ : BrauerIrrep G) :
    (brauerCharacterBasis G).repr (brauerClassFunctionOfRep V) φ =
      (brauerCompositionMultiplicity V φ : ℂ) := by
  rw [brauerClassFunctionOfRep_eq_compositionSum]
  exact brauerCharacterBasis_repr_compositionSum
    (brauerCompositionData V) φ

theorem decompositionNumberAtOne_eq_compositionMultiplicity
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    decompositionNumberAtOne χ φ =
      (brauerCompositionMultiplicity
        (ordinaryReducedRepresentation χ) φ : ℂ) := by
  rw [decompositionNumberAtOne,
    ← brauerClassFunctionOfRep_ordinaryReducedRepresentation]
  exact brauerCharacterBasis_repr_eq_compositionMultiplicity
    (ordinaryReducedRepresentation χ) φ

end

end Submission
