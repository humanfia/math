import Submission.BrauerProjectiveReciprocity
import Submission.BrauerCompositionSupport

namespace Submission
open CategoryTheory
noncomputable section
attribute [local instance] Fintype.ofFinite
local instance {α : Type*} : DecidableEq α := Classical.decEq α

noncomputable def brauerSubrepresentationModuleInclusion
    {G : Type} [Group G] (V : FDRep BrauerField G)
    (W : Subrepresentation (FDRep.ρ V)) :
    ((forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj
        (brauerSubrepresentation V W)).ρ.asModule →ₗ[ModularGroupAlgebra G]
      ((forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj V).ρ.asModule where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' a x := by
    change (modularRepresentationAction (brauerSubrepresentation V W) a x).1 =
      modularRepresentationAction V a x.1
    exact modularRepresentationAction_subrepresentation_val V W a x

noncomputable def brauerQuotientModuleMap
    {G : Type} [Group G] (V : FDRep BrauerField G)
    (W : Subrepresentation (FDRep.ρ V)) :
    ((forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj V).ρ.asModule
      →ₗ[ModularGroupAlgebra G]
    ((forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj
      (brauerQuotientRepresentation V W)).ρ.asModule where
  toFun x := Submodule.Quotient.mk x
  map_add' _ _ := Submodule.Quotient.mk_add _
  map_smul' a x := by
    change Submodule.Quotient.mk (modularRepresentationAction V a x) =
      modularRepresentationAction (brauerQuotientRepresentation V W) a
        (Submodule.Quotient.mk x)
    exact (modularRepresentationAction_quotient_mk V W a x).symm



noncomputable def modularProjectiveHomSubMap
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G)
    (V : FDRep BrauerField G) (W : Subrepresentation (FDRep.ρ V)) :
    ModularProjectiveHom φ (brauerSubrepresentation V W) →ₗ[BrauerField]
      ModularProjectiveHom φ V where
  toFun f := (brauerSubrepresentationModuleInclusion V W).comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def modularProjectiveHomQuotientMap
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G)
    (V : FDRep BrauerField G) (W : Subrepresentation (FDRep.ρ V)) :
    ModularProjectiveHom φ V →ₗ[BrauerField]
      ModularProjectiveHom φ (brauerQuotientRepresentation V W) where
  toFun f := (brauerQuotientModuleMap V W).comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem modularProjectiveHomSubMap_injective
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G)
    (V : FDRep BrauerField G) (W : Subrepresentation (FDRep.ρ V)) :
    Function.Injective (modularProjectiveHomSubMap φ V W) := by
  intro f g h
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact LinearMap.congr_fun h x

private theorem modularProjectiveHomQuotientMap_surjective
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G)
    (V : FDRep BrauerField G) (W : Subrepresentation (FDRep.ρ V)) :
    Function.Surjective (modularProjectiveHomQuotientMap φ V W) := by
  intro f
  obtain ⟨lift, hlift⟩ := Module.projective_lifting_property
    (brauerQuotientModuleMap V W) f
    (by
      intro x
      induction x using Submodule.Quotient.induction_on with
      | _ x => exact ⟨x, rfl⟩)
  exact ⟨lift, hlift⟩

private theorem modularProjectiveHomSubMap_range_eq_ker
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G)
    (V : FDRep BrauerField G) (W : Subrepresentation (FDRep.ρ V)) :
    LinearMap.range (modularProjectiveHomSubMap φ V W) =
      LinearMap.ker (modularProjectiveHomQuotientMap φ V W) := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro x
    change Submodule.Quotient.mk (f x).1 = 0
    exact Submodule.Quotient.mk_eq_zero W.toSubmodule |>.mpr (f x).2
  · intro f hf
    rw [LinearMap.mem_ker] at hf
    let toW : brauerIrrepProjectiveIdeal φ →
        (brauerSubrepresentation V W) := fun x => ⟨f x, by
      apply (Submodule.Quotient.mk_eq_zero W.toSubmodule).mp
      exact LinearMap.congr_fun hf x⟩
    let lift : ModularProjectiveHom φ (brauerSubrepresentation V W) :=
      { toFun := toW
        map_add' := by intro x y; apply Subtype.ext; exact f.map_add x y
        map_smul' := by
          intro a x
          apply Subtype.ext
          change f (a • x) =
            (modularRepresentationAction (brauerSubrepresentation V W) a (toW x)).1
          rw [modularRepresentationAction_subrepresentation_val]
          exact f.map_smul a x }
    refine ⟨lift, ?_⟩
    apply LinearMap.ext
    intro x
    rfl

theorem modularProjectiveHom_finrank_add
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G)
    (V : FDRep BrauerField G) (W : Subrepresentation (FDRep.ρ V)) :
    Module.finrank BrauerField (ModularProjectiveHom φ V) =
      Module.finrank BrauerField
          (ModularProjectiveHom φ (brauerSubrepresentation V W)) +
        Module.finrank BrauerField
          (ModularProjectiveHom φ (brauerQuotientRepresentation V W)) := by
  let subMap := modularProjectiveHomSubMap φ V W
  let quotientMap := modularProjectiveHomQuotientMap φ V W
  letI : Module.Finite BrauerField
      ((forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj V).ρ.asModule := by
    change Module.Finite BrauerField V
    infer_instance
  letI : Module.Finite BrauerField
      (LinearMap.range (DistribSMul.toLinearMap BrauerField
        ((forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj V).ρ.asModule
        (brauerIrrepProjectiveIdempotent φ))) :=
    Module.Finite.of_injective (LinearMap.range (DistribSMul.toLinearMap BrauerField
      ((forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj V).ρ.asModule
      (brauerIrrepProjectiveIdempotent φ))).subtype
      (LinearMap.range (DistribSMul.toLinearMap BrauerField
        ((forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj V).ρ.asModule
        (brauerIrrepProjectiveIdempotent φ))).injective_subtype
  letI : Module.Finite BrauerField (ModularProjectiveHom φ V) :=
    Module.Finite.equiv (modularProjectiveEvaluationEquiv φ V).symm
  have hsub := modularProjectiveHomSubMap_injective φ V W
  have hquot := modularProjectiveHomQuotientMap_surjective φ V W
  calc
    Module.finrank BrauerField (ModularProjectiveHom φ V) =
        Module.finrank BrauerField (LinearMap.range quotientMap) +
          Module.finrank BrauerField (LinearMap.ker quotientMap) := by
      rw [LinearMap.finrank_range_add_finrank_ker]
    _ = Module.finrank BrauerField
          (ModularProjectiveHom φ (brauerQuotientRepresentation V W)) +
        Module.finrank BrauerField (LinearMap.ker quotientMap) := by
      have hrange : LinearMap.range quotientMap = ⊤ :=
        LinearMap.range_eq_top.mpr hquot
      rw [hrange, finrank_top]
    _ = Module.finrank BrauerField
          (ModularProjectiveHom φ (brauerSubrepresentation V W)) +
        Module.finrank BrauerField
          (ModularProjectiveHom φ (brauerQuotientRepresentation V W)) := by
      rw [← modularProjectiveHomSubMap_range_eq_ker φ V W,
        ← (LinearEquiv.ofInjective subMap hsub).finrank_eq, add_comm]


noncomputable def modularProjectiveHomEquivOfIso
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G)
    {V W : FDRep BrauerField G} (i : V ≅ W) :
    ModularProjectiveHom φ V ≃ₗ[BrauerField] ModularProjectiveHom φ W := by
  let repIso := (forget₂ (FDRep BrauerField G) (Rep BrauerField G)).mapIso i
  let moduleEquiv :
      ((forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj V).ρ.asModule
        ≃ₗ[ModularGroupAlgebra G]
      ((forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj W).ρ.asModule :=
    (Rep.toModuleMonoidAlgebra.mapIso repIso).toLinearEquiv
  exact
    { toFun := fun f => moduleEquiv.toLinearMap.comp f
      invFun := fun f => moduleEquiv.symm.toLinearMap.comp f
      left_inv := by
        intro f
        apply LinearMap.ext
        intro x
        change moduleEquiv.symm (moduleEquiv (f x)) = f x
        exact moduleEquiv.symm_apply_apply _
      right_inv := by
        intro f
        apply LinearMap.ext
        intro x
        change moduleEquiv (moduleEquiv.symm (f x)) = f x
        exact moduleEquiv.apply_symm_apply _
      map_add' := by
        intro f g
        apply LinearMap.ext
        intro x
        change moduleEquiv (f x + g x) = moduleEquiv (f x) + moduleEquiv (g x)
        exact moduleEquiv.map_add _ _
      map_smul' := by
        intro a f
        apply LinearMap.ext
        intro x
        change moduleEquiv (a • f x) = a • moduleEquiv (f x)
        exact (moduleEquiv.restrictScalars BrauerField).map_smul a (f x) }

private theorem modularProjectiveHom_finrank_simple
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G)
    (V : FDRep BrauerField G) [CategoryTheory.Simple V] :
    Module.finrank BrauerField (ModularProjectiveHom φ V) =
      brauerCompositionMultiplicity V φ := by
  let ψ : BrauerIrrep G :=
    IrrepIndex.mk (⟨V, inferInstance⟩ : SimpleFDRep BrauerField G)
  have hIso : Nonempty (ψ.rep ≅ V) :=
    IrrepIndex.rep_mk_iso (⟨V, inferInstance⟩ : SimpleFDRep BrauerField G)
  have hHom : Module.finrank BrauerField (ModularProjectiveHom φ V) =
      if φ = ψ then 1 else 0 := by
    rw [← (modularProjectiveHomEquivOfIso φ hIso.some).finrank_eq,
      (projectiveCoverHomEquiv φ ψ).finrank_eq,
      modularSimpleHom_finrank]
  have hcharacter : brauerClassFunctionOfRep V =
      brauerIrrepClassFunction ψ := by
    apply Subtype.ext
    exact brauerCharacter_iso hIso.some |>.symm
  have hmultiplicity : brauerCompositionMultiplicity V φ =
      if φ = ψ then 1 else 0 := by
    apply Nat.cast_injective (R := ℂ)
    rw [← brauerCharacterBasis_repr_eq_compositionMultiplicity, hcharacter]
    rw [show brauerIrrepClassFunction ψ = brauerCharacterBasis G ψ by
      simp [brauerCharacterBasis]]
    rw [(brauerCharacterBasis G).repr_self]
    by_cases h : φ = ψ
    · subst φ
      simp
    · simp [h]
  rw [hHom, hmultiplicity]

private theorem brauerCompositionMultiplicity_add_subrepresentation_quotient
    {G : Type} [Group G] [Finite G]
    (V : FDRep BrauerField G) (W : Subrepresentation (FDRep.ρ V))
    (φ : BrauerIrrep G) :
    brauerCompositionMultiplicity V φ =
      brauerCompositionMultiplicity (brauerSubrepresentation V W) φ +
        brauerCompositionMultiplicity (brauerQuotientRepresentation V W) φ := by
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_add]
  change (brauerCompositionMultiplicity V φ : ℂ) =
    (brauerCompositionMultiplicity (brauerSubrepresentation V W) φ : ℂ) +
      (brauerCompositionMultiplicity (brauerQuotientRepresentation V W) φ : ℂ)
  rw [← brauerCharacterBasis_repr_eq_compositionMultiplicity,
    ← brauerCharacterBasis_repr_eq_compositionMultiplicity,
    ← brauerCharacterBasis_repr_eq_compositionMultiplicity]
  have hcharacter : brauerClassFunctionOfRep V =
      brauerClassFunctionOfRep (brauerSubrepresentation V W) +
        brauerClassFunctionOfRep (brauerQuotientRepresentation V W) := by
    apply Subtype.ext
    funext g
    exact brauerCharacter_subrepresentation_add_quotient V W g
  rw [hcharacter, map_add, Finsupp.add_apply]

private theorem modularProjectiveHom_finrank_zero
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G)
    (V : FDRep BrauerField G) (hV : Module.finrank BrauerField V = 0) :
    Module.finrank BrauerField (ModularProjectiveHom φ V) =
      brauerCompositionMultiplicity V φ := by
  haveI : Subsingleton V := Module.finrank_zero_iff.mp hV
  haveI : Subsingleton
      ((forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj V) := by
    change Subsingleton V
    infer_instance
  haveI : Subsingleton
      ((forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj V).ρ.asModule :=
    ⟨fun x y => (((forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj V).ρ.asModuleEquiv).injective (Subsingleton.elim _ _)⟩
  haveI : Subsingleton (ModularProjectiveHom φ V) := inferInstance
  have hHom : Module.finrank BrauerField (ModularProjectiveHom φ V) = 0 :=
    Module.finrank_eq_zero_of_subsingleton BrauerField _
  have hcharacter : brauerClassFunctionOfRep V = 0 := by
    apply Subtype.ext
    funext g
    have hrho : FDRep.ρ V (g : G) = 0 := by
      ext x
      exact Subsingleton.elim _ _
    simp [brauerClassFunctionOfRep, brauerCharacter,
      modularEigenvalues, hrho, hV]
  have hmultiplicity : brauerCompositionMultiplicity V φ = 0 := by
    apply Nat.cast_injective (R := ℂ)
    rw [← brauerCharacterBasis_repr_eq_compositionMultiplicity, hcharacter,
      map_zero, Finsupp.zero_apply, Nat.cast_zero]
  rw [hHom, hmultiplicity]

theorem modularProjectiveHom_finrank_eq_compositionMultiplicity
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G)
    (V : FDRep BrauerField G) :
    Module.finrank BrauerField (ModularProjectiveHom φ V) =
      brauerCompositionMultiplicity V φ := by
  classical
  generalize hdimension : Module.finrank BrauerField V = dimension
  revert V
  induction dimension using Nat.strong_induction_on with
  | ind dimension inductionHypothesis =>
      intro V hdimension
      by_cases hzero : dimension = 0
      · exact modularProjectiveHom_finrank_zero φ V (hdimension.trans hzero)
      · haveI : Nontrivial V := by
          rw [← not_subsingleton_iff_nontrivial]
          intro hsub
          haveI : Subsingleton V := hsub
          have hfinrank : Module.finrank BrauerField V = 0 :=
            Module.finrank_eq_zero_of_subsingleton BrauerField V
          exact hzero (hdimension ▸ hfinrank)
        obtain ⟨W, hWne, hWsimple⟩ :=
          exists_nonzero_simpleSubrepresentation_public V
        let Vsub : FDRep BrauerField G := brauerSubrepresentation V W
        let Vquot : FDRep BrauerField G := brauerQuotientRepresentation V W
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
        have hquotient := inductionHypothesis _ hquotientLt Vquot rfl
        have hsub : Module.finrank BrauerField (ModularProjectiveHom φ Vsub) =
            brauerCompositionMultiplicity Vsub φ := by
          exact modularProjectiveHom_finrank_simple φ Vsub
        rw [modularProjectiveHom_finrank_add φ V W, hsub, hquotient,
          brauerCompositionMultiplicity_add_subrepresentation_quotient V W φ]

end
end Submission
