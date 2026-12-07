import Submission.BrauerProjectiveCharacter
import Submission.BrauerProjectiveCover
import Mathlib.LinearAlgebra.Isomorphisms

namespace Submission

open CategoryTheory

noncomputable section

attribute [local instance] Fintype.ofFinite
local instance {α : Type*} : DecidableEq α := Classical.decEq α

abbrev ModularProjectiveHom
    {G : Type} [Group G] [Finite G]
    (φ : BrauerIrrep G) (V : FDRep BrauerField G) :=
  brauerIrrepProjectiveIdeal φ →ₗ[ModularGroupAlgebra G]
    ((forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj V).ρ.asModule

abbrev ModularSimpleHom
    {G : Type} [Group G] [Finite G]
    (φ ψ : BrauerIrrep G) :=
  (BrauerIrrepCarrier φ).ρ.asModule →ₗ[ModularGroupAlgebra G]
    (BrauerIrrepCarrier ψ).ρ.asModule

noncomputable def modularProjectiveEvaluation
    {G : Type} [Group G] [Finite G]
    (φ : BrauerIrrep G) (V : FDRep BrauerField G) :
    ModularProjectiveHom φ V →ₗ[BrauerField]
      LinearMap.range (DistribSMul.toLinearMap BrauerField
        ((forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj V).ρ.asModule
        (brauerIrrepProjectiveIdempotent φ)) where
  toFun f := ⟨f ⟨brauerIrrepProjectiveIdempotent φ,
    Ideal.mem_span_singleton_self _⟩, by
      refine ⟨f ⟨brauerIrrepProjectiveIdempotent φ,
        Ideal.mem_span_singleton_self _⟩, ?_⟩
      change brauerIrrepProjectiveIdempotent φ •
          f ⟨brauerIrrepProjectiveIdempotent φ,
            Ideal.mem_span_singleton_self _⟩ = _
      rw [← f.map_smul]
      apply congrArg f
      apply Subtype.ext
      exact (brauerIrrepProjectiveIdempotent_isIdempotent φ).eq⟩
  map_add' f g := by
    apply Subtype.ext
    simp
  map_smul' a f := by
    apply Subtype.ext
    simp

noncomputable def modularProjectiveEvaluationInv
    {G : Type} [Group G] [Finite G]
    (φ : BrauerIrrep G) (V : FDRep BrauerField G) :
    LinearMap.range (DistribSMul.toLinearMap BrauerField
      ((forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj V).ρ.asModule
      (brauerIrrepProjectiveIdempotent φ)) →ₗ[BrauerField]
      ModularProjectiveHom φ V where
  toFun y :=
    { toFun := fun x => (x : ModularGroupAlgebra G) •
        (y : ((forget₂ (FDRep BrauerField G)
          (Rep BrauerField G)).obj V).ρ.asModule)
      map_add' := by
        intro x z
        rw [Submodule.coe_add, add_smul]
      map_smul' := by
        intro a x
        change (a * (x : ModularGroupAlgebra G)) •
            (y : ((forget₂ (FDRep BrauerField G)
              (Rep BrauerField G)).obj V).ρ.asModule) =
          a • ((x : ModularGroupAlgebra G) •
            (y : ((forget₂ (FDRep BrauerField G)
              (Rep BrauerField G)).obj V).ρ.asModule))
        rw [mul_smul] }
  map_add' y z := by
    apply LinearMap.ext
    intro x
    simp [smul_add]
  map_smul' a y := by
    apply LinearMap.ext
    intro x
    change (x : ModularGroupAlgebra G) •
        (a • (y : ((forget₂ (FDRep BrauerField G)
          (Rep BrauerField G)).obj V).ρ.asModule)) =
      a • ((x : ModularGroupAlgebra G) •
        (y : ((forget₂ (FDRep BrauerField G)
          (Rep BrauerField G)).obj V).ρ.asModule))
    exact smul_comm _ _ _

noncomputable def modularProjectiveEvaluationEquiv
    {G : Type} [Group G] [Finite G]
    (φ : BrauerIrrep G) (V : FDRep BrauerField G) :
    ModularProjectiveHom φ V ≃ₗ[BrauerField]
      LinearMap.range (DistribSMul.toLinearMap BrauerField
        ((forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj V).ρ.asModule
        (brauerIrrepProjectiveIdempotent φ)) := by
  apply LinearEquiv.ofLinear
    (modularProjectiveEvaluation φ V)
    (modularProjectiveEvaluationInv φ V)
  · apply LinearMap.ext
    intro y
    apply Subtype.ext
    change brauerIrrepProjectiveIdempotent φ •
        (y : ((forget₂ (FDRep BrauerField G)
          (Rep BrauerField G)).obj V).ρ.asModule) = y
    obtain ⟨z, hz⟩ := y.property
    rw [← hz]
    change brauerIrrepProjectiveIdempotent φ •
        (brauerIrrepProjectiveIdempotent φ • z) =
      brauerIrrepProjectiveIdempotent φ • z
    rw [← mul_smul, (brauerIrrepProjectiveIdempotent_isIdempotent φ).eq]
  · apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    change (x : ModularGroupAlgebra G) •
        f ⟨brauerIrrepProjectiveIdempotent φ,
          Ideal.mem_span_singleton_self _⟩ = f x
    rw [← f.map_smul]
    apply congrArg f
    exact brauerIrrepProjectiveProjection_subtype φ x

private theorem projectiveHom_ker_cover_le
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G)
    (f : ModularProjectiveHom φ ψ.rep) :
    LinearMap.ker (brauerIrrepProjectiveCoverLinear φ) ≤
      LinearMap.ker f := by
  rw [brauerIrrepProjectiveCoverLinear_ker]
  intro x hx
  rw [LinearMap.mem_ker]
  have hfx : f x ∈ Ring.jacobson (ModularGroupAlgebra G) •
      (⊤ : Submodule (ModularGroupAlgebra G)
        (BrauerIrrepCarrier ψ).ρ.asModule) := by
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro a ha y _
      rw [map_smul]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    · intro y z hy hz
      rw [map_add]
      exact Submodule.add_mem _ hy hz
  have hle : Ring.jacobson (ModularGroupAlgebra G) •
      (⊤ : Submodule (ModularGroupAlgebra G)
        (BrauerIrrepCarrier ψ).ρ.asModule) ≤ ⊥ :=
    (Ring.jacobson_smul_top_le _ _).trans (by
      letI : IsSimpleModule (ModularGroupAlgebra G)
          (BrauerIrrepCarrier ψ).ρ.asModule :=
        brauerIrrepCarrier_isSimpleModule ψ
      rw [IsSimpleModule.jacobson_eq_bot])
  exact hle hfx

noncomputable def projectiveCoverFactor
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    ModularProjectiveHom φ ψ.rep →ₗ[BrauerField] ModularSimpleHom φ ψ where
  toFun f :=
    (LinearMap.ker (brauerIrrepProjectiveCoverLinear φ)).liftQ f
        (projectiveHom_ker_cover_le φ ψ f) |>.comp
      ((brauerIrrepProjectiveCoverLinear φ).quotKerEquivOfSurjective
        (brauerIrrepProjectiveCoverLinear_surjective φ)).symm.toLinearMap
  map_add' _ _ := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := brauerIrrepProjectiveCoverLinear_surjective φ x
    simp [Submodule.liftQ_apply]
  map_smul' _ _ := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := brauerIrrepProjectiveCoverLinear_surjective φ x
    simp [Submodule.liftQ_apply]

noncomputable def projectiveCoverPrecomp
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    ModularSimpleHom φ ψ →ₗ[BrauerField] ModularProjectiveHom φ ψ.rep where
  toFun f := f.comp (brauerIrrepProjectiveCoverLinear φ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def projectiveCoverHomEquiv
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    ModularProjectiveHom φ ψ.rep ≃ₗ[BrauerField] ModularSimpleHom φ ψ := by
  apply LinearEquiv.ofLinear (projectiveCoverFactor φ ψ)
    (projectiveCoverPrecomp φ ψ)
  · apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := brauerIrrepProjectiveCoverLinear_surjective φ x
    simp [projectiveCoverFactor, projectiveCoverPrecomp, Submodule.liftQ_apply]
  · apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    simp [projectiveCoverFactor, projectiveCoverPrecomp, Submodule.liftQ_apply]

noncomputable def repHomToModularSimpleHom
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    ((BrauerIrrepCarrier φ) ⟶ (BrauerIrrepCarrier ψ)) →ₗ[BrauerField]
      ModularSimpleHom φ ψ where
  toFun f := (Rep.toModuleMonoidAlgebra.map f).hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem repHomToModularSimpleHom_bijective
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    Function.Bijective (repHomToModularSimpleHom φ ψ) := by
  constructor
  · intro f g h
    apply (Rep.toModuleMonoidAlgebra
      (k := BrauerField) (G := G)).map_injective
    ext x
    exact LinearMap.congr_fun h x
  · intro f
    obtain ⟨h, hh⟩ := (Rep.toModuleMonoidAlgebra
      (k := BrauerField) (G := G)).map_surjective (ModuleCat.ofHom f)
    refine ⟨h, ?_⟩
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hh) x

noncomputable def modularSimpleHomRepEquiv
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    ((BrauerIrrepCarrier φ) ⟶ (BrauerIrrepCarrier ψ)) ≃ₗ[BrauerField]
      ModularSimpleHom φ ψ :=
  LinearEquiv.ofBijective (repHomToModularSimpleHom φ ψ)
    (repHomToModularSimpleHom_bijective φ ψ)

noncomputable def modularSimpleHomFDRepEquiv
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    ModularSimpleHom φ ψ ≃ₗ[BrauerField] (φ.rep ⟶ ψ.rep) :=
  (modularSimpleHomRepEquiv φ ψ).symm.trans
    (FDRep.forget₂HomLinearEquiv φ.rep ψ.rep)

theorem modularSimpleHom_finrank
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    Module.finrank BrauerField (ModularSimpleHom φ ψ) =
      if φ = ψ then 1 else 0 := by
  letI : CategoryTheory.Simple φ.rep := BrauerIrrep.rep_simple φ
  letI : CategoryTheory.Simple ψ.rep := BrauerIrrep.rep_simple ψ
  rw [(modularSimpleHomFDRepEquiv φ ψ).finrank_eq,
    FDRep.finrank_hom_simple_simple]
  congr 1
  apply propext
  constructor
  · intro h
    rw [← IrrepIndex.mk_rep φ, ← IrrepIndex.mk_rep ψ]
    exact Quotient.sound h
  · intro h
    subst ψ
    exact ⟨Iso.refl _⟩

theorem brauerIrrepProjectiveIdempotent_range_finrank
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    Module.finrank BrauerField
      (LinearMap.range (DistribSMul.toLinearMap BrauerField
        (BrauerIrrepCarrier ψ).ρ.asModule
        (brauerIrrepProjectiveIdempotent φ))) =
      if φ = ψ then 1 else 0 := by
  rw [← (modularProjectiveEvaluationEquiv φ ψ.rep).finrank_eq,
    (projectiveCoverHomEquiv φ ψ).finrank_eq,
    modularSimpleHom_finrank]

end

end Submission
