import Submission.Tower.Cohomology.ContinuousOneCocycleDescent
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Finite-stage models of continuous tower-unit one-cocycles

This file turns the quotient descent proved in
`ContinuousOneCocycleDescent` into an element of Mathlib's ordinary
finite-group degree-one cocycle module.  A finite-stage automorphism is
lifted to the full tower, and the corresponding tower-unit cocycle value has
a unique preimage in the chosen stage.  Coset constancy makes these choices
compatible with multiplication.
-/

namespace Submission.Tower.TowerUnits

open NumberField
open scoped NumberField

set_option linter.style.haveILetI false

variable (F : Type) [Field F] [NumberField F]

/-- The natural action of a finite-stage Galois group on the units of the
stage's ring of integers. -/
noncomputable instance stageUnitGroupMulDistribMulAction
    (L : FiniteStageUnitNorms.Stage F) :
    MulDistribMulAction (L.field ≃ₐ[F] L.field)
      (FiniteStageUnitNorms.UnitGroup L.field) :=
  Units.mulDistribMulActionRight

/-- A choice of lift of a finite-stage automorphism to the full tower. -/
noncomputable def stageAutomorphismLift
    (L : FiniteStageUnitNorms.Stage F)
    (σ : L.field ≃ₐ[F] L.field) : TowerGaloisGroup F :=
  Classical.choose
    (maximalUnramified_restrictNormalHom_surjective F 3 L.field σ)

@[simp]
theorem stageAutomorphismLift_spec
    (L : FiniteStageUnitNorms.Stage F)
    (σ : L.field ≃ₐ[F] L.field) :
    AlgEquiv.restrictNormalHom L.field
      (stageAutomorphismLift F L σ) = σ :=
  Classical.choose_spec
    (maximalUnramified_restrictNormalHom_surjective F 3 L.field σ)

/-- Restricting a chosen full-tower lift to stage units is the natural
finite-stage Galois action. -/
theorem restrictedStageUnitMap_stageAutomorphismLift
    (L : FiniteStageUnitNorms.Stage F)
    (σ : L.field ≃ₐ[F] L.field)
    (u : FiniteStageUnitNorms.UnitGroup L.field) :
    restrictedStageUnitMap F L (stageAutomorphismLift F L σ) u =
      σ • u := by
  apply Units.ext
  apply RingOfIntegers.ext
  change AlgEquiv.restrictNormalHom L.field
      (stageAutomorphismLift F L σ) (u.val : L.field) =
    σ (u.val : L.field)
  rw [stageAutomorphismLift_spec]

/-- The unique finite-stage unit representing the cocycle value at a chosen
lift of a stage automorphism. -/
noncomputable def finiteStageOneCocycleValue
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g)
    (σ : L.field ≃ₐ[F] L.field) :
    FiniteStageUnitNorms.UnitGroup L.field :=
  Classical.choose (hvalues (stageAutomorphismLift F L σ))

@[simp]
theorem stageUnitMap_finiteStageOneCocycleValue
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g)
    (σ : L.field ≃ₐ[F] L.field) :
    stageUnitMap F L (finiteStageOneCocycleValue F f L hvalues σ) =
      f (stageAutomorphismLift F L σ) :=
  Classical.choose_spec (hvalues (stageAutomorphismLift F L σ))

/-- A full-tower one-cocycle takes the same value on a chosen lift of a
product as on the product of the chosen lifts. -/
theorem oneCocycle_stageAutomorphismLift_mul
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g)
    (σ τ : L.field ≃ₐ[F] L.field) :
    f (stageAutomorphismLift F L (σ * τ)) =
      f (stageAutomorphismLift F L σ * stageAutomorphismLift F L τ) := by
  let h : L.field.fixingSubgroup :=
    ⟨(stageAutomorphismLift F L (σ * τ))⁻¹ *
        (stageAutomorphismLift F L σ * stageAutomorphismLift F L τ), by
      rw [← IntermediateField.restrictNormalHom_ker,
        MonoidHom.mem_ker]
      simp⟩
  have hconst := oneCocycle_mul_fixing_eq F hcubic f hf L hvalues
    (stageAutomorphismLift F L (σ * τ)) h
  have hmul :
      stageAutomorphismLift F L (σ * τ) *
          (h : TowerGaloisGroup F) =
        stageAutomorphismLift F L σ * stageAutomorphismLift F L τ := by
    dsimp only [h]
    group
  exact hconst.symm.trans (congrArg f hmul)

/-- The descended finite-stage value function satisfies Mathlib's
multiplicative one-cocycle convention. -/
theorem finiteStageOneCocycleValue_isMulCocycle
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g) :
    groupCohomology.IsMulCocycle₁
      (finiteStageOneCocycleValue F f L hvalues) := by
  intro σ τ
  apply stageUnitMap_injective F L
  calc
    stageUnitMap F L
          (finiteStageOneCocycleValue F f L hvalues (σ * τ)) =
        f (stageAutomorphismLift F L (σ * τ)) := by simp
    _ = f (stageAutomorphismLift F L σ *
          stageAutomorphismLift F L τ) :=
      oneCocycle_stageAutomorphismLift_mul F hcubic f hf L hvalues σ τ
    _ = f (stageAutomorphismLift F L σ) *
          stageAutomorphismLift F L σ •
            f (stageAutomorphismLift F L τ) := hf _ _
    _ = stageUnitMap F L (finiteStageOneCocycleValue F f L hvalues σ) *
          stageAutomorphismLift F L σ •
            stageUnitMap F L
              (finiteStageOneCocycleValue F f L hvalues τ) := by simp
    _ = stageUnitMap F L (finiteStageOneCocycleValue F f L hvalues σ) *
          stageUnitMap F L
            (σ • finiteStageOneCocycleValue F f L hvalues τ) := by
      rw [smul_stageUnitMap,
        restrictedStageUnitMap_stageAutomorphismLift]
    _ = stageUnitMap F L
          (σ • finiteStageOneCocycleValue F f L hvalues τ *
            finiteStageOneCocycleValue F f L hvalues σ) := by
      rw [map_mul, mul_comm]

/-- The finite-stage cocycle as an element of Mathlib's low-degree cocycle
module for the multiplicative unit action. -/
noncomputable def finiteStageOneCocycle
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g) :
    groupCohomology.cocycles₁
      (Rep.ofMulDistribMulAction (L.field ≃ₐ[F] L.field)
        (FiniteStageUnitNorms.UnitGroup L.field)) :=
  groupCohomology.cocyclesOfIsMulCocycle₁
    (finiteStageOneCocycleValue_isMulCocycle F hcubic f hf L hvalues)

end Submission.Tower.TowerUnits
