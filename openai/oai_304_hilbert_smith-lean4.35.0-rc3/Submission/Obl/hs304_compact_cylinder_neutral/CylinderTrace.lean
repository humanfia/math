import Submission.Obl.hs304_compact_cylinder_neutral.ProjectionEndpoint
import Submission.Obl.hs304_compact_cylinder_neutral.ProjectedTrace
import Submission.Obl.hs304_compact_cylinder_neutral.TraceNaturality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance cylinderTraceDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

variable (X Z : TestSpace) (e : unitInterval × X.top ≃ₜ Z.top)

abbrev ambientProjectionPush : Ambient Z.top ⥤ Ambient X.top :=
  derivedPush (TopCat.ofHom (cylinderProjection e))

/-- The difference of the two actual endpoint/projection identifications. -/
def ambientBoundaryDifferenceNat :
    ambientBoundaryFunctor X Z e ⋙ ambientProjectionPush X Z e ⟶ 𝟭 (Ambient X.top) where
  app A := (ambientProjectionPush X Z e).map biprod.fst ≫
      (ambientEndpointProjectionIso X Z e 0).hom.app A -
    (ambientProjectionPush X Z e).map biprod.snd ≫
      (ambientEndpointProjectionIso X Z e 1).hom.app A
  naturality A B f := by
    let P := ambientProjectionPush X Z e
    have hfst : (ambientBoundaryFunctor X Z e).map f ≫ biprod.fst =
        biprod.fst ≫ (ambientEndpoint X Z e 0).map f := biprod.map_fst _ _
    have hsnd : (ambientBoundaryFunctor X Z e).map f ≫ biprod.snd =
        biprod.snd ≫ (ambientEndpoint X Z e 1).map f := biprod.map_snd _ _
    have hn₀ : P.map ((ambientEndpoint X Z e 0).map f) ≫
        (ambientEndpointProjectionIso X Z e 0).hom.app B =
        (ambientEndpointProjectionIso X Z e 0).hom.app A ≫ f :=
      (ambientEndpointProjectionIso X Z e 0).hom.naturality f
    have hn₁ : P.map ((ambientEndpoint X Z e 1).map f) ≫
        (ambientEndpointProjectionIso X Z e 1).hom.app B =
        (ambientEndpointProjectionIso X Z e 1).hom.app A ≫ f :=
      (ambientEndpointProjectionIso X Z e 1).hom.naturality f
    have hp₀ : P.map ((ambientBoundaryFunctor X Z e).map f) ≫
        P.map biprod.fst ≫ (ambientEndpointProjectionIso X Z e 0).hom.app B =
        P.map biprod.fst ≫ (ambientEndpointProjectionIso X Z e 0).hom.app A ≫ f := by
      rw [← P.map_comp_assoc, hfst, P.map_comp, Category.assoc, hn₀]
    have hp₁ : P.map ((ambientBoundaryFunctor X Z e).map f) ≫
        P.map biprod.snd ≫ (ambientEndpointProjectionIso X Z e 1).hom.app B =
        P.map biprod.snd ≫ (ambientEndpointProjectionIso X Z e 1).hom.app A ≫ f := by
      rw [← P.map_comp_assoc, hsnd, P.map_comp, Category.assoc, hn₁]
    change P.map ((ambientBoundaryFunctor X Z e).map f) ≫
      (P.map biprod.fst ≫ (ambientEndpointProjectionIso X Z e 0).hom.app B -
        P.map biprod.snd ≫ (ambientEndpointProjectionIso X Z e 1).hom.app B) = _
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, hp₀, hp₁]
    rfl

/-- The actual relative interval has an invertible projected trace at any
core object where the absolute projection unit is invertible. -/
theorem projectedBoundaryTrace_exists (A : TestCategory X.top)
    (hu : IsIso ((ambientCylinderAdjunction X Z e).unit.app A.obj)) :
    ∃ τ : (ambientProjectionPush X Z e).obj
        (((ambientRelativeInterval X Z e).obj A.obj)⟦(1 : ℤ)⟧) ⟶ A.obj,
      IsIso τ ∧ Epi ((ambientProjectionPush X Z e).map
        ((ambientBoundaryConnectingNat X Z e).app A.obj)) ∧
      (ambientProjectionPush X Z e).map ((ambientBoundaryConnectingNat X Z e).app A.obj) ≫ τ =
        (ambientBoundaryDifferenceNat X Z e).app A.obj := by
  let P := ambientProjectionPush X Z e
  let : P.CommShift ℤ := by
    dsimp [P, ambientProjectionPush, derivedPush]
    infer_instance
  let : P.IsTriangulated := by
    dsimp [P, ambientProjectionPush, derivedPush]
    infer_instance
  let L := (ambientCylinder X Z e).obj A.obj
  let M₀ := (ambientEndpoint X Z e 0).obj A.obj
  let M₁ := (ambientEndpoint X Z e 1).obj A.obj
  let R := ((ambientRelativeInterval X Z e).obj A.obj)⟦(1 : ℤ)⟧
  let i := ambientBoundaryEvaluation X Z e A.obj
  let b := (ambientBoundaryConnectingNat X Z e).app A.obj
  let δ := -((shiftFunctor (Ambient Z.top) (1 : ℤ)).map ((relativeIntervalToCylinder X Z e).app A.obj))
  have ht : Triangle.mk i b δ ∈ distTriang (Ambient Z.top) :=
    rot_of_distTriang _ (ambientBoundaryConnecting_distinguished X Z e A.obj)
  have h₀ : (ambientCylinderAdjunction X Z e).unit.app A.obj ≫ P.map (i ≫ biprod.fst) =
      (ambientEndpointProjectionIso X Z e 0).inv.app A.obj := by
    simpa only [i, ambientBoundaryEvaluation, biprod.lift_fst] using
      ambientEndpointProjectionIso_unit X Z e 0 A.obj
  have h₁ : (ambientCylinderAdjunction X Z e).unit.app A.obj ≫ P.map (i ≫ biprod.snd) =
      (ambientEndpointProjectionIso X Z e 1).inv.app A.obj := by
    simpa only [i, ambientBoundaryEvaluation, biprod.lift_snd] using
      ambientEndpointProjectionIso_unit X Z e 1 A.obj
  obtain ⟨τ, hτ, hb, hEq, _⟩ := exists_unique_projected_trace P A.obj L M₀ M₁ R
    (asIso ((ambientCylinderAdjunction X Z e).unit.app A.obj))
    ((ambientEndpointProjectionIso X Z e 0).app A.obj)
    ((ambientEndpointProjectionIso X Z e 1).app A.obj) i b δ h₀ h₁ ht
  refine ⟨τ, hτ, hb, ?_⟩
  rw [hEq]
  change biprod.lift (P.map biprod.fst ≫ (ambientEndpointProjectionIso X Z e 0).hom.app A.obj)
      (P.map biprod.snd ≫ (ambientEndpointProjectionIso X Z e 1).hom.app A.obj) ≫
      biprod.desc (𝟙 A.obj) (-𝟙 A.obj) = _
  simp only [biprod.desc_eq, Preadditive.comp_add, Preadditive.comp_neg, Category.assoc,
    biprod.lift_fst_assoc, biprod.lift_snd_assoc]
  have hc₀ : (ambientEndpointProjectionIso X Z e 0).hom.app A.obj ≫ (𝟙 A.obj) =
      (ambientEndpointProjectionIso X Z e 0).hom.app A.obj := Category.comp_id _
  have hc₁ : (ambientEndpointProjectionIso X Z e 1).hom.app A.obj ≫ (𝟙 A.obj) =
      (ambientEndpointProjectionIso X Z e 1).hom.app A.obj := Category.comp_id _
  change _ = P.map biprod.fst ≫ (ambientEndpointProjectionIso X Z e 0).hom.app A.obj -
    P.map biprod.snd ≫ (ambientEndpointProjectionIso X Z e 1).hom.app A.obj
  simp only [hc₀, hc₁, Preadditive.neg_comp, sub_eq_add_neg]

/-- The projected trace is natural on the fixed core; the unit hypothesis is
required only on its actual core objects. -/
def cylinderProjectedTraceIso
    (hu : ∀ A : TestCategory X.top, IsIso ((ambientCylinderAdjunction X Z e).unit.app A.obj)) :
    (testInclusion X.top ⋙ ambientRelativeInterval X Z e ⋙ shiftFunctor (Ambient Z.top) (1 : ℤ)) ⋙
        ambientProjectionPush X Z e ≅ testInclusion X.top := by
  let τ (A : TestCategory X.top) := Classical.choose (projectedBoundaryTrace_exists X Z e A (hu A))
  have hτ (A : TestCategory X.top) := Classical.choose_spec (projectedBoundaryTrace_exists X Z e A (hu A))
  exact traceNatIso (ambientProjectionPush X Z e)
    (testInclusion X.top ⋙ ambientBoundaryFunctor X Z e)
    (testInclusion X.top ⋙ ambientRelativeInterval X Z e ⋙ shiftFunctor (Ambient Z.top) (1 : ℤ))
    (testInclusion X.top)
    (Functor.whiskerLeft (testInclusion X.top) (ambientBoundaryConnectingNat X Z e))
    (Functor.whiskerLeft (testInclusion X.top) (ambientBoundaryDifferenceNat X Z e))
    τ (fun A => (hτ A).2.1) (fun A => (hτ A).2.2) (fun A => (hτ A).1)

/-- The trace retains the specified oriented boundary equation. -/
theorem cylinderProjectedTraceIso_boundary
    (hu : ∀ A : TestCategory X.top, IsIso ((ambientCylinderAdjunction X Z e).unit.app A.obj))
    (A : TestCategory X.top) :
    (ambientProjectionPush X Z e).map ((ambientBoundaryConnectingNat X Z e).app A.obj) ≫
        (cylinderProjectedTraceIso X Z e hu).hom.app A =
      (ambientBoundaryDifferenceNat X Z e).app A.obj := by
  exact (Classical.choose_spec (projectedBoundaryTrace_exists X Z e A (hu A))).2.2

end
end Submission.Obl.hs304_compact_cylinder_neutral
