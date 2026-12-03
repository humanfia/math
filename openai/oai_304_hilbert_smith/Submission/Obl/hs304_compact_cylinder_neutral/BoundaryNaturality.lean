import Submission.Obl.hs304_compact_cylinder_neutral.CylinderBoundary
import Submission.Obl.hs304_compact_cylinder_neutral.TriangleNaturality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_germ_calculus
open scoped Submission.Obl.hs304_compact_source_germ_calculus
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance boundaryNaturalityDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

variable (X Z : TestSpace) (e : unitInterval × X.top ≃ₜ Z.top)

/-- The actual sum of endpoint direct images as a functor. -/
def ambientBoundaryFunctor : Ambient X.top ⥤ Ambient Z.top where
  obj A := (ambientEndpoint X Z e 0).obj A ⊞ (ambientEndpoint X Z e 1).obj A
  map f := biprod.map ((ambientEndpoint X Z e 0).map f) ((ambientEndpoint X Z e 1).map f)
  map_id A := by apply biprod.hom_ext <;> simp
  map_comp f g := by apply biprod.hom_ext <;> simp

/-- Endpoint evaluations are natural in the actual derived source object. -/
theorem ambientEndpointEvaluation_naturality (a : unitInterval) {A B : Ambient X.top}
    (f : A ⟶ B) :
    (ambientCylinder X Z e).map f ≫ ambientEndpointEvaluation X Z e a B =
      ambientEndpointEvaluation X Z e a A ≫ (ambientEndpoint X Z e a).map f := by
  let Q := Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ)
    (TopCat.ofHom (cylinderSlice e a))
  let adj := Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction (R := ℝ)
    (TopCat.ofHom (cylinderSlice e a))
  have hn : (ambientCylinder X Z e).map f ≫ adj.unit.app ((ambientCylinder X Z e).obj B) =
      adj.unit.app ((ambientCylinder X Z e).obj A) ≫
        (ambientEndpoint X Z e a).map (Q.map ((ambientCylinder X Z e).map f)) :=
    adj.unit.naturality ((ambientCylinder X Z e).map f)
  have hν : Q.map ((ambientCylinder X Z e).map f) ≫ (ambientSliceRestrictionIso X Z e a).hom.app B =
      (ambientSliceRestrictionIso X Z e a).hom.app A ≫ f :=
    (ambientSliceRestrictionIso X Z e a).hom.naturality f
  dsimp only [ambientEndpointEvaluation]
  change (ambientCylinder X Z e).map f ≫ (adj.unit.app ((ambientCylinder X Z e).obj B) ≫
    (ambientEndpoint X Z e a).map ((ambientSliceRestrictionIso X Z e a).hom.app B)) = _
  rw [← Category.assoc, hn, Category.assoc, ← Functor.map_comp, hν, Functor.map_comp,
    Category.assoc]
  rfl

/-- The pair of endpoint units is a natural transformation. -/
def ambientBoundaryEvaluationNat : ambientCylinder X Z e ⟶ ambientBoundaryFunctor X Z e where
  app A := ambientBoundaryEvaluation X Z e A
  naturality A B f := by
    apply biprod.hom_ext
    · change ((ambientCylinder X Z e).map f ≫ ambientBoundaryEvaluation X Z e B) ≫ biprod.fst =
        (ambientBoundaryEvaluation X Z e A ≫ biprod.map
          ((ambientEndpoint X Z e 0).map f) ((ambientEndpoint X Z e 1).map f)) ≫ biprod.fst
      simpa only [Category.assoc, biprod.map_fst, ambientBoundaryEvaluation,
        biprod.lift_fst, biprod.lift_fst_assoc] using
        ambientEndpointEvaluation_naturality X Z e 0 f
    · change ((ambientCylinder X Z e).map f ≫ ambientBoundaryEvaluation X Z e B) ≫ biprod.snd =
        (ambientBoundaryEvaluation X Z e A ≫ biprod.map
          ((ambientEndpoint X Z e 0).map f) ((ambientEndpoint X Z e 1).map f)) ≫ biprod.snd
      simpa only [Category.assoc, biprod.map_snd, ambientBoundaryEvaluation,
        biprod.lift_snd, biprod.lift_snd_assoc] using
        ambientEndpointEvaluation_naturality X Z e 1 f

/-- The open interior restriction kills the sum of actual endpoint images. -/
theorem ambientBoundaryRestriction_isZero (A : Ambient X.top) :
    IsZero ((derivedRestriction (TopCat.ofHom (cylinderInteriorInclusion X Z e))
      (cylinderInteriorInclusion_isOpenEmbedding X Z e)).obj
        ((ambientBoundaryFunctor X Z e).obj A)) := by
  let j := TopCat.ofHom (cylinderInteriorInclusion X Z e)
  let hj := cylinderInteriorInclusion_isOpenEmbedding X Z e
  let s₀ := TopCat.ofHom (cylinderSlice e 0)
  let s₁ := TopCat.ofHom (cylinderSlice e 1)
  have hc : Set.range s₀ ∪ Set.range s₁ = (Set.range j)ᶜ := by
    have hr : Set.range j = (cylinderInteriorOpen e : Set Z.top) := Subtype.range_val
    rw [hr]
    exact (cylinderInterior_compl e).symm
  have hd₀ : Disjoint (Set.range j) (Set.range s₀) := by
    apply Set.disjoint_left.mpr
    intro x hx hxs
    have hn : x ∉ Set.range j := by
      rw [← Set.mem_compl_iff, ← hc]
      exact Or.inl hxs
    exact hn hx
  have hd₁ : Disjoint (Set.range j) (Set.range s₁) := by
    apply Set.disjoint_left.mpr
    intro x hx hxs
    have hn : x ∉ Set.range j := by
      rw [← Set.mem_compl_iff, ← hc]
      exact Or.inr hxs
    exact hn hx
  have hz₀ := restriction_closedPush_isZero j hj s₀ (cylinderSlice_isClosedEmbedding e 0) hd₀ A
  have hz₁ := restriction_closedPush_isZero j hj s₁ (cylinderSlice_isClosedEmbedding e 1) hd₁ A
  exact Triangle.isZero₂_of_isZero₁₃ _ ((derivedRestriction j hj).map_distinguished _
    (binaryBiproductTriangle_distinguished ((ambientEndpoint X Z e 0).obj A)
      ((ambientEndpoint X Z e 1).obj A))) hz₀ hz₁

/-- A choice of connecting maps from the actual localization triangles. -/
def ambientBoundaryConnecting (A : Ambient X.top) :
    (ambientBoundaryFunctor X Z e).obj A ⟶ ((ambientRelativeInterval X Z e).obj A)⟦(1 : ℤ)⟧ :=
  Classical.choose (ambientCylinder_localization_triangle X Z e A)

theorem ambientBoundaryConnecting_distinguished (A : Ambient X.top) :
    Triangle.mk ((relativeIntervalToCylinder X Z e).app A)
      ((ambientBoundaryEvaluationNat X Z e).app A) (ambientBoundaryConnecting X Z e A)
        ∈ distTriang (Ambient Z.top) := by
  simpa [relativeIntervalToCylinder, ambientBoundaryEvaluationNat, ambientBoundaryConnecting] using
    Classical.choose_spec (ambientCylinder_localization_triangle X Z e A)

/-- Although the localization proof chose cones pointwise, the connecting
maps are natural: open-extension image objects have no maps to the boundary. -/
def ambientBoundaryConnectingNat : ambientBoundaryFunctor X Z e ⟶
    ambientRelativeInterval X Z e ⋙ shiftFunctor (Ambient Z.top) (1 : ℤ) where
  app A := ambientBoundaryConnecting X Z e A
  naturality A B f := by
    let T := Triangle.mk ((relativeIntervalToCylinder X Z e).app A)
      ((ambientBoundaryEvaluationNat X Z e).app A) (ambientBoundaryConnecting X Z e A)
    let T' := Triangle.mk ((relativeIntervalToCylinder X Z e).app B)
      ((ambientBoundaryEvaluationNat X Z e).app B) (ambientBoundaryConnecting X Z e B)
    apply (triangle_connecting_naturality T T'
      (ambientBoundaryConnecting_distinguished X Z e A)
      (ambientBoundaryConnecting_distinguished X Z e B)
      ((ambientRelativeInterval X Z e).map f) ((ambientCylinder X Z e).map f)
      ((ambientBoundaryFunctor X Z e).map f)
      ((relativeIntervalToCylinder X Z e).naturality f).symm
      ((ambientBoundaryEvaluationNat X Z e).naturality f).symm ?_).symm
    intro g
    exact extension_shift_hom_eq_zero
      (TopCat.ofHom (cylinderInteriorInclusion X Z e))
      (cylinderInteriorInclusion_isOpenEmbedding X Z e) _ _
      (ambientBoundaryRestriction_isZero X Z e B) g

end
end Submission.Obl.hs304_compact_cylinder_neutral
