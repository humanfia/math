import Submission.Obl.hs304_compact_cylinder_neutral.CylinderSheaves
import Submission.Obl.hs304_compact_cylinder_neutral.OpenClosedTriangle
import Submission.Lib.HS304DerivedSheaves.SheafAdjunction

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

local instance boundaryTriangleDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

variable (X Z : TestSpace) (e : unitInterval × X.top ≃ₜ Z.top)

/-- The actual direct image of a slice. -/
abbrev ambientEndpoint (a : unitInterval) : Ambient X.top ⥤ Ambient Z.top :=
  derivedPush (TopCat.ofHom (cylinderSlice e a))

/-- The restriction of the actual constant cylinder to a slice. -/
-- The composition comparison is also used in this obligation by
-- x0720/86b0844, Submission/Lib/HS304CylinderData.lean (not yet admitted).
def ambientSliceRestrictionIso (a : unitInterval) :
    ambientCylinder X Z e ⋙
        Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ)
          (TopCat.ofHom (cylinderSlice e a)) ≅ 𝟭 (Ambient X.top) :=
  (Submission.Lib.HS304DerivedSheaves.derivedPullbackCompIso ℝ
    (TopCat.ofHom (cylinderSlice e a)) (TopCat.ofHom (cylinderProjection e))).symm ≪≫
    eqToIso (congrArg (fun f : X.top ⟶ X.top =>
      Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ) f)
      (show TopCat.ofHom (cylinderSlice e a) ≫ TopCat.ofHom (cylinderProjection e) =
        𝟙 X.top by ext x; exact cylinderProjection_slice e a x)) ≪≫
    Submission.Lib.HS304DerivedSheaves.derivedPullbackIdIso ℝ

/-- The actual endpoint evaluation, defined from the slice adjunction unit. -/
def ambientEndpointEvaluation (a : unitInterval) (A : Ambient X.top) :
    (ambientCylinder X Z e).obj A ⟶ (ambientEndpoint X Z e a).obj A :=
  (Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction (R := ℝ)
    (TopCat.ofHom (cylinderSlice e a))).unit.app ((ambientCylinder X Z e).obj A) ≫
      (ambientEndpoint X Z e a).map ((ambientSliceRestrictionIso X Z e a).app A).hom

/-- The two endpoint evaluations, with their actual ambient image objects. -/
def ambientBoundaryEvaluation (A : Ambient X.top) :
    (ambientCylinder X Z e).obj A ⟶
      (ambientEndpoint X Z e 0).obj A ⊞ (ambientEndpoint X Z e 1).obj A :=
  biprod.lift (ambientEndpointEvaluation X Z e 0 A) (ambientEndpointEvaluation X Z e 1 A)

/-- The localization triangle of the actual cylinder inverse image. No compactness,
relative duality or homotopy-invariance hypothesis is used. -/
theorem ambientCylinder_localization_triangle (A : Ambient X.top) :
    ∃ b : ((ambientEndpoint X Z e 0).obj A ⊞ (ambientEndpoint X Z e 1).obj A) ⟶
        ((ambientRelativeInterval X Z e).obj A)⟦(1 : ℤ)⟧,
      Triangle.mk ((ambientOpenExtensionAdjunction Z (cylinderInterior X Z e)
            (cylinderInteriorInclusion X Z e)
            (cylinderInteriorInclusion_isOpenEmbedding X Z e)).counit.app
              ((ambientCylinder X Z e).obj A)) (ambientBoundaryEvaluation X Z e A) b
        ∈ distTriang (Ambient Z.top) := by
  let j := TopCat.ofHom (cylinderInteriorInclusion X Z e)
  let hj := cylinderInteriorInclusion_isOpenEmbedding X Z e
  let s₀ := TopCat.ofHom (cylinderSlice e 0)
  let s₁ := TopCat.ofHom (cylinderSlice e 1)
  have hc : Set.range s₀ ∪ Set.range s₁ = (Set.range j)ᶜ := by
    have hr : Set.range j = (cylinderInteriorOpen e : Set Z.top) := Subtype.range_val
    rw [hr]
    exact (cylinderInterior_compl e).symm
  obtain ⟨δ, hT⟩ := OpenClosedTriangle.exists_distinguished_pair j hj s₀
    (cylinderSlice_isClosedEmbedding e 0) s₁ (cylinderSlice_isClosedEmbedding e 1)
    (cylinderSlice_disjoint e 0 1 (by exact zero_ne_one)) hc
      ((ambientCylinder X Z e).obj A)
  let B := (ambientCylinder X Z e).obj A
  let J := (ambientRelativeInterval X Z e).obj A
  let ε : J ⟶ B :=
    (ambientOpenExtensionAdjunction Z (cylinderInterior X Z e)
      (cylinderInteriorInclusion X Z e)
      (cylinderInteriorInclusion_isOpenEmbedding X Z e)).counit.app B
  let m :
      ((OpenClosedTriangle.closedPush s₀).obj ((OpenClosedTriangle.closedPullback s₀).obj B) ⊞
        (OpenClosedTriangle.closedPush s₁).obj ((OpenClosedTriangle.closedPullback s₁).obj B)) ≅
      ((ambientEndpoint X Z e 0).obj A ⊞ (ambientEndpoint X Z e 1).obj A) :=
    biprod.mapIso ((ambientEndpoint X Z e 0).mapIso ((ambientSliceRestrictionIso X Z e 0).app A))
      ((ambientEndpoint X Z e 1).mapIso ((ambientSliceRestrictionIso X Z e 1).app A))
  have hm : OpenClosedTriangle.pairUnit s₀ s₁ B ≫ m.hom = ambientBoundaryEvaluation X Z e A := by
    apply biprod.hom_ext
    · dsimp only [m, biprod.mapIso, CategoryTheory.Functor.mapIso]
      simp only [Category.assoc, biprod.map_fst, biprod.lift_fst,
        OpenClosedTriangle.pairUnit, biprod.lift_fst_assoc,
        ambientBoundaryEvaluation, ambientEndpointEvaluation]
      rfl
    · dsimp only [m, biprod.mapIso, CategoryTheory.Functor.mapIso]
      simp only [Category.assoc, biprod.map_snd, biprod.lift_snd,
        OpenClosedTriangle.pairUnit, biprod.lift_snd_assoc,
        ambientBoundaryEvaluation, ambientEndpointEvaluation]
      rfl
  let T := Triangle.mk ε (OpenClosedTriangle.pairUnit s₀ s₁ B) δ
  let T' := Triangle.mk ε (ambientBoundaryEvaluation X Z e A) (m.inv ≫ δ)
  have ht' : T' ∈ distTriang (Ambient Z.top) := by
    refine isomorphic_distinguished T hT T' ?_
    refine (Triangle.isoMk T T' (Iso.refl J) (Iso.refl B) m ?_ ?_ ?_).symm
    · change ε ≫ (𝟙 B) = (𝟙 J) ≫ ε
      simp
    · change OpenClosedTriangle.pairUnit s₀ s₁ B ≫ m.hom = (𝟙 B) ≫ ambientBoundaryEvaluation X Z e A
      simpa only [Category.id_comp] using hm
    · change δ ≫ (shiftFunctor (Ambient Z.top) (1 : ℤ)).map (𝟙 J) = m.hom ≫ m.inv ≫ δ
      simp only [Iso.hom_inv_id_assoc]
      rw [(shiftFunctor (Ambient Z.top) (1 : ℤ)).map_id J]
      exact Category.comp_id _
  exact ⟨m.inv ≫ δ, ht'⟩

/-- Rotating the localization triangle gives the actual cylinder boundary
triangle with its specified connecting arrow. -/
theorem ambientCylinder_boundary_triangle (A : Ambient X.top) :
    ∃ b : ((ambientEndpoint X Z e 0).obj A ⊞ (ambientEndpoint X Z e 1).obj A) ⟶
        ((ambientRelativeInterval X Z e).obj A)⟦(1 : ℤ)⟧,
      Triangle.mk (ambientBoundaryEvaluation X Z e A) b
        (-((shiftFunctor (Ambient Z.top) (1 : ℤ)).map
          ((ambientOpenExtensionAdjunction Z (cylinderInterior X Z e)
            (cylinderInteriorInclusion X Z e)
            (cylinderInteriorInclusion_isOpenEmbedding X Z e)).counit.app
              ((ambientCylinder X Z e).obj A)))) ∈ distTriang (Ambient Z.top) := by
  obtain ⟨b, hb⟩ := ambientCylinder_localization_triangle X Z e A
  exact ⟨b, rot_of_distTriang _ hb⟩

/-- The relative interval value belongs to the core whenever the cylinder and
the two endpoint values do. -/
theorem ambientRelativeInterval_mem (A : Ambient X.top)
    (hH : testObjects Z.top ((ambientCylinder X Z e).obj A))
    (h₀ : testObjects Z.top ((ambientEndpoint X Z e 0).obj A))
    (h₁ : testObjects Z.top ((ambientEndpoint X Z e 1).obj A)) :
    testObjects Z.top ((ambientRelativeInterval X Z e).obj A) := by
  let : (testObjects Z.top).IsTriangulated := testObjects_triangulated Z.top
  let : (testObjects Z.top).IsClosedUnderIsomorphisms := by
    dsimp [testObjects]
    infer_instance
  obtain ⟨b, hb⟩ := ambientCylinder_boundary_triangle X Z e A
  have hB : testObjects Z.top
      ((ambientEndpoint X Z e 0).obj A ⊞ (ambientEndpoint X Z e 1).obj A) :=
    (testObjects Z.top).ext_of_isTriangulatedClosed₂ _
      (binaryBiproductTriangle_distinguished _ _) h₀ h₁
  have hJ := (testObjects Z.top).ext_of_isTriangulatedClosed₃ _ hb hH
    hB
  exact ((testObjects Z.top).prop_shift_iff_of_isStableUnderShift
    ((ambientRelativeInterval X Z e).obj A) (1 : ℤ)).mp hJ

/-- On the fixed core, relative-interval membership is a consequence of
ordinary-cylinder membership and the supplied actual endpoint images. -/
theorem ambientRelativeInterval_preserves_core
    (hH : testObjects X.top ≤ (testObjects Z.top).inverseImage (ambientCylinder X Z e))
    (F₀ F₁ : TestCategory X.top ⥤ TestCategory Z.top)
    (α₀ : F₀ ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e 0)
    (α₁ : F₁ ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e 1) :
    testObjects X.top ≤ (testObjects Z.top).inverseImage (ambientRelativeInterval X Z e) := by
  let : (testObjects Z.top).IsClosedUnderIsomorphisms := by
    dsimp [testObjects]
    infer_instance
  intro A hA
  let A' : TestCategory X.top := ⟨A, hA⟩
  exact ambientRelativeInterval_mem X Z e A (hH A hA)
    ((testObjects Z.top).prop_of_iso (α₀.app A') (F₀.obj A').property)
    ((testObjects Z.top).prop_of_iso (α₁.app A') (F₁.obj A').property)

end
end Submission.Obl.hs304_compact_cylinder_neutral
