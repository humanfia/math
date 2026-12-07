import Submission.Obl.hs304_regular_ball_global_form_normalization.LocalGradedParts
import Submission.Obl.hs304_regular_ball_global_form_normalization.ThreePartCoordinates
import Submission.Obl.hs304_regular_ball_global_form_normalization.FiniteConstantRestriction
import Submission.Obl.hs304_regular_ball_global_form_normalization.RestrictionForms
import Submission.Obl.hs304_regular_ball_global_form_normalization.SphereFiniteModels

/-! From killed old graded entries to an actual presentation in the smaller chart. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304RegularLocalWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

local instance restrictedPresentationDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance restrictedPresentationTri {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance restrictedPresentationTestTri (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

/-- Keep the actual old graded coordinates through restriction, group their
zero blocks, and then identify the negative and middle objects with the
required global image and the specified new finite constant object. -/
def sphereThreePartOfRestrictedGradedBlocks {j : ℕ} (T : Geometry j)
    (U V : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (k : C((TestSpace.euclideanOpen (2 * j + 3) U).top,
      (TestSpace.sphere (2 * j + 3)).top)) (hk : Topology.IsOpenEmbedding k)
    (i : C((TestSpace.euclideanOpen (2 * j + 3) V).top,
      (TestSpace.euclideanOpen (2 * j + 3) U).top)) (hi : Topology.IsOpenEmbedding i)
    (A : (T.duality (TestSpace.sphere (2 * j + 3))).Form)
    (I : ℤ → Type) [∀ r, Fintype (I r)] (S : Finset ℤ) (h0 : (0 : ℤ) ∈ S)
    (e : localGradedObject T.localTheory U I S ≅
      ((restriction T (TestSpace.euclideanOpen (2 * j + 3) U) k hk).mapForm A).obj)
    (h : ∀ a b : S, (a : ℤ) + (b : ℤ) ≠ 0 →
      let R := T.localTheory.restrict (TestSpace.euclideanOpen (2 * j + 3) U)
        (TestSpace.euclideanOpen (2 * j + 3) V) i hi
      let P (r : S) := ((T.localTheory.finiteConstants U).obj (gradedCoefficient I r))⟦-(r : ℤ)⟧
      R.functor.map (biproduct.ι P a ≫ e.hom) ≫
        (R.toDualityFunctor.mapForm
          ((restriction T (TestSpace.euclideanOpen (2 * j + 3) U) k hk).mapForm A)).pairing.hom ≫
        (T.localTheory.duality (TestSpace.euclideanOpen (2 * j + 3) V)).map
          (R.functor.map (biproduct.ι P b ≫ e.hom)) = 0) :
    SphereThreePartPresentation T V (k.comp i) (hk.comp hi)
      ((restriction T (TestSpace.euclideanOpen (2 * j + 3) V) (k.comp i) (hk.comp hi)).mapForm A) := by
  let X := TestSpace.euclideanOpen (2 * j + 3) U
  let Y := TestSpace.euclideanOpen (2 * j + 3) V
  let R := T.localTheory.restrict X Y i hi
  letI := R.additive
  let P (r : S) := ((T.localTheory.finiteConstants U).obj (gradedCoefficient I r))⟦-(r : ℤ)⟧
  let Q (r : S) := R.functor.obj (P r)
  let A0 := (restriction T X k hk).mapForm A
  let A1 := R.toDualityFunctor.mapForm A0
  let eQ : (⨁ Q) ≅ A1.obj :=
    (R.functor.mapBiproduct P).symm ≪≫ R.functor.mapIso e
  have hcoord (a : S) : biproduct.ι Q a ≫ eQ.hom =
      R.functor.map (biproduct.ι P a ≫ e.hom) := by
    simp only [eQ, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Functor.mapBiproduct_inv, biproduct.ι_desc_assoc, ← Functor.map_comp]
  have hQ : ∀ a b : S, (a : ℤ) + (b : ℤ) ≠ 0 →
      (biproduct.ι Q a ≫ eQ.hom) ≫ A1.pairing.hom ≫
        (T.localTheory.duality Y).map (biproduct.ι Q b ≫ eQ.hom) = 0 := by
    intro a b hab
    rw [hcoord, hcoord]
    exact h a b hab
  let N := sphereGradedPartObject I S T (fun r => r < 0)
  let c := sphereRestrictionCompositionComparison T X Y k hk i hi
  let eN : (restriction T Y (k.comp i) (hk.comp hi)).functor.obj N ≅
      ⨁ Subtype.restrict (fun r : S => (r : ℤ) < 0) Q :=
    (c.iso.app N).symm ≪≫
      R.functor.mapIso (sphereGradedPartIso U I S T (fun r => r < 0) k hk) ≪≫
      R.functor.mapBiproduct (Subtype.restrict (fun r : S => (r : ℤ) < 0) P)
  let eZ : (T.localTheory.finiteConstants V).obj (gradedCoefficient I 0) ≅
      ⨁ Subtype.restrict (fun r : S => (r : ℤ) = 0) Q :=
    (finiteConstantRestrictionIso T.localTheory U V i hi (gradedCoefficient I 0)).symm ≪≫
      R.functor.mapIso (localGradedZeroIso T.localTheory U I S h0).symm ≪≫
      R.functor.mapBiproduct (Subtype.restrict (fun r : S => (r : ℤ) = 0) P)
  let e3 := degreeThreePartIso Q (fun r : S => (r : ℤ)) ≪≫ eQ
  have hz : ThreePartZeros A1 e3 := ThreePartZeros.ofDegrees A1 Q _ eQ hQ
  let e4 := biprod.mapIso (biprod.mapIso eN (Iso.refl _)) eZ ≪≫ e3
  have hz4 : ThreePartZeros A1 e4 := hz.changeComponents eN (Iso.refl _) eZ
  let f := sphereRestrictionCompositionIsometry T X Y k hk i hi A
  let ef := e4 ≪≫ f.iso
  have hzf : ThreePartZeros _ ef := hz4.mapIsometry f
  refine
    { negative := N
      positive := ⨁ Subtype.restrict (fun r : S => 0 < (r : ℤ)) Q
      middle := gradedCoefficient I 0
      splitting := ef
      middle_cross_left := ?_
      middle_cross_right := ?_
      negative_isotropic := ?_
      positive_isotropic := ?_ }
  · rw [transport_pairing_block]
    exact hzf.middle_left
  · rw [transport_pairing_block]
    exact hzf.middle_right
  · rw [transport_pairing_block]
    exact hzf.negative
  · rw [transport_pairing_block]
    exact hzf.positive

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
