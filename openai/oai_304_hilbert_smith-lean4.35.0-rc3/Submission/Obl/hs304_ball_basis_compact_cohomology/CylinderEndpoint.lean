import Submission.Obl.hs304_ball_basis_compact_cohomology.CylinderCoordinates
import Submission.Obl.hs304_ball_basis_compact_cohomology.CylinderPatches
import Submission.Obl.hs304_ball_basis_compact_cohomology.AcyclicRestriction
import Submission.Obl.hs304_ball_basis_compact_cohomology.SubsetMayerVietoris
import Submission.Obl.hs304_ball_basis_compact_cohomology.SupportedComparison
import Submission.Obl.hs304_ball_basis_compact_cohomology.ComplementComparison
import Submission.Obl.hs304_semialgebraic_sphere_duality.FiniteComplex

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology.Cylinder

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_semialgebraic_sphere_duality

noncomputable section

local instance cylinderEndpointDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance cylinderEndpointPointSubsingleton : Subsingleton TestSpace.point.top :=
  ⟨fun x y => Subtype.ext
    ((Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm)⟩
local instance cylinderEndpointPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) f).Additive where
  map_add := by intros; rfl

/-- The two convex models of a disk cylinder and its end identify the
actual coefficient restriction as an isomorphism after derived direct image. -/
theorem diskCylinderSupportRestriction_isIso {X : TopCat.{0}} (n : ℕ)
    (A B : Set X) (hA : IsClosed A) (hB : IsClosed B) (hBA : B ⊆ A)
    (e : (TestSpace.closedBall n).top × unitInterval ≃ₜ A)
    (d : (TestSpace.closedBall n).top ≃ₜ B) :
    IsIso ((derivedPush (toPoint X)).map
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map
        (subsetCoefficientRestriction A B hBA))) := by
  letI := ballCylinder_preconnected n
  letI := ball_preconnected n
  letI : PreconnectedSpace A := e.surjective.denseRange.preconnectedSpace e.continuous
  letI : PreconnectedSpace B := d.surjective.denseRange.preconnectedSpace d.continuous
  have hBne : B.Nonempty := by
    let b : (TestSpace.closedBall n).top := ⟨0, by simp⟩
    exact ⟨(d b).val, (d b).property⟩
  apply derivedSubsetRestriction_isIso_of_concentration (toPoint X) hBA hBne
  · intro q hq
    exact (ballCylinder_cohomology_isZero n q hq).of_iso
      ((DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) q).mapIso
        (supportedConstantPushIso (M := TopCat.of ((TestSpace.closedBall n).top × unitInterval))
          A hA e))
  · intro q hq
    exact (ball_cohomology_isZero n q hq).of_iso
      ((DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) q).mapIso
        (supportedConstantPushIso (M := (TestSpace.closedBall n).top) B hB d))

/-- Endpoint restriction on every actual sphere cylinder is invertible under
the specified derived direct image, including the empty zero-dimensional sphere. -/
theorem sphereCylinder_endpoint_invariant : CylinderEndpointInvariant := by
  intro n
  induction n with
  | zero => exact cylinderEndpointInvariant_zero
  | succ n ih =>
    let C := cylinderObject (n + 1)
    let A : Set C := upperPatch n
    let B : Set C := lowerPatch n
    let E : Set C := closedEnd (sphereObject (n + 1))
    let p := toPoint C
    let G := DerivedCategory.Plus.singleFunctor (RealSheaf C) 0 ⋙ derivedPush p
    have hA : IsClosed A := upperPatch_isClosed n
    have hB : IsClosed B := lowerPatch_isClosed n
    have hE : IsClosed E := closedEnd_isClosed _
    have ha : IsIso (G.map (subsetCoefficientRestriction A (A ∩ E) Set.inter_subset_left)) :=
      diskCylinderSupportRestriction_isIso n A (A ∩ E) hA (hA.inter hE)
        Set.inter_subset_left (upperPatchModel n) (upperEndModel n)
    have hb : IsIso (G.map (subsetCoefficientRestriction B (B ∩ E) Set.inter_subset_left)) :=
      diskCylinderSupportRestriction_isIso n B (B ∩ E) hB (hB.inter hE)
        Set.inter_subset_left (lowerPatchModel n) (lowerEndModel n)
    have hab : IsIso (G.map (subsetCoefficientRestriction (A ∩ B) ((A ∩ E) ∩ (B ∩ E))
        (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left))) :=
      supportedRestriction_isIso_of_models (M := cylinderObject n) (N := sphereObject n)
        (A ∩ B) ((A ∩ E) ∩ (B ∩ E)) (hA.inter hB)
        (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left)
        (equatorPatchModel n) (equatorEndModel n) (endpointMap n)
        (equatorModels_endpoint n) ih
    have hu := derivedRestriction_union_isIso p hA hB (hA.inter hE) (hB.inter hE)
      Set.inter_subset_left Set.inter_subset_left ha hb hab
    have hcover : A ∪ B = Set.univ := cylinderPatch_cover n
    have hcoverEnd : (A ∩ E) ∪ (B ∩ E) = E := by
      rw [← Set.union_inter_distrib_right, hcover, Set.univ_inter]
    let r := subsetCoefficientRestriction (Set.univ : Set C) E (Set.subset_univ E)
    let u := subsetCoefficientSheafUnivIso C
    have hf : u.inv ≫ r = ambientCoefficientRestriction E := by
      apply CategoryTheory.Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      ext s
      rfl
    have htransport (S T S' T' : Set C) (h0 : T ⊆ S) (h1 : T' ⊆ S')
        (eS : S = S') (eT : T = T')
        (hi : IsIso (G.map (subsetCoefficientRestriction S T h0))) :
        IsIso (G.map (subsetCoefficientRestriction S' T' h1)) := by
      subst S'
      subst T'
      exact hi
    haveI : IsIso (G.map r) :=
      htransport (A ∪ B) ((A ∩ E) ∪ (B ∩ E)) Set.univ E
        (Set.union_subset_union Set.inter_subset_left Set.inter_subset_left)
        (Set.subset_univ E) hcover hcoverEnd hu
    have hclosed : IsIso (G.map (ambientCoefficientRestriction E)) := by
      have hcomp : IsIso (G.map u.inv ≫ G.map r) := by infer_instance
      rw [← G.map_comp, hf] at hcomp
      exact hcomp
    have he : G.map (lcPullbackMap (sphereCylinderEndpoint (n + 1))) ≫
        G.map (cylinderEndpointCoefficientIso (n + 1)).hom =
        G.map (ambientCoefficientRestriction E) := by
      rw [← G.map_comp, cylinderEndpointCoefficient_fac]
      rfl
    haveI : IsIso (G.map (ambientCoefficientRestriction E)) := hclosed
    have hcomp : IsIso (G.map (lcPullbackMap (sphereCylinderEndpoint (n + 1))) ≫
        G.map (cylinderEndpointCoefficientIso (n + 1)).hom) := by
      rw [he]
      infer_instance
    exact (isIso_comp_right_iff (G.map (lcPullbackMap (sphereCylinderEndpoint (n + 1))))
      (G.map (cylinderEndpointCoefficientIso (n + 1)).hom)).mp hcomp

end
end Submission.Obl.hs304_ball_basis_compact_cohomology.Cylinder
