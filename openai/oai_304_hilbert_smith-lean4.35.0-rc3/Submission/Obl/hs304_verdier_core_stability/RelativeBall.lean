import Submission.Obl.hs304_verdier_core_stability.PolyhedronReduction
import Submission.Obl.hs304_ball_dual_constant_envelope.BallDual
import Submission.Obl.hs304_polyhedral_sphere_approx.SimplexBoundary

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_verdier_core_stability

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors
open Submission.Obl.hs304_ball_dual_constant_envelope

noncomputable section

local instance relativeBallDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance relativeBallTestTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance relativeBallTestRetracts (X : TopCat.{0}) :
    (testObjects X).IsStableUnderRetracts := by dsimp [testObjects]; infer_instance
local instance relativeBallT2 (n : ℕ) : T2Space (ballTop n) := by
  change T2Space ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  infer_instance

def ballBoundaryHomeomorph (n : ℕ) :
    ballSphereSet n ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, Metric.sphere_subset_closedBall x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The literal boundary of a closed ball is a compact finite-polyhedral test source.
The affine-basis boundary model includes the empty boundary in dimension zero. -/
theorem ball_boundary_constant_test (n : ℕ) :
    testObjects (TopCat.of (ballSphereSet n))
      (realConstantComplex (TopCat.of (ballSphereSet n))) := by
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (k := ℝ) (V := Fin n → ℝ) (P := Fin n → ℝ) (ι := Fin (n + 1)) (by simp)
  let K := Submission.Obl.hs304_polyhedral_sphere_approx.boundaryComplex b
  have hK : K.faces.Finite :=
    Submission.Obl.hs304_polyhedral_sphere_approx.boundaryComplex_faces_finite b
  obtain ⟨h⟩ :=
    Submission.Obl.hs304_polyhedral_sphere_approx.boundaryComplex_homeomorph_sphere b e
  exact constant_test_of_polyhedron_model _ n K hK (h.trans (ballBoundaryHomeomorph n).symm)

/-- The given interior constant identification and zero boundary stalks put
the degree-zero sheaf in the fixed compact-source category. -/
theorem relative_ball_test (n : ℕ) (F : RealSheaf (TestSpace.closedBall n).top)
    (hi : Nonempty (onBallInterior n F ≅ onBallInterior n (realConstant _)))
    (hb : ∀ x : (TestSpace.closedBall n).top,
      x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
        IsZero (sheafStalk _ F x)) :
    testObjects _ ((DerivedCategory.Plus.singleFunctor (RealSheaf _) 0).obj F) := by
  obtain ⟨ei⟩ := hi
  let D : InteriorIdentification (ballTop n) (ballInteriorOpen n) F :=
    { iso := ei ≪≫ Functor.isoWhiskerLeft (Over.forget (ballInteriorOpen n)).op
        ((sheafToPresheaf _ _).mapIso (realConstantLCIso (ballTop n)))
      boundary x hx := hb x ((not_mem_ballInterior_iff n x).mp hx) }
  apply triangulated_property_of_shortExact (testObjects (ballTop n)) D.shortExact
  · exact (testObjects (ballTop n)).prop_of_iso
      ((DerivedCategory.Plus.singleFunctor (RealSheaf (ballTop n)) 0).mapIso
        (realConstantLCIso (ballTop n))) (ball_constant_test n)
  · change testObjects (ballTop n)
      ((DerivedCategory.Plus.singleFunctor (RealSheaf (ballTop n)) 0).obj
        (subsetCoefficientSheaf ((ballInteriorOpen n : Set (ballTop n))ᶜ)))
    rw [ballInterior_compl]
    apply (testObjects (ballTop n)).prop_of_iso
      (closedSubsetConstantIso (ballSphereSet n) (ballSphereSet_isClosed n))
    exact derivedPush_testObjects _ _ (ball_boundary_constant_test n)

end

end Submission.Obl.hs304_verdier_core_stability
