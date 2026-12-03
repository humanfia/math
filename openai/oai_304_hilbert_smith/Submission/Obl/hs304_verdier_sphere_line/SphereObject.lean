import Submission.Lib.HS304CompactSourceFunctors.CanonicalConstants
import Submission.Obl.hs304_polyhedral_sphere_approx

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace Submission.Obl.hs304_verdier_sphere_line

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance sphereObjectDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance sphereObjectTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- A constant on a finite-polyhedral model is an actual generator. -/
theorem constant_generator_of_polyhedron (X : TopCat.{0}) (N : ℕ)
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite)
    (g : ↥K.space ≃ₜ X) : generators X (realConstantComplex X) := by
  let e : TopCat.of ↥K.space ≅ X := TopCat.isoOfHomeo g
  let f : C(↥K.space, X) := e.hom.hom
  haveI : IsIso (canonicalConstantPush (TopCat.ofHom f)) :=
    Submission.Lib.HS304CompactSourceFunctors.canonicalConstantPush_isIso_of_iso
      e
  exact Or.inr ⟨N, K, hK, f, ⟨asIso (canonicalConstantPush (TopCat.ofHom f))⟩⟩

/-- The actual constant sphere complex is one of the compact-source generators. -/
theorem sphereConstant_generator (n : ℕ) :
    generators (TestSpace.sphere n).top (realConstantComplex (TestSpace.sphere n).top) := by
  let N := n + 1
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (k := ℝ) (V := Fin N → ℝ) (P := Fin N → ℝ) (ι := Fin (N + 1)) (by simp)
  let K := Submission.Obl.hs304_polyhedral_sphere_approx.boundaryComplex b
  have hK : K.faces.Finite :=
    Submission.Obl.hs304_polyhedral_sphere_approx.boundaryComplex_faces_finite b
  let a : (Fin N → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm
  obtain ⟨g⟩ := Submission.Obl.hs304_polyhedral_sphere_approx.boundaryComplex_homeomorph_sphere b a
  change ↥K.space ≃ₜ (TestSpace.sphere n).top at g
  exact constant_generator_of_polyhedron _ N K hK g

theorem sphereConstant_test (n : ℕ) :
    testObjects (TestSpace.sphere n).top (realConstantComplex (TestSpace.sphere n).top) :=
  (generators (TestSpace.sphere n).top).le_triangEnvelope _ (sphereConstant_generator n)

/-- A chosen core object whose ambient object is literally the sphere constant. -/
def sphereConstant (n : ℕ) : TestCategory (TestSpace.sphere n).top :=
  ⟨realConstantComplex (TestSpace.sphere n).top, sphereConstant_test n⟩

end

end Submission.Obl.hs304_verdier_sphere_line
