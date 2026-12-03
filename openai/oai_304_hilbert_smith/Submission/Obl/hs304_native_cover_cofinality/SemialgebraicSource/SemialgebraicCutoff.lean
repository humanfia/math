-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/SemialgebraicSource/SemialgebraicCutoff.lean.
-- Earlier source attribution is preserved below.
-- Adapted from this LOT tree oai_304_hilbert_smith, obligation o173, session x0756,
-- commit db2b3e7, file Submission/Obl/hs304_semialgebraic_sphere_comparison/SemialgebraicCutoff.lean.
-- Existing source credits, including x0610 source-model provenance, are retained below.
import Submission.Lib.HS304SemialgebraicWitt.Restricted
import Submission.Obl.hs304_semialgebraic_sphere_duality.GraphRestriction
import Submission.Obl.hs304_semialgebraic_sphere_duality.ClosedCover
import Submission.Obl.hs304_semialgebraic_sphere_duality.BallDual
import Submission.Lib.HS304CompactSourceFunctors.TestTopology
import Submission.Lib.HS304DerivedSheaves.SheafComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_semialgebraic_sphere_duality
open scoped ZeroObject

noncomputable section

local instance cutoffDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance cutoffGeneratorsNonempty (d : ℕ) : (semialgebraicGenerators d).Nonempty :=
  ⟨0, Or.inl rfl⟩
local instance cutoffSemiTriangulated (d : ℕ) : (semialgebraicObjects d).IsTriangulated := by
  dsimp [semialgebraicObjects]
  infer_instance
local instance cutoffSemiRetracts (d : ℕ) : (semialgebraicObjects d).IsStableUnderRetracts := by
  dsimp [semialgebraicObjects]
  infer_instance

/-- The kernel in a short exact sheaf sequence stays semialgebraic after
actual derived direct image whenever its last two terms do. -/
theorem semialgebraic_push_kernel_of_shortExact {X : TopCat.{0}} {d : ℕ}
    (f : C(X, (TestSpace.sphere d).top))
    (S : ShortComplex (RealSheaf X)) (hS : S.ShortExact)
    (h₂ : semialgebraicObjects d ((derivedPush (TopCat.ofHom f)).obj
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj S.X₂)))
    (h₃ : semialgebraicObjects d ((derivedPush (TopCat.ofHom f)).obj
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj S.X₃))) :
    semialgebraicObjects d ((derivedPush (TopCat.ofHom f)).obj
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj S.X₁)) := by
  let F := derivedPush (TopCat.ofHom f)
  let P := (semialgebraicObjects d).inverseImage F
  letI : F.CommShift ℤ := by dsimp [F, derivedPush]; infer_instance
  letI : F.IsTriangulated := by dsimp [F, derivedPush]; infer_instance
  letI : P.IsTriangulated := by dsimp [P]; infer_instance
  letI : P.IsStableUnderRetracts :=
    ⟨fun r hr => (semialgebraicObjects d).prop_of_retract (r.map F) hr⟩
  exact triangulated_property_of_shortExact P hS h₂ h₃

/-- The literal support of a subpolyhedron inside another polyhedron. -/
def subpolyhedronSupport {N : ℕ}
    (L K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) : Set ↥K.space :=
  Subtype.val ⁻¹' L.space

/-- A subpolyhedron and its literal image in the source are homeomorphic. -/
def subpolyhedronSupportHomeo {N : ℕ}
    (L K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (h : L.space ⊆ K.space) :
    ↥L.space ≃ₜ ↥(subpolyhedronSupport L K) where
  toFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The literal inclusion of a homeomorphic finite-polyhedron model of a
subset into its ambient space. -/
def polyhedronSubsetInclusion {N : ℕ} {X : TopCat.{0}} (A : Set X)
    {K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)} (e : ↥K.space ≃ₜ A) :
    C(↥K.space, X) :=
  ⟨fun x => (e x).val, continuous_subtype_val.comp e.continuous⟩

/-- A compact subset with an actual polynomial-graph polyhedron model has
semialgebraic pushed coefficient complex. This applies to finite-halfspace
source cells as well as literal subcomplexes. -/
theorem semialgebraic_push_subset_of_model {N d : ℕ} {X : TopCat.{0}} [T2Space X]
    (A : Set X) (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (hK : K.faces.Finite) (e : ↥K.space ≃ₜ A)
    (f : C(X, (TestSpace.sphere d).top))
    (hf : PolynomialSet (Fin N ⊕ Fin (d + 1))
      (sphereGraph K (f.comp (polyhedronSubsetInclusion (K := K) A e)))) :
    semialgebraicObjects d ((derivedPush (TopCat.ofHom f)).obj
      (subsetCoefficientComplex X A)) := by
  let Y := TopCat.of ↥K.space
  let i : C(Y, X) := polyhedronSubsetInclusion (K := K) A e
  haveI : CompactSpace Y := isCompact_iff_compactSpace.mp
    (Submission.Lib.HS304CompactSourceFunctors.polyhedron_isCompact N K hK)
  have hi : IsClosedMap (TopCat.ofHom i) := i.continuous.isClosedMap
  have hinj : Function.Injective (TopCat.ofHom i) := by
    intro x y he
    apply e.injective
    exact Subtype.ext he
  let a : (derivedPush (TopCat.ofHom i)).obj (realConstantComplex Y) ≅
      subsetCoefficientComplex X A :=
    closedConstantDerivedIso (TopCat.ofHom i) hi hinj ≪≫
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).mapIso
        (locallyConstantPushIsoOfHomeomorph e (TopCat.ofHom i)
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) (fun _ => rfl))
  have hg : semialgebraicObjects d
      ((derivedPush (TopCat.ofHom (f.comp i))).obj (realConstantComplex Y)) :=
    (semialgebraicGenerators d).le_triangEnvelope _
      (Or.inr ⟨N, K, hK, f.comp i, hf, ⟨Iso.refl _⟩⟩)
  exact (semialgebraicObjects d).prop_of_iso
    (((Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso (R := ℝ)
      (TopCat.ofHom i) (TopCat.ofHom f)).app _) ≪≫
        (derivedPush (TopCat.ofHom f)).mapIso a) hg

/-- Closed subpolyhedron coefficients, pushed along the original polynomial
source map, belong to the fixed semialgebraic category. -/
theorem semialgebraic_push_subpolyhedron {N d : ℕ}
    (L K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (hL : L.faces.Finite) (h : L.space ⊆ K.space)
    (f : C(↥K.space, (TestSpace.sphere d).top))
    (hf : PolynomialSet (Fin N ⊕ Fin (d + 1)) (sphereGraph K f)) :
    semialgebraicObjects d ((derivedPush (TopCat.ofHom f)).obj
      (subsetCoefficientComplex (TopCat.of ↥K.space) (subpolyhedronSupport L K))) := by
  have hi : polyhedronSubsetInclusion (X := TopCat.of ↥K.space) (K := L) (subpolyhedronSupport L K)
      (subpolyhedronSupportHomeo L K h) = polyhedronInclusion L K h := rfl
  apply semialgebraic_push_subset_of_model (X := TopCat.of ↥K.space) (subpolyhedronSupport L K) L hL
    (subpolyhedronSupportHomeo L K h) f
  rw [hi]
  exact polynomialSet_graph_restrict L K hL h f hf

/-- The actual sheaf kernel used to cut a source off at a finite
subpolyhedron. Its inclusion into the constant coefficient sheaf is the
canonical kernel inclusion. -/
def polyhedronCutoffSheaf {N : ℕ}
    (L K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) :
    RealSheaf (TopCat.of ↥K.space) :=
  kernel (ambientCoefficientRestriction (subpolyhedronSupport L K))

/-- Finite polyhedral source cutoffs preserve the literal semialgebraic
category after pushforward. No duality or localization assumption is used. -/
theorem semialgebraic_push_polyhedronCutoff {N d : ℕ}
    (L K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (hL : L.faces.Finite) (hK : K.faces.Finite) (h : L.space ⊆ K.space)
    (f : C(↥K.space, (TestSpace.sphere d).top))
    (hf : PolynomialSet (Fin N ⊕ Fin (d + 1)) (sphereGraph K f)) :
    semialgebraicObjects d ((derivedPush (TopCat.ofHom f)).obj
      ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of ↥K.space)) 0).obj
        (polyhedronCutoffSheaf L K))) := by
  let X := TopCat.of ↥K.space
  let A := subpolyhedronSupport L K
  have hA : IsClosed A :=
    (Submission.Lib.HS304CompactSourceFunctors.polyhedron_isCompact N L hL).isClosed.preimage
      continuous_subtype_val
  let u := ambientCoefficientRestriction (X := X) A
  haveI : Epi u := ambientCoefficientRestriction_epi (X := X) A hA
  let S := ShortComplex.mk (kernel.ι u) u (kernel.condition u)
  have hS : S.ShortExact := ⟨ShortComplex.exact_kernel u⟩
  apply semialgebraic_push_kernel_of_shortExact f S hS
  · have hconst : semialgebraicObjects d
        ((derivedPush (TopCat.ofHom f)).obj (realConstantComplex X)) :=
      (semialgebraicGenerators d).le_triangEnvelope _
        (Or.inr ⟨N, K, hK, f, hf, ⟨Iso.refl _⟩⟩)
    exact (semialgebraicObjects d).prop_of_iso
      ((derivedPush (TopCat.ofHom f)).mapIso
        ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).mapIso (realConstantLCIso X)))
      hconst
  · exact semialgebraic_push_subpolyhedron L K hL h f hf

end
end Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource
