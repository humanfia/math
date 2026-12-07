-- Reused from this LOT tree, o176, session x0641, commit f7086f16;
-- original source credits are retained below.
import Submission.Obl.hs304_sphere_unit_degree.GermIsometry
import Submission.Obl.hs304_sphere_unit_degree.NativeQuotient
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Sphere

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# Germ detection of integral Witt classes

Given the frozen localization predicates `GermLocalization T` and `OpenWittLocalization T`,
the integral Witt class of a form on a compact test space `X` is determined by the germ of
the form along the closed complement of any nonempty contractible open `U`: forms whose
local restrictions to a neighbourhood of `X \ U` are isometric have the same class.

The native Verdier quotient of the test category by the open support of `U` (adapted from
session x0614, `NativeQuotient.lean`) is a localization to which `OpenWittLocalization`
applies, so its Witt map is bijective; `germ_isometry` provides an isometry of the two images.

On the standard sphere the complement of a point is contractible (stereographic
projection), so a form is detected by its germ at any single point.
-/

namespace Submission.Obl.hs304_sphere_unit_degree

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance germDetectionDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance germDetectionTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance germDetectionLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated :=
  L.triangulated
local instance germDetectionSupportTriangulated (X : TestSpace)
    (U : Opens X.top) : (nativeSupport X U).IsTriangulated :=
  nativeSupport_isTriangulated X U

variable {j : ℕ} (T : Geometry j)

/-- Isometric germs give equal integral classes whenever the actual native
quotient map is injective. The open need not be contractible for this step. -/
theorem wittClass_eq_of_germ_isometry_of_injective (hG : GermLocalization T)
    (X : TestSpace) [CompactSpace X.top] (U : Opens X.top)
    (hinj : Function.Injective (nativeWittMap T X U))
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hcov : (U : Set X.top)ᶜ ⊆ Set.range k)
    (A B : (T.duality X).Form)
    (a : ((T.localTheory.restrict X N k hk).toDualityFunctor.mapForm
        ((T.inclusionDuality X).toDualityFunctor.mapForm A)).Isometry
      ((T.localTheory.restrict X N k hk).toDualityFunctor.mapForm
        ((T.inclusionDuality X).toDualityFunctor.mapForm B))) :
    wittClass (T.duality X) A = wittClass (T.duality X) B := by
  apply hinj
  have hA := nativeWittMap_class T X U A
  have hB := nativeWittMap_class T X U B
  refine hA.trans (Eq.trans ?_ hB.symm)
  have := nativeProjection_isLocalization T X U
  have hrange : Set.range (openSpaceInclusion X U) = (U : Set X.top) := Subtype.range_coe
  obtain ⟨e⟩ := germ_isometry T hG X (Submission.Lib.HS304CharacterGeometry.openSpace X U) (openSpaceInclusion X U)
    (openSpaceInclusion_open X U) N k hk (by rw [hrange]; exact hcov)
    (nativeProjection T X U).toDualityFunctor
    (Localization.inverts (nativeProjection T X U).functor _) A B a
  exact Submission.Lib.HS304SemialgebraicWitt.nativeWittClass_isometry _ e

/-- **Germ detection.** Isometric local restrictions to a neighbourhood of the closed
complement of a nonempty contractible open `U` give equal integral Witt classes. -/
theorem wittClass_eq_of_germ_isometry (hG : GermLocalization T) (hW : OpenWittLocalization T)
    (X : TestSpace) [CompactSpace X.top] (U : Opens X.top) (hne : (U : Set X.top).Nonempty)
    (hc : ContractibleSpace U)
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hcov : (U : Set X.top)ᶜ ⊆ Set.range k)
    (A B : (T.duality X).Form)
    (a : ((T.localTheory.restrict X N k hk).toDualityFunctor.mapForm
        ((T.inclusionDuality X).toDualityFunctor.mapForm A)).Isometry
      ((T.localTheory.restrict X N k hk).toDualityFunctor.mapForm
        ((T.inclusionDuality X).toDualityFunctor.mapForm B))) :
    wittClass (T.duality X) A = wittClass (T.duality X) B :=
  wittClass_eq_of_germ_isometry_of_injective T hG X U
    (nativeWittMap_bijective T X U hW hne hc).1 N k hk hcov A B a

end

end Submission.Obl.hs304_sphere_unit_degree
