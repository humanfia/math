import Submission.Obl.hs304_verdier_sphere_line.DerivedHeart
import Submission.Obl.hs304_verdier_sphere_line.ConstantRestriction
import Submission.Obl.hs304_verdier_sphere_line.SphereCharts
import Submission.Lib.HS304FiniteConstantForms

/-!
# The local dual of the constant sphere object is the constant sphere object

On each inverse stereographic chart the local duality of the constant object
is the dual of the finite constant line, hence again the constant line. The
dual object is therefore a degree-zero sheaf which is constant on both charts,
and the charts have a connected overlap, so it is the constant sheaf.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_verdier_sphere_line

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance selfDualityDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance selfDualityLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- On a chart, the restriction of the local dual of a constant object is constant. -/
def chartDualConstantIso (j : ℕ) (L : ∀ X : TestSpace, LocalCategoryData X)
    (M : LocalTheory j L) {X : TestSpace} (A : LocalCategory (L X))
    (a : A.obj ≅ realConstantComplex X.top)
    (i : C((TestSpace.euclideanOpen (2 * j + 3) ⊤).top, X.top)) (hi : IsOpenEmbedding i) :
    (M.ambientRestriction X _ i hi).functor.obj ((M.duality X).obj A).obj ≅
      realConstantComplex (TestSpace.euclideanOpen (2 * j + 3) ⊤).top := by
  let U := TestSpace.euclideanOpen (2 * j + 3) ⊤
  let R := M.ambientRestriction X U i hi
  let F := M.restrict X U i hi
  let DU := M.duality U
  let fc := M.finiteConstants ⊤
  let b : (localInclusion (L U)).obj (F.functor.obj A) ≅ realConstantComplex U.top :=
    (M.restrictionUnderlying X U i hi).app A ≪≫ R.functor.mapIso a ≪≫
      restrictionConstantIso i hi R
  let c : F.functor.obj A ≅ fc.obj realLine :=
    (localInclusion (L U)).preimageIso (b ≪≫ (finiteRealIso M ⊤).symm)
  let d : DU.obj (F.functor.obj A) ≅ fc.obj realLine :=
    (DU.functor.mapIso c.op).symm ≪≫ ((M.finiteDualComparison ⊤).app (op realLine)).symm ≪≫
      fc.mapIso Submission.Lib.HS304FiniteConstantForms.positiveLineIso.symm
  exact ((M.restrictionUnderlying X U i hi).app ((M.duality X).obj A)).symm ≪≫
    (localInclusion (L U)).mapIso (F.toDualityFunctor.compare A ≪≫ d) ≪≫ finiteRealIso M ⊤

/-- The local dual of the constant sphere object is isomorphic to it. -/
theorem sphere_selfDual (j : ℕ) (L : ∀ X : TestSpace, LocalCategoryData X)
    (M : LocalTheory j L) (A : LocalCategory (L (TestSpace.sphere (2 * j + 3))))
    (a : A.obj ≅ realConstantComplex (TestSpace.sphere (2 * j + 3)).top) :
    Nonempty (A ≅ (M.duality (TestSpace.sphere (2 * j + 3))).obj A) := by
  let n := 2 * j + 3
  let X := TestSpace.sphere n
  let U := sphereChartDomain n
  let v := spherePole n
  let w := sphereAntipode n v
  let i₁ := sphereChart n v
  let i₂ := sphereChart n w
  have hi₁ : IsOpenEmbedding i₁ := sphereChart_openEmbedding n v
  have hi₂ : IsOpenEmbedding i₂ := sphereChart_openEmbedding n w
  have hr₁ : Set.range i₁ = (sphereChartImage n v : Set X.top) := sphereChart_range n v
  have hr₂ : Set.range i₂ = (sphereChartImage n w : Set X.top) := sphereChart_range n w
  have hcov : ∀ x : X.top, x ∈ Set.range i₁ ∨ x ∈ Set.range i₂ := by
    intro x
    have hx : x ∈ sphereChartImage n v ⊔ sphereChartImage n w := by
      rw [sphereChartImages_cover n v]
      trivial
    rw [hr₁, hr₂]
    exact hx
  have hconn : IsConnected (Set.range i₁ ∩ Set.range i₂) := by
    rw [hr₁, hr₂]
    exact sphereChartOverlap_connected n (by omega) v
  let E : Ambient X.top := ((M.duality X).obj A).obj
  let e₁ := chartDualConstantIso j L M A a i₁ hi₁ ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf U.top) 0).mapIso (realConstantIsoLC U.top)
  let e₂ := chartDualConstantIso j L M A a i₂ hi₂ ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf U.top) 0).mapIso (realConstantIsoLC U.top)
  obtain ⟨F, ⟨eE⟩, ⟨β₁⟩, ⟨β₂⟩⟩ := exists_single_of_two_charts
    (M.ambientRestriction X U i₁ hi₁) (M.ambientRestriction X U i₂ hi₂) hcov E
    (lcSheaf U.top) (lcSheaf U.top) e₁ e₂
  obtain ⟨σ⟩ := nonempty_iso_of_two_charts (ι₁ := TopCat.ofHom i₁) (ι₂ := TopCat.ofHom i₂)
    hi₁ hi₂ hcov hconn.isPreconnected hconn.nonempty F β₁ β₂
  let eA : E ≅ A.obj := eE ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0).mapIso
      (σ.symm ≪≫ (realConstantIsoLC X.top).symm) ≪≫ a.symm
  exact ⟨((localInclusion (L X)).preimageIso eA).symm⟩

end

end Submission.Obl.hs304_verdier_sphere_line
