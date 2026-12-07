-- Adapted from LOT tree g-oai-304-v45 (this tree), obligation o183
-- `hs304_verdier_sphere_line`, branch x0662, commit 037b84b, file
-- Submission/Obl/hs304_verdier_sphere_line/SpherePairingSymmetry.lean
-- (session x0662), renamed into this obligation's namespace.
import Submission.Obl.hs304_local_sphere_pairing_symmetry.LineSymmetry
import Submission.Obl.hs304_local_sphere_pairing_symmetry.ConstantRestriction
import Submission.Obl.hs304_local_sphere_pairing_symmetry.SphereCharts
import Submission.Lib.HS304FiniteConstantForms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
# Symmetry of a self-duality of the local constant sphere

Every endomorphism of the local constant sphere object is a real scalar, so the
transpose of a self-duality `p` is a multiple of `p`. Restricting along one
inverse stereographic chart lands on the finite constant real line, where the
accepted positive line form is symmetric and every pairing is a multiple of it;
the restriction is nonzero and linear, so the multiple is one.
-/

namespace Submission.Obl.hs304_local_sphere_pairing_symmetry

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance spherePairingDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance spherePairingAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X
local instance spherePairingLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The scalar-endomorphism input, with the fixed ambient real-linear structure. -/
abbrev ConstantScalarEndomorphisms : Prop :=
  ∀ (X : TopCat.{0}) [ConnectedSpace X] (f : realConstantComplex X ⟶ realConstantComplex X),
    ∃ r : ℝ, f = r • 𝟙 (realConstantComplex X)

/-- Reflect scalar endomorphisms through the actual full local inclusion. -/
theorem localScalarEndomorphisms (H : ConstantScalarEndomorphisms)
    {X : TestSpace} [ConnectedSpace X.top] (L : LocalCategoryData X)
    (A : LocalCategory L) (a : A.obj ≅ realConstantComplex X.top) :
    ∀ f : A ⟶ A, ∃ r : ℝ, f = r • 𝟙 A := by
  intro f
  obtain ⟨r, hr⟩ := H X.top (a.inv ≫ f.hom ≫ a.hom)
  refine ⟨r, ?_⟩
  apply (localInclusion L).map_injective
  change f.hom = r • 𝟙 A.obj
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.id_comp, Category.comp_id, Linear.comp_smul, Linear.smul_comp] using
    congrArg (fun k => a.hom ≫ k ≫ a.inv) hr

/-- Scalar endomorphisms and one positive Euclidean restriction force every sphere pairing
to be symmetric for the given local theory. -/
theorem spherePairing_symmetric (H : ConstantScalarEndomorphisms)
    (j : ℕ) (L : ∀ X : TestSpace, LocalCategoryData X) (M : LocalTheory j L)
    (A : LocalCategory (L (TestSpace.sphere (2 * j + 3))))
    (a : A.obj ≅ realConstantComplex (TestSpace.sphere (2 * j + 3)).top)
    (p : A ≅ (M.duality (TestSpace.sphere (2 * j + 3))).obj A) :
    p.hom = ((M.duality (TestSpace.sphere (2 * j + 3))).eta A).hom ≫
      (M.duality (TestSpace.sphere (2 * j + 3))).map p.hom := by
  let n := 2 * j + 3
  let X := TestSpace.sphere n
  let U := sphereChartDomain n
  haveI : ConnectedSpace X.top := sphere_connectedSpace n (by omega)
  haveI : ConnectedSpace U.top := sphereChartDomain_connectedSpace n
  let i := sphereChart n (spherePole n)
  let hi := sphereChart_openEmbedding n (spherePole n)
  let R := M.ambientRestriction X U i hi
  let F := M.restrict X U i hi
  let b : (localInclusion (L U)).obj (F.functor.obj A) ≅ realConstantComplex U.top :=
    (M.restrictionUnderlying X U i hi).app A ≪≫
      R.functor.mapIso a ≪≫ restrictionConstantIso i hi R
  let c : F.functor.obj A ≅ (M.finiteConstants ⊤).obj realLine :=
    (localInclusion (L U)).preimageIso (b ≪≫ (finiteRealIso M ⊤).symm)
  have hn : 𝟙 (F.functor.obj A) ≠ 0 := by
    intro h
    have h' : 𝟙 ((F.functor.obj A).obj) = 0 := congrArg (fun f => f.hom) h
    have hz : IsZero ((F.functor.obj A).obj) := (IsZero.iff_id_eq_zero _).2 h'
    exact realConstantComplex_id_ne_zero U.top (⟨0, trivial⟩ : U.top)
      ((hz.of_iso b.symm).eq_of_src (𝟙 _) 0)
  exact symmetric_of_line_image F.toDualityFunctor
    (M.restrictionLinear X U i hi) (M.linear U) A p
    (localScalarEndomorphisms H (L X) A a)
    (localScalarEndomorphisms H (L U) (F.functor.obj A) b) hn
    (Submission.Lib.HS304FiniteConstantForms.localPositiveLine M ⊤).toForm c

end

end Submission.Obl.hs304_local_sphere_pairing_symmetry
