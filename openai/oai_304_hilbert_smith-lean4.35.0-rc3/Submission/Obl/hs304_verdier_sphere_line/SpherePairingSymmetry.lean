import Submission.Obl.hs304_verdier_sphere_line.ConstantRestriction
import Submission.Obl.hs304_verdier_sphere_line.ConstantNonzero
import Submission.Obl.hs304_verdier_sphere_line.ConstantComplexEndomorphisms
import Submission.Obl.hs304_verdier_sphere_line.LineSymmetry
import Submission.Obl.hs304_verdier_sphere_line.SphereCharts
import Submission.Lib.HS304FiniteConstantForms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_verdier_sphere_line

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
to be symmetric for the given normalized local theory. -/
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
  letI : PathConnectedSpace X.top := by
    have hd : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < n + 1)
    exact isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere hd (0 : EuclideanSpace ℝ (Fin (n + 1))) zero_le_one)
  letI : ConnectedSpace U.top := sphereChartDomainConnected n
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
  exact (formFromLineRestriction F.toDualityFunctor
    (M.restrictionLinear X U i hi) (M.linear U) A p
    (localScalarEndomorphisms H (L X) A a)
    (localScalarEndomorphisms H (L U) (F.functor.obj A) b) hn
    (Submission.Lib.HS304FiniteConstantForms.localPositiveLine M ⊤).toForm c).symmetric

/-- The scalar input is a consequence of the actual constant-sheaf model. -/
theorem spherePairing_symmetric_closed
    (j : ℕ) (L : ∀ X : TestSpace, LocalCategoryData X) (M : LocalTheory j L)
    (A : LocalCategory (L (TestSpace.sphere (2 * j + 3))))
    (a : A.obj ≅ realConstantComplex (TestSpace.sphere (2 * j + 3)).top)
    (p : A ≅ (M.duality (TestSpace.sphere (2 * j + 3))).obj A) :
    p.hom = ((M.duality (TestSpace.sphere (2 * j + 3))).eta A).hom ≫
      (M.duality (TestSpace.sphere (2 * j + 3))).map p.hom :=
  spherePairing_symmetric (fun X _ f => realConstantComplex_endo_eq_smul X f) j L M A a p

end

end Submission.Obl.hs304_verdier_sphere_line
