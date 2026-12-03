import Submission.Obl.hs304_regular_ball_middle_duality.Postnikov
import Submission.Lib.HS304SphereWittInputs

set_option autoImplicit false

namespace Submission.Obl.hs304_regular_ball_middle_duality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt
open TopologicalSpace

noncomputable section

local instance regularDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance regularLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated
local instance regularLocalRetracts {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsStableUnderRetracts :=
  L.retracts

/-- A finite constant sheaf, without choosing its coefficient vector space. -/
def FiniteConstant (X : TopCat.{0}) (F : RealSheaf X) : Prop :=
  ∃ V : FGModuleCat.{0} ℝ, Nonempty (F ≅
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj
      ((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj V))

theorem finiteConstant_of_iso {X : TopCat.{0}} {F G : RealSheaf X}
    (e : F ≅ G) (h : FiniteConstant X F) : FiniteConstant X G := by
  obtain ⟨V, ⟨eV⟩⟩ := h
  exact ⟨V, ⟨e.symm ≪≫ eV⟩⟩

theorem finiteConstant_of_isZero {X : TopCat.{0}} {F : RealSheaf X}
    (h : IsZero F) : FiniteConstant X F := by
  let V := FGModuleCat.of ℝ (Fin 0 → ℝ)
  have hV : IsZero ((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj V) := by
    letI : Subsingleton ((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj V) := by
      change Subsingleton (Fin 0 → ℝ)
      infer_instance
    exact ModuleCat.isZero_of_subsingleton _
  exact ⟨V, ⟨h.isoZero ≪≫
    ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).map_isZero hV).isoZero.symm⟩⟩

/-- All actual cohomology sheaves have finite constant coefficients. -/
def Regular (X : TopCat.{0}) (A : Ambient X) : Prop :=
  ∀ r : ℤ, FiniteConstant X (cohomologySheaf X A r)

theorem regular_of_iso {X : TopCat.{0}} {A B : Ambient X}
    (e : A ≅ B) (h : Regular X A) : Regular X B := by
  intro r
  exact finiteConstant_of_iso ((DerivedCategory.Plus.homologyFunctor (RealSheaf X) r).mapIso e)
    (h r)

theorem regular_truncLT {X : TopCat.{0}} {A : Ambient X}
    (h : Regular X A) (b : ℤ) :
    Regular X ((DerivedCategory.Plus.TStructure.t.truncLT b).obj A) := by
  intro r
  by_cases hr : r < b
  · haveI := homology_truncLTι_isIso A b r hr
    exact finiteConstant_of_iso
      (asIso ((DerivedCategory.Plus.homologyFunctor (RealSheaf X) r).map
        ((DerivedCategory.Plus.TStructure.t.truncLTι b).app A))).symm (h r)
  · exact finiteConstant_of_isZero
      (DerivedCategory.Plus.isZero_homology_of_isLE _ (b - 1) r (by omega))

theorem regular_truncGE {X : TopCat.{0}} {A : Ambient X}
    (h : Regular X A) (a : ℤ) :
    Regular X ((DerivedCategory.Plus.TStructure.t.truncGE a).obj A) := by
  intro r
  by_cases hr : a ≤ r
  · let f := (DerivedCategory.Plus.homologyFunctor (RealSheaf X) r).map
      ((DerivedCategory.Plus.TStructure.t.truncGEπ a).app A)
    have hf : IsIso f := homology_truncGEπ_isIso A a r hr
    exact finiteConstant_of_iso (@asIso _ _ _ _ f hf) (h r)
  · exact finiteConstant_of_isZero
      (DerivedCategory.Plus.isZero_homology_of_isGE _ a r (by omega))

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
  (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))

include M

/-- Every single finite constant cohomology object belongs to the supplied
local category, in any cohomological degree. -/
theorem local_single_of_finiteConstant
    (F : RealSheaf (TestSpace.euclideanOpen (2 * j + 3) U).top) (r : ℤ)
    (hF : FiniteConstant _ F) :
    (L (TestSpace.euclideanOpen (2 * j + 3) U)).objects
      ((DerivedCategory.Plus.singleFunctor _ r).obj F) := by
  let X := TestSpace.euclideanOpen (2 * j + 3) U
  obtain ⟨V, ⟨eV⟩⟩ := hF
  apply Submission.Obl.hs304_ball_dual_constant_envelope.prop_single_of_prop_single_zero
  exact (L X).objects.prop_of_iso
    (((M.finiteConstantsUnderlying U).app V) ≪≫
      (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0).mapIso eV.symm)
    ((M.finiteConstants U).obj V).property

/-- A bounded object with finite constant cohomology is an object of the
supplied local category. This also applies to its canonical truncations. -/
theorem local_of_bounded_regular
    (A : Ambient (TestSpace.euclideanOpen (2 * j + 3) U).top)
    (a b : ℤ)
    (hbound : ∀ r : ℤ, r < a ∨ b < r → IsZero (cohomologySheaf _ A r))
    (hA : Regular _ A) :
    (L (TestSpace.euclideanOpen (2 * j + 3) U)).objects A := by
  apply property_of_bounded_homology _ A a b hbound
  intro r
  exact local_single_of_finiteConstant M U _ r (hA r)

end
end Submission.Obl.hs304_regular_ball_middle_duality
