-- Reused from LOT o166, session x0614, commit e93eb20, Submission/Obl/hs304_concrete_character_measures/SupportTriangulated.lean.
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304CharacterGeometry.Localization

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# The support subcategory of a test category is triangulated

`supportIn T X U` (x0618's definition for o166's localization child) consists of the test objects `A` such that `A` and its dual have
all cohomology-sheaf stalks zero outside one compact subset of `U`. It contains zero, is
stable under shifts, and is closed under extensions, because cohomology sheaves form a
homological functor and exactness of sheaves is checked on stalks.
-/

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt
open scoped ZeroObject

noncomputable section

local instance supportTriangulatedLocal1 (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance supportTriangulatedLocal2 (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X

/-- Both the object and its actual dual vanish outside one compact subset of `U`
(the definition of x0618's `HS304CharacterGeometry.supportIn`). -/
abbrev supportIn {j : ℕ} (T : Geometry j) (X : TestSpace) (U : Opens X.top) :
    ObjectProperty (TestCategory X.top) :=
  Submission.Lib.HS304CharacterGeometry.supportIn T X U

/-- In a distinguished triangle of the ambient category, a stalk of a cohomology sheaf
of the middle object vanishes when the corresponding stalks of the outer objects do. -/
theorem stalk_isZero_of_distinguished (X : TopCat.{0}) (Tr : Triangle (Ambient X))
    (hT : Tr ∈ distTriang (Ambient X)) (x : X) (r : ℤ)
    (h₁ : IsZero (sheafStalk X (cohomologySheaf X Tr.obj₁ r) x))
    (h₃ : IsZero (sheafStalk X (cohomologySheaf X Tr.obj₃ r) x)) :
    IsZero (sheafStalk X (cohomologySheaf X Tr.obj₂ r) x) := by
  have hex := (DerivedCategory.Plus.homologyFunctor (RealSheaf X) r).map_distinguished_exact
    Tr hT
  have hst := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).1 hex x
  exact hst.isZero_X₂ (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

/-- Vanishing of one stalk of one cohomology sheaf. -/
def StalkZero (X : TopCat.{0}) (A : Ambient X) (x : X) (r : ℤ) : Prop :=
  IsZero (sheafStalk X (cohomologySheaf X A r) x)

theorem StalkZero.of_iso {X : TopCat.{0}} {A B : Ambient X} (e : A ≅ B) {x : X} {r : ℤ}
    (h : StalkZero X A x r) : StalkZero X B x r :=
  IsZero.of_iso h ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x).mapIso
    ((TopCat.Sheaf.forget (ModuleCat ℝ) X).mapIso
      ((DerivedCategory.Plus.homologyFunctor (RealSheaf X) r).mapIso e.symm)))

theorem stalkZero_of_isZero {X : TopCat.{0}} {A : Ambient X} (hA : IsZero A) (x : X) (r : ℤ) :
    StalkZero X A x r :=
  ((TopCat.Sheaf.forget (ModuleCat ℝ) X ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x).map_isZero
    ((DerivedCategory.Plus.homologyFunctor (RealSheaf X) r).map_isZero hA))

/-- Cohomology sheaves of a shift are shifted cohomology sheaves. -/
def cohomologyShiftIso {X : TopCat.{0}} (A : Ambient X) (n r : ℤ) :
    cohomologySheaf X (A⟦n⟧) r ≅ cohomologySheaf X A (n + r) :=
  ((DerivedCategory.Plus.homologyFunctor (RealSheaf X) 0).shiftIso n r (n + r) rfl).app A

theorem stalkZero_shift {X : TopCat.{0}} (A : Ambient X) (n r : ℤ) (x : X)
    (h : StalkZero X A x (n + r)) : StalkZero X (A⟦n⟧) x r :=
  IsZero.of_iso h ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x).mapIso
    ((TopCat.Sheaf.forget (ModuleCat ℝ) X).mapIso (cohomologyShiftIso A n r)))

variable {j : ℕ} (T : Geometry j) (X : TestSpace) (U : Opens X.top)

theorem supportIn_isClosedUnderIsomorphisms : (supportIn T X U).IsClosedUnderIsomorphisms where
  of_iso {A B} e hA := by
    obtain ⟨K, hK, hKU, h⟩ := hA
    refine ⟨K, hK, hKU, fun x hx r => ⟨?_, ?_⟩⟩
    · exact StalkZero.of_iso ((testInclusion X.top).mapIso e) (h x hx r).1
    · exact StalkZero.of_iso ((testInclusion X.top).mapIso
        ((T.duality X).functor.mapIso e.symm.op)) (h x hx r).2

theorem supportIn_containsZero : (supportIn T X U).ContainsZero where
  exists_zero := by
    have := (T.duality X).additive
    refine ⟨0, isZero_zero _, ∅, isCompact_empty, Set.empty_subset _, fun x _ r => ⟨?_, ?_⟩⟩
    · exact stalkZero_of_isZero ((testInclusion X.top).map_isZero (isZero_zero _)) x r
    · exact stalkZero_of_isZero ((testInclusion X.top).map_isZero
        ((T.duality X).functor.map_isZero (isZero_zero _).op)) x r

theorem supportIn_shift (n : ℤ) : (supportIn T X U).IsStableUnderShiftBy n where
  le_shift A hA := by
    let := (T.duality X).commShift
    obtain ⟨K, hK, hKU, h⟩ := hA
    refine ⟨K, hK, hKU, fun x hx r => ⟨?_, ?_⟩⟩
    · exact StalkZero.of_iso (((testObjects X.top).ι.commShiftIso n).app A).symm
        (stalkZero_shift A.obj n r x (h x hx (n + r)).1)
    · have e : ((T.duality X).obj ((shiftFunctor (TestCategory X.top) n).obj A)).obj ≅
          (((T.duality X).obj A).obj)⟦-n⟧ :=
        (testInclusion X.top).mapIso ((T.duality X).functor.mapIso
          ((shiftFunctorOpIso (TestCategory X.top) (-n) n (by omega)).app (Opposite.op A)).symm ≪≫
          ((T.duality X).functor.commShiftIso (-n)).app (Opposite.op A)) ≪≫
        ((testObjects X.top).ι.commShiftIso (-n)).app ((T.duality X).obj A)
      exact StalkZero.of_iso e.symm (stalkZero_shift _ (-n) r x (h x hx (-n + r)).2)

theorem supportIn_ext₂ : (supportIn T X U).IsTriangulatedClosed₂ := by
  have := supportIn_isClosedUnderIsomorphisms T X U
  apply ObjectProperty.IsTriangulatedClosed₂.mk'
  intro Tr hTr h₁ h₃
  obtain ⟨K₁, hK₁, hK₁U, g₁⟩ := h₁
  obtain ⟨K₃, hK₃, hK₃U, g₃⟩ := h₃
  refine ⟨K₁ ∪ K₃, hK₁.union hK₃, Set.union_subset hK₁U hK₃U, fun x hx r => ?_⟩
  have hx₁ : x ∉ K₁ := fun h => hx (Or.inl h)
  have hx₃ : x ∉ K₃ := fun h => hx (Or.inr h)
  refine ⟨?_, ?_⟩
  · exact stalk_isZero_of_distinguished X.top ((testObjects X.top).ι.mapTriangle.obj Tr) hTr x r
      (g₁ x hx₁ r).1 (g₃ x hx₃ r).1
  · exact stalk_isZero_of_distinguished X.top
      ((testObjects X.top).ι.mapTriangle.obj ((T.duality X).dualTriangle Tr))
      ((T.exact X).1 Tr hTr) x r (g₃ x hx₃ r).2 (g₁ x hx₁ r).2

/-- The support subcategory is a triangulated subcategory. -/
theorem supportIn_isTriangulated : (supportIn T X U).IsTriangulated :=
  { toContainsZero := supportIn_containsZero T X U
    toIsStableUnderShift := ⟨fun n => supportIn_shift T X U n⟩
    toIsTriangulatedClosed₂ := supportIn_ext₂ T X U }

/-- The support subcategory is stable under the duality. -/
theorem supportIn_dual {A : TestCategory X.top} (hA : supportIn T X U A) :
    supportIn T X U ((T.duality X).obj A) := by
  obtain ⟨K, hK, hKU, h⟩ := hA
  refine ⟨K, hK, hKU, fun x hx r => ⟨(h x hx r).2, ?_⟩⟩
  exact StalkZero.of_iso ((testInclusion X.top).mapIso ((T.duality X).eta A)) (h x hx r).1

end

end Submission.Obl.hs304_concrete_character_measures
