import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
Comparison of the actual total right derived functor on a degree-zero
object with ordinary positive right derived functors, using one chosen
injective resolution on both sides.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_bounded

open CategoryTheory CategoryTheory.Limits

noncomputable section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] (A : C) (I : InjectiveResolution A)

/-- A chosen injective resolution computes the actual total right derived
functor on the actual degree-zero single object. -/
def derivedSingleResolutionIso :
    F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A) ≅
      DerivedCategory.Plus.Q.obj
        ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex,
          0, inferInstance⟩ := by
  let K : CochainComplex.Plus C :=
    ⟨(CochainComplex.singleFunctor C 0).obj A, 0, inferInstance⟩
  let L : CochainComplex.Plus C := ⟨I.cochainComplex, 0, inferInstance⟩
  let i : K ⟶ L := ObjectProperty.homMk I.ι'
  have hi : CochainComplex.Plus.quasiIso C i := inferInstanceAs (QuasiIso I.ι')
  haveI hiQ : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso C) _ hi
  haveI hiUnit : IsIso (F.rightDerivedFunctorPlusUnit.app L) := by
    simp only [Functor.rightDerivedFunctorPlusUnit_app]
    infer_instance
  change F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ≅
    DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj L)
  exact F.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map i)) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnit.app L)).symm

/-- Cohomology of the actual total derived image is homology of the mapped
chosen injective resolution, extended by zero to the integers. -/
def derivedSingleHomologyIso (r : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D r).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A)) ≅
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex).homology r :=
  (DerivedCategory.Plus.homologyFunctor D r).mapIso (derivedSingleResolutionIso F A I) ≪≫
    (DerivedCategory.homologyFunctorFactors D r).app _

/-- In positive degrees, mapping the extended resolution gives the same
homology as mapping the original natural-number-indexed resolution. -/
def mappedResolutionPositiveHomologyIso (n : ℕ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex).homology
      (n + 1 : ℤ) ≅
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homology (n + 1) := by
  let L := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex
  let M := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let e : L.sc' (n : ℤ) (n + 1 : ℤ) (n + 2 : ℤ) ≅ M.sc' n (n + 1) (n + 2) :=
    ShortComplex.isoMk
      (F.mapIso (I.cochainComplexXIso (n : ℤ) n rfl))
      (F.mapIso (I.cochainComplexXIso (n + 1 : ℤ) (n + 1) (by push_cast; rfl)))
      (F.mapIso (I.cochainComplexXIso (n + 2 : ℤ) (n + 2) (by push_cast; rfl)))
      (by
        change F.map (I.cochainComplexXIso (n : ℤ) n rfl).hom ≫
          F.map (I.cocomplex.d n (n + 1)) =
          F.map (I.cochainComplex.d (n : ℤ) (n + 1 : ℤ)) ≫
          F.map (I.cochainComplexXIso (n + 1 : ℤ) (n + 1) (by push_cast; rfl)).hom
        rw [I.cochainComplex_d (n : ℤ) (n + 1 : ℤ) n (n + 1) rfl (by push_cast; rfl)]
        simp only [← F.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id])
      (by
        change F.map (I.cochainComplexXIso (n + 1 : ℤ) (n + 1) (by push_cast; rfl)).hom ≫
          F.map (I.cocomplex.d (n + 1) (n + 2)) =
          F.map (I.cochainComplex.d (n + 1 : ℤ) (n + 2 : ℤ)) ≫
          F.map (I.cochainComplexXIso (n + 2 : ℤ) (n + 2) (by push_cast; rfl)).hom
        rw [I.cochainComplex_d (n + 1 : ℤ) (n + 2 : ℤ) (n + 1) (n + 2)
          (by push_cast; rfl) (by push_cast; rfl)]
        simp only [← F.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  exact L.homologyIsoSc' (n : ℤ) (n + 1 : ℤ) (n + 2 : ℤ)
    (by simp) (by simp only [CochainComplex.next]; omega) ≪≫
    ShortComplex.homologyMapIso e ≪≫
    (M.homologyIsoSc' n (n + 1) (n + 2) (by simp) (by simp)).symm

/-- The ordinary and total positive right derived functors agree on
degree-zero objects, as actual objects of the target abelian category. -/
def derivedSinglePositiveCohomologyIso (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (n + 1 : ℤ)).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A)) ≅
      (F.rightDerived (n + 1)).obj A :=
  derivedSingleHomologyIso F A I (n + 1) ≪≫
    mappedResolutionPositiveHomologyIso F A I n ≪≫ (I.isoRightDerivedObj F (n + 1)).symm

/-- A uniform bound for the ordinary right derived functors on one object
is an upper bound for its actual total right derived image. -/
theorem derivedSingle_isLE_of_rightDerived_vanishing (b : ℕ)
    (h : ∀ n : ℕ, b ≤ n → IsZero ((F.rightDerived n).obj A)) :
    (F.rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor C 0).obj A)).IsLE (b : ℤ) := by
  rw [← DerivedCategory.Plus.isLE_ι_obj_iff, DerivedCategory.isLE_iff]
  intro r hr
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le
    (le_trans (Int.natCast_nonneg b) (le_of_lt hr))
  cases n with
  | zero => omega
  | succ n =>
      exact (h (n + 1) (by omega)).of_iso
        (derivedSinglePositiveCohomologyIso F A (injectiveResolution A) n)

end

end Submission.Obl.hs304_compact_source_bounded
