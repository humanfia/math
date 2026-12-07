-- Adapted from this LOT tree, o180, session x0660, commit
-- 14b55e2317c5203dac93e6e253d5756baf8bd198,
-- Submission/Obl/hs304_local_verdier_construction/CompactSectionDimension.lean.
import Submission.Obl.hs304_local_verdier_theory_exists.GlobalPrimitives
import Submission.Obl.hs304_local_verdier_theory_exists.BoundedDevissage
import Submission.Obl.hs304_local_verdier_theory_exists.CompactSectionModels

/-! Uniform upper bounds for the actual compact-section cochain and derived functors. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open CompactSectionModels

noncomputable section

variable {X : TopCat.{0}}

local instance dimensionSheafDerivedChoice :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance dimensionCompactSectionsAdditive (U : Opens X) :
    (compactSectionsFunctor (R := ℝ) U).Additive := compactSectionsFunctor_additive U

/-- The actual compact-section cochain complex is exact beyond a uniform
finite-dimensional bound, even when the support is an arbitrary compact subset. -/
theorem compactSections_complex_exactAt
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (I : CochainComplex (RealSheaf X) ℤ)
    (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (hex : ∀ q : ℤ, 0 < q → I.ExactAt q)
    (q : ℤ) (hq : (N : ℤ) + 2 < q) (U : Opens X) :
    ((compactSectionsFunctor (R := ℝ) U).mapHomologicalComplex (ComplexShape.up ℤ)).obj I
      |>.ExactAt q := by
  let L := ((compactSectionsFunctor (R := ℝ) U).mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  change L.ExactAt q
  rw [HomologicalComplex.exactAt_iff' L (q - 1) q (q + 1) (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro s hs
  have hs' : (I.d q (q + 1)).hom.app (op U) s.val = 0 := congrArg Subtype.val hs
  obtain ⟨K, hK, hKU, hsK⟩ := s.property
  obtain ⟨t, ht, htK⟩ := compact_supported_primitive_finiteDimension I N φ hφ hinj hfl hex
    q hq U s.val hs' K hK hsK
  refine ⟨⟨t, K, hK, hKU, htK⟩, ?_⟩
  apply Subtype.ext
  exact ht

/-- A cohomological upper bound on an arbitrary flabby complex gives the
same finite-dimensional upper bound after compact sections. The input complex
need not be bounded below. -/
theorem compactSections_complex_exactAt_of_isLE
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (I : CochainComplex (RealSheaf X) ℤ) (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (b : ℤ) [I.IsLE b] (q : ℤ) (hq : b + (N : ℤ) + 2 < q) (U : Opens X) :
    (((compactSectionsFunctor (R := ℝ) U).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I).ExactAt q := by
  let F := (compactSectionsFunctor (R := ℝ) U).mapHomologicalComplex (ComplexShape.up ℤ)
  have hfl' : ∀ i : ℤ, ((I⟦b⟧).X i).IsFlasque := by
    intro i
    change (I.X (i + b)).IsFlasque
    exact hfl (i + b)
  have hex' (i : ℤ) (hi : 0 < i) : (I⟦b⟧).ExactAt i := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact (I.exactAt_of_isLE b (b + i) (by omega)).isZero_homology.of_iso
      (((HomologicalComplex.homologyFunctor (RealSheaf X) (ComplexShape.up ℤ) 0).shiftIso
        b i (b + i) rfl).app I)
  have h := compactSections_complex_exactAt N φ hφ hinj (I⟦b⟧) hfl' hex'
    (q - b) (by omega) U
  let e₁ := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ) (ComplexShape.up ℤ) (q - b)).mapIso
    ((F.commShiftIso b).app I)
  let e₂ := ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ) (ComplexShape.up ℤ) 0).shiftIso
    b (q - b) q (by omega)).app (F.obj I)
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
    (h.isZero_homology.of_iso (e₁ ≪≫ e₂).symm)

variable [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- The native total derived compact-section functor has finite cohomological
dimension on every degree-zero real sheaf. -/
theorem compactDerivedSections_single_isLE
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (U : Opens X) (A : RealSheaf X) :
    ((compactSectionsFunctor (R := ℝ) U).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj A)).IsLE ((N : ℤ) + 2) := by
  let I := injectiveResolution A
  rw [← DerivedCategory.Plus.isLE_ι_obj_iff, DerivedCategory.isLE_iff]
  intro q hq
  have hfl : ∀ n : ℤ, (I.cochainComplex.X n).IsFlasque :=
    fun n => Submission.Obl.hs304_compact_source_bounded.injective_moduleSheaf_isFlasque _
  have hI := compactSections_complex_exactAt N φ hφ hinj I.cochainComplex hfl
    (fun q hq => I.cochainComplex.exactAt_of_isLE 0 q hq) q hq U
  exact hI.isZero_homology.of_iso
    (Submission.Obl.hs304_compact_source_bounded.derivedSingleHomologyIso
      (compactSectionsFunctor (R := ℝ) U) A I q)


/-- Compactly supported derived sections preserve boundedness on every
bounded derived sheaf object. -/
theorem compactDerivedSections_boundedAbove
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (U : Opens X) (A : Ambient X) (b : ℤ) (hb : A.IsLE b) :
    ∃ c : ℤ, ((compactSectionsFunctor (R := ℝ) U).rightDerivedFunctorPlus.obj A).IsLE c := by
  let P : ObjectProperty (Ambient X) :=
    DerivedCategory.Plus.TStructure.t.minus.inverseImage
      (compactSectionsFunctor (R := ℝ) U).rightDerivedFunctorPlus
  have : P.IsTriangulated := by
    dsimp [P]
    infer_instance
  have : P.IsClosedUnderIsomorphisms := by
    dsimp [P]
    infer_instance
  change P A
  apply boundedPlus_mem_of_singles P _ A b hb
  intro F n
  have hzero : P ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj F) :=
    ⟨(N : ℤ) + 2, compactDerivedSections_single_isLE N φ hφ hinj U F⟩
  exact P.prop_of_iso
    (((DerivedCategory.Plus.singleFunctors (RealSheaf X)).shiftIso (-n) n 0 (by omega)).app F)
    (P.le_shift (-n) _ hzero)

end
end Submission.Obl.hs304_local_verdier_theory_exists
