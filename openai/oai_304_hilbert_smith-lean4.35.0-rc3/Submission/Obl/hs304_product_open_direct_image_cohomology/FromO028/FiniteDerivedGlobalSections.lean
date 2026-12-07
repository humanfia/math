-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/FiniteDerivedGlobalSections.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularDerivedGlobalComparison

/-! Transfer finite, bounded literal singular cohomology to the actual derived functor. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits
open scoped Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
open scoped Submission.Lib.HS304SheafCharacters

namespace SingularCochainSheaf

open Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304Transgression.CupProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (K : Type) [Field K] (X : TopCat.{0})
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) X)]
    [HasDerivedCategory (ModuleCat.{0} K)]

/-- The actual chosen derived global sections of the canonical constant sheaf. -/
abbrev constantDerivedGlobalSections : DerivedCategory.Plus (ModuleCat.{0} K) :=
  (moduleSheafGlobalSections X).rightDerivedFunctorPlus.obj
    ((DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) 0).obj
      (Submission.Lib.HS304TestTopology.constantModuleSheaf K (ModuleCat.of K K) X))

variable [TopologicalSpace.MetrizableSpace X] [DivisibleBy K ℤ]
    (hX : Submission.Lib.HS304TestTopology.HasContractibleOpenBasis X)

include hX

/-- The comparison also computes every integer degree, including the negative ones. -/
def derivedSingularIntegerCohomologyIso (i : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} K) i).obj
        (constantDerivedGlobalSections K X) ≅
      (nativeSingularPlusComplex K X).obj.homology i :=
  (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} K) i).mapIso
      (derivedSingularComparisonIso K X hX).symm ≪≫
    plusQHomologyIso K (nativeSingularPlusComplex K X) i

theorem constantDerivedGlobalSections_negative (i : ℤ) (hi : i < 0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} K) i).obj
      (constantDerivedGlobalSections K X)) := by
  apply (derivedSingularIntegerCohomologyIso K X hX i).isZero_iff.mpr
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
  apply HomologicalComplex.extend_exactAt
  intro n hn
  simp only [ComplexShape.embeddingUpIntGE_f, zero_add] at hn
  omega

/-- Finiteness is transported to every degree of the chosen derived object. -/
theorem constantDerivedGlobalSections_finite
    (hfinite : ∀ n : ℕ, Module.Finite K
      ((cochainComplex K (TopCat.toSSet.obj X)).homology n)) (i : ℤ) :
    Module.Finite K ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} K) i).obj
      (constantDerivedGlobalSections K X)) := by
  cases i with
  | ofNat n =>
    have := hfinite n
    exact Module.Finite.equiv (derivedSingularCohomologyIso K X hX n).symm.toLinearEquiv
  | negSucc n =>
    have : Subsingleton ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} K)
        (Int.negSucc n)).obj (constantDerivedGlobalSections K X)) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (constantDerivedGlobalSections_negative K X hX _ (by omega))
    infer_instance

/-- A literal singular-cohomology bound is also a bound for the actual
derived object, with zero below degree zero. -/
theorem constantDerivedGlobalSections_vanishing
    (d : ℕ) (hbound : ∀ n : ℕ, d ≤ n →
      IsZero ((cochainComplex K (TopCat.toSSet.obj X)).homology n))
    (i : ℤ) (hi : i < 0 ∨ (d : ℤ) ≤ i) :
    IsZero ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} K) i).obj
      (constantDerivedGlobalSections K X)) := by
  rcases hi with hi | hi
  · exact constantDerivedGlobalSections_negative K X hX i hi
  · cases i with
    | ofNat n =>
      exact (derivedSingularCohomologyIso K X hX n).isZero_iff.mpr
        (hbound n (Int.ofNat_le.mp hi))
    | negSucc n => omega

end

end SingularCochainSheaf

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
