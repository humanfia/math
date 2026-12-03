-- Adapted from this LOT tree, o180, session x0660, commit
-- 14b55e2317c5203dac93e6e253d5756baf8bd198,
-- Submission/Obl/hs304_local_verdier_construction/RawDualBound.lean.
import Submission.Obl.hs304_local_verdier_theory_exists.RawDualModels.Complex
import Submission.Obl.hs304_local_verdier_theory_exists.CompactDualBound
import Submission.Obl.hs304_local_verdier_theory_exists.AcyclicCompactSections

/-! Finite cohomology bounds for the actual sheafified compact-dual cochain model. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open CompactSectionModels

noncomputable section

variable {X : TopCat.{0}} [T2Space X]

local instance rawBoundDerivedChoice : HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance rawBoundFunctorAdditive :
    (rawCompactDualFunctor (K := ℝ) (X := X)).Additive := rawCompactDualFunctor_additive

local instance rawBoundSectionsAdditive (U : Opens X) :
    (compactSectionsFunctor (R := ℝ) U).Additive := compactSectionsFunctor_additive U

/-- Exactness of dual compact sections on every open gives exactness
of the actual dual presheaf complex. -/
theorem compactDualPresheafComplex_exactAt_of_sections
    (I : CochainComplex (RealSheaf X) ℤ) (r : ℤ)
    (hsections : ∀ U : Opens X,
      (((compactSectionsFunctor (R := ℝ) U).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I).ExactAt (-r)) :
    (compactDualPresheafComplex I).ExactAt r := by
  let S := (compactDualPresheafComplex I).sc' (r - 1) r (r + 1)
  rw [HomologicalComplex.exactAt_iff' _ (r - 1) r (r + 1) (by simp) (by simp)]
  change S.Exact
  rw [ShortComplex.exact_iff_isZero_homology]
  apply Functor.isZero
  intro U
  let E := (evaluation (Opens X)ᵒᵖ (ModuleCat.{0} ℝ)).obj U
  have hU : (S.map E).Exact :=
    (HomologicalComplex.exactAt_iff' (compactSectionDualComplex I U.unop)
      (r - 1) r (r + 1) (by simp) (by simp)).mp
      (compactSectionDualComplex_exactAt_of_exactAt I U.unop r (hsections U.unop))
  exact ((ShortComplex.exact_iff_isZero_homology (S.map E)).mp hU).of_iso
    (S.mapHomologyIso E).symm

/-- Exact sheafification gives exactness of the actual raw compact dual
whenever compact sections are exact in the reversed degree on every open. -/
theorem rawCompactDualComplex_exactAt_of_sections
    (I : CochainComplex (RealSheaf X) ℤ) (r : ℤ)
    (hsections : ∀ U : Opens X,
      (((compactSectionsFunctor (R := ℝ) U).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I).ExactAt (-r)) :
    (rawCompactDualComplex I).ExactAt r := by
  let Q := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)
  have h := compactDualPresheafComplex_exactAt_of_sections I r hsections
  rw [HomologicalComplex.exactAt_iff' _ (r - 1) r (r + 1) (by simp) (by simp)] at h ⊢
  exact h.map Q

/-- On a finite-dimensional test space the actual raw dual preserves
acyclicity of flabby complexes, without any bound on their degrees. -/
theorem rawCompactDualComplex_acyclic
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (I : CochainComplex (RealSheaf X) ℤ)
    (hfl : ∀ n : ℤ, (I.X n).IsFlasque) (hI : I.Acyclic) :
    (rawCompactDualComplex I).Acyclic := by
  intro r
  exact rawCompactDualComplex_exactAt_of_sections I r
    (fun U => compactSections_map_acyclic N φ hφ hinj I hfl hI U (-r))

/-- The dual presheaf cochains are exact below the finite bound on a
flabby resolution-type model. -/
theorem compactDualPresheafComplex_exactAt
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (I : CochainComplex (RealSheaf X) ℤ)
    (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (hex : ∀ q : ℤ, 0 < q → I.ExactAt q)
    (r : ℤ) (hr : r < -((N : ℤ) + 2)) :
    (compactDualPresheafComplex I).ExactAt r :=
  compactDualPresheafComplex_exactAt_of_sections I r
    (fun U => compactSections_complex_exactAt N φ hφ hinj I hfl hex (-r) (by omega) U)

/-- Exact sheafification carries the finite bound to the raw compact dual. -/
theorem rawCompactDualComplex_exactAt
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (I : CochainComplex (RealSheaf X) ℤ)
    (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (hex : ∀ q : ℤ, 0 < q → I.ExactAt q)
    (r : ℤ) (hr : r < -((N : ℤ) + 2)) :
    (rawCompactDualComplex I).ExactAt r :=
  rawCompactDualComplex_exactAt_of_sections I r
    (fun U => compactSections_complex_exactAt N φ hφ hinj I hfl hex (-r) (by omega) U)

/-- An arbitrary upper cohomological bound on a flabby input complex
gives a finite lower bound on the actual raw dual, with no lower input bound. -/
theorem rawCompactDualComplex_exactAt_of_isLE
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (I : CochainComplex (RealSheaf X) ℤ) (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (b : ℤ) [I.IsLE b] (r : ℤ) (hr : r < -(b + (N : ℤ) + 2)) :
    (rawCompactDualComplex I).ExactAt r :=
  rawCompactDualComplex_exactAt_of_sections I r
    (fun U => compactSections_complex_exactAt_of_isLE N φ hφ hinj I hfl b (-r) (by omega) U)

/-- The raw compact-dual model has no positive terms on a nonnegative input model. -/
theorem rawCompactDualComplex_isZero_X_of_pos
    (I : CochainComplex (RealSheaf X) ℤ) [I.IsStrictlyGE 0] (r : ℤ) (hr : 0 < r) :
    IsZero ((rawCompactDualComplex I).X r) :=
  (rawCompactDualFunctor (K := ℝ) (X := X)).map_isZero
    (I.isZero_of_isStrictlyGE 0 (-r) (by omega)).op

/-- In the full native derived category, the actual raw dual of a flabby
resolution has the finite lower bound required to lift it into D^+. -/
theorem rawCompactDualComplex_Q_isGE
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (I : CochainComplex (RealSheaf X) ℤ)
    (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (hex : ∀ q : ℤ, 0 < q → I.ExactAt q) :
    (DerivedCategory.Q.obj (rawCompactDualComplex I)).IsGE (-((N : ℤ) + 2)) := by
  rw [DerivedCategory.isGE_iff]
  intro r hr
  exact (rawCompactDualComplex_exactAt N φ hφ hinj I hfl hex r hr).isZero_homology.of_iso
    ((DerivedCategory.homologyFunctorFactors (RealSheaf X) r).app (rawCompactDualComplex I))

/-- The upper bound is zero on an injective-resolution-type nonnegative model. -/
theorem rawCompactDualComplex_Q_isLE (I : CochainComplex (RealSheaf X) ℤ) [I.IsStrictlyGE 0] :
    (DerivedCategory.Q.obj (rawCompactDualComplex I)).IsLE 0 := by
  rw [DerivedCategory.isLE_iff]
  intro r hr
  exact (((rawCompactDualComplex I).sc r).isZero_homology_of_isZero_X₂
    (rawCompactDualComplex_isZero_X_of_pos I r hr)).of_iso
      ((DerivedCategory.homologyFunctorFactors (RealSheaf X) r).app (rawCompactDualComplex I))


/-- Any strict lower bound on a cochain model reverses to an upper bound. -/
theorem rawCompactDualComplex_Q_isLE_of_isStrictlyGE
    (I : CochainComplex (RealSheaf X) ℤ) (a : ℤ) [I.IsStrictlyGE a] :
    (DerivedCategory.Q.obj (rawCompactDualComplex I)).IsLE (-a) := by
  rw [DerivedCategory.isLE_iff]
  intro r hr
  have hz : IsZero ((rawCompactDualComplex I).X r) :=
    (rawCompactDualFunctor (K := ℝ) (X := X)).map_isZero
      (I.isZero_of_isStrictlyGE a (-r) (by omega)).op
  exact (((rawCompactDualComplex I).sc r).isZero_homology_of_isZero_X₂ hz).of_iso
    ((DerivedCategory.homologyFunctorFactors (RealSheaf X) r).app (rawCompactDualComplex I))

/-- Native lower cohomological boundedness of the actual raw dual on
ANY upper-bounded flabby model. -/
theorem rawCompactDualComplex_Q_isGE_of_isLE
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (I : CochainComplex (RealSheaf X) ℤ) (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (b : ℤ) [I.IsLE b] :
    (DerivedCategory.Q.obj (rawCompactDualComplex I)).IsGE (-(b + (N : ℤ) + 2)) := by
  rw [DerivedCategory.isGE_iff]
  intro r hr
  exact (rawCompactDualComplex_exactAt_of_isLE N φ hφ hinj I hfl b r hr).isZero_homology.of_iso
    ((DerivedCategory.homologyFunctorFactors (RealSheaf X) r).app (rawCompactDualComplex I))

/-- A bounded-below flabby model with bounded cohomology has an actual
raw dual in the native bounded derived category. -/
theorem rawCompactDualComplex_Q_bounded
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (I : CochainComplex (RealSheaf X) ℤ) (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (a b : ℤ) [I.IsStrictlyGE a] [I.IsLE b] :
    DerivedCategory.TStructure.t.bounded (DerivedCategory.Q.obj (rawCompactDualComplex I)) :=
  ⟨⟨-(b + (N : ℤ) + 2), rawCompactDualComplex_Q_isGE_of_isLE N φ hφ hinj I hfl b⟩,
    ⟨-a, rawCompactDualComplex_Q_isLE_of_isStrictlyGE I a⟩⟩

end
end Submission.Obl.hs304_local_verdier_theory_exists
