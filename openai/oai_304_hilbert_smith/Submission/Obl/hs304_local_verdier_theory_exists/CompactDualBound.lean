-- Adapted from this LOT tree, o180, session x0660, commit
-- 14b55e2317c5203dac93e6e253d5756baf8bd198,
-- Submission/Obl/hs304_local_verdier_construction/CompactDualBound.lean.
import Submission.Obl.hs304_local_verdier_theory_exists.CompactSectionDimension
import Submission.Lib.HS304Transgression.FieldCohomology
import Mathlib.Algebra.Homology.CochainComplexOpposite

/-! The finite lower bound for dual compact-section cochains. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304Transgression.FieldCohomology
open CompactSectionModels

noncomputable section

variable {X : TopCat.{0}}

local instance dualBoundCompactSectionsAdditive (U : Opens X) :
    (compactSectionsFunctor (R := ℝ) U).Additive := compactSectionsFunctor_additive U

/-- Full linear duals of compact-section cochains, with degrees reversed
using Mathlib's actual chain/cochain equivalence. -/
def compactSectionDualComplex (I : CochainComplex (RealSheaf X) ℤ) (U : Opens X) :
    CochainComplex (ModuleCat.{0} ℝ) ℤ :=
  (ChainComplex.cochainComplexEquivalence (ModuleCat.{0} ℝ)).functor.obj
    (dualComplex ℝ (((compactSectionsFunctor (R := ℝ) U).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I))

/-- Any exactness degree of compact sections reverses to an exactness
degree of their full linear dual cochains. -/
theorem compactSectionDualComplex_exactAt_of_exactAt
    (I : CochainComplex (RealSheaf X) ℤ) (U : Opens X) (r : ℤ)
    (hL : (((compactSectionsFunctor (R := ℝ) U).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I).ExactAt (-r)) :
    (compactSectionDualComplex I U).ExactAt r := by
  let L := ((compactSectionsFunctor (R := ℝ) U).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj I
  have hS : (L.sc' (-(r + 1)) (-r) (-(r - 1))).Exact :=
    (HomologicalComplex.exactAt_iff' L (-(r + 1)) (-r) (-(r - 1))
      (by simp only [CochainComplex.prev]; omega)
      (by simp only [CochainComplex.next]; omega)).mp hL
  rw [HomologicalComplex.exactAt_iff' _ (r - 1) r (r + 1) (by simp) (by simp)]
  exact (vectorDual_exact_iff ℝ (L.sc' (-(r + 1)) (-r) (-(r - 1)))).mpr hS

/-- Dual compact-section cochains are exact below the negative of the
finite compact-section dimension. Full algebraic duals require no finite rank. -/
theorem compactSectionDualComplex_exactAt
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (I : CochainComplex (RealSheaf X) ℤ)
    (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (hex : ∀ q : ℤ, 0 < q → I.ExactAt q)
    (r : ℤ) (hr : r < -((N : ℤ) + 2)) (U : Opens X) :
    (compactSectionDualComplex I U).ExactAt r :=
  compactSectionDualComplex_exactAt_of_exactAt I U r
    (compactSections_complex_exactAt N φ hφ hinj I hfl hex (-r) (by omega) U)

/-- A nonnegative cochain model has no positive-degree dual terms. -/
theorem compactSectionDualComplex_isZero_X_of_pos
    (I : CochainComplex (RealSheaf X) ℤ) [I.IsStrictlyGE 0]
    (U : Opens X) (r : ℤ) (hr : 0 < r) :
    IsZero ((compactSectionDualComplex I U).X r) := by
  have hz : IsZero ((compactSectionsFunctor (R := ℝ) U).obj (I.X (-r))) :=
    (compactSectionsFunctor (R := ℝ) U).map_isZero
      (I.isZero_of_isStrictlyGE 0 (-r) (by omega))
  have : Subsingleton (compactSections (I.X (-r)) U) :=
    ModuleCat.subsingleton_of_isZero hz
  change IsZero (ModuleCat.of ℝ (Module.Dual ℝ (compactSections (I.X (-r)) U)))
  exact ModuleCat.isZero_of_subsingleton _

/-- The actual full-dual compact-section cochains have cohomology in the
single finite interval [-(N+2),0] on an injective-resolution-type model. -/
theorem compactSectionDualComplex_cohomology_bounded
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (I : CochainComplex (RealSheaf X) ℤ) [I.IsStrictlyGE 0]
    (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (hex : ∀ q : ℤ, 0 < q → I.ExactAt q) (U : Opens X) :
    ∀ r : ℤ, r < -((N : ℤ) + 2) ∨ 0 < r →
      IsZero ((compactSectionDualComplex I U).homology r) := by
  intro r hr
  rcases hr with hr | hr
  · exact (compactSectionDualComplex_exactAt N φ hφ hinj I hfl hex r hr U).isZero_homology
  · exact ((compactSectionDualComplex I U).sc r).isZero_homology_of_isZero_X₂
      (compactSectionDualComplex_isZero_X_of_pos I U r hr)

end
end Submission.Obl.hs304_local_verdier_theory_exists
