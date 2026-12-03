-- Adapted from this LOT tree, o180, session x0660, commit
-- 14b55e2317c5203dac93e6e253d5756baf8bd198,
-- Submission/Obl/hs304_local_verdier_construction/RawDualModels/Complex.lean.
-- Adapted from this LOT tree, o164, session x0609,
-- Submission/Lib/HS304CompactSections/CompactDual/Complex.lean.
import Submission.Obl.hs304_local_verdier_theory_exists.RawDualModels.RawFunctor
import Submission.Lib.HS304SheafWitt
import Mathlib.Algebra.Homology.CochainComplexOpposite

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.CompactSectionModels

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- The same unsigned, opposite-degree cochain operation used by the
shared raw compact dual construction. -/
def contravariantComplexFunctor {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : Cᵒᵖ ⥤ D) [F.Additive] :
    (CochainComplex C ℤ)ᵒᵖ ⥤ CochainComplex D ℤ :=
  (CochainComplex.opEquivalence C).functor ⋙ F.mapHomologicalComplex (.up ℤ)

variable {X : TopCat.{0}} [T2Space X]

local instance presheafComplexAdditive :
    (compactDualPresheafFunctor (K := ℝ) (X := X)).Additive := compactDualPresheafFunctor_additive

local instance rawDualComplexAdditive :
    (rawCompactDualFunctor (K := ℝ) (X := X)).Additive := rawCompactDualFunctor_additive

abbrev compactDualPresheafComplex (I : CochainComplex (RealSheaf X) ℤ) :=
  (contravariantComplexFunctor (compactDualPresheafFunctor (K := ℝ) (X := X))).obj (op I)

abbrev rawCompactDualComplex (I : CochainComplex (RealSheaf X) ℤ) :=
  (contravariantComplexFunctor (rawCompactDualFunctor (K := ℝ) (X := X))).obj (op I)

end
end Submission.Obl.hs304_local_verdier_theory_exists.CompactSectionModels
