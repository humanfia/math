-- Adapted from: here:o004
-- Source: branch x0111 (continued by x1206), commit dd08984c26f8d54b3518f64ffcbfa870ed2a13da,
-- Submission/Obl/hs304_local_exclusion/NativeRationalLinear.lean.
-- Only namespace, own-module imports and anonymous local-instance names are changed.
-- Local instances have explicit names to avoid collisions on combined imports.
-- Earlier source credits are retained.
import Submission.Lib.HS304SheafWitt.Basic
import Mathlib.Algebra.Category.ModuleCat.Algebra

set_option autoImplicit false

namespace Submission.Obl.hs304_concrete_character_measures.Evaluated

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

-- The transfer follows accepted HS304SheafWitt.Basic.realSheafLinear,
-- with rational scalars in place of real scalars.
/-- Rational linearity of actual real sheaves, for the nilpotent unitary correction. -/
abbrev realSheafRationalLinear (X : TopCat.{0}) : Linear ℚ (RealSheaf X) where
  homModule F G := (sheafHomAddEquiv X F G).module ℚ
  smul_comp := by
    intro F G H r f g
    apply (sheafHomAddEquiv X F H).injective
    exact Linear.smul_comp _ _ _ r f.hom g.hom
  comp_smul := by
    intro F G H f r g
    apply (sheafHomAddEquiv X F H).injective
    exact Linear.comp_smul _ _ _ f.hom r g.hom

end
end Submission.Obl.hs304_concrete_character_measures.Evaluated
