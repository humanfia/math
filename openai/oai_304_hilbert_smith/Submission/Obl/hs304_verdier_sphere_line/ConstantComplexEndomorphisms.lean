import Submission.Obl.hs304_verdier_sphere_line.ConstantSheaf

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_verdier_sphere_line

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance constantEndDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance constantEndSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X
local instance constantEndAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X

/-- The canonical single functor preserves real coefficients. -/
theorem singleSheaf_map_smul (X : TopCat.{0}) (A B : RealSheaf X) (r : ℝ) (f : A ⟶ B) :
    (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map (r • f) =
      r • (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map f := by
  apply DerivedCategory.Plus.ι.map_injective
  change (DerivedCategory.singleFunctor (RealSheaf X) 0).map (r • f) =
    r • (DerivedCategory.singleFunctor (RealSheaf X) 0).map f
  exact (DerivedCategory.singleFunctor (RealSheaf X) 0).map_smul r f

/-- Every endomorphism of the actual degree-zero constant complex is scalar on a
preconnected space. -/
theorem realConstantComplex_endo_eq_smul (X : TopCat.{0}) [PreconnectedSpace X]
    (f : realConstantComplex X ⟶ realConstantComplex X) :
    ∃ r : ℝ, f = r • 𝟙 (realConstantComplex X) := by
  let F := DerivedCategory.Plus.singleFunctor (RealSheaf X) 0
  haveI : F.Faithful :=
    Functor.Faithful.of_comp_iso (DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) 0)
  haveI : F.Full :=
    Functor.Full.of_comp_faithful_iso (DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) 0)
  obtain ⟨r, hr⟩ := realConstant_endo_eq_smul X (F.preimage f)
  refine ⟨r, ?_⟩
  calc
    f = F.map (F.preimage f) := (F.map_preimage f).symm
    _ = F.map (r • 𝟙 (realConstant X)) := congrArg F.map hr
    _ = r • 𝟙 (realConstantComplex X) := by
      rw [singleSheaf_map_smul, F.map_id]
      rfl

end

end Submission.Obl.hs304_verdier_sphere_line
