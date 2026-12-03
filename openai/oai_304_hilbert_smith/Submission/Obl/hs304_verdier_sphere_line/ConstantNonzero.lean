import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_verdier_sphere_line

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance constantNonzeroDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- The actual constant sheaf has a nonzero identity on every nonempty space. -/
theorem realConstant_id_ne_zero (X : TopCat.{0}) (x : X) : 𝟙 (realConstant X) ≠ 0 := by
  intro h
  let a := Submission.Lib.HS304SheafCharacters.constantSheafLocallyConstantIso ℝ X
  have hzero : IsZero (realConstant X) := (IsZero.iff_id_eq_zero _).2 h
  have h' := (hzero.of_iso a.symm).eq_of_src
    (𝟙 (Submission.Lib.HS304SheafCharacters.locallyConstantModuleSheaf ℝ X)) 0
  have h'' := congrArg (fun f => f.hom.app (op (⊤ : Opens X))) h'
  change (𝟙 (ModuleCat.of ℝ (LocallyConstant (⊤ : Opens X) ℝ))) = 0 at h''
  have hz := congrArg (fun f : ModuleCat.of ℝ (LocallyConstant (⊤ : Opens X) ℝ) ⟶ _ =>
    (show LocallyConstant (⊤ : Opens X) ℝ from
      f (LocallyConstant.const (⊤ : Opens X) (1 : ℝ))) (⟨x, trivial⟩ : (⊤ : Opens X))) h''
  exact one_ne_zero (show (1 : ℝ) = 0 from hz)

/-- A degree-zero constant complex is nonzero on every nonempty space. -/
theorem realConstantComplex_id_ne_zero (X : TopCat.{0}) (x : X) :
    𝟙 (realConstantComplex X) ≠ 0 := by
  haveI : (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).Faithful :=
    Functor.Faithful.of_comp_iso (DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) 0)
  intro h
  apply realConstant_id_ne_zero X x
  apply (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map_injective
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact h

end

end Submission.Obl.hs304_verdier_sphere_line
