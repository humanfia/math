-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/StalkHom.lean. Original source credits are retained below.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.InjectiveHom
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.LinearAdjunction
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.StalkDetection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open scoped Classical Submission.Lib.HS304SheafCharacters

noncomputable section

/-- A vector space whose full dual is a line is itself a line; no finiteness premise is needed. -/
def vectorLineOfDualLine {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (e : Module.Dual K V ≃ₗ[K] K) : V ≃ₗ[K] K := by
  letI : Module.Finite K (Module.Dual K V) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  letI : Module.Finite K V := (Module.finite_dual_iff K).mp inferInstance
  exact LinearEquiv.ofFinrankEq V K
    ((Subspace.dual_finrank_eq (K := K) (V := V)).symm.trans e.finrank_eq)

local instance stalkHomDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance stalkHomAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X

/-- The actual derived maps to a real skyscraper single form the dual of a cohomology stalk. -/
def cohomologyStalkHomLinearEquiv (X : TopCat.{0}) (A : Ambient X) (q : ℤ) (z : X) :
    (A ⟶ (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj
      ((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ))) ≃ₗ[ℝ]
      (sheafStalk X (cohomologySheaf X A q) z ⟶ ModuleCat.of ℝ ℝ) := by
  let I : RealSheaf X := (skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ)
  letI : Injective I :=
    Submission.Lib.HS304SheafCharacters.skyscraperSheaf_injective z (ModuleCat.of ℝ ℝ)
  exact (plusInjectiveHomLinearEquiv ℝ A q I).trans
    (linearAdjunctionHomEquiv ℝ (stalkSkyscraperSheafAdjunction (C := ModuleCat.{0} ℝ) z)
      (cohomologySheaf X A q) (ModuleCat.of ℝ ℝ)).symm

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct
