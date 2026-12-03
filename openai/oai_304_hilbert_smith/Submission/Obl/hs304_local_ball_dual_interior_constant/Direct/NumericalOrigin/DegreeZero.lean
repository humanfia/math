-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin/DegreeZero.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/DegreeZero.lean.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.BasicDegrees
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.SupportedSections
import Submission.Obl.hs304_verdier_sphere_line.DerivedHeart

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open scoped Classical

noncomputable section

local instance degreeZeroDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance degreeZeroSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance degreeZeroAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) :=
  ambientLinear X

/-- A locally constant section on a nontrivial connected space cannot be supported at one point. -/
theorem locallyConstant_pointSupported_eq_zero (X : TopCat.{0}) [ConnectedSpace X]
    [Nontrivial X] [T1Space X] (z : X)
    (s : pointSupportedSections z (locallyConstantModuleSheaf ℝ X)) : s = 0 := by
  have : ConnectedSpace (⊤ : Opens X) :=
    isConnected_iff_connectedSpace.mp (show IsConnected (Set.univ : Set X) from isConnected_univ)
  obtain ⟨c, hc⟩ := (show LocallyConstant (⊤ : Opens X) ℝ from s.val).exists_eq_const
  obtain ⟨y, hy⟩ := exists_ne z
  let U : Opens X := ⟨{z}ᶜ, isClosed_singleton.isOpen_compl⟩
  have hs := s.property U (by simp [U])
  have hv := congrArg (fun t : LocallyConstant U ℝ => t ⟨y, hy⟩) hs
  change (show LocallyConstant (⊤ : Opens X) ℝ from s.val)
    (⟨y, trivial⟩ : (⊤ : Opens X)) = 0 at hv
  have hc0 : c = 0 := by simpa [hc] using hv
  apply Subtype.ext
  change (show LocallyConstant (⊤ : Opens X) ℝ from s.val) = 0
  rw [hc, hc0]
  rfl

/-- The ordinary point-to-constant Hom group is zero on a nontrivial connected T1 space. -/
theorem skyscraperHomConstant_subsingleton (X : TopCat.{0}) [ConnectedSpace X]
    [Nontrivial X] [T1Space X] (z : X) :
    Subsingleton ((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ) ⟶ realConstant X) := by
  have : Subsingleton (pointSupportedSections z (locallyConstantModuleSheaf ℝ X)) :=
    subsingleton_of_forall_eq 0 (locallyConstant_pointSupported_eq_zero X z)
  let e := (Linear.homCongr ℝ
    (Iso.refl ((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ)))
      (constantSheafLocallyConstantIso ℝ X)).trans
    (skyscraperHomSupportedEquiv z (locallyConstantModuleSheaf ℝ X))
  exact e.toEquiv.subsingleton

local instance degreeZeroEuclideanConnected (n : ℕ) : ConnectedSpace (euclideanTest n).top :=
  isConnected_iff_connectedSpace.mp (show IsConnected
    (Set.univ : Set (EuclideanSpace ℝ (Fin n))) from isConnected_univ)

local instance degreeZeroEuclideanT1 (n : ℕ) : T1Space (euclideanTest n).top := by
  change T1Space ↥(⊤ : Opens (EuclideanSpace ℝ (Fin n)))
  infer_instance

/-- The degree-zero origin costalk vanishes in every positive Euclidean dimension. -/
theorem originCostalk_degreeZero (n : ℕ) (hn : 0 < n) :
    Subsingleton (originCostalk n 0) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (euclideanTest n).top :=
    (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin n))).toEquiv.nontrivial
  let S := (skyscraperSheafFunctor (euclideanOrigin n)).obj (ModuleCat.of ℝ ℝ)
  have : Subsingleton (S ⟶ realConstant (euclideanTest n).top) :=
    skyscraperHomConstant_subsingleton (euclideanTest n).top (euclideanOrigin n)
  let F := DerivedCategory.Plus.singleFunctor (RealSheaf (euclideanTest n).top) 0
  have hSS : Subsingleton (F.obj S ⟶ F.obj (realConstant (euclideanTest n).top)) :=
    (Submission.Obl.hs304_verdier_sphere_line.singleFullyFaithful
      (euclideanTest n).top).homEquiv.symm.subsingleton
  exact @Equiv.subsingleton _ _ (Iso.homCongr (originSourceIso n)
    ((shiftFunctorZero (Ambient (euclideanTest n).top) ℤ).app _)) hSS

end
end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin
