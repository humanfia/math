import Submission.Obl.hs304_local_point_ball_models.ConstantModels
import Submission.Obl.hs304_local_point_ball_models.PointNormalizationReduction
import Submission.Obl.hs304_local_point_ball_models.InteriorDirect

/-! The complete model construction from the two numerical costalk calculations. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304SheafCharacters

namespace Submission.Obl.hs304_local_point_ball_models

noncomputable section

local instance modelsCostalkChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance modelsCostalkAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X
local instance modelsCostalkTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The actual full-Euclidean origin costalk, including its nonzero top line. -/
def OriginCostalkCalculation (n : ℕ) : Prop :=
  (∀ r : ℤ, r ≠ (n : ℤ) → Subsingleton
    ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top
      (⟨0, trivial⟩ : (TestSpace.euclideanOpen n ⊤).top)))).obj
        (realConstantComplex TestSpace.point.top) ⟶
      (realConstantComplex (TestSpace.euclideanOpen n ⊤).top)⟦r⟧)) ∧
  Nonempty (((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top
      (⟨0, trivial⟩ : (TestSpace.euclideanOpen n ⊤).top)))).obj
        (realConstantComplex TestSpace.point.top) ⟶
      (realConstantComplex (TestSpace.euclideanOpen n ⊤).top)⟦(n : ℤ)⟧) ≃ₗ[ℝ] ℝ)

/-- Off-degree and boundary costalk vanishing on the actual compact balls. -/
def BallCostalkCalculation : Prop :=
  ∀ (n : ℕ) (z : (TestSpace.closedBall n).top) (t : ℤ),
    t ≠ (n : ℤ) ∨ z.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      Subsingleton ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
        (realConstantComplex TestSpace.point.top) ⟶
          (realConstantComplex (TestSpace.closedBall n).top)⟦t⟧)

/-- The exact parent statement follows from the two actual numerical costalk calculations. -/
theorem point_ball_models_of_costalks
    (hE : ∀ n : ℕ, OriginCostalkCalculation n) (hB : BallCostalkCalculation) : ∀ j:ℕ,match Submission.Lib.HS304SheafWitt.TestSpace.point with|p=>match Submission.Lib.HS304SheafWitt.TestSpace.closedBall with|B=>match Submission.Lib.HS304SheafWitt.TestSpace.sphere with|Q=>match Submission.Lib.HS304SheafWitt.TestSpace with|T=>match Submission.Lib.HS304SheafWitt.TestCategory with|C=>match Submission.Lib.HS304SheafWitt.testInclusion with|i=>match Submission.Lib.HS304SheafWitt.realConstantComplex with|k=>match Submission.Lib.HS304SheafWitt.cohomologySheaf with|h=>match Submission.Lib.HS304SheafWitt.onBallInterior with|b=>(@id (_→_→_→Prop) (fun [_T:∀ X:TopCat.{0},(Submission.Lib.HS304SheafWitt.testObjects X).IsTriangulated] [_L:∀ X:TopCat.{0},CategoryTheory.Linear ℝ (C X)] [_U:∀(X:T) (L:Submission.Lib.HS304SheafWitt.LocalCategoryData X),L.objects.IsTriangulated]=>∀ (l:∀ X:T,Submission.Lib.HS304SheafWitt.LocalCategoryData X) (m:Submission.Lib.HS304SheafWitt.LocalTheory j l),Nonempty (Σ' (x:C p.top),(Σ' (_:(i p.top).obj x≅k p.top),(Σ' (_:(m.duality p).obj ((Submission.Lib.HS304SheafWitt.coreToLocal (l p)).obj x)≅((Submission.Lib.HS304SheafWitt.coreToLocal (l p)).obj x)⟦(-(2*j+3:ℤ))⟧),(Σ' (v:∀ n:ℕ,C (B n).top),(Σ' (_:∀ n:ℕ,(i (B n).top).obj (v n)≅k (B n).top),(Σ' (_:∀(n:ℕ) (r:ℤ),r≠(2*j+3:ℤ)-n→CategoryTheory.Limits.IsZero (h (B n).top (((m.duality (B n)).obj ((Submission.Lib.HS304SheafWitt.coreToLocal (l (B n))).obj (v n))).obj) r)),(Σ' (_:∀ n:ℕ,Nonempty (b n (h (B n).top (((m.duality (B n)).obj ((Submission.Lib.HS304SheafWitt.coreToLocal (l (B n))).obj (v n))).obj) ((2*j+3:ℤ)-n))≅b n (Submission.Lib.HS304SheafWitt.realConstant (B n).top))),∀(n:ℕ) (z:(B n).top),z.val ∈ Metric.sphere (0:EuclideanSpace ℝ (Fin n)) 1→CategoryTheory.Limits.IsZero (Submission.Lib.HS304SheafWitt.sheafStalk (B n).top (h (B n).top (((m.duality (B n)).obj ((Submission.Lib.HS304SheafWitt.coreToLocal (l (B n))).obj (v n))).obj) ((2*j+3:ℤ)-n)) z))))))))) Submission.Lib.HS304SheafWitt.testObjects_triangulated Submission.Lib.HS304SheafWitt.testLinear (fun _ L=>L.triangulated)) := by
  classical
  intro j
  dsimp only [id]
  intro L M
  letI : ∀ X : TestSpace, (L X).objects.IsTriangulated := fun X => (L X).triangulated
  let z₀ : (TestSpace.euclideanOpen (2 * j + 3) ⊤).top := ⟨0, trivial⟩
  have hz := (hE (2 * j + 3)).1
  obtain ⟨hl⟩ := (hE (2 * j + 3)).2
  change ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z₀))).obj
      (realConstantComplex TestSpace.point.top) ⟶
    (realConstantComplex (TestSpace.euclideanOpen (2 * j + 3) ⊤).top)
      ⟦((2 * j + 3 : ℕ) : ℤ)⟧) ≃ₗ[ℝ] ℝ at hl
  have hd : ((2 * j + 3 : ℕ) : ℤ) = (2 * j + 3 : ℤ) := by omega
  rw [hd] at hl
  let ep := pointDualShiftIsoOfEuclideanCostalk M pointConstant pointConstantIso ⊤ z₀
    (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hz)
    hl
  have hc : ∀ (n : ℕ) (r : ℤ), r ≠ (2 * (j : ℤ) + 3) - (n : ℤ) →
      IsZero (cohomologySheaf (TestSpace.closedBall n).top
        ((M.duality (TestSpace.closedBall n)).obj
          ((coreToLocal (L (TestSpace.closedBall n))).obj (ballConstant n))).obj r) := by
    intro n r hr
    apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mpr
    intro z
    apply (local_dual_stalk_costalk_zero_aux M pointConstant pointConstantIso ep
      (TestSpace.closedBall n)
      ((coreToLocal (L (TestSpace.closedBall n))).obj (ballConstant n)) r z).mpr
    exact hB n z ((2 * (j : ℤ) + 3) - r) (Or.inl (by omega))
  refine ⟨⟨pointConstant, pointConstantIso, ep, ballConstant, ballConstantIso, hc, ?_, ?_⟩⟩
  · intro n
    exact ballInterior_constant_of_origin_costalk_line M pointConstant pointConstantIso ep n
      ((coreToLocal (L (TestSpace.closedBall n))).obj (ballConstant n))
      (ballConstantIso n) (hc n) (Classical.choice (hE n).2)
  · intro n z hz
    apply (local_dual_stalk_costalk_zero_aux M pointConstant pointConstantIso ep
      (TestSpace.closedBall n)
      ((coreToLocal (L (TestSpace.closedBall n))).obj (ballConstant n))
      ((2 * (j : ℤ) + 3) - (n : ℤ)) z).mpr
    exact hB n z ((2 * (j : ℤ) + 3) - ((2 * (j : ℤ) + 3) - (n : ℤ))) (Or.inr hz)

end

end Submission.Obl.hs304_local_point_ball_models
