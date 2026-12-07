import Submission.Obl.hs304_regular_ball_middle_duality.MiddleTruncation
import Submission.Obl.hs304_regular_ball_middle_duality.LocalCore
import Submission.Obl.hs304_regular_ball_middle_duality.Spans

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
Perfect middle duality for all regular local objects on a connected
Euclidean open set: the core duality on finite constants extended along
the canonical truncation spans `A ← τ_{<1} A → τ_{≥0} τ_{<1} A`.
-/

namespace Submission.Obl.hs304_regular_ball_middle_duality

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304MiddleDuality

noncomputable section

local instance localMiddleDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance localMiddleTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
  (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))

/-- The canonical middle spans of regular local objects. -/
def localMiddleSpan (x₀ : (TestSpace.euclideanOpen (2 * j + 3) U).top) :
    MiddleSpan (M.duality (TestSpace.euclideanOpen (2 * j + 3) U))
      (localMiddleStalkFunctor (L (TestSpace.euclideanOpen (2 * j + 3) U)) x₀)
      (finiteConstantLocal M U) (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))) where
  left := localTruncLT M U 1
  core := localMiddleCore M U
  toObj := localTruncLTι M U 1
  toCore := localMiddleToCore M U
  left_mem A := regular_truncLT A.property 1
  core_mem A := localMiddleCore_mem M U A
  left_core A hA := localTruncLT_core_mem M U A hA
  toObj_iso A := middleStalk_localTruncLTι_isIso M U x₀ A
  toCore_iso A := middleStalk_localTruncGEπ_isIso M U x₀ ((regularLocalTruncLT M U 1).obj A)
  dual_toObj_iso A := middleStalk_dual_localTruncLTι_isIso M U x₀ A
  dual_toCore_iso A :=
    middleStalk_dual_localTruncGEπ_isIso M U x₀ ((regularLocalTruncLT M U 1).obj A)

/-- Perfect, natural and bidual-coherent middle duality on regular local
objects of a connected Euclidean open set, at any point. -/
def localRegularDuality [PreconnectedSpace U] (x₀ : (TestSpace.euclideanOpen (2 * j + 3) U).top) :
    MiddleDualityData (M.duality (TestSpace.euclideanOpen (2 * j + 3) U))
      (localMiddleStalkFunctor (L (TestSpace.euclideanOpen (2 * j + 3) U)) x₀)
      (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))) :=
  (localMiddleSpan M U x₀).middleDualityData (localConstantDuality M U x₀)
    (fun A hA => (finiteConstantLocal_pure M U A hA).2.2)
    (fun A hA => dual_regular M U A hA)

end

end Submission.Obl.hs304_regular_ball_middle_duality
