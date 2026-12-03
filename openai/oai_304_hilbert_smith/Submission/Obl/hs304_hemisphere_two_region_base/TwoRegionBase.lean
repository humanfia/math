-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/TwoRegionBase.lean; only the namespace is renamed.
import Submission.Obl.hs304_hemisphere_two_region_base.Base
import Submission.Obl.hs304_hemisphere_two_region_base.SupportedReducedPresentation

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

/-!
# The frozen two-region base

The lib stage `HS304SupportedWittStages.stage d d` is the union of the two regions, so the
native base theorem and the presentation bridge give the exponent-one bound of the frozen
reduced stage `reducedStage T d d`.
-/

namespace Submission.Obl.hs304_hemisphere_two_region_base

open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs

/-- The frozen last stage is the union of the two regions. -/
theorem libStage_eq_union (n : ℕ) :
    Submission.Lib.HS304SupportedWittStages.stage n n =
      Stages.leftPiece n n ∪ Stages.rightPiece n n := by
  ext x
  rw [Set.mem_union, Stages.mem_leftPiece, Stages.mem_rightPiece]
  constructor
  · rintro ⟨hA, hB⟩
    rcases hB with ⟨i, hi, hpos⟩ | hs
    · left
      intro k hk
      induction k using Fin.lastCases with
      | last => exact absurd hk (by simp)
      | cast k =>
          rw [Stages.coordFun_castSucc]
          by_cases hkn : k.val < n
          · exact hA k hkn
          · have : k = i := Fin.ext (by have := k.isLt; have := i.isLt; omega)
            rw [this]
            exact hpos
    · right
      refine ⟨fun k hk => ?_, Fin.last (n + 1), by simp, ?_⟩
      · induction k using Fin.lastCases with
        | last => exact absurd hk (by simp)
        | cast k =>
            rw [Stages.coordFun_castSucc]
            exact hA k (by simpa using hk)
      · rw [Stages.coordFun_last]
        linarith
  · rintro (hU | ⟨hA, j, hj, hpos⟩)
    · refine ⟨fun i hi => ?_, Or.inl ⟨Fin.last n, by simp, ?_⟩⟩
      · have := hU (Fin.castSucc i) (by simp; omega)
        rwa [Stages.coordFun_castSucc] at this
      · have := hU (Fin.castSucc (Fin.last n)) (by simp)
        rwa [Stages.coordFun_castSucc] at this
    · refine ⟨fun i hi => ?_, Or.inr ?_⟩
      · have := hA (Fin.castSucc i) (by simpa using hi)
        rwa [Stages.coordFun_castSucc] at this
      · have hjl : j = Fin.last (n + 1) := Fin.ext (by have := j.isLt; simp; omega)
        rw [hjl, Stages.coordFun_last] at hpos
        linarith

/-- The frozen two-region base: the reduced comparison of the last stage is an integral
isomorphism. -/
theorem twoRegionBase (j : ℕ) (T : Geometry j) (hT : SemialgebraicDuality T)
    (cofinality : NativeOpenCoverCofinality) (hRC : RegionContraction T) :
    Submission.Lib.HS304FiniteAlgebra.HasExponentBound
      (Submission.Lib.HS304SupportedWittStages.reducedStage T (2 * j + 3) (2 * j + 3)).map 1 :=
  (supportedNativeStageEquiv T hT (2 * j + 3)).bound 1
    (union_reduced_bound T hT hRC (2 * j + 3) _ (libStage_eq_union (2 * j + 3)) cofinality)

end Submission.Obl.hs304_hemisphere_two_region_base
