import Submission.Obl.hs304_reduced_stage_chain.CenteredExcision
import Submission.Obl.hs304_reduced_stage_chain.Stages
import Submission.Obl.hs304_reduced_stage_chain.SupportedReducedPresentation

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304ReducedExcisionInputs Submission.Lib.HS304CharacterLattice

noncomputable section

/-- The positive-functional model is the literal fixed hemisphere stage. -/
theorem nativeStage_eq_fixed (n k : ℕ) (hk : k ≤ n + 1) :
    Stages.stage n k = Submission.Lib.HS304SupportedWittStages.stage n k := by
  ext x
  rw [Stages.mem_stage]
  constructor
  · rintro ⟨hA, i, hi, hp⟩
    refine ⟨fun r hr => ?_, ?_⟩
    · have h := hA r.castSucc hr
      rwa [Stages.coordFun_castSucc] at h
    · induction i using Fin.lastCases with
      | last =>
          right
          rw [Stages.coordFun_last] at hp
          linarith
      | cast r =>
          left
          exact ⟨r, hi, by rwa [Stages.coordFun_castSucc] at hp⟩
  · rintro ⟨hA, hrest⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      induction i using Fin.lastCases with
      | last => exact (by have hi' : n + 1 < k := hi; omega)
      | cast r =>
          rw [Stages.coordFun_castSucc]
          exact hA r hi
    · rcases hrest with ⟨r, hr, hp⟩ | hs
      · exact ⟨r.castSucc, hr, by rwa [Stages.coordFun_castSucc]⟩
      · exact ⟨Fin.last (n + 1), hk, by rw [Stages.coordFun_last]; linarith⟩

/-- Both pieces of each proper stage meet the centered-region interface. -/
theorem stage_left_centered (n k : ℕ) (hk : k ≤ n) :
    CenteredPositive n (Stages.leftPiece n k) :=
  ⟨n + 2, Stages.coordFun n, Stages.leftFamily n k,
    Stages.center n (Fin.last (n + 1)),
    Stages.leftFamily_nonempty n k, Stages.leftFamily_center n k hk, rfl⟩

theorem stage_right_centered (n k : ℕ) (hk : k < n + 2) :
    CenteredPositive n (Stages.rightPiece n k) :=
  ⟨n + 2, Stages.coordFun n, Stages.rightFamily n k, Stages.center n ⟨k, hk⟩,
    Stages.rightFamily_nonempty n k, Stages.rightFamily_center n k hk, rfl⟩

/-- The actual centered excision square transports integrally to the
exact fixed stage presentations in the frozen statement. -/
theorem fixedReducedStage_step {j : ℕ} (T : Geometry j) (hT : SemialgebraicDuality T)
    (rows : LocalizationRows) (cofinality : NativeOpenCoverCofinality)
    (hRC : RegionContraction T) (doubling : DenseDoubling)
    (k : ℕ) (hk : k < 2 * j + 3) :
    Nonempty (DenseSquare
      (Submission.Lib.HS304SupportedWittStages.reducedStage T (2 * j + 3) (k + 1))
      (Submission.Lib.HS304SupportedWittStages.reducedStage T (2 * j + 3) k)) := by
  let d := 2 * j + 3
  let p := (Stages.stage_nonempty d (k + 1) (by dsimp [d]; omega)).choose
  have hp : p ∈ Stages.stage d (k + 1) :=
    (Stages.stage_nonempty d (k + 1) (by dsimp [d]; omega)).choose_spec
  have hI : Stages.rightPiece d k ∩ Stages.leftPiece d k = Stages.stage d (k + 1) :=
    (Set.inter_comm _ _).trans (Stages.left_inter_right d k)
  have hpI : p ∈ (Stages.rightOpen d k : Set (TestSpace.sphere d).top) ∩ Stages.leftOpen d k := by
    change p ∈ Stages.rightPiece d k ∩ Stages.leftPiece d k
    rw [hI]
    exact hp
  let D := centeredNativeExcision T hT hRC rows cofinality doubling
    (Stages.leftOpen d k) (Stages.rightOpen d k) (Stages.stageOpen d k)
    (Stages.left_sup_right d k)
    (stage_left_centered d k (by dsimp [d]; omega))
    (stage_right_centered d k (by dsimp [d]; omega)) p hpI k
  have hS : Stages.rightPiece d k ∩ Stages.leftPiece d k =
      Submission.Lib.HS304SupportedWittStages.stage d (k + 1) :=
    hI.trans (nativeStage_eq_fixed d (k + 1) (by dsimp [d]; omega))
  have hW := nativeStage_eq_fixed d k (by dsimp [d]; omega)
  let D' := Eq.mp (congrArg₂
    (fun A B : Set (TestSpace.sphere d).top =>
      DenseSquare (supportedNativeReducedComparison T hT A (k + 1))
        (supportedNativeReducedComparison T hT B k)) hS hW) D
  exact ⟨transportDenseSquare (supportedNativeStageEquiv T hT (k + 1))
    (supportedNativeStageEquiv T hT k) D'⟩

end
end Submission.Obl.hs304_reduced_stage_chain
