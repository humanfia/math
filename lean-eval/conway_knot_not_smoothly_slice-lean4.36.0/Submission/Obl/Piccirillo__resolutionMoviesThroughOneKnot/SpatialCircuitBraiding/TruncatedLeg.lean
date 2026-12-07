-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/TruncatedLeg.lean.
-- Adapted from o004/x0003 7c25b66, Submission/Obl/Piccirillo__rankOneOfSliceBraid/TruncatedLeg.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleChains

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Set Function Filter Topology LeanEval.KnotTheory
open Lib.RelativeGraphBraiding
open SaddleReading.SaddleGerm SaddleReading.SaddleBox

noncomputable section

/-- All four physical cuts eventually lie before the four fixed marked tips. -/
theorem radii_before_tips : ∀ᶠ q in 𝓝[>] (0:ℝ),
    (∀ i, inRadius q i ∈ Icc 0 (tipLength true i)) ∧
      ∀ j, outRadius q ∈ Icc 0 (tipLength false j) := by
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/100 by norm_num)] with q hq
  have qrange : q ∈ Ioo 0 (1/3:ℝ) := ⟨hq.1,by linarith [hq.2]⟩
  constructor
  · intro i
    refine ⟨(radius_mem qrange i).1.1.le,?_⟩
    have den : 0 < 1-q*sign i := by cases i <;> simp [sign] <;> linarith [hq.1,hq.2]
    apply (div_le_iff₀ den).mpr
    cases i <;> norm_num [tipLength,sign] <;> linarith [hq.2]
  · intro j
    refine ⟨(radius_mem qrange j).2.1.le,?_⟩
    cases j <;> norm_num [outRadius,tipLength] <;> linarith [hq.2]

/-- The cut image of one whole original band side or foot follows the directed
outer edges, the two marked shoulders, and the local resolving chord. -/
theorem truncated_leg {κ : Type*} (a b : κ → R3) {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (i j : Bool)
    (hi : inRadius q i ∈ Icc 0 (tipLength true i)) (hj : outRadius q ∈ Icc 0 (tipLength false j)) :
    ArcChain (SaddlePiece (diamondFirst a b) (diamondLast a b) q)
      (saddlePosition.H 1 (input i)) (saddlePosition.H 1 (output j))
      (saddlePosition.H 1 '' cutSide (input i) (output j) (inRadius q i) (outRadius q)) := by
  let h := saddlePosition.H 1
  let r := inRadius q i
  let s := outRadius q
  have ir : r ∈ Icc 0 1 := ⟨hi.1,hi.2.trans (tipLength_mem true i).2.le⟩
  have js : s ∈ Icc 0 1 := ⟨hj.1,hj.2.trans (tipLength_mem false j).2.le⟩
  have oneI : spokePoint true i 1 = input i := by simp [spokePoint,ray]
  have oneJ : spokePoint false j 1 = output j := by simp [spokePoint,ray]
  have enter : h '' segment ℝ (input i) (r • input i) =
      segment ℝ (h (input i)) (innerInput q i) := by
    have eq := straight_spoke true i (r := 1) (by simp) ir
    unfold StraightImage at eq
    rw [oneI] at eq
    exact eq
  have leave : h '' segment ℝ (s • output j) (output j) =
      segment ℝ (innerOutput q j) (h (output j)) := by
    have eq := straight_spoke false j js (s := 1) (by simp)
    unfold StraightImage at eq
    rw [oneJ] at eq
    exact eq
  have cross : h '' segment ℝ (r • input i) (s • output j) = segment ℝ (innerInput q i) (innerOutput q j) := by
    change (projectiveTurn.H 1 ∘ tilt.H 1) '' _ = _
    change (projectiveTurn.H 1 ∘ tilt.H 1) '' segment ℝ (inRadius q i • input i) (outRadius q • output j) = _
    rw [image_comp,←point_image hq i j,chord_segment hq]
  have start : placedSpoke true i 1 = h (input i) := congrArg h oneI
  have finish : placedSpoke false j 1 = h (output j) := congrArg h oneJ
  have incoming := incoming_piece a b q i hi
  have outgoing := outgoing_piece a b q j hj
  rw [start] at incoming
  rw [finish] at outgoing
  change ArcChain _ _ _ (h '' ((segment ℝ (input i) (r • input i) ∪ segment ℝ (r • input i) (s • output j)) ∪ segment ℝ (s • output j) (output j)))
  rw [image_union,image_union,enter,cross,leave]
  exact (incoming.join (chord_chain _ _ q i j)).join outgoing

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
