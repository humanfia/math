-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Geometry/FlatDiamond.lean.
-- Adapted from this LOT tree, o011 at d529469, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/FlatBand.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm
import Submission.Obl.Piccirillo__sliceOfTraceEmbedding.Coordinates
import Submission.Lib.BandedUnlink

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm

open Set Function LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open Submission.Lib.BraidSaddleMoves.SaddleBox (mk_ext leg)
open scoped ContDiff
noncomputable section

/-- Placement of the marked square with its two long sides oriented as the
stationary resolution. The horizontal parameter is reversed for a negative strip chart. -/
def flatStrip (rev : Bool) (p : Plane) : R3 :=
  let u := if rev then 1-p.1 else p.1
  mkR3 (u+p.2-1) 0 (p.2-u)

def stripCoords (rev : Bool) (x : R3) : Plane :=
  let u := (1+x 0-x 2)/2
  (if rev then 1-u else u,(1+x 0+x 2)/2)

theorem strip_inverse (rev : Bool) : LeftInverse (stripCoords rev) (flatStrip rev) := by
  rintro ⟨u,v⟩
  cases rev <;> apply Prod.ext <;> simp [flatStrip,stripCoords,mkR3] <;> ring

theorem flat_smooth (rev : Bool) : ContDiff ℝ ∞ (flatStrip rev) := by
  apply (contDiff_piLp _).mpr
  intro k
  fin_cases k <;> cases rev <;> simp [flatStrip,mkR3] <;> fun_prop

theorem flat_deriv (rev : Bool) (p : Plane) : Injective (fderiv ℝ (flatStrip rev) p) := by
  apply (Piccirillo__sliceOfTraceEmbedding.regularAt_of_leftInverse (g := stripCoords rev)
    (flat_smooth rev).contDiffAt _ (Filter.Eventually.of_forall (strip_inverse rev))).inj
  cases rev <;> unfold stripCoords <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem flat_long (rev s : Bool) (t : ℝ) :
    flatStrip rev (if xor s rev then 1-t else t, if s then 1 else 0) = leg s s t := by
  cases rev <;> cases s <;> apply mk_ext <;> simp [flatStrip,leg,mkR3]

theorem flat_foot (rev s : Bool) (t : ℝ) :
    flatStrip rev (if xor s rev then 1 else 0, if s then 1-t else t) = leg s (!s) t := by
  cases rev <;> cases s <;> apply mk_ext <;> simp [flatStrip,leg,mkR3]

theorem leg_segment (i j : Bool) : leg i j '' Icc 0 1 = segment ℝ (input i) (output j) := by
  rw [segment_eq_image_lineMap]
  apply EqOn.image_eq
  intro t _
  rw [Submission.Lib.BraidSaddleMoves.SaddleBox.leg_line]
  cases i <;> cases j <;> simp [leg,input,output,sign,mkR3]

theorem flat_combo (rev : Bool) (p q : Plane) {a b : ℝ} (ab : a+b=1) :
    flatStrip rev (a • p+b • q) = a • flatStrip rev p+b • flatStrip rev q := by
  cases rev <;> apply mk_ext <;> simp [flatStrip,mkR3] <;> linarith only [ab]

theorem convex_flat (rev : Bool) : Convex ℝ (flatStrip rev '' strip) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ a b ha hb ab
  exact ⟨_,((convex_Icc (0:ℝ) 1).prod (convex_Icc 0 1)) hp hq ha hb ab,flat_combo rev p q ab⟩

theorem flat_sector (rev i j : Bool) : convexHull ℝ ({0,input i,output j} : Set R3) ⊆
    flatStrip rev '' strip := by
  apply convexHull_min _ (convex_flat rev)
  have zero : (0:R3) ∈ flatStrip rev '' strip := by
    refine ⟨(1/2,1/2),by norm_num [strip],?_⟩
    cases rev <;> apply mk_ext <;> norm_num [flatStrip,mkR3]
  have incl (s : Bool) : leg s s '' Icc 0 1 ⊆ flatStrip rev '' strip := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨_,?_,flat_long rev s t⟩
    cases rev <;> cases s <;> simp [strip] <;> constructor <;> linarith [ht.1,ht.2]
  have st := incl i; have en := incl j
  rw [leg_segment] at st en
  simpa only [insert_subset_iff,singleton_subset_iff] using
    And.intro zero (And.intro (st (left_mem_segment ..)) (en (right_mem_segment ..)))

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm
