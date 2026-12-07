-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Geometry/SlabDiamond.lean.
-- Adapted from this LOT tree, o011 at f125d4b, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/SlabDiamond.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Geometry.FlatDiamond
import Submission.Lib.PolygonRounding.RoundFamily

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm

open Function Set LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.RibbonSurface Submission.Lib.PolygonRounding
open Submission.Lib.BraidSaddleMoves.SaddleBox (mk_cont mk_ext)
noncomputable section

private def ca (rev : Bool) (t : ℝ) : ℝ := if rev then 1-2*t else 1
private def cb (rev : Bool) (t : ℝ) : ℝ := if rev then -t else t
private def det (rev : Bool) (t : ℝ) := ca rev t^2+cb rev t^2
private theorem det_pos (rev : Bool) (t : ℝ) : 0 < det rev t := by
  by_cases e : t=0
  · cases rev <;> simp [e,det,ca,cb]
  · cases rev <;> simp [det,ca,cb] <;> nlinarith [sq_pos_of_ne_zero e,sq_nonneg (1-2*t)]
private def rotate (rev : Bool) (t : ℝ) (p : R3) :=
  mkR3 (ca rev t*p 0+cb rev t*p 2) (p 1) (ca rev t*p 2-cb rev t*p 0)
private def unrotate (rev : Bool) (t : ℝ) (p : R3) :=
  mkR3 ((ca rev t*p 0-cb rev t*p 2)/det rev t) (p 1) ((cb rev t*p 0+ca rev t*p 2)/det rev t)

private def rotation (rev : Bool) : TopAmbientIsotopy where
  H := rotate rev
  Hinv := unrotate rev
  continuous := by cases rev <;> unfold uncurry rotate ca cb <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> apply mk_cont <;> fun_prop
  continuous_inv := by
    have d : Continuous (det rev) := by cases rev <;> unfold det ca cb <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> fun_prop
    have a : Continuous (ca rev) := by cases rev <;> unfold ca <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> fun_prop
    have b : Continuous (cb rev) := by cases rev <;> unfold cb <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> fun_prop
    unfold uncurry unrotate
    apply mk_cont <;> fun_prop (disch := exact fun p => (det_pos rev p.1).ne')
  inv_left t p := by
    have nz := (det_pos rev t).ne'
    apply mk_ext <;> simp [rotate,unrotate,mkR3] <;> field_simp [nz] <;> unfold det <;> ring
  inv_right t p := by
    have nz := (det_pos rev t).ne'
    apply mk_ext <;> simp [rotate,unrotate,mkR3] <;> field_simp [nz] <;> unfold det <;> ring
  start := by funext p; cases rev <;> apply mk_ext <;> simp [rotate,ca,cb,mkR3]

private def recenter (R P : ℝ) : TopAmbientIsotopy where
  H t x := mkR3 (x 0-t*(R+1/2)) (x 1-t*P*x 0) (x 2-t/2)
  Hinv t x := mkR3 (x 0+t*(R+1/2)) (x 1+t*P*(x 0+t*(R+1/2))) (x 2+t/2)
  continuous := by unfold uncurry; apply mk_cont <;> fun_prop
  continuous_inv := by unfold uncurry; apply mk_cont <;> fun_prop
  inv_left t x := by apply mk_ext <;> simp [mkR3]
  inv_right t x := by apply mk_ext <;> simp [mkR3]
  start := by funext x; apply mk_ext <;> simp [mkR3]

/-- Globally affine coordinates taking a flat rectangle in a radial slab to
the marked diamond. Straight edges of the entire exterior remain straight. -/
def slabDiamond (R P : ℝ) (rev : Bool) : TopAmbientIsotopy :=
  composeIsotopies (recenter R P) (rotation rev)

theorem slabDiamond_flat (R P : ℝ) (rev : Bool) (p : Plane) :
    (slabDiamond R P rev).H 1 (mkR3 (R+p.1) (P*(R+p.1)) (if rev then 1-p.2 else p.2)) = flatStrip rev p := by
  cases rev <;> apply mk_ext <;> simp [slabDiamond,composeIsotopies,recenter,rotation,rotate,ca,cb,flatStrip,mkR3] <;> ring

theorem slabDiamond_line (R P : ℝ) (rev : Bool) (t : ℝ) (p q : R3) (u : ℝ) :
    (slabDiamond R P rev).H t (AffineMap.lineMap p q u) =
      AffineMap.lineMap ((slabDiamond R P rev).H t p) ((slabDiamond R P rev).H t q) u := by
  simp only [AffineMap.lineMap_apply_module]
  apply mk_ext <;> simp [slabDiamond,composeIsotopies,recenter,rotation,rotate,mkR3] <;> ring

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm
