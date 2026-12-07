-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Geometry/ShearPL.lean.
-- Adapted from this LOT tree, o030 at 508f422, Submission/Obl/Piccirillo__bandsOfPlanarRibbon/ShearPL.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Geometry.PolyhedralSaddles
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Geometry.PolygonalPieces

/-! The ambient shear used for the band rectangles preserves polygonality
on every exterior segment, even where the support of two formulas meets. -/

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.PolyhedralWindows

open Set Function LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.BraidSaddleMoves (coordinates)
open Submission.Lib.BraidSaddleMoves.SaddleBox (mk_ext)
open Submission.Obl.Piccirillo__rectangularLinkOfGridReading (HasPieces pieces_affine)
noncomputable section

private theorem cst (v : ℝ) : HasPieces (fun _ : R3 => v) :=
  pieces_affine (AffineMap.const ℝ R3 v)

private theorem coord (j : Fin 3) : HasPieces (fun x : R3 => x j) :=
  pieces_affine (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).toLinearMap.toAffineMap

private theorem scale {f : R3 → ℝ} (c : ℝ) (hf : HasPieces f) :
    HasPieces (fun x => c*f x) :=
  hf.postcomp (c • AffineMap.id ℝ ℝ)

private theorem sub {f g : R3 → ℝ} (hf : HasPieces f) (hg : HasPieces g) :
    HasPieces (fun x => f x-g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (scale (-1) hg)

private theorem choose {f g h : R3 → ℝ} (hf : HasPieces f) (hg : HasPieces g)
    (select : ∀ x, h x = f x ∨ h x = g x) : HasPieces h := by
  classical
  obtain ⟨A,a⟩ := hf
  obtain ⟨B,b⟩ := hg
  refine ⟨A ∪ B,fun x => ?_⟩
  rcases select x with eq | eq
  · obtain ⟨L,mem,e⟩ := a x
    exact ⟨L,Finset.mem_union_left _ mem,eq.trans e⟩
  · obtain ⟨L,mem,e⟩ := b x
    exact ⟨L,Finset.mem_union_right _ mem,eq.trans e⟩

private theorem maximum {f g : R3 → ℝ} (hf : HasPieces f) (hg : HasPieces g) :
    HasPieces (fun x => max (f x) (g x)) := choose hf hg (fun _ => max_choice ..)

private theorem minimum {f g : R3 → ℝ} (hf : HasPieces f) (hg : HasPieces g) :
    HasPieces (fun x => min (f x) (g x)) := choose hf hg (fun _ => min_choice ..)

private theorem absolute {f : R3 → ℝ} (hf : HasPieces f) : HasPieces (fun x => |f x|) := by
  simpa only [abs_eq_max_neg,neg_one_mul] using maximum hf (scale (-1) hf)

private theorem half {f : R3 → ℝ} (hf : HasPieces f) : HasPieces (fun x => f x/2) := by
  simpa only [div_eq_inv_mul] using scale (2:ℝ)⁻¹ hf

private theorem local_pieces (i : ℕ) : HasPieces (fun x : R3 => localBend i (x 0) (x 2)) := by
  let U := fun x : R3 => 2*(x 0-radius i)-1
  let V := fun x : R3 => 2*x 2-1
  have hu : HasPieces U := sub (scale 2 (sub (coord 0) (cst (radius i)))) (cst 1)
  have hv : HasPieces V := sub (scale 2 (coord 2)) (cst 1)
  have hs : HasPieces (fun x => saddle (U x) (V x)) :=
    half (sub (absolute (hu.add hv)) (absolute (sub hu hv)))
  have hb : HasPieces (fun x => bend i (U x) (V x)) :=
    half ((scale (2*radius i+1) hs).add hv)
  let bound := fun x => (radius i+2)*max 0 (min 1 (2-|U x|))
  have hcap : HasPieces bound :=
    scale (radius i+2) (maximum (cst 0) (minimum (cst 1) (sub (cst 2) (absolute hu))))
  have negcap : HasPieces (fun x => -bound x) := by simpa only [neg_one_mul] using scale (-1) hcap
  exact maximum negcap (minimum hcap hb)

theorem shear_pieces (n : ℕ) (s : ℝ) : HasPieces ((shear n).H s) := by
  have h : HasPieces (fun x : R3 => totalBend n (x 0) (x 2)) :=
    HasPieces.sum Finset.univ (fun (i : Fin n) _ => local_pieces i)
  let axis := mkR3 0 1 0
  let L := ((ContinuousLinearMap.id ℝ ℝ).smulRight axis).toLinearMap.toAffineMap
  have p := (pieces_affine (AffineMap.id ℝ R3)).add ((scale (-s) h).postcomp L)
  convert p using 1
  funext x
  rw [shear_apply]
  change _ = x + (-s*totalBend n (x 0) (x 2)) • axis
  apply mk_ext <;> simp [axis,coordinates,sub_eq_add_neg]

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.PolyhedralWindows
