-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/Clipping.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.SmoothApproximation

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology NNReal
open Submission.Obl.Piccirillo__collarTriangulatedRegion

noncomputable section

abbrev cubeCoordinates := EuclideanSpace.equiv (Fin 3) ℝ
abbrev Cube := Fin 3 → ℝ

/-- Truncate each coordinate to the indicated interval. -/
def cubeClip (p : ℝ × Cube) : Cube := fun i => max (-p.1) (min p.1 (p.2 i))

theorem cubeClip_lipschitz : LipschitzWith 1 cubeClip := by
  have hr : LipschitzWith 1 (fun p : ℝ × Cube => p.1) := LipschitzWith.prod_fst
  have hi (i : Fin 3) : LipschitzWith 1 (fun p : ℝ × Cube => p.2 i) :=
    LipschitzWith.mk_one (fun x y => (dist_le_pi_dist x.2 y.2 i).trans (max_le_iff.mp le_rfl).2)
  apply LipschitzWith.mk_one
  intro x y
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  have h : LipschitzWith 1 (fun p : ℝ × Cube => max (-p.1) (min p.1 (p.2 i))) := by
    simpa only [max_self, Pi.neg_apply] using! hr.neg.max (hr.min (hi i))
  simpa only [cubeClip, NNReal.coe_one, one_mul] using! h.dist_le_mul x y

theorem norm_cubeClip_le {r : ℝ} (hr : 0 ≤ r) (z : Cube) : ‖cubeClip (r,z)‖ ≤ r := by
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  apply abs_le.mpr
  exact ⟨le_max_left .., max_le (neg_le_self hr) (min_le_left ..)⟩

theorem cubeClip_eq {r : ℝ} {z : Cube} (h : ‖z‖ ≤ r) : cubeClip (r,z) = z := by
  funext i
  have hi := abs_le.mp ((norm_le_pi_norm z i).trans h)
  exact (congrArg (max (-r)) (min_eq_right hi.2)).trans (max_eq_right hi.1)

@[simp] theorem cubeClip_zero (z : Cube) : cubeClip (0,z) = 0 :=
  norm_le_zero_iff.mp (norm_cubeClip_le le_rfl z)

/-- An ambient displacement using a PL operation in the source and target.
The width is nonnegative at every point where it is used for a bound. -/
def clippedError (width : R3 → ℝ) (e : R3 → R3) (x : R3) : R3 :=
  cubeCoordinates.symm (cubeClip (width x, cubeCoordinates (e x)))

theorem clippedError_formulas {w : R3 → ℝ} {f : R3 → R3} (hw : Formulas w) (hf : Formulas f) :
    Formulas (clippedError w f) := by
  apply formulas_coordinates
  intro i
  have hi := (Formulas.affine (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).toLinearMap.toAffineMap).comp hf
  have hn := ((Formulas.const 0).sub hw)
  change Formulas (fun x => max (-w x) (min (w x) (f x i)))
  simpa only [zero_sub, Function.comp_apply] using! hn.max (hw.min hi)

theorem clippedError_continuous {w : R3 → ℝ} {f : R3 → R3} (hw : Continuous w)
    (hf : Continuous f) : Continuous (clippedError w f) :=
  cubeCoordinates.symm.continuous.comp (cubeClip_lipschitz.continuous.comp
    (hw.prodMk (cubeCoordinates.continuous.comp hf)))

theorem clippedError_zero {w : R3 → ℝ} (f : R3 → R3) {x : R3} (h : w x = 0) :
    clippedError w f x = 0 := by simp [clippedError, h]

theorem clippedError_eq {w : R3 → ℝ} {f : R3 → R3} {x : R3} (h : ‖cubeCoordinates (f x)‖ ≤ w x) :
    clippedError w f x = f x := by simp [clippedError, cubeClip_eq h]

theorem clippedError_bound {w : R3 → ℝ} (f : R3 → R3) {x : R3} (h : 0 ≤ w x) :
    ‖clippedError w f x‖ ≤ ‖cubeCoordinates.symm.toContinuousLinearMap‖ * w x :=
  (cubeCoordinates.symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_cubeClip_le h _) (norm_nonneg _))

theorem clippedError_lipschitz {w : R3 → ℝ} {f : R3 → R3} {B : Set R3} {k l : ℝ≥0}
    (hw : LipschitzWith l w) (hf : LipschitzOnWith k f B) :
    LipschitzOnWith (‖cubeCoordinates.symm.toContinuousLinearMap‖₊ *
      max l (‖cubeCoordinates.toContinuousLinearMap‖₊ * k)) (clippedError w f) B := by
  simpa only [clippedError, Function.comp_def, one_mul] using! cubeCoordinates.symm.toContinuousLinearMap.lipschitzWith.comp_lipschitzOnWith
    (cubeClip_lipschitz.comp_lipschitzOnWith
      (hw.lipschitzOnWith.prodMk (cubeCoordinates.toContinuousLinearMap.lipschitzWith.comp_lipschitzOnWith hf)))

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
