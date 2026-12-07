import Submission.Obl.Configuration__poweredAngularComparison.FacePin

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Set Filter Topology NormedSpace
open Submission.Lib TetrahedronIntegral AngularPairBoundary DiskGraphCalculus CubicalGraphStokes GraphCutoffFlux
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff

noncomputable section

theorem pin_frame (k : Fin 16) (j : Fin 18) : pinMap k (coordinateFrame ((k.natAdd 3).succAbove j)) =
    coordinateFrame ((k.natAdd 3).succAbove j) := by
  ext i
  change pin k _ i = _
  rw [pin_apply]
  split_ifs with h
  · subst i
    simp [coordinateFrame]
  · rfl

private theorem coeff_pin (k : Fin 16) (A : Z [⋀^Fin 18]→L[ℝ] ℝ) (h : A.compContinuousLinearMap (pinMap k) = 0) :
    A ((k.natAdd 3).removeNth coordinateFrame) = 0 := by
  have H := congrArg (fun α : Z [⋀^Fin 18]→L[ℝ] ℝ ↦ α ((k.natAdd 3).removeNth coordinateFrame)) h
  change A (fun j ↦ pinMap k (coordinateFrame ((k.natAdd 3).succAbove j))) = 0 at H
  change A (fun j ↦ coordinateFrame ((k.natAdd 3).succAbove j)) = 0
  simpa only [pin_frame] using H


private theorem wedge_pin_value (k : Fin 16) (z : Z) {F : Fin 6 → ThreeForm Z} (hz : scales z k = 0) :
    numberedEdgeWedge (n := 18) finProdFinEquiv (fun e ↦ pull (pin k) (F e) z) =
      (assemble F z).compContinuousLinearMap (pinMap k) := by
  have hd : fderiv ℝ (pin k) z = pinMap k := (pinMap k).fderiv
  have h (e : Fin 6) : pull (pin k) (F e) z = (F e z).compContinuousLinearMap (pinMap k) := by
    unfold pull
    rw [pin_fixed hz,hd]
  rw [funext h]
  unfold assemble
  apply numbered_comp

private theorem normal_of_obj (A : OrderedGapStokes.Field) (k : Fin 16) (z : Z)
    (h : (A z).compContinuousLinearMap (pinMap k) = 0) : normalCoefficients A (k.natAdd 3) z = 0 := by
  unfold normalCoefficients
  rw [coeff_pin k (A z) h,mul_zero]

theorem normalCoeff_zero {F : Fin 6 → ThreeForm Z} {k : Fin 16} {z : Z} (hz : scales z k = 0)
    (h : numberedEdgeWedge (n := 18) finProdFinEquiv (fun e ↦ pull (pin k) (F e) z) = 0) :
    normalCoefficients (n := 18) (assemble F) (k.natAdd 3) z = 0 := by
  apply normal_of_obj
  rw [← wedge_pin_value k z hz]
  exact h

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
