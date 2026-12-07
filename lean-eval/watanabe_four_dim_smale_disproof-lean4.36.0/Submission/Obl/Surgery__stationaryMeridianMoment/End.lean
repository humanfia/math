import Submission.Obl.Surgery__stationaryMeridianMoment.Readouts

/-! The calibrated integrand has the two flattened tunnel readouts and a
compressed point direction that depends only on the spatial coordinates. -/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.End

open Submission.Lib.SurgeryVertex Coordinates Readouts MeridianForm Area.StaticVertexFields
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.Prism
open MeasureTheory
open scoped ContDiff
noncomputable section

variable (S : Stationary) (F : S.Flags)

def a (x : Local 4) := circle (tunnels S F (pagePoint x)).2
def b (x : Local 4) := circle (tunnels S F (pagePoint x)).1
def v (x : Local 4) := vec3 (Cap.direction (scale S) (pagePoint x).2)
def fields := read (a S F) (b S F) (v S)

def density (x : Local 4) := rowDet ![pullCircle (a S F) x,pullCircle (b S F) x,
    pullSphere (v S) x 0,pullSphere (v S) x 1]

theorem regular {x : Local 4} (hx : x ∈ domain S) :
    ContDiffAt ℝ ∞ (a S F) x ∧ ContDiffAt ℝ ∞ (b S F) x ∧ ContDiffAt ℝ ∞ (v S) x := by
  have h := tunnels_ne S F (p := pagePoint x) hx
  have hs := (tunnels_smooth S F).comp smooth_page
  have hp : (pagePoint x).2 ≠ 0 := norm_pos_iff.mp
    ((half_pos S.push.positive).trans_le (show S.push.r/2 ≤ ‖(pagePoint x).2‖ from hx.2 .mark))
  have hd : ContDiffAt ℝ ∞ ((Cap.direction (scale S)) ∘ (fun x ↦ (pagePoint x).2)) x :=
    (Cap.smooth_direction (v := (pagePoint x).2) (scale_pos S) hp).comp x smooth_page.snd.contDiffAt
  exact ⟨(smooth_circle h.2).comp x hs.snd.contDiffAt, (smooth_circle h.1).comp x hs.fst.contDiffAt,
    vec3.contDiff.contDiffAt.comp x hd⟩

theorem frame_eq {n : ℕ} (i : Fin n) : Submission.Lib.CubicalGraphStokes.coordinateFrame i =
    Pi.basisFun ℝ (Fin n) i := by
  simpa [Submission.Lib.CubicalGraphStokes.coordinateFrame, Pi.basisFun_apply]

theorem value {x : Local 4} (hx : x ∈ domain S) : Box.value (fields S F) x = density S F x := by
  obtain ⟨ha,hb,hv⟩ := regular S F hx
  rw [Box.value, fields, pull_rows (a := a S F) (b := b S F) (v := v S) (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp))
    (hv.differentiableAt (by simp)), wedge_apply]
  simp only [frame_eq, density, rowDet]

end
end Submission.Obl.Surgery__stationaryMeridianMoment.End
