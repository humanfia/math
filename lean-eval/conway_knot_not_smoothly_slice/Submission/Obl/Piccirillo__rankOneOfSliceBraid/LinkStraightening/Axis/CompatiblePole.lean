-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/CompatiblePole.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.AxialGermSign
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SinglePole

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology

/-- A PL germ that fixes the local axis, with compatible orientation
witnessed by the identity germ at a second pole, extends to a homeomorphism
fixing the whole axis with arbitrarily small support at the first pole. -/
theorem supported_compatible_axial_pole (h : R3 ≃ₜ R3) (t s : ℝ) (ne : t ≠ s)
    (pl : PLAt h (axialPoint t)) (axis : ∀ᶠ d in 𝓝 t, h (axialPoint d) = axialPoint d)
    (other : ⇑h =ᶠ[𝓝 (axialPoint s)] id) {r : ℝ} (hr : 0 < r) :
    ∃ u : R3 ≃ₜ R3, SupportedIn u (ball (axialPoint t) r) ∧
      EqOn u id (range axialPoint) ∧ ⇑u =ᶠ[𝓝 (axialPoint t)] h := by
  let a := axialPoint t
  let b := axialPoint s
  have ab : a ≠ b := fun e => ne (congrArg (fun x : R3 => x 1) e)
  let d := min r (dist b a)
  have hd : 0 < d := lt_min hr (dist_pos.mpr ab.symm)
  obtain ⟨A,W,lA,sW,lW,near⟩ := factor_axial_pole h t pl axis hd
  let k := W.symm.trans h
  have inv : W.symm a = a := W.symm_apply_eq.mpr (lW (mem_range_self t)).symm
  have ct : Tendsto W.symm (𝓝 a) (𝓝 a) := by simpa only [inv] using W.symm.continuous.tendsto a
  have ka : ⇑k =ᶠ[𝓝 a] A := by
    filter_upwards [ct.eventually near] with x hx
    change h (W.symm x) = A x
    exact hx.trans (congrArg A (W.apply_symm_apply x))
  have away : b ∉ ball a d := fun hb => (not_lt_of_ge (min_le_right ..)) (mem_ball.mp hb)
  have kb : ⇑k =ᶠ[𝓝 b] id := by
    filter_upwards [sW.eq_near away,other] with x hx he
    have wx : W.symm x = x := W.symm_apply_eq.mpr hx.symm
    change h (W.symm x) = x
    rwa [wx]
  have positive := positive_axial_affine_germ a b ab k A (lA (mem_range_self t)) (lA (mem_range_self s)) ka kb
  obtain ⟨V,sV,lV,eq⟩ := supported_axial_affine A lA positive t hr
  have wa : W a = a := lW (mem_range_self t)
  have tw : Tendsto W (𝓝 a) (𝓝 a) := by simpa only [wa] using W.continuous.tendsto a
  refine ⟨W.trans V,(sW.mono (ball_subset_ball (min_le_left ..))).trans sV,?_,?_⟩
  · intro x hx
    exact (congrArg V (lW hx)).trans (lV hx)
  · filter_upwards [near,eq.comp_tendsto tw] with x hx he using he.trans hx.symm

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
