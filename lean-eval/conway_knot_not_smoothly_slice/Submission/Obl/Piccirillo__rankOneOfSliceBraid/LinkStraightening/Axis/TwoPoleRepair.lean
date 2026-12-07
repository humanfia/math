-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/TwoPoleRepair.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CompatiblePole
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TraceTransport

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (HasAffineFormulasAt)

private theorem orientation_choice (A J : R3 ≃ᵃ[ℝ] R3) {C : Set R3}
    (fix : EqOn J id C) (line : EqOn J id (range axialPoint)) (neg : J.linear.toLinearMap.det < 0) :
    ∃ B : R3 ≃ᵃ[ℝ] R3, EqOn B id C ∧ EqOn B id (range axialPoint) ∧
      0 < (A.trans B).linear.toLinearMap.det := by
  rcases lt_or_gt_of_ne A.linear.isUnit_det'.ne_zero with h | h
  · refine ⟨J,fix,line,?_⟩
    change 0 < (J.linear.toLinearMap.comp A.linear.toLinearMap).det
    rw [LinearMap.det_comp]
    exact mul_pos_of_neg_of_neg neg h
  · exact ⟨AffineEquiv.refl ℝ R3,fun _ _ => rfl,fun _ _ => rfl,h⟩

private theorem agrees_on_curve {u : R3 ≃ₜ R3} {U C : Set R3} (s : SupportedIn u U)
    (line : EqOn u id (range axialPoint)) (straight : C ∩ U ⊆ range axialPoint) : EqOn u id C := by
  intro x hx
  by_cases mem : x ∈ U
  · exact line (straight ⟨hx,mem⟩)
  · exact s.eq_off mem

/-- A marked planar loop admits both prescribed full PL germs when its
parametrization already agrees with them along the two local axis arcs.
The witness for the two germs is a single global homeomorphism. -/
theorem repair_two_axis_germs (g : R3 ≃ₜ R3) (J : R3 ≃ᵃ[ℝ] R3) {C : Set R3}
    (fJ : EqOn J id C) (lJ : EqOn J id (range axialPoint)) (dJ : J.linear.toLinearMap.det < 0)
    {a b ρ : ℝ} (ab : a ≠ b) (pos : 0 < ρ)
    (atA : PLAt g (axialPoint a)) (atB : PLAt g (axialPoint b))
    (la : ∀ᶠ s in 𝓝 a, g (axialPoint s) = axialPoint s)
    (lb : ∀ᶠ s in 𝓝 b, g (axialPoint s) = axialPoint s)
    (ca : C ∩ ball (axialPoint a) ρ ⊆ range axialPoint)
    (cb : C ∩ ball (axialPoint b) ρ ⊆ range axialPoint) :
    ∃ v : R3 ≃ₜ R3, EqOn v id C ∧ ⇑v =ᶠ[𝓝 (axialPoint a)] g ∧ ⇑v =ᶠ[𝓝 (axialPoint b)] g := by
  let p := axialPoint a
  let q := axialPoint b
  have pq : p ≠ q := fun eq => ab (congrArg (fun x : R3 => x 1) eq)
  let r := min ρ (dist p q)
  have hr : 0 < r := lt_min pos (dist_pos.mpr pq)
  have rle : r ≤ ρ := min_le_left .. 
  have outA : p ∉ ball q r := fun h => (min_le_right ρ (dist p q)).not_gt h
  have outB : q ∉ ball p r := fun h => (min_le_right ρ (dist p q)).not_gt ((dist_comm p q).trans_lt (mem_ball.mp h))
  obtain ⟨A,u,lA,su,lu,au⟩ := factor_axial_pole g a atA la hr
  obtain ⟨B,fB,lB,dB⟩ := orientation_choice A J fJ lJ dJ
  have lD : EqOn (A.trans B) id (range axialPoint) := fun x hx =>
    (congrArg B (lA hx)).trans (lB hx)
  obtain ⟨v,sv,lv,ev⟩ := supported_axial_affine (A.trans B) lD dB a hr
  let W := u.trans v
  have lW : EqOn W id (range axialPoint) := fun x hx => (congrArg v (lu hx)).trans (lv hx)
  have sW := su.trans sv
  have swC := agrees_on_curve (sW.mono (ball_subset_ball rle)) lW ca
  let H := B.toContinuousAffineEquiv.toHomeomorph
  let k := g.trans H
  have up : u p = p := lu (mem_range_self a)
  have tu : Tendsto u (𝓝 p) (𝓝 p) := by simpa only [up] using u.continuous.tendsto p
  have atp : ⇑W =ᶠ[𝓝 p] k := by
    filter_upwards [ev.comp_tendsto tu,au] with x hx gx
    exact hx.trans (congrArg B gx).symm
  let j := W.symm.trans k
  have wp : W.symm p = p := W.symm_apply_eq.mpr (lW (mem_range_self a)).symm
  have tj : Tendsto W.symm (𝓝 p) (𝓝 p) := by simpa only [wp] using W.symm.continuous.tendsto p
  have jp : ⇑j =ᶠ[𝓝 p] id := by
    filter_upwards [atp.comp_tendsto tj] with x hx
    exact hx.symm.trans (W.apply_symm_apply x)
  have jq : ⇑j =ᶠ[𝓝 q] k := by
    filter_upwards [sW.eq_near outB] with x hx
    exact congrArg k (W.symm_apply_eq.mpr hx.symm)
  have lbk : ∀ᶠ s in 𝓝 b, k (axialPoint s) = axialPoint s := by
    filter_upwards [lb] with s hs using (congrArg B hs).trans (lB (mem_range_self s))
  have lbj : ∀ᶠ s in 𝓝 b, j (axialPoint s) = axialPoint s := by
    filter_upwards [lbk] with s hs
    have eq : W.symm (axialPoint s) = axialPoint s := W.symm_apply_eq.mpr (lW (mem_range_self s)).symm
    exact (congrArg k eq).trans hs
  have regK : PLAt k q := (affine_PLAt B _).comp atB g.continuous.continuousAt
  obtain ⟨w,sw,lw,atw⟩ := supported_compatible_axial_pole j b a ab.symm (regK.congr jq) lbj jp hr
  have cw := agrees_on_curve (sw.mono (ball_subset_ball rle)) lw cb
  let total := W.trans (w.trans H.symm)
  refine ⟨total,fun x hx => ?_,?_,?_⟩
  · apply H.symm_apply_eq.mpr
    change w (W x) = B x
    rw [swC hx,id_eq,cw hx,id_eq,fB hx,id_eq]
  · have wpp : W p = p := lW (mem_range_self a)
    have TW : Tendsto W (𝓝 p) (𝓝 p) := by simpa only [wpp] using W.continuous.tendsto p
    filter_upwards [atp,(sw.eq_near outA).comp_tendsto TW] with x hw hx
    exact H.symm_apply_eq.mpr (hx.trans hw)
  · filter_upwards [sW.eq_near outB,atw.trans jq] with x hx hw
    apply H.symm_apply_eq.mpr
    change w (W x) = k x
    rw [hx,id_eq,hw]

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
