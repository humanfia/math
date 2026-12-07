import Submission.Obl.Piccirillo__localizeTopAmbientEndpoint.Boundary
import Submission.Obl.Piccirillo__nestedBallAnnulusChart
import Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy

noncomputable section

open Function Set Metric LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__localizeTopAmbientEndpoint

/-- Mark the concentric round shell by applying the supplied sphere isotopy to each
angular slice. Radius is strictly increasing, so the chart has exactly the desired range. -/
def roundChart {r R : ℝ} {b : S ≃ₜ S} (hr : 0 < r) (hrR : r < R)
    (A : ContinuousMap.HomotopyWith (ContinuousMap.id S) ⟨b, b.continuous⟩
      (fun f => Bijective f)) : ShellChart r R b := by
  let radius (t : unitInterval) := r + (t : ℝ) * (R - r)
  have hgap := sub_pos.mpr hrR
  have hlower (t : unitInterval) : r ≤ radius t := le_add_of_nonneg_right (mul_nonneg t.2.1 hgap.le)
  have hupper (t : unitInterval) : radius t ≤ R := by
    dsimp [radius]
    linarith [mul_le_mul_of_nonneg_right t.2.2 hgap.le]
  let P (z : unitInterval × S) : R3 := radius z.1 • (A z : R3)
  have hnorm (z : unitInterval × S) : ‖P z‖ = radius z.1 :=
    norm_radial (hr.le.trans (hlower z.1)) (A z)
  have hbij (t : unitInterval) : Bijective (fun u => A (t, u)) := A.prop' t
  refine {
    inner := Homeomorph.refl R3
    nested := by simpa using (closedBall_subset_ball hrR : closedBall (0 : R3) r ⊆ ball 0 R)
    shell := P
    continuous_shell := by
      dsimp [P, radius]
      fun_prop
    injective_shell := ?_
    range_shell := ?_
    at_inner := fun u => by simp [P, radius]
    at_outer := fun u => by simp [P, radius] }
  · rintro ⟨t, u⟩ ⟨t', u'⟩ heq
    have hn := (hnorm (t, u)).symm.trans ((congrArg norm heq).trans (hnorm (t', u')))
    have ht : t = t' := Subtype.ext (mul_right_cancel₀ hgap.ne' (add_left_cancel hn))
    subst t'
    have hv : A (t, u) = A (t, u') := Subtype.ext ((smul_right_inj (hr.trans_le (hlower t)).ne').mp heq)
    rw [(hbij t).injective hv]
  · change range P = closedBall 0 R \ (id '' ball 0 r)
    rw [image_id]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨mem_closedBall_zero_iff.mpr ((hnorm z).trans_le (hupper z.1)),
        fun h => (not_lt_of_ge ((hlower z.1).trans_eq (hnorm z).symm)) (mem_ball_zero_iff.mp h)⟩
    · rintro ⟨hxR, hxr⟩
      have hlo : r ≤ ‖x‖ := le_of_not_gt fun hlt => hxr (mem_ball_zero_iff.mpr hlt)
      have hhi := mem_closedBall_zero_iff.mp hxR
      let t : unitInterval := ⟨(‖x‖ - r) / (R - r), div_nonneg (sub_nonneg.mpr hlo) hgap.le,
        (div_le_one hgap).mpr (sub_le_sub_right hhi _)⟩
      have ht : radius t = ‖x‖ := by
        dsimp [radius, t]
        rw [div_mul_cancel₀ _ hgap.ne']
        ring
      obtain ⟨v, hv⟩ := exists_direction (hr.trans_le hlo) (rfl : ‖x‖ = ‖x‖)
      obtain ⟨u, hu⟩ := (hbij t).surjective v
      exact ⟨(t, u), by simpa [P, ht, hu] using hv⟩

end Submission.Obl.Piccirillo__localizeTopAmbientEndpoint

open Submission.Obl.Piccirillo__localizeTopAmbientEndpoint in
theorem Submission.Piccirillo.localizeTopAmbientEndpoint : ∀ (H : LeanEval.KnotTheory.TopAmbientIsotopy) (K : Set LeanEval.KnotTheory.R3), IsCompact K → ∃ (h : LeanEval.KnotTheory.R3 ≃ₜ LeanEval.KnotTheory.R3) (L : Set LeanEval.KnotTheory.R3), IsCompact L ∧ Set.EqOn h id Lᶜ ∧ Set.EqOn h (H.H 1) K := by
  intro H K hK
  let e : R3 ≃ₜ R3 := {
    toFun := H.H 1
    invFun := H.Hinv 1
    left_inv := H.inv_left 1
    right_inv := H.inv_right 1
    continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := H.continuous_inv.comp (continuous_const.prodMk continuous_id) }
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : R3)
  let track (z : unitInterval × R3) := H.H (z.1 : ℝ) z.2
  have htrack : Continuous track := H.continuous.comp
    (show Continuous (fun z : unitInterval × R3 => ((z.1 : ℝ), z.2)) by fun_prop)
  obtain ⟨R, hrR, hbound⟩ :=
    (((isCompact_univ (X := unitInterval)).prod (isCompact_closedBall 0 r)).image htrack).isBounded.subset_ball_lt r 0
  have hnested (t : unitInterval) : H.H (t : ℝ) '' closedBall 0 r ⊆ ball 0 R := by
    rintro _ ⟨x, hx, rfl⟩
    exact hbound ⟨(t, x), ⟨mem_univ _, hx⟩, rfl⟩
  obtain ⟨b, C, hc, hi, himg, hstart, hend⟩ := nestedBallAnnulusChart H r R hr hrR hnested
  let target : ShellChart r R b := ⟨e, hnested 1, C, hc, hi, himg, hstart, hend⟩
  obtain ⟨A⟩ := sphereIsotopyOfHomotopy b (boundaryHomotopy H target hr (fun _ => rfl))
  let source := roundChart hr hrR A
  obtain ⟨h, hchart⟩ := source.changeCharts target hr (hr.trans hrR)
  refine ⟨h, closedBall 0 R, isCompact_closedBall _ _, ?_, ?_⟩
  · intro x hx
    exact hchart (.inr (.inr ⟨x, fun hball => hx (ball_subset_closedBall hball)⟩))
  · intro x hx
    exact hchart (.inl ⟨x, hKr hx⟩)
