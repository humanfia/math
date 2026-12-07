-- Namespace-preserving proof step from o154/x0408 at e87dc52 in this LOT tree.
-- Adapted from this LOT tree, o154/x0408 at 6be9a3b, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/SmoothPoint.lean.
import Submission.Lib.CompactChartMotion
import Submission.Lib.MarkedSuperlevels.Extension
import Submission.Obl.Piccirillo__straightenTriangulatedVertexStars.TaylorCutoff

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology ContDiff NNReal
open Submission.Obl.Piccirillo__straightenTriangulatedVertexStars
  (scaledBump scaledBump_one scaledBump_contDiff eventually_lipschitz_cutoff)

/-- Extend a single smooth coordinate germ by a global diffeomorphism.
The linear part absorbs its orientation, so either orientation is allowed. -/
theorem realize_smooth_point (q : OpenPartialHomeomorph R3 R3) {c : R3} (hc : c ∈ q.source)
    (sq : ContDiffOn ℝ ∞ q q.source) (si : ContDiffOn ℝ ∞ q.symm q.target) :
    ∃ B : R3 ≃ₜ R3, ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ B.symm ∧ ⇑B =ᶠ[𝓝 c] q := by
  obtain ⟨F,sF,_,_,eq⟩ := Submission.Lib.MarkedSuperlevels.compact_germ_extension
    (isCompact_singleton (x := c)) q.open_source (singleton_subset_iff.mpr hc) sq
  have near := eq c (mem_singleton c)
  have inv : (fun x => q.symm (F x)) =ᶠ[𝓝 c] id := by
    filter_upwards [near,q.open_source.mem_nhds hc] with x hx h using hx ▸ q.left_inv h
  have dF := (sF.differentiable (by decide) c).hasFDerivAt
  have ci := si.contDiffAt (q.open_target.mem_nhds (q.map_source hc))
  have dinv := (ci.differentiableAt (by decide)).hasFDerivAt
  rw [← near.eq_of_nhds] at dinv
  have left := ((dinv.comp c dF).congr_of_eventuallyEq inv.symm).unique (hasFDerivAt_id c)
  let D := fderiv ℝ F c
  have inj : Function.Injective D := by
    intro x y he
    have h (v : R3) := DFunLike.congr_fun left v
    exact ((h x).symm.trans ((congrArg (fderiv ℝ q.symm (F c)) he).trans (h y)))
  let A := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective (f := D.toLinearMap) inj))
  let u (x : R3) := A.symm (F x-F c) + c - x
  have su : ContDiff ℝ ∞ u := ((A.symm.contDiff.comp (sF.sub contDiff_const)).add contDiff_const).sub contDiff_id
  have comp : A.symm.toContinuousLinearMap.comp D = ContinuousLinearMap.id ℝ R3 :=
    ContinuousLinearMap.ext fun x => A.symm_apply_apply x
  have du : HasStrictFDerivAt u (0 : R3 →L[ℝ] R3) c := by
    have ds : HasStrictFDerivAt F D c := sF.contDiffAt.hasStrictFDerivAt_fderiv (by decide)
    have da := A.symm.toContinuousLinearMap.hasStrictFDerivAt.comp c (ds.sub_const (F c))
    simpa only [u,comp,sub_self,Function.comp_def,Pi.sub_def,id_eq,
      ContinuousLinearEquiv.coe_coe] using (da.add_const c).sub (hasStrictFDerivAt_id (𝕜 := ℝ) c)
  obtain ⟨r,lip,zero⟩ := ((eventually_lipschitz_cutoff (u := u) (by simp [u]) du
    (by norm_num : (0:ℝ≥0) < 1/2)).and (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  obtain ⟨e,he,se,sie⟩ := Submission.Lib.CompactChartMotion.smooth_displacement
    (by norm_num : (1/2:ℝ≥0) < 1) lip ((scaledBump_contDiff c r).smul su)
  let B := e.trans ((Homeomorph.addRight (-c)).trans (A.toHomeomorph.trans (Homeomorph.addRight (F c))))
  have act (x : R3) : B x = A (e x-c) + F c := by
    change A (e x + -c) + F c = A (e x-c) + F c
    rw [sub_eq_add_neg]
  have rev (x : R3) : B.symm x = e.symm (A.symm (x-F c) + c)  := by
    change e.symm (A.symm (x-F c) - -c) = _
    rw [sub_neg_eq_add]
  refine ⟨B,?_,?_,?_⟩
  · rw [show ⇑B = _ from funext act]
    exact (A.contDiff.comp (se.sub contDiff_const)).add contDiff_const
  · rw [show ⇑B.symm = _ from funext rev]
    exact sie.comp ((A.symm.contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const)
  filter_upwards [ball_mem_nhds c (half_pos zero),near] with x hx hn
  rw [act,he,scaledBump_one zero hx.le,one_smul]
  simp [u,hn]

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
