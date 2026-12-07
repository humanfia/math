-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/SupportedFrame.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.AxisFrames
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.Subdivision
import Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm.Displacement

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter LeanEval.KnotTheory
open scoped NNReal Topology ContDiff

/-- Realize a positive linear map near the origin by a compactly supported
homeomorphism fixing every point on its prescribed fixed line. -/
theorem supported_fixed_vector_frame (v : R3) (nv : v ≠ 0) (B : R3 ≃ₗ[ℝ] R3)
    (bv : B v = v) (positive : 0 < B.toLinearMap.det) :
    ∃ G : R3 ≃ₜ R3, SupportedIn G univ ∧ (∀ t : ℝ, G (t • v) = t • v) ∧
      ⇑G =ᶠ[𝓝 0] B := by
  obtain ⟨C,cc,start,stop,fixed⟩ := fixed_vector_frame_path v nv B bv positive
  let R (t s : unitInterval) := ∃ G : R3 ≃ₜ R3, SupportedIn G univ ∧
    (∀ a : ℝ, G (a • v) = a • v) ∧ ∀ᶠ x in 𝓝 (0:R3), G (C t x) = C s x
  let _ : Std.Symm R := ⟨by
    intro t s h
    obtain ⟨G,⟨K,cK,sub,off⟩,line,near⟩ := h
    exact ⟨G.symm,⟨K,cK,sub,fun x hx => G.symm_apply_eq.mpr (off hx).symm⟩,
      fun a => G.symm_apply_eq.mpr (line a).symm,near.mono fun x hx => G.symm_apply_eq.mpr hx.symm⟩⟩
  have trans : IsTrans unitInterval R := ⟨by
    rintro t s u ⟨G,gk,gl,ge⟩ ⟨H,hk,hl,he⟩
    refine ⟨G.trans H,gk.trans hk,fun a => (congrArg H (gl a)).trans (hl a),?_⟩
    filter_upwards [ge,he] with x hx hy using (congrArg H hx).trans hy⟩
  let b : ContDiffBump (0:R3) := ⟨1/2,1,by norm_num,by norm_num⟩
  let p (x : R3) := b x • x
  have smooth : ContDiff ℝ 1 p := b.contDiff.smul contDiff_id
  have compact : HasCompactSupport p := b.hasCompactSupport.smul_right (f' := id)
  obtain ⟨L,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport compact smooth one_ne_zero
  have near (t : unitInterval) : ∀ᶠ s in 𝓝 t, R t s := by
    let D (s : unitInterval) : R3 →L[ℝ] R3 :=
      ((C s).toLinearMap - (C t).toLinearMap).toContinuousLinearMap.comp
        (C t).symm.toLinearMap.toContinuousLinearMap
    have eval (s : unitInterval) (y : R3) : D s y = C s ((C t).symm y) - C t ((C t).symm y) := rfl
    have cd : Continuous D := continuous_clm_apply.mpr fun y =>
      (cc.comp (continuous_id.prodMk continuous_const)).sub continuous_const
    have zero : D t = 0 := ContinuousLinearMap.ext fun y => sub_self _
    have small : ∀ᶠ s in 𝓝 t, ‖D s‖ * (L:ℝ) < 1/2 :=
      (cd.norm.mul continuous_const).continuousAt
        (Iio_mem_nhds (show ‖D t‖ * (L:ℝ) < 1/2 by simp [zero]))
    filter_upwards [small] with s hs
    have ld : LipschitzWith (1/2 : ℝ≥0) (fun x => D s (p x)) :=
      ((D s).lipschitzWith.comp lip).weaken (by exact_mod_cast hs.le)
    obtain ⟨G,g⟩ := Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm.homeomorph_of_displacement _ ld
    have dv : D s v = 0 := by rw [eval,show (C t).symm v = v from (C t).symm_apply_eq.mpr (fixed t).symm,fixed s,fixed t,sub_self]
    refine ⟨G,⟨closedBall 0 1,isCompact_closedBall ..,subset_univ _,?_⟩,?_,?_⟩
    · intro x hx
      have far : 1 ≤ dist x (0:R3) := (lt_of_not_ge (fun e => hx (mem_closedBall.mpr e))).le
      rw [g,show p x = 0 by simp [p,b.zero_of_le_dist far],map_zero,add_zero,id_eq]
    · intro a
      rw [g,show p (a • v) = b (a • v) • a • v from rfl,map_smul,map_smul,dv,smul_zero,smul_zero,add_zero]
    · have ct : Tendsto (C t) (𝓝 0) (𝓝 0) := by
        have c : Continuous (fun x : R3 => C t x) := cc.comp (continuous_const.prodMk continuous_id)
        simpa only [map_zero] using c.tendsto 0
      filter_upwards [b.eventuallyEq_one.comp_tendsto ct] with x hx
      have hbx : b (C t x) = 1 := hx
      rw [g,show p (C t x) = C t x by simp only [p,hbx,one_smul],eval,(C t).symm_apply_apply]
      abel
  obtain ⟨G,sG,line,ge⟩ := PreconnectedSpace.induction₂ R near trans 0 1
  exact ⟨G,sG,line,ge.mono fun x hx => (congrArg G (start x)).symm.trans (hx.trans (stop x))⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
