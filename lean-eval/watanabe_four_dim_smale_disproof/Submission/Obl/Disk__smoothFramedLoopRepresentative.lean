import Mathlib
import Submission.Lib.TetrahedronIntegral
import Submission.Obl.Disk__smoothFramedLoopRepresentative.Coordinates

/-!
# Smooth representatives of framed disk loops

Interpolate both the displacement and the residual frame field to their
finite smooth approximations. Adding back the reference frame along the
interpolation enforces the derivative condition on the top face.
-/

namespace Submission.Obl.Disk__smoothFramedLoopRepresentative

noncomputable section

open Set Function Filter Topology
open scoped ContDiff unitInterval Manifold
open Submission.Lib Submission.Lib.TetrahedronIntegral

/-- Assemble a family of framed disks from its two coordinates. -/
def framedFamily {P : Type*} [TopologicalSpace P]
    (d : C(P, DiskDisplacement)) (R : C(P × FrameDomain, MatrixSpace))
    (hd : ∀ b, d b ∈ diffeoDisplacements)
    (hc : ∀ b, ∃ r < (1 : ℝ), ∀ x, r < ‖x‖ → d b x = 0)
    (hinv : ∀ z : P × FrameDomain,
      Bijective ⇑(referenceFrame (d z.1) z.2.1 z.2.2 + R z : MatrixSpace))
    (h0 : ∀ b x, R (b, 0, x) = 0) (h1 : ∀ b x, R (b, 1, x) = 0)
    (hb : ∀ b (s : I) (x : DiskPoint), ‖(x : E)‖ = 1 → R (b, s, x) = 0) :
    C(P, FramedDisk.Space 4) := by
  have hm (b : P) : ∃ e : E ≃ₘ[ℝ] E, ∀ x, e x = x + d b x := by
    obtain ⟨k, hk⟩ := hd b
    exact hk ▸ k.property
  let motion : C(P, FramedDisk.Collared 4) :=
    ⟨fun b ↦ ⟨⟨d b, hm b⟩, hc b⟩, (d.continuous.subtype_mk _).subtype_mk _⟩
  let fields : C(P × FrameDomain, FramedDisk.Frame 4) :=
    ⟨fun z ↦ ⟨referenceFrame (d z.1) z.2.1 z.2.2 + R z, hinv z⟩,
      ((continuous_referenceFrame (d.continuous.comp continuous_fst) continuous_snd.fst.subtype_val
        continuous_snd.snd.subtype_val).add R.continuous).subtype_mk _⟩
  refine ⟨fun b ↦ ⟨(motion b, fields.curry b), ?_⟩, ?_⟩
  · refine ⟨fun x ↦ Subtype.ext ?_, fun x ↦ ?_, fun s x hx ↦ Subtype.ext ?_⟩
    · change referenceFrame (d b) 0 x + R (b, 0, x) = ContinuousLinearMap.id ℝ E
      rw [referenceFrame, zero_smul ℝ (A := MatrixSpace), add_zero, h0, add_zero]
    · change referenceFrame (d b) 1 x + R (b, 1, x) = _
      rw [h1, add_zero]
      exact referenceFrame_top (motion b).val x
    · obtain ⟨r, hr, hu⟩ := hc b
      change referenceFrame (d b) s x + R (b, s, x) = ContinuousLinearMap.id ℝ E
      rw [referenceFrame, spatialDeriv_zero_outside _ hu (hx ▸ hr),
        smul_zero (A := MatrixSpace) (s : ℝ), hb b s x hx, add_zero, add_zero]
  · exact (motion.continuous.prodMk fields.curry.continuous).subtype_mk _

private theorem framed_ext {a b : FramedDisk.Space 4}
    (hm : a.val.1.val.val = b.val.1.val.val)
    (hf : ∀ z : FrameDomain, (a.val.2 z).val = (b.val.2 z).val) : a = b :=
  Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext hm)) (ContinuousMap.ext fun z ↦ Subtype.ext (hf z)))

theorem smoothHomotopic (p : FramedLoop) : ∃ l : SmoothLoop, p.Homotopic l.path := by
  obtain ⟨W, hW, cv, ε, hε, hD, hGL⟩ := uniformTolerance p
  obtain ⟨g, hg, hgs, hg0, hgw, r, hr, hrg⟩ := approximateMotion (displacement p)
    (continuous_displacement p) (fun t ↦ (p t).val.1.property) hW cv
  obtain ⟨f, hfs, hf0, hfe, r', hr', hrf⟩ := approximateResidual (residual p)
    (continuous_residual p) (residual_boundary p) hε
  let d : C(I × I, DiskDisplacement) := {
    toFun b := displacement p b.2 + (b.1 : ℝ) • (g b.2 - displacement p b.2)
    continuous_toFun := ((continuous_displacement p).comp continuous_snd).add
      (continuous_fst.subtype_val.smul ((hg.comp continuous_snd.subtype_val).sub
        ((continuous_displacement p).comp continuous_snd))) }
  have dv (b : I × I) : (b.1 : ℝ) • (g b.2 - displacement p b.2) ∈ W :=
    cv.smul_mem_of_zero_mem (mem_of_mem_nhds hW) (hgw b.2) b.1.property
  have dc (b : I × I) : ∃ c < (1 : ℝ), ∀ x, c < ‖x‖ → d b x = 0 := by
    obtain ⟨c, hc, hu⟩ := (p b.2).val.1.property
    refine ⟨max r c, max_lt hr hc, fun x hx ↦ ?_⟩
    change displacement p b.2 x + (b.1 : ℝ) • (g b.2 x - displacement p b.2 x) = 0
    rw [show displacement p b.2 x = 0 from hu x ((le_max_right _ _).trans_lt hx),
      hrg _ _ ((le_max_left _ _).trans_lt hx), sub_self, smul_zero, add_zero]
  let param (y : (I × I) × FrameDomain) : Parameters := (y.1.2, y.2)
  have hparam : Continuous param := continuous_fst.snd.prodMk continuous_snd
  let R : C((I × I) × FrameDomain, MatrixSpace) := {
    toFun y := residual p (param y) + (y.1.1 : ℝ) • (f (chartPoint (param y)) - residual p (param y))
    continuous_toFun := ((continuous_residual p).comp hparam).add
      (continuous_fst.fst.subtype_val.smul ((hfs.continuous.comp (continuous_chartPoint.comp hparam)).sub
        ((continuous_residual p).comp hparam))) }
  have Rzero (y : (I × I) × FrameDomain) (hy : residual p (param y) = 0) : R y = 0 := by
    change residual p (param y) + (y.1.1 : ℝ) • (f (chartPoint (param y)) - residual p (param y)) = 0
    rw [hf0 _ hy, hy, sub_self, smul_zero (A := MatrixSpace) (y.1.1 : ℝ), add_zero]
  have hinv (y : (I × I) × FrameDomain) :
      Bijective ⇑(referenceFrame (d y.1) y.2.1 y.2.2 + R y : MatrixSpace) := by
    apply hGL (param y) _ (dv y.1)
    have hball : f (chartPoint (param y)) - residual p (param y) ∈ Metric.ball 0 ε := by
      simpa only [Metric.mem_ball, dist_zero_right] using hfe (param y)
    have h := (convex_ball (0 : MatrixSpace) ε).smul_mem_of_zero_mem (Metric.mem_ball_self hε)
      hball y.1.1.property
    simpa only [Metric.mem_ball, dist_zero_right] using h
  let H := framedFamily d R (fun b ↦ hD b.2 _ (dv b)) dc hinv
    (fun b x ↦ Rzero (b, 0, x) (residual_bottom p b.2 x)) (fun b x ↦ Rzero (b, 1, x) (residual_top p b.2 x))
    (fun b s x hx ↦ Rzero (b, s, x) (residual_boundary p (b.2, s, x) hx))
  have d0 (t : I) : d (0, t) = displacement p t := by simp [d]
  have d1 (t : I) : d (1, t) = g t := by simp [d]
  have H0 (t : I) : H (0,t) = p t := by
    apply framed_ext (d0 t)
    intro z
    change referenceFrame (d (0, t)) z.1 z.2 + R ((0, t), z) = originalFrame p (t, z)
    simp only [d0, R, ContinuousMap.coe_mk, Set.Icc.coe_zero, zero_smul ℝ (A := MatrixSpace),
      add_zero, param, residual, add_sub_cancel]
  have fixed (v t : I) (ht : p t = FramedDisk.basepoint 4) : H (v,t) = FramedDisk.basepoint 4 := by
    have hu := displacement_at_base p ht
    have hd : d (v,t) = 0 := by simp [d, hg0 t hu, hu]
    apply framed_ext hd
    intro z
    change referenceFrame (d (v, t)) z.1 z.2 + R ((v,t), z) = ContinuousLinearMap.id ℝ E
    rw [Rzero ((v, t), z) (residual_at_base p ht z), add_zero, hd, referenceFrame, map_zero]
    change ContinuousLinearMap.id ℝ E + (z.1 : ℝ) • (0 : MatrixSpace) = _
    rw [smul_zero (A := MatrixSpace) (z.1 : ℝ), add_zero]
  let q : FramedLoop := ⟨⟨fun t ↦ H (1,t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fixed 1 0 p.source, fixed 1 1 p.target⟩
  have hom : p.Homotopic q := by
    refine ⟨⟨⟨H, H0, fun _ ↦ rfl⟩, ?_⟩⟩
    intro v t ht
    rcases (show t = 0 ∨ t = 1 from ht) with rfl | rfl
    · exact (fixed v 0 p.source).trans p.source.symm
    · exact (fixed v 1 p.target).trans p.target.symm
  let l : SmoothLoop := {
    path := q
    motion := fun z ↦ z.2 + g z.1 z.2
    frame := fun z ↦ referenceFrame (g z.1.2) z.1.1 z.2 + f z
    smooth_motion := contDiff_snd.add hgs
    smooth_frame := (smooth_referenceFrame hgs).add hfs
    motion_eq := by
      intro t x
      change x + g t x = x + d (1,t) x
      rw [d1]
    frame_eq := by
      intro s t x
      change referenceFrame (g t) s x + f (chartPoint (t,s,x)) =
        referenceFrame (d (1,t)) s x + R ((1,t),s,x)
      simp only [d1, R, ContinuousMap.coe_mk, Set.Icc.coe_one, one_smul ℝ, param, add_sub_cancel]
    collar := by
      refine ⟨max r r', max_lt hr hr', fun a _ x hx ↦ ?_⟩
      have hgr := (le_max_left r r').trans_lt hx
      have hfr := (le_max_right r r').trans_lt hx
      simp only [hrg _ _ hgr, add_zero, referenceFrame, spatialDeriv_zero_outside _ (hrg _) hgr,
        smul_zero (A := MatrixSpace) a.1, hrf _ _ hfr, and_self] }
  exact ⟨l, hom⟩

end
end Submission.Obl.Disk__smoothFramedLoopRepresentative

theorem Submission.Disk.smoothFramedLoopRepresentative : ∀ a : Submission.Lib.TetrahedronIntegral.LoopGroup, ∃ p : Submission.Lib.TetrahedronIntegral.SmoothLoop, Submission.Lib.TetrahedronIntegral.SmoothLoop.loopClass p = a := by
  intro a
  obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath a)
  obtain ⟨l, hl⟩ := Submission.Obl.Disk__smoothFramedLoopRepresentative.smoothHomotopic p
  exact ⟨l, congrArg FundamentalGroup.fromPath ((Path.Homotopic.Quotient.eq.mpr hl).symm.trans hp)⟩
