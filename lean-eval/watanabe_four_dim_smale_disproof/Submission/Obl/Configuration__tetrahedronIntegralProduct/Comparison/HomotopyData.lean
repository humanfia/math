-- Adapted from o003/x0014, 04df0b3, Submission/Obl/Disk__nontrivialFundamentalGroup/HomotopyData.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.RelativeApproximation

/-!
# Admissible smooth motions and frame residuals over the homotopy square

Openness of diffeomorphism displacements and of the invertible matrices
gives tolerances uniform over the whole compact family. The affine error
correction at the two ends keeps the approximations within these tolerances.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.HomotopyData

open Set Filter Function Topology
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Disk__smoothFramedLoopRepresentative
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.RelativeApproximation
open scoped ContDiff unitInterval Distributions

noncomputable section

variable {p q : SmoothLoop} (P : p.path.Homotopy q.path)

def disp (z : Times) := displacement (P.eval z.1) z.2
def resid (z : FrameTimes) := residual (P.eval z.1) z.2
def times (z : FrameTimes) : Times := (z.1,z.2.1)

theorem cont_disp : Continuous (disp P) := P.continuous.subtype_val.fst.subtype_val.subtype_val

theorem cont_times : Continuous times := continuous_fst.prodMk continuous_snd.fst

theorem cont_resid : Continuous (resid P) := by
  have hf := (continuous_eval.comp (((P.continuous.comp cont_times).subtype_val.snd).prodMk
    (continuous_snd.comp continuous_snd))).subtype_val
  exact hf.sub (continuous_referenceFrame ((cont_disp P).comp cont_times)
    (continuous_snd.snd.fst.subtype_val) (continuous_snd.snd.snd.subtype_val))

theorem uniform_open {K V Z : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace V] [TopologicalSpace Z]
    {v : V} (f : V × K → Z) (hf : Continuous f) {O : Set Z} (hO : IsOpen O) (hv : ∀ k, f (v,k) ∈ O) :
    ∀ᶠ w in 𝓝 v, ∀ k, f (w,k) ∈ O := by
  suffices h : ∀ᶠ w in 𝓝 v, ∀ k ∈ (univ : Set K), f (w,k) ∈ O by simpa using h
  apply isCompact_univ.eventually_forall_of_forall_eventually
  exact fun k _ ↦ hf.continuousAt.preimage_mem_nhds (hO.mem_nhds (hv k))

theorem uniform_tolerances :
    ∃ D ∈ 𝓝 (0 : DiskDisplacement), ∃ F ∈ 𝓝 (0 : MatrixSpace),
    (∀ t v, v ∈ D → disp P t + v ∈ diffeoDisplacements) ∧
    ∀ z v, v ∈ D → ∀ b ∈ F, Bijective ⇑(referenceFrame (disp P (times z) + v) z.2.2.1 z.2.2.2 + (resid P z + b) : MatrixSpace) := by
  let V := DiskDisplacement × MatrixSpace
  have hd := uniform_open (v := (0:V)) (f := fun w : V × Times ↦ disp P w.2 + w.1.1)
    (((cont_disp P).comp continuous_snd).add continuous_fst.fst)
    Submission.Obl.Disk__smoothRepresentative.isOpen_diffeomorphismDisplacements (by
      intro t
      change disp P t + 0 ∈ diffeoDisplacements
      rw [add_zero]
      exact mem_range_self (f := Subtype.val) (P t).val.1.val)
  let g (w : V × FrameTimes) := referenceFrame (disp P (times w.2) + w.1.1) w.2.2.2.1 w.2.2.2.2 +
    (resid P w.2 + w.1.2)
  have hg : Continuous g := (continuous_referenceFrame (((cont_disp P).comp (cont_times.comp continuous_snd)).add continuous_fst.fst)
    continuous_snd.snd.snd.fst.subtype_val continuous_snd.snd.snd.snd.subtype_val).add
    (((cont_resid P).comp continuous_snd).add continuous_fst.snd)
  have hop : IsOpen {m : MatrixSpace | Bijective m} := by
    have he : {m : MatrixSpace | Bijective m} = {m : MatrixSpace | m.IsInvertible} := by
      ext m
      constructor
      · intro hm
        exact ⟨ContinuousLinearEquiv.ofBijective m (LinearMap.ker_eq_bot.mpr hm.1) (LinearMap.range_eq_top.mpr hm.2),
          ContinuousLinearEquiv.coe_ofBijective ..⟩
      · exact ContinuousLinearMap.IsInvertible.bijective
    rw [he]
    exact ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hf := uniform_open (v := (0:V)) g hg hop (by
    intro z
    change Bijective ⇑(referenceFrame (disp P (times z) + 0) z.2.2.1 z.2.2.2 + (resid P z + 0))
    simp only [add_zero,resid,Submission.Obl.Disk__smoothFramedLoopRepresentative.residual,disp,times,add_sub_cancel]
    exact ((P (z.1,z.2.1)).val.2 z.2.2).property)
  obtain ⟨D,hD,F,hF,hDF⟩ := mem_nhds_prod_iff.mp (hd.and hf)
  exact ⟨D,hD,F,hF,fun t v hv ↦ (hDF (show (v,0) ∈ D ×ˢ F from ⟨hv,mem_of_mem_nhds hF⟩)).1 t,
    fun t v hv b hb ↦ (hDF (show (v,b) ∈ D ×ˢ F from ⟨hv,hb⟩)).2 t⟩

theorem convex_difference {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [LocallyConvexSpace ℝ V] {O : Set V} (hO : O ∈ 𝓝 0) :
    ∃ W ∈ 𝓝 (0:V), Convex ℝ W ∧ ∀ x ∈ W, ∀ y ∈ W, x-y ∈ O := by
  have h : (fun z : V × V ↦ z.1 - z.2) ⁻¹' O ∈ 𝓝 (0,0) :=
    (continuous_fst.sub continuous_snd).continuousAt.preimage_mem_nhds (by simpa using hO)
  obtain ⟨U,hU,V',hV,hUV⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨W,⟨hw,hc⟩,hi⟩ := (LocallyConvexSpace.convex_basis (𝕜 := ℝ) (0:V)).mem_iff.mp (inter_mem hU hV)
  exact ⟨W,hw,hc,fun x hx y hy ↦ hUV (show (x,y) ∈ U ×ˢ V' from ⟨(hi hx).1,(hi hy).2⟩)⟩

def adjustedD (g : Base → DiskDisplacement) (z : Times) := correct z.1 (g (timesPoint z))
  (disp P (0,z.2)) (g (0,z.2)) (disp P (1,z.2)) (g (1,z.2))

def adjustedR (f : FrameChart → MatrixSpace) (z : FrameTimes) := correct z.1 (f (framePoint z))
  (resid P (0,z.2)) (f (0,chartPoint z.2)) (resid P (1,z.2)) (f (1,chartPoint z.2))

structure Approximation where
  g : Base → DiskDisplacement
  f : FrameChart → MatrixSpace
  cont_g : Continuous g
  smooth_g : ContDiff ℝ ∞ (fun z : Base × E ↦ g z.1 z.2)
  smooth_f : ContDiff ℝ ∞ f
  g_zero : ∀ z, disp P z = 0 → g (timesPoint z) = 0
  f_zero : ∀ z, resid P z = 0 → f (framePoint z) = 0
  g_support : ∃ c < (1:ℝ), ∀ z x, c < ‖x‖ → g z x = 0
  f_support : ∃ c < (1:ℝ), ∀ a b x, c < ‖x‖ → f (a,b,x) = 0
  diffeo : ∀ z, adjustedD P g z ∈ diffeoDisplacements
  invertible : ∀ z, Bijective ⇑(referenceFrame (adjustedD P g (times z)) z.2.2.1 z.2.2.2 + adjustedR P f z : MatrixSpace)

theorem exists_approximation : Nonempty (Approximation P) := by
  obtain ⟨D,hD,F,hF,hd,hf⟩ := uniform_tolerances P
  obtain ⟨W,hW,cv,hsub⟩ := convex_difference hD
  obtain ⟨U,hU,cu,hus⟩ := convex_difference hF
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨g,hg,hgs,hgz,hgc,hgr⟩ := approximate_motion (disp P) (cont_disp P)
    (fun z ↦ (P z).val.1.property) hW cv
  obtain ⟨f,hfs,hfz,hfc,hfr⟩ := approximate_residual (resid P) (cont_resid P)
    (fun z ↦ residual_boundary (P.eval z.1) z.2) hε
  have hfd (z : FrameTimes) : f (framePoint z) - resid P z ∈ U :=
    hball (by simpa only [Metric.mem_ball,dist_zero_right] using hfc z)
  have cd (z : Times) : adjustedD P g z - disp P z ∈ D :=
    correct_error cv hsub z.1 _ _ _ _ _ _ (hgc z) (hgc (0,z.2)) (hgc (1,z.2))
  have cr (z : FrameTimes) : adjustedR P f z - resid P z ∈ F :=
    correct_error cu hus z.1 _ _ _ _ _ _ (hfd z) (hfd (0,z.2)) (hfd (1,z.2))
  refine ⟨⟨g,f,hg,hgs,hfs,hgz,hfz,hgr,hfr,?_,?_⟩⟩
  · intro z
    simpa only [add_sub_cancel] using hd z _ (cd z)
  · intro z
    simpa only [add_sub_cancel] using hf z _ (cd (times z)) _ (cr z)

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.HomotopyData
