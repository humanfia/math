-- Adapted from this LOT tree, o058/x0145 at 52f52d1, JointFrameJets.lean.
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.Bootstrap
import Submission.Obl.Weinstein__gradedMonopoleTubeCompactness.ChartLimits
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-! # Joint smoothness on a cylinder from its time and frame derivatives -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_open box_in_double region region_open pullOne pullOne_smoothAt)
open Submission.Obl.Weinstein__coulombMonopoleChartBounds
open Set Filter Function
open scoped ContDiff Manifold Topology

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The partial derivatives in time and in the moving spatial frame
determine the total derivative on each product chart. -/
theorem joint_of_frame_jets (c : BoxCover I M) (f : Frame I M) (u : ℕ → ℝ → M → V)
    (space : ∀ j t, ContMDiff I 𝓘(ℝ,V) ∞ (u j t))
    (cts : ∀ j w, Continuous (fun z : ℝ × M => frameJet f w (u j z.1) z.2))
    (dt : ∀ j w t x, HasDerivAt (fun s => frameJet f w (u j s) x) (frameJet f w (u (j+1) t) x) t) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,V) ∞ (fun z : ℝ × M => u 0 z.1 z.2) := by
  intro z
  obtain ⟨i,p,hp,ep⟩ := c.covers z.2
  let e := c.chart i
  let Ω := (univ : Set ℝ) ×ˢ box
  have ho : IsOpen Ω := isOpen_univ.prod box_open
  let Z (j : ℕ) (w : List (Fin 3)) (v : ℝ × BoxSpace) := frameJet f w (u j v.1) (e v.2)
  let τ (j : ℕ) (w : List (Fin 3)) (v : ℝ × BoxSpace) := ContinuousLinearMap.toSpanSingleton ℝ (Z (j+1) w v)
  let A (d : Fin 3) (v : ℝ × BoxSpace) := pullOne I e (f.covec d) v.2
  let B := ContinuousLinearMap.smulRightL ℝ BoxSpace V
  let σ (j : ℕ) (w : List (Fin 3)) (v : ℝ × BoxSpace) := ∑ d : Fin 3, B (A d v) (Z j (d::w) v)
  have ce (x : BoxSpace) (hx : x ∈ box) : ContMDiffAt 𝓘(ℝ,BoxSpace) I ∞ e x :=
    (c.smooth i x (box_in_double hx)).2.1
  have cZ (j w) : ContinuousOn (Z j w) Ω := by
    intro v hv
    exact ((cts j w).continuousAt.comp
      (continuousAt_fst.prodMk ((ce v.2 hv.2).continuousAt.comp continuousAt_snd))).continuousWithinAt
  have cA d (n : ℕ) : ContDiffOn ℝ n (A d) Ω := by
    intro v hv
    exact (((pullOne_smoothAt (f.covec d) (ce v.2 hv.2)).comp v contDiffAt_snd).of_le (by simp)).contDiffWithinAt
  have rows (n : ℕ) (reg : ∀ j w, ContDiffOn ℝ n (Z j w) Ω) (j w) :
      ContDiffOn ℝ n (τ j w) Ω ∧ ContDiffOn ℝ n (σ j w) Ω := by
    refine ⟨?_,ContDiffOn.sum (fun d _ => ?_)⟩
    · exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := V)).contDiff.comp_contDiffOn (reg (j+1) w)
    · exact (B.contDiff.comp_contDiffOn (cA d n)).clm_apply (reg j (d::w))
  have hd (j w) (v : ℝ × BoxSpace) (hv : v ∈ Ω) :
      HasFDerivAt (Z j w) ((τ j w v).coprod (σ j w v)) v := by
    have hrow := rows 0 (fun j w => contDiffOn_zero.mpr (cZ j w)) j w
    let U (s : ℝ) (y : BoxSpace) := Z j w (s,y)
    apply (hasStrictFDerivAt_uncurry_coprod (f := U)
      (f₁ := fun s y => τ j w (s,y)) (f₂ := fun s y => σ j w (s,y)) ?_ ?_ ?_ ?_).hasFDerivAt
    · exact .of_forall fun a => (dt j w a.1 (e a.2)).hasFDerivAt
    · filter_upwards [ho.mem_nhds hv] with a ha
      have sm := frameJet_smooth f w (space j a.1)
      have d := (contMDiffAt_iff_contDiffAt.mp ((sm (e a.2)).comp a.2 (ce a.2 ha.2))).differentiableAt (by simp)
      have heq := fderiv_chart_frame f (ce a.2 ha.2) sm
      change HasFDerivAt (frameJet f w (u j a.1) ∘ e)
        (∑ z : Fin 3, (ContinuousLinearMap.smulRightL ℝ BoxSpace V (pullOne I e (f.covec z) a.2))
          (f.deriv z (frameJet f w (u j a.1)) (e a.2))) a.2
      rw [← heq]
      exact d.hasFDerivAt
    · exact hrow.1.continuousOn.continuousAt (ho.mem_nhds hv)
    · exact hrow.2.continuousOn.continuousAt (ho.mem_nhds hv)
  have reg (n : ℕ) : ∀ j w, ContDiffOn ℝ n (Z j w) Ω := by
    induction n with
    | zero => exact fun j w => contDiffOn_zero.mpr (cZ j w)
    | succ n ih =>
      intro j w
      rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
      have hrow := rows n ih j w
      have cτ := hrow.1.clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ BoxSpace))
      have cσ := hrow.2.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ BoxSpace))
      exact ⟨fun x hx => (hd j w x hx).differentiableAt.differentiableWithinAt,by simp,
        (cτ.add cσ).congr (fun x hx => (hd j w x hx).fderiv)⟩
  have inv : e.symm z.2 = p := by rw [← ep]; exact e.left_inv (c.smooth i p (box_in_double hp)).1
  have cz : ContDiffAt ℝ ∞ (Z 0 []) (z.1,e.symm z.2) :=
    (contDiffOn_infty.mpr (fun n => reg n 0 [])).contDiffAt (ho.mem_nhds ⟨mem_univ _,inv ▸ hp⟩)
  have cm : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ,ℝ × BoxSpace) ∞ (fun q : ℝ × M => (q.1,e.symm q.2)) z := by
    refine (contMDiffAt_prod_module_iff _).mpr ⟨contMDiffAt_fst,?_⟩
    have cj : ContMDiffAt I 𝓘(ℝ,BoxSpace) ∞ e.symm z.2 := ep ▸ (c.smooth i p (box_in_double hp)).2.2
    exact cj.comp z contMDiffAt_snd
  apply ((contMDiffAt_iff_contDiffAt.mpr cz).comp z cm).congr_of_eventuallyEq
  have hmem : z.2 ∈ e.target := ep ▸ e.map_source (c.smooth i p (box_in_double hp)).1
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hmem)] with q hq
  change u 0 q.1 q.2 = u 0 q.1 (e (e.symm q.2))
  rw [e.right_inv hq]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers
