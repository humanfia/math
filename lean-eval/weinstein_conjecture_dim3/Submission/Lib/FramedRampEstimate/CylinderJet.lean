-- Adapted from: here:o019
import Submission.Lib.FramedWeitzenbock.FrameCalculus

/-! Time differentiation commutes with the action of a fixed spatial frame
field on a smooth function on the cylinder. -/

noncomputable section
namespace Submission.Lib.FramedRampEstimate

open Submission.Lib.FramedMonopole
open Filter Set
open scoped Manifold ContDiff Topology

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

private theorem chart_time {F : ℝ × E → V} {s : ℝ} {y : E}
    (hF : DifferentiableAt ℝ F (s,y)) :
    HasDerivAt (fun z => F (z,y)) (fderiv ℝ F (s,y) (1,0)) s :=
  hF.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))

private theorem chart_space {F : ℝ × E → V} {s : ℝ} {y : E}
    (hF : DifferentiableAt ℝ F (s,y)) (v : E) :
    fderiv ℝ (fun z => F (s,z)) y v = fderiv ℝ F (s,y) (0,v) :=
  DFunLike.congr_fun (hF.hasFDerivAt.comp y ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))).fderiv v

/-- The ordinary time derivative of a smooth field is smooth jointly in time
and space. The source and target of the partial derivative are vector spaces. -/
theorem smooth_time_derivative (u : ℝ × M → V)
    (hu : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, V) ∞ u) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, V) ∞ (fun z : ℝ × M => deriv (fun s => u (s,z.2)) z.1) := by
  let F (z : ℝ × M) (s : ℝ) := u (s,z.2)
  have hF : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ)) 𝓘(ℝ,V) ∞ (Function.uncurry F) :=
    hu.comp (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst))
  intro z
  have hd := ContMDiffAt.mfderiv F Prod.fst (hF (z,z.1)) (contMDiffAt_fst (n := ∞)) (m := ∞) (by simp)
  rw [inTangentCoordinates_model_space (I := 𝓘(ℝ)) (I' := 𝓘(ℝ,V)) Prod.fst (fun w => F w w.1) (fun w => (mfderiv 𝓘(ℝ) 𝓘(ℝ,V) (F w) w.1 : ℝ →L[ℝ] V)) z] at hd
  have he (w : ℝ × M) : deriv (fun s => u (s,w.2)) w.1 =
      (mfderiv 𝓘(ℝ) 𝓘(ℝ,V) (F w) w.1 : ℝ →L[ℝ] V) 1 := by
    rw [mfderiv_eq_fderiv]; rfl
  simp_rw [he]
  exact hd.clm_apply contMDiffAt_const

/-- The time derivative of a differentiated smooth spinor (or any vector-valued
field) is the same spatial derivative of its time velocity. -/
theorem hasDerivAt_frame_deriv_time [I.Boundaryless] (f : Frame I M) (j : Fin 3)
    (u v : ℝ × M → V) (hu : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, V) ∞ u)
    (hvs : ∀ s, ContMDiff I 𝓘(ℝ, V) ∞ (fun y => v (s,y)))
    (ht : ∀ s y, HasDerivAt (fun z => u (z,y)) (v (s,y)) s)
    (t : ℝ) (x : M) : HasDerivAt (fun z => f.deriv j (fun y => u (z,y)) x)
      (f.deriv j (fun y => v (t,y)) x) t := by
  let e := extChartAt I x
  let p := e x
  let w : E := mfderiv I 𝓘(ℝ,E) e x (f.vec j x)
  let F (z : ℝ × E) := u (z.1, e.symm z.2)
  have hp : p ∈ e.target := mem_extChartAt_target x
  have hei {y : E} (hy : y ∈ e.target) : ContMDiffAt 𝓘(ℝ,E) I ∞ e.symm y :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target _).mem_nhds hy)
  have hF (z : ℝ) {y : E} (hy : y ∈ e.target) : ContDiffAt ℝ ∞ F (z,y) := by
    have hm : ContMDiffAt 𝓘(ℝ,ℝ × E) (𝓘(ℝ).prod I) ∞
        (fun q : ℝ × E => (q.1, e.symm q.2)) (z,y) :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk ((hei hy).comp (z,y) contDiff_snd.contMDiff.contMDiffAt)
    have h := (hu (z,e.symm y)).comp (z,y) hm
    exact h.contDiffAt
  have hspace (a : M → V) (ha : ContMDiff I 𝓘(ℝ,V) ∞ a) :
      f.deriv j a x = fderiv ℝ (fun y => a (e.symm y)) p w := by
    let A := fun y => a (e.symm y)
    have hA := ((ha _).comp p (hei hp)).mdifferentiableAt (by simp)
    have he : MDifferentiableAt I 𝓘(ℝ,E) e x := contMDiffAt_extChartAt.mdifferentiableAt (n := ∞) (by simp)
    have hc := hA.hasMFDerivAt.comp x he.hasMFDerivAt
    have heq : (A ∘ e) =ᶠ[𝓝 x] a := by
      filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
      exact congrArg a (e.left_inv hy)
    have hcmp : mfderiv I 𝓘(ℝ,V) a x = (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,V) A p).comp (mfderiv I 𝓘(ℝ,E) e x) :=
      heq.mfderiv_eq.symm.trans hc.mfderiv
    rw [Frame.deriv, hcmp, mfderiv_eq_fderiv]
    rfl
  have hus (s : ℝ) : ContMDiff I 𝓘(ℝ,V) ∞ (fun y => u (s,y)) :=
    hu.comp (contMDiff_const.prodMk contMDiff_id)
  have hx (s : ℝ) : f.deriv j (fun y => u (s,y)) x = fderiv ℝ F (s,p) (0,w) :=
    (hspace _ (hus s)).trans (chart_space ((hF s hp).differentiableAt (by simp)) w)
  have hv : (fun y => v (t,e.symm y)) =ᶠ[𝓝 p] fun y => fderiv ℝ F (t,y) (1,0) := by
    filter_upwards [(isOpen_extChartAt_target (I := I) x).mem_nhds hp] with y hy
    exact (ht t (e.symm y)).unique (chart_time ((hF t hy).differentiableAt (by simp)))
  have hg := ((hF t hp).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  let eval (a : ℝ × E) := ContinuousLinearMap.apply ℝ V a
  have hd := (eval (0,w)).hasFDerivAt.comp_hasDerivAt t (chart_time hg)
  apply (hd.congr_of_eventuallyEq (Eventually.of_forall hx)).congr_deriv
  rw [hspace _ (hvs t), hv.fderiv_eq]
  have h := ((eval (1,0)).hasFDerivAt.comp (t,p) hg.hasFDerivAt)
  change fderiv ℝ (fderiv ℝ F) (t,p) (1,0) (0,w) = _
  rw [chart_space (F := fun z => fderiv ℝ F z (1,0)) h.differentiableAt w]
  exact (((hF t hp).isSymmSndFDerivAt (by simp)).eq (1,0) (0,w)).trans
    (DFunLike.congr_fun h.fderiv (0,w)).symm

end Submission.Lib.FramedRampEstimate
