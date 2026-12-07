-- Adapted from this LOT tree, o058/x0145 at 3cbf5c3, TimePrimitive.lean.
import Mathlib

/-! # Integrating a smooth field along the time factor of a cylinder -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.TimePrimitive

open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology Interval

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [I.Boundaryless] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A finite time integral of a jointly smooth field is smooth in its manifold parameter. -/
theorem smooth_intervalIntegral {F : M × ℝ → V} (hF : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ,V) ∞ F)
    (a b : ℝ) : ContMDiff I 𝓘(ℝ,V) ∞ (fun x => ∫ s in a..b, F (x,s)) := by
  intro x
  let e := extChartAt I x
  let f (y : E) (s : ℝ) := F (e.symm y,s)
  have oe : IsOpen e.target := isOpen_extChartAt_target x
  have inv : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target := contMDiffOn_extChartAt_symm x
  have hf : ContDiffOn ℝ ∞ (Function.uncurry f) (e.target ×ˢ uIcc a b) := by
    apply ContMDiffOn.contDiffOn
    have fst : ContMDiffOn 𝓘(ℝ,E × ℝ) I ∞ (fun z : E × ℝ => e.symm z.1) (e.target ×ˢ uIcc a b) :=
      inv.comp contDiff_fst.contMDiff.contMDiffOn (fun _ h => h.1)
    exact hF.comp_contMDiffOn (fst.prodMk contDiff_snd.contMDiff.contMDiffOn)
  have h := hf.parametric_intervalIntegral (μ := volume) oe
  have atp := (h.contDiffAt (oe.mem_nhds (mem_extChartAt_target (I := I) x))).contMDiffAt
  apply (atp.comp x contMDiffAt_extChartAt).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
  change (∫ s in a..b, F (y,s)) = ∫ s in a..b, F (e.symm (e y),s)
  rw [e.left_inv hy]

/-- Time primitive normalized on the central slice. -/
def primitive (z : ℝ × M → V) (p : ℝ × M) := ∫ s in (0:ℝ)..p.1, z (s,p.2)

theorem smooth {z : ℝ × M → V} (hz : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,V) ∞ z) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,V) ∞ (primitive z) := by
  let F (p : (ℝ × M) × ℝ) := z (p.1.1*p.2,p.1.2)
  have hF : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ)) 𝓘(ℝ,V) ∞ F :=
    hz.comp (((contMDiff_fst.comp contMDiff_fst).mul contMDiff_snd).prodMk
      (contMDiff_snd.comp contMDiff_fst))
  have hs := (contMDiff_fst (I := 𝓘(ℝ)) (J := I) (n := ∞)).smul (smooth_intervalIntegral hF 0 1)
  apply hs.congr
  intro p
  change (∫ s in (0:ℝ)..p.1, z (s,p.2)) = p.1 • ∫ s in (0:ℝ)..1, z (p.1*s,p.2)
  simpa only [F,primitive,mul_zero,mul_one,Pi.smul_apply] using
    (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun s => z (s,p.2)) p.1).symm

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem hasDerivAt [CompleteSpace V] {z : ℝ × M → V} (hz : Continuous z) (t : ℝ) (x : M) :
    HasDerivAt (fun s => primitive z (s,x)) (z (t,x)) t := by
  have hc : Continuous (fun s => z (s,x)) := hz.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.TimePrimitive
