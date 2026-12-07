-- Adapted from this LOT tree, o058/x0146 at 7a9d6c6, SpinGraph.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ApproximateRamp
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderField
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.HarmonicForms

/-! # Compact physical embedding for spinor paths with integrated Dirac norm -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpinGraph

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.FramedHessianL2 Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open ApproximateRamp Picard MeasureTheory Set Filter Topology UniformSpace
open scoped Manifold ContDiff Interval VariationHilbert GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c) [T2Space M] [CompactSpace M] [BorelSpace M] [I.Boundaryless]

local instance : IsFiniteMeasure g.vol := framed_volume_finite g

def dirac (f : Frame I M) (Φ : ℝ × M → Spinor) (p : ℝ × M) :=
  f.dirac (fun _ _ => 0) (fun y => Φ (p.1,y)) p.2

theorem dirac_cont (f : Frame I M) {Φ : ℝ × M → Spinor} (hΦ : PhysicalGain.Smooth (I := I) Φ) :
    Continuous (dirac f Φ) := by
  have hc (j : Fin 3) : Continuous (cliff j) := by
    simpa only [show (fun v => cliffL j v) = cliff j from funext (cliffL_apply j)] using (cliffL j).continuous
  unfold dirac Frame.dirac
  simp only [Complex.ofReal_zero,mul_zero,zero_smul,add_zero]
  apply continuous_finsetSum
  intro i _
  apply (hc i).comp
  apply Continuous.add (smooth_spatial_derivative f i hΦ).continuous
  apply continuous_finsetSum
  intro j _
  apply continuous_finsetSum
  intro k _
  exact (((ChartAxes.smooth_christoffel f i j k).continuous.comp continuous_snd).div_const 4).smul
    ((hc j).comp ((hc k).comp hΦ.continuous))

def core {Φ : ℝ × M → Spinor} (hΦ : PhysicalGain.Smooth (I := I) Φ) (t : ℝ) : Domain g :=
  ofSmooth g (v := fun x => (0,Φ (t,x),0)) (contMDiff_const.prodMk_space
    ((hΦ.comp (contMDiff_const.prodMk contMDiff_id)).prodMk_space contMDiff_const))

theorem action_core {Φ : ℝ × M → Spinor} (hΦ : PhysicalGain.Smooth (I := I) Φ) (t : ℝ) (x : M) :
    field g (referenceHessian g (core g hΦ t)) x = (0,dirac g.frame Φ (t,x),0) := by
  have z := referenceHessian_blocks g (0 : Domain g) x
  rw [map_zero] at z
  have hz : (fun j => g.frame.curl (fun _ _ => 0) x j - g.frame.deriv j (fun _ => 0) x) = 0 :=
    congrArg Prod.fst z.symm
  have dz : g.frame.divergence (fun _ _ => 0) x = 0 := congrArg (fun v : Variation => v.2.2) z.symm
  rw [referenceHessian_blocks]
  change (_,dirac g.frame Φ (t,x),_) = _
  exact Prod.ext hz (Prod.ext rfl dz)

def path {Φ : ℝ × M → Spinor} (hΦ : PhysicalGain.Smooth (I := I) Φ) : C(ℝ,GraphHilbert.Space (referenceHessian g)) where
  toFun t := GraphHilbert.testGraph (referenceHessian g) (core g hΦ t)
  continuous_toFun := CylinderField.continuous_testGraph g _ _ (continuous_const.prodMk (hΦ.continuous.prodMk continuous_const))
    (by simp only [action_core]; exact continuous_const.prodMk ((dirac_cont g.frame hΦ).prodMk continuous_const))

private def projection : Fiber →L[ℝ] SpinFiber :=
  spinLift.toContinuousLinearMap.comp (((ContinuousLinearMap.fst ℝ Spinor ℝ).comp
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ))).comp fiberEquiv.symm.toContinuousLinearMap)

private abbrev zeroSmooth : ContMDiff I 𝓘(ℝ,Spinor) ∞ (referenceConfig a).spinor := contMDiff_const

/-- Compact inclusion, restricted to the spinor row of the reference Hessian. -/
def read : GraphHilbert.Space (referenceHessian g) →L[ℝ] Lp SpinFiber 2 g.vol :=
  (projection.compLpL 2 g.vol).comp (graphValue g (zeroSmooth (a := a)) 0 0)

theorem compact_read : IsCompactOperator (read g) :=
  (physical_graph_compact g (zeroSmooth (a := a)) 0 0).clm_comp (projection.compLpL 2 g.vol)

theorem read_path {Φ : ℝ × M → Spinor} (hΦ : PhysicalGain.Smooth (I := I) Φ) (t : ℝ) :
    read g (path g hΦ t) = spinPath g hΦ.continuous t := by
  change projection.compLpL 2 g.vol ((graphValue g (zeroSmooth (a := a)) 0 0)
    (GraphHilbert.testGraph _ (core g hΦ t))) = _
  rw [graphValue_test,physicalEquiv_coe]
  apply Lp.ext
  filter_upwards [projection.coeFn_compLpL (smoothAsLp g (core g hΦ t)),smoothAsLp_ae g (core g hΦ t),
    MeasuredCylinder.measured_ae g.vol (spinLift.continuous.comp hΦ.continuous) t] with x hx hy hz
  exact (hx.trans (congrArg projection hy)).trans hz.symm

theorem norm_sq {Φ : ℝ × M → Spinor} (hΦ : PhysicalGain.Smooth (I := I) Φ) (t : ℝ) :
    ‖path g hΦ t‖^2 = (∫ x, realPair (Φ (t,x)) (Φ (t,x)) ∂g.vol) +
      (∫ x, realPair (dirac g.frame Φ (t,x)) (dirac g.frame Φ (t,x)) ∂g.vol) := by
  change ‖GraphHilbert.testGraph _ (core g hΦ t)‖^2 = _
  rw [GraphHilbert.completed_norm_sq]
  simp only [GraphHilbert.inclusion_testGraph,GraphHilbert.action_testGraph,Completion.norm_coe,norm_sq_eq,action_core]
  apply congrArg₂ (·+·) <;> apply integral_congr_ae <;> filter_upwards with x
  · change SpectralBands.fiberPair (0,Φ (t,x),0) (0,Φ (t,x),0) = _
    simp [SpectralBands.fiberPair_apply,variationPair]
  · simp [SpectralBands.fiberPair_apply,variationPair]

/-- A spatial Dirac bound integrated on unit slabs is sufficient to obtain a strong spinor
limit at every time, locally uniformly, for a kinetically bounded approximate family. -/
theorem compact {h : OneForm I (M := M)} {ρ : ℝ → ℝ} {K : ℝ} {e : ℕ → ℝ}
    (P : (n : ℕ) → Trajectory g h ρ K (e n))
    (bound : ∀ s, ∃ D : ℝ, ∀ n, (∫ t in s..s+1, (∫ x, realPair ((P n).Φ (t,x)) ((P n).Φ (t,x)) ∂g.vol) +
      ∫ x, realPair (dirac g.frame (P n).Φ (t,x)) (dirac g.frame (P n).Φ (t,x)) ∂g.vol) ≤ D) :
    ∃ (φ : ℕ → ℕ) (ψ : C(ℝ,Lp SpinFiber 2 g.vol)), StrictMono φ ∧
      ∀ J : Set ℝ, IsCompact J → TendstoUniformlyOn (fun n => spinPath g (P (φ n)).smoothΦ.continuous) ψ atTop J := by
  have hx : UniformEquicontinuous (fun n t => read g (path g (P n).smoothΦ t)) := by
    simpa only [read_path] using (equicontinuity g P).2
  obtain ⟨φ,y,hφ,hy⟩ := KineticCompact.compact_from_energy (read g) (compact_read g)
    (fun n => path g (P n).smoothΦ) hx (by simpa only [norm_sq] using! bound)
  exact ⟨φ,y,hφ,fun J hJ => by simpa only [read_path] using hy J hJ⟩

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpinGraph
