-- Adapted from this LOT tree, o058/x0145 at 7c38981, ReferenceGain.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SmoothCylinder
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.GaugeVelocity
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.TemporalGauge

/-! # Smooth realization of a reference-graph trajectory in temporal gauge -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedFloerTransport Submission.Lib.FloerContinuationData
open Set Filter Function MeasureTheory UniformSpace HessianGradient
open scoped Topology ContDiff Manifold
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "h₀" => (contMDiff_const (c := (0 : Spinor)) : ContMDiff I 𝓘(ℝ,Spinor) ∞ (Configuration.spinor (Picard.referenceConfig a)))
local notation "A" => operator g (u := Picard.referenceConfig a) h₀ 0 0
local notation "J" => graphValue g h₀ 0 0
local notation "T" => graphAction g h₀ 0 0
local notation "Q" => graphBilinear g h₀ 0 0 quadraticFiber

/-- The fixed smooth perturbation of the magnetic row of the ramp. -/
def magneticSource : Domain g := ofSmooth g (v := fun y => (g.frame.curl (g.frame.components h) y,0,0))
  ((contMDiff_pi_module_iff.mpr (ChartAxes.smooth_curl g.frame h)).prodMk_space
    (contMDiff_const.prodMk_space contMDiff_const))

/-- The measured equation for the zero-coupling reference operator produces
an actual temporal-gauge gain for the reconstructed field with bounded spinor. -/
theorem reference_gain {ρ : ℝ → ℝ} {a₀ a₁ : ℝ} (hρ : UnitRamp a₀ a₁ ρ)
    (x : ℝ → GraphHilbert.Space A) (sx : ContDiff ℝ ∞ x)
    (flow : ∀ s, HasDerivAt (fun q => J (x q))
      (-((T (x s)+couplingColumn g (ρ s))+Q (x s) (x s)-smoothAsLp g (magneticSource g h))) s) :
    ∃ d : ℝ → Domain g, (∀ s, GraphHilbert.testGraph A (d s) = x s) ∧
      ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,Variation) ∞ (fun q : ℝ × M => field g (d q.1) q.2) ∧
      ((∃ K : ℝ, ∀ q : ℝ × M, realPair (field g (d q.1) q.2).2.1 (field g (d q.1) q.2).2.1 ≤ K) →
        TemporalGauge.gain g ρ (fun q => (field g (d q.1) q.2).1)
          (fun q => (field g (d q.1) q.2).2.2) ∈ rampGains g h a₀ a₁) := by
  have lift := quadratic_spatial_lifts g h₀ 0 0 (magneticSource g h) hρ.1 x sx flow
  obtain ⟨v,hv,cs,dt⟩ := joint_core g h₀ 0 0 lift
  let d := v 0
  have hd (s : ℝ) : GraphHilbert.testGraph A (d s) = x s := by simpa only [iteratedDeriv_zero,d] using hv 0 s
  have dv (s : ℝ) : GraphHilbert.testGraph A (v 1 s) = deriv x s := by simpa only [iteratedDeriv_one] using hv 1 s
  have val (w : Domain g) : J (GraphHilbert.testGraph A w) = smoothAsLp g w :=
    (graphValue_test g h₀ 0 0 w).trans (physicalEquiv_coe g _)
  have act (w : Domain g) : T (GraphHilbert.testGraph A w) = smoothAsLp g (A w) :=
    (graphAction_test g h₀ 0 0 w).trans (physicalEquiv_coe g _)
  have prod (w : Domain g) : Q (GraphHilbert.testGraph A w) (GraphHilbert.testGraph A w) =
      smoothAsLp g (Picard.quadraticDomain g w) := (quadratic_measured g h₀ 0 0 w w).symm
  have eq (s : ℝ) : v 1 s = magneticSource g h - (A (d s)+Picard.quadraticDomain g (d s)+ρ s • couplingTest g) := by
    have e := ((J).hasFDerivAt.comp_hasDerivAt s ((contDiff_infty_iff_deriv.mp sx).1 s).hasDerivAt).unique (flow s)
    rw [← dv,← hd s,val,act,prod,neg_sub] at e
    apply ShiftedHessian.measured_core_injective g
    rw [map_sub,map_add,map_add,map_smul,e]
    change _ - ((smoothAsLp g (A (d s))+ρ s • smoothAsLp g (couplingTest g))+_) = _
    abel
  let f (q : ℝ × M) := field g (d q.1) q.2
  have smooth : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,Variation) ∞ f := cs 0
  have row (s : ℝ) (y : M) : field g (v 1 s) y =
      (g.frame.curl (g.frame.components h) y,0,0) -
      (field g (A (d s)+Picard.quadraticDomain g (d s)) y + ρ s • (g.frame.components a y,0,0)) := by
    rw [eq,map_sub,map_add,map_smul]
    rfl
  refine ⟨d,hd,smooth,fun bound => TemporalGauge.gain_mem g hρ.1 hρ.2.1 hρ.2.2.1 hρ.2.2.2
    (formPart.contDiff.contMDiff.comp smooth) (spinPart.contDiff.contMDiff.comp smooth)
    (gaugePart.contDiff.contMDiff.comp smooth) bound ?_ ?_⟩
  · intro s y j
    have der := ((ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).comp formPart).hasFDerivAt.comp_hasDerivAt s (dt 0 s y)
    change deriv (fun b => (field g (d b) y).1 j) s = _
    rw [show deriv (fun b => (field g (d b) y).1 j) s = (field g (v 1 s) y).1 j from der.deriv,row]
    change g.frame.curl _ y j - (((field g (A (d s)) y).1 j + (field g (Picard.quadraticDomain g (d s)) y).1 j) + ρ s * g.frame.components a y j) = _
    rw [← show Picard.referenceHessian g = A from rfl,Picard.referenceHessian_blocks,Picard.quadratic_rows]
    change _ = -g.frame.curl (fun y => (field g (d s) y).1) y j + moment j (field g (d s) y).2.1 / 2 - ρ s * g.frame.components a y j + g.frame.curl (g.frame.components h) y j + g.frame.deriv j (fun y => (field g (d s) y).2.2) y
    ring
  · intro s y
    apply (spinPart.hasFDerivAt.comp_hasDerivAt s (dt 0 s y)).congr_deriv
    change (field g (v 1 s) y).2.1 = _
    rw [row]
    change 0-((field g (A (d s)+Picard.quadraticDomain g (d s)) y).2.1+ρ s • (0:Spinor)) = _
    rw [smul_zero,add_zero,zero_sub,← show Picard.referenceHessian g = A from rfl,Picard.dirac_row]
    dsimp only [f]
    abel

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers
