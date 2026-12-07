-- Adapted from this LOT tree, o058/x0146 at 7a9d6c6, RawRampCompact.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderCore
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.PhysicalWeakGraph

/-! # Compactness for jointly smooth extended fields with integrated physical errors -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.RawRampCompact

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedWeitzenbock Submission.Lib.FramedRampEstimate Submission.Lib.SpinorFrame Submission.Lib.FloerContinuationData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open MeasureTheory Filter Set UniformSpace Picard SpectralBands HessianGradient CylinderCore
open scoped Manifold ContDiff Topology NNReal GraphHilbert VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local instance : IsFiniteMeasure g.vol := framed_volume_finite g
private abbrev smoothRef : ContMDiff I 𝓘(ℝ,Spinor) ∞ (referenceConfig a).spinor := contMDiff_const
local notation "J" => graphValue g (smoothRef (a := a)) 0 0
local notation "T" => graphAction g (smoothRef (a := a)) 0 0
local notation "Q" => graphBilinear g (smoothRef (a := a)) 0 0 quadraticFiber

/-- Compactness takes pointwise spinor bounds, space-time mass, and the explicit
residual of the three extended monopole rows. Its limit is strong in physical L²,
uniformly on compact time intervals, and solves the reference flow at every time. -/
theorem compact (p : Domain g) {ρ : ℝ → ℝ} {p₀ p₁ : ℝ} (ramp : UnitRamp p₀ p₁ ρ)
    (u : ℕ → ℝ × M → Variation) (hu : ∀ n, PhysicalGain.Smooth (I := I) (u n)) (K : ℝ)
    (spin : ∀ n q, realPair (u n q).2.1 (u n q).2.1 ≤ K)
    (mass : ∀ l r : ℝ, l ≤ r → ∃ C, ∀ n,
      (∫ t in l..r, ∫ y, ‖fiberEquiv (u n (t,y))‖^2 ∂g.vol) ≤ C)
    (small : ∀ l r : ℝ, l ≤ r → Tendsto (fun n => ∫ t in l..r,
      ∫ y, ‖fiberEquiv (residual g p ρ (u n) t y)‖^2 ∂g.vol) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (w : C(ℝ,GraphHilbert.Space (referenceHessian g))),
      StrictMono φ ∧
      (∀ L : Set ℝ, IsCompact L → TendstoUniformlyOn
        (fun n t => measured g (hu (φ n)).continuous t) (fun t => J (w t)) atTop L) ∧
      (∀ t, J (w t) ∈ CappedSource.cap g.vol (Real.sqrt K).toNNReal) ∧
      ∀ t, HasDerivAt (fun s => J (w s))
        (-(T (w t)+(Q (w t) (w t)+(couplingColumn g (ρ t)-smoothAsLp g p)))) t := by
  let D := (2*|p₀-p₁|).toNNReal
  have lip : LipschitzWith D ρ := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun t => (ramp.1.differentiable (by simp)).differentiableAt)
    intro t
    change |deriv ρ t| ≤ (D:ℝ)
    exact ((ramp.2.2.2 t).2).trans (Real.le_coe_toNNReal _)
  let f : C(ℝ,SectionL2 g) := ⟨fun t => couplingColumn g (ρ t) - smoothAsLp g p,
    ((couplingColumn g).continuous.comp ramp.1.continuous).sub continuous_const⟩
  have hf : LipschitzWith (‖couplingColumn g‖₊ * D) f := by
    intro t s
    change edist (couplingColumn g (ρ t) - smoothAsLp g p) (couplingColumn g (ρ s) - smoothAsLp g p) ≤ _
    rw [edist_sub_right]
    exact ((couplingColumn g).lipschitzWith.comp lip) t s
  let S := (Real.sqrt K).toNNReal
  have cap (n : ℕ) (t : ℝ) : J (graphPath g (hu n) t) ∈ CappedSource.cap g.vol S := by
    rw [physical]
    filter_upwards [measured_ae g (hu n).continuous t] with y hy
    simp only [hy,ContinuousLinearEquiv.symm_apply_apply]
    exact (spin_norm_le _).trans ((Real.sqrt_le_sqrt ((spinPair_value _ _).le.trans (spin n (t,y)))).trans
      (Real.le_coe_toNNReal _))
  have mass' (l r : ℝ) (hlr : l ≤ r) : ∃ C, ∀ n, (∫ t in l..r, ‖J (graphPath g (hu n) t)‖^2) ≤ C := by
    simpa only [physical,norm_measured_sq] using mass l r hlr
  have small' (l r : ℝ) (hlr : l ≤ r) : Tendsto (fun n => ∫ t in l..r,
      ‖measured g (velocity_smooth (hu n)).continuous t + (T (graphPath g (hu n) t) +
        (Q (graphPath g (hu n) t) (graphPath g (hu n) t) + f t))‖^2) atTop (𝓝 0) := by
    simpa only [f,ContinuousMap.coe_mk,residual_norm_sq] using small l r hlr
  obtain ⟨φ,w,hφ,converge,capw,flow⟩ := PhysicalWeakGraph.compact_strong g (smoothRef (a := a)) 0 0 S f hf
    (fun n => graphPath g (hu n)) (fun n => measured g (velocity_smooth (hu n)).continuous)
    (fun n => deriv_physical g (hu n)) cap mass' small'
  refine ⟨φ,w,hφ,?_,capw,flow⟩
  intro L hL
  have fields : (fun n t => measured g (hu (φ n)).continuous t) =
      (fun n t => J (graphPath g (hu (φ n)) t)) := by
    funext n t
    exact (physical g (hu (φ n)) t).symm
  rw [fields]
  exact converge L hL

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.RawRampCompact
