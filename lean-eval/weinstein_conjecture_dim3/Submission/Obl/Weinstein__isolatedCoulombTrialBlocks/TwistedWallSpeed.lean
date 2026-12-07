import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.TwistedConfinement
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombHarmonicSpeed
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.HarmonicTransition

/-! # Uniform harmonic speed of an interpolated based wall solution -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CorrectedInterior

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (reference_solves onSmooth scalarBlock)
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open ActionConfinement Set MeasureTheory UniformSpace SpectralBands HessianGradient
open scoped Manifold ContDiff RealInnerProductSpace GraphHilbert VariationHilbert NNReal ENNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "G" => GraphHilbert.testGraph A
local notation "S₀" => onSmooth g scalarBlock

local notation "Q" => testProduct g quadraticVariation

variable [ConnectedSpace M]

/-- The harmonic speed has a common bound chosen before the width, position or
amplitude of the scalar barrier, once the contact and magnetic sizes are bounded. -/
theorem twisted_harmonic_time_bounds (d : Domain g) (S : ℝ) (K H₀ : ℝ≥0) :
    ∃ D : ℝ≥0, ∀ (u z β : ℝ → Domain g) (α : ℝ → ℝ),
      TimePath.Smooth I (fun w : ℝ × M => field g (u w.1) w.2) →
      (∀ t, ‖β t‖ ≤ K) → (∀ t, |α t| ≤ H₀) →
      (∀ t x, (field g (u t) x).2.2 = 0) →
      (∀ t x, g.frame.divergence (fun y => (field g (u t) y).1) x = 0) →
      (∀ t x, realPair (field g (u t) x).2.1 (field g (u t) x).2.1 ≤ S) →
      (∀ t x, HasDerivAt (fun s => field g (u s) x) (basedVelocity g h (u t) (z t) (α t • Q (u t) d+β t) x) t) →
      LipschitzWith D (fun t => harmonicCoordinate g (u t)) ∧
        ∀ (μ : ℝ → ℝ) (P L : ℝ≥0), LipschitzWith P μ → (∀ t, |μ t| ≤ L) →
          LipschitzWith (P+L*(2*D)) (fun t => μ t • HarmonicPenalty.force (harmonicCoordinate g (u t))) := by
  let cap : ℝ≥0 := ⟨(H₀:ℝ)*(‖quadraticFiber‖*Real.sqrt S*‖d‖)+K,by positivity⟩
  obtain ⟨D,estimate⟩ := harmonic_time_bounds g S cap
  refine ⟨D,?_⟩
  intro u z β α hu bβ bα scalar div spin ode
  let ext (t : ℝ) := α t • Q (u t) d+β t
  have norm (t : ℝ) : ‖ext t‖ ≤ cap := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul (bα t) (test_twist_bound g h (u t) d (spin t)) (norm_nonneg _) H₀.coe_nonneg) (bβ t)
  obtain ⟨f,weak,corr⟩ := weak_coulomb_source g h u z ext hu ode
  exact estimate u f ext weak scalar div spin norm corr

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CorrectedInterior

namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.HarmonicWall

open Set
open scoped ContDiff NNReal RealInnerProductSpace

/-- A common multiplier and speed bound on all constrained solutions of the scalar
wall ODE. The harmonic speed enters only multiplied by the chosen slope. -/
theorem radial_multiplier {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {A U κ : ℝ} (p : Transition A U κ) (hA : 0 ≤ A) (hκ : 0 ≤ κ)
    (s μ : ℝ → ℝ) (q : ℝ → Z) (D P L : ℝ≥0)
    (sq : ContDiff ℝ ∞ q) (speed : LipschitzWith D q)
    (sμ : ContDiff ℝ ∞ μ) (lm : LipschitzWith P μ) (bm : ∀ t, |μ t| ≤ L)
    (strip : ∀ t, s t ∈ Icc (-2:ℝ) 2)
    (wall : ∀ t, HasDerivAt s (velocity A (p.k (HarmonicPenalty.height (q t))) (s t)) t) :
    let c (t : ℝ) := μ t+(s t+2)*deriv p.k (HarmonicPenalty.height (q t))
    (∀ t, |c t| ≤ L+4*κ) ∧ LipschitzWith (P + ⟨5*A*κ+4*κ*D,by positivity⟩) c := by
  let h := fun t => HarmonicPenalty.height (q t)
  have sh : ContDiff ℝ ∞ h := HarmonicPenalty.smooth_height.comp sq
  have bounded (t : ℝ) : |deriv h t| ≤ D := by
    let d := deriv q t
    have dq : HasDerivAt q d t := (sq.differentiable (by simp) t).hasDerivAt
    have de := ((HarmonicPenalty.height_derivative (q t)).comp_hasDerivAt t dq).deriv
    change deriv h t = ⟪HarmonicPenalty.force (q t),d⟫ at de
    rw [de]
    have m := mul_le_mul (HarmonicPenalty.norm_force (q t)) (dq.le_of_lipschitz speed) (norm_nonneg d) zero_le_one
    exact (abs_real_inner_le_norm ..).trans (by simpa only [one_mul] using m)
  have est (t : ℝ) := coefficient_derivative p hA (strip t) (wall t)
    ((sh.differentiable (by simp) t).hasDerivAt) (bounded t)
  refine ⟨fun t => (abs_add_le ..).trans (add_le_add (bm t) (est t).1),?_⟩
  apply lm.add
  apply lipschitzWith_of_nnNorm_deriv_le
  · have ds : Differentiable ℝ s := fun t => (wall t).differentiableAt
    exact (ds.add_const 2).mul
      (((contDiff_infty_iff_deriv.mp p.smooth).2.differentiable (by simp)).comp (sh.differentiable (by simp)))
  · intro t
    exact_mod_cast (show ‖deriv (fun t => (s t+2)*deriv p.k (h t)) t‖ ≤ 5*A*κ+4*κ*D by
      simpa only [Real.norm_eq_abs] using (est t).2)

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.HarmonicWall
