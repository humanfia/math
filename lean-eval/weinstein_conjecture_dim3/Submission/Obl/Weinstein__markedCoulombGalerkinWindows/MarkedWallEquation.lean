-- Adapted from this LOT tree, o070/x0171 at deb4397, MarkedWallEquation.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MarkedFamily

/-! The physical Euler equation at every marked wall critical point, before testing its action. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open MorseIndex InvariantMorse HarmonicWall StabilizedIndex
open scoped Manifold ContDiff Gradient RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "C" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)
local notation "X" => fun n : ℕ => State (realModes g n) (complexModes g n)
local notation "Y" => fun n : ℕ => State (realModes g n + 1) (complexModes g n)
local notation "T" => fun n : ℕ => ℝ × Coeff (realModes g n) (complexModes g n)

set_option maxHeartbeats 1200000

theorem marked_wall_equation {A R κ : ℝ} (p : Transition A R κ) (n : ℕ) (r μ : ℝ) (b : T n)
    (k : ℝ) (z : Lifted (C n)) :
    let d := z.snd
    let u := harmonicGradient g n d
    let F := stabilized p (fun y => markBase g h n r b k y + μ*markHeight g n y) (markHeight g n)
    critical F (wallCoordinates g n z) →
      physicalGradient g h n (r,d) + (μ+(z.fst+2)*deriv p.k (trialHeight g n d)) • u + ∇ (physicalMorse g n b) d = 0 := by
  intro d u F hc
  let e := coordinates g n
  let w := wallCoordinates g n
  let f (v : C n) := familyAction g h n (1,r,μ) v + physicalMorse g n b v
  let absF := fun v : C n => f v+k
  let v := familyGradient g h n ((1,r,μ),d) + ∇ (physicalMorse g n b) d
  have df : HasGradientAt f v d := correction_gradient (family_gradient g h n (1,r,μ) d)
    ((smooth_physicalMorse g n b).differentiable (by simp) d)
  have normed : HasGradientAt absF v d := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact df.hasFDerivAt.add_const k
  let H := trialHeight g n
  have vals : (fun y => markBase g h n r b k y + μ*markHeight g n y) = absF ∘ e.symm := by
    funext y
    simp only [absF,f,Function.comp_apply,familyAction,sub_self,zero_mul,one_mul,zero_add,
      markBase,physicalMorse,markHeight]
    change physicalAction g h n (r,e.symm y) + SimultaneousMorse.correction b y + k + μ*H (e.symm y) =
      physicalAction g h n (r,e.symm y) + μ*H (e.symm y) + SimultaneousMorse.correction b (e (e.symm y)) + k
    rw [e.apply_symm_apply]
    ring
  have full : F = liftedAction p absF H ∘ w.symm := by
    change stabilized p _ (H ∘ e.symm) = _
    rw [vals]
    exact (coordinates_action e p absF H).symm
  have grad := lifted_gradient p z normed (gradient_trialHeight g n d)
  have zero : fderiv ℝ (liftedAction p absF H) z = 0 := by
    change fderiv ℝ F (w z) = 0 at hc
    rw [full] at hc
    exact (FlowCoordinates.critical_comp w grad.differentiableAt).mp hc
  rw [grad.hasFDerivAt.fderiv] at zero
  have allzero : liftedGradient p H z v u = 0 := (InnerProductSpace.toDual ℝ (Lifted (C n))).injective
    (zero.trans (map_zero _).symm)
  have spatial := congrArg WithLp.snd allzero
  change familyGradient g h n ((1,r,μ),d) + ∇ (physicalMorse g n b) d +
    ((z.fst+2)*deriv p.k (trialHeight g n d)) • u = 0 at spatial
  rw [sampled_gradient] at spatial
  rw [add_smul]
  convert spatial using 1
  abel

theorem marked_wall_force {A R κ : ℝ} (p : Transition A R κ) (n : ℕ) (μ : ℝ)
    (z : Lifted (C n)) (slab : z.fst ∈ Set.Icc (-2:ℝ) 2) :
    let s := μ+(z.fst+2)*deriv p.k (trialHeight g n z.snd)
    let q := s • harmonicGradient g n z.snd
    (∀ x, (field g q.val x).2.1 = 0) ∧ ‖q‖ ≤ |μ| + 4*κ := by
  intro s q
  refine ⟨fun x => ?_,?_⟩
  · change s • (field g (harmonicGradient g n z.snd).val x).2.1 = 0
    rw [harmonic_spinor,smul_zero]
  · have hk := p.slope (trialHeight g n z.snd)
    have hs : 0 ≤ z.fst+2 := by linarith [slab.1]
    have bound : |(z.fst+2)*deriv p.k (trialHeight g n z.snd)| ≤ 4*κ := by
      rw [abs_mul,abs_of_nonneg hs,abs_of_nonneg hk.1]
      exact mul_le_mul (by linarith [slab.2]) hk.2 hk.1 (by norm_num)
    change ‖s • harmonicGradient g n z.snd‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ |s| * 1 := mul_le_mul_of_nonneg_left (harmonic_norm g n z.snd) (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact (abs_add_le ..).trans (add_le_add le_rfl bound)

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
