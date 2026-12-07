-- Adapted from this LOT tree, o070/x0183 at fb27250, WeakTrialEnergy.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, WeakTrialEnergy.lean.
-- Adapted from this LOT tree, o060/x0156 at 36a9027, WeakTrialEnergy.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.PhaseTests

/-! # Weak convergence of both physical velocity rows from locally strong fields -/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.PhaseTests

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__expandingSlabGainApproximation
open Submission.Obl.Weinstein__expandingSlabGainApproximation.KineticTests
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onMeasured scalarBlock)
open VariationHilbert ReferenceFlow HessianGradient SpectralBands MeasureTheory Set Filter
open scoped Manifold ContDiff Interval Topology NNReal RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

private def linearTest (l r : ℝ) {Z : ℝ × M → Variation} (hZ : TimePath.Smooth I Z)
    (y : C(ℝ,SectionL2 g)) : ℝ :=
  ⟪y r,path g hZ r⟫ - ⟪y l,path g hZ l⟫ -
    (∫ t in l..r, ⟪y t,path g (TimePath.smooth_dt hZ) t⟫) +
    ∫ t in l..r, ⟪y t,scalarAdjoint g hZ t⟫

private theorem continuous_linearTest (l r : ℝ) {Z : ℝ × M → Variation} (hZ : TimePath.Smooth I Z) :
    Continuous (linearTest g l r hZ) := by
  have integral (z : C(ℝ,SectionL2 g)) : Continuous (fun y : C(ℝ,SectionL2 g) => ∫ t in l..r, ⟪y t,z t⟫) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_eval.inner (𝕜 := ℝ) (z.continuous.comp continuous_snd)) l r
  exact ((((continuous_eval_const r).inner (𝕜 := ℝ) continuous_const).sub
    ((continuous_eval_const l).inner (𝕜 := ℝ) continuous_const)).sub
    (integral (path g (TimePath.smooth_dt hZ)))).add (integral (scalarAdjoint g hZ))

private theorem velocity_test (l r : ℝ) {F Z : ℝ × M → Variation}
    (hF : TimePath.Smooth I F) (hZ : TimePath.Smooth I Z) (sp : ∀ z, (Z z).2.2 = 0) :
    (∫ t in l..r, ⟪path g (smooth_velocity g hF) t,path g hZ t⟫) =
      linearTest g l r hZ (path g hF) + ∫ t in l..r, ⟪path g (smooth_phase hF) t,path g hZ t⟫ := by
  simp_rw [test_identity g hF hZ sp]
  let dt := fun t => ⟪path g (TimePath.smooth_dt hF) t,path g hZ t⟫
  let a := fun t => ⟪path g hF t,scalarAdjoint g hZ t⟫
  let p := fun t => ⟪path g (smooth_phase hF) t,path g hZ t⟫
  have cd : Continuous dt := (path g (TimePath.smooth_dt hF)).continuous.inner (path g hZ).continuous
  have ca : Continuous a := (path g hF).continuous.inner (scalarAdjoint g hZ).continuous
  have cp : Continuous p := (path g (smooth_phase hF)).continuous.inner (path g hZ).continuous
  change (∫ t in l..r, (dt t+a t)+p t) = _
  rw [intervalIntegral.integral_add (f := fun t => dt t+a t) (g := p) ((cd.add ca).intervalIntegrable ..)
    (cp.intervalIntegrable ..),intervalIntegral.integral_add (f := dt) (g := a) (cd.intervalIntegrable ..) (ca.intervalIntegrable ..)]
  unfold dt
  rw [parts (hasDerivAt_path g hF) (hasDerivAt_path g hZ) (path g (TimePath.smooth_dt hF)).continuous
    (path g (TimePath.smooth_dt hZ)).continuous]
  rfl

/-- The entire magnetic and spinor velocity converges weakly against smooth
spatial tests under local strong physical convergence of the fields alone. -/
theorem weak_velocity {F : ℕ → ℝ × M → Variation} {W Z : ℝ × M → Variation}
    (hF : ∀ n, TimePath.Smooth I (F n)) (hW : TimePath.Smooth I W) (hZ : TimePath.Smooth I Z)
    (sp : ∀ p, (Z p).2.2 = 0) (hc : Tendsto (fun n => path g (hF n)) atTop (𝓝 (path g hW)))
    (l r : ℝ) (hlr : l ≤ r) :
    Tendsto (fun n => ∫ t in l..r, ⟪path g (smooth_velocity g (hF n)) t,path g hZ t⟫) atTop
      (𝓝 (∫ t in l..r, ⟪path g (smooth_velocity g hW) t,path g hZ t⟫)) := by
  have e (n : ℕ) := velocity_test g l r (hF n) hZ sp
  rw [funext e,velocity_test g l r hW hZ sp]
  exact (((continuous_linearTest g l r hZ).tendsto _).comp hc).add (integral_limit g hF hW hZ hc l r hlr)

/-- A varying sequence of upper budgets passes to the complete kinetic energy.
Only the smooth limiting velocity is used as the quadratic dual test. -/
theorem energy_limit {F : ℕ → ℝ × M → Variation} {W : ℝ × M → Variation}
    (hF : ∀ n, TimePath.Smooth I (F n)) (hW : TimePath.Smooth I W)
    (hc : Tendsto (fun n => path g (hF n)) atTop (𝓝 (path g hW)))
    (l r : ℝ) (hlr : l ≤ r) {B : ℕ → ℝ} {b : ℝ} (hb : Tendsto B atTop (𝓝 b))
    (budget : ∀ᶠ n in atTop, (∫ t in l..r, ‖path g (smooth_velocity g (hF n)) t‖^2) ≤ B n) :
    (∫ t in l..r, ‖path g (smooth_velocity g hW) t‖^2) ≤ b := by
  let Y := fun n => path g (smooth_velocity g (hF n))
  let y := path g (smooth_velocity g hW)
  let K := ∫ t in l..r, ‖y t‖^2
  have weak : Tendsto (fun n => ∫ t in l..r, ⟪Y n t,y t⟫) atTop (𝓝 K) := by
    simpa only [K,y,Y,real_inner_self_eq_norm_sq] using
      weak_velocity g hF hW (smooth_velocity g hW) (fun _ => rfl) hc l r hlr
  have conv := (weak.const_mul 2).sub_const K
  rw [show (2:ℝ)*K-K = K by ring] at conv
  apply le_of_tendsto_of_tendsto conv hb
  filter_upwards [budget] with n hn
  have h₁ : Continuous (fun t => 2*⟪Y n t,y t⟫) := ((Y n).continuous.inner y.continuous).const_mul 2
  have h₂ : Continuous (fun t => ‖y t‖^2) := y.continuous.norm.pow 2
  have h₃ : Continuous (fun t => ‖Y n t‖^2) := (Y n).continuous.norm.pow 2
  have mono := intervalIntegral.integral_mono_on (μ := volume) hlr
    (f := fun t => 2*⟪Y n t,y t⟫-‖y t‖^2) (g := fun t => ‖Y n t‖^2)
    ((h₁.sub h₂).intervalIntegrable ..) (h₃.intervalIntegrable ..) (fun t _ => by
      have sq := sq_nonneg ‖Y n t-y t‖
      rw [norm_sub_sq_real] at sq
      linarith only [sq])
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable ..) (h₂.intervalIntegrable ..),
    intervalIntegral.integral_const_mul] at mono
  exact mono.trans hn

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.PhaseTests
