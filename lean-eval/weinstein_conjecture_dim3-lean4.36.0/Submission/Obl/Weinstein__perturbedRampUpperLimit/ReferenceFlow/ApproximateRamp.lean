-- Adapted from this LOT tree, o058/x0146 at fb4a70a, ApproximateRamp.lean.
import Submission.Lib.FloerContinuationData
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.PhysicalGain
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.KineticCompact

/-! # Physical trajectories and the kinetic estimate in the perturbed ramp condition -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ApproximateRamp

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FloerContinuationData
open Submission.Lib.FramedWeitzenbock Submission.Lib.FramedRampEstimate
open Submission.Obl.Weinstein__hessianSpectralWindows
open PhysicalGain MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Interval

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c) (h : OneForm I (M := M)) (ρ : ℝ → ℝ) (K δ : ℝ)

def spinVelocity (Φ : ℝ × M → Spinor) (p : ℝ × M) := deriv (fun s => Φ (s,p.2)) p.1

def rate (B : ℝ × M → Row) (Φ : ℝ × M → Spinor) (t : ℝ) :=
  ∫ x, (∑ j, (velocity B (t,x) j)^2) + realPair (spinVelocity Φ (t,x)) (spinVelocity Φ (t,x)) ∂g.vol

/-- The witnesses of membership in the public approximate gain set. -/
structure Trajectory where
  B : ℝ × M → Row
  Φ : ℝ × M → Spinor
  smoothB : Smooth (I := I) B
  smoothΦ : Smooth (I := I) Φ
  spin : ∀ p, realPair (Φ p) (Φ p) ≤ K
  energy : ∀ T : ℝ, 0 ≤ T → (∫ u in -T..T, rate g B Φ u) ≤ K
  connection : ∀ t x j, |velocity B (t,x) j + g.frame.curl (fun y => B (t,y)) x j -
    moment j (Φ (t,x))/2 + ρ t * g.frame.components a x j - g.frame.curl (g.frame.components h) x j| ≤ δ
  dirac : ∀ t x, ‖spinVelocity Φ (t,x) + g.frame.dirac (fun y => B (t,y)) (fun y => Φ (t,y)) x‖ ≤ δ

variable {h ρ K δ}
theorem witnesses {v : ℝ} (hv : v ∈ approximateGains g h ρ K δ) :
    ∃ P : Trajectory g h ρ K δ, TemporalGauge.gain g ρ P.B 0 = v := by
  obtain ⟨B,Φ,hB,hΦ,hS,hE,hc,hd,rfl⟩ := hv
  refine ⟨⟨B,Φ,hB,hΦ,hS,hE,hc,hd⟩,?_⟩
  have zero (j : Fin 3) (x : M) : g.frame.deriv j (fun _ => (0:ℝ)) x = 0 := by
    rw [Frame.deriv,mfderiv_const]; rfl
  simp only [TemporalGauge.gain,Pi.zero_apply,zero,sub_zero]

abbrev SpinFiber := WithLp 2 Spinor
def spinLift : Spinor ≃L[ℝ] SpinFiber := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm

variable [CompactSpace M] [BorelSpace M] [IsFiniteMeasure g.vol]

def spinPath {Φ : ℝ × M → Spinor} (hΦ : Continuous Φ) : C(ℝ,Lp SpinFiber 2 g.vol) :=
  MeasuredCylinder.measured g.vol (spinLift.continuous.comp hΦ)

theorem norm_spin_sq {Φ : ℝ × M → Spinor} (hΦ : Continuous Φ) (t : ℝ) :
    ‖spinPath g hΦ t‖^2 = ∫ x, realPair (Φ (t,x)) (Φ (t,x)) ∂g.vol := by
  calc
    _ = inner ℝ (spinPath g hΦ t) (spinPath g hΦ t) := (real_inner_self_eq_norm_sq _).symm
    _ = _ := by
      rw [spinPath,MeasuredCylinder.inner_measured]
      apply integral_congr_ae
      filter_upwards with x
      rw [real_inner_self_eq_norm_sq,WithLp.prod_norm_sq_eq_of_L2,← spinPair_value,spinPair_self]
      rfl

theorem spin_deriv {Φ : ℝ × M → Spinor} (hΦ : Smooth (I := I) Φ) (t : ℝ) :
    HasDerivAt (spinPath g hΦ.continuous) (spinPath g (smooth_time_derivative Φ hΦ).continuous t) t := by
  apply MeasuredCylinder.hasDerivAt
  intro s x
  apply spinLift.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
  exact ((hΦ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) s).hasDerivAt

variable (P : Trajectory g h ρ K δ)

theorem rate_eq (t : ℝ) :
    rate g P.B P.Φ t = ‖row g (smooth_velocity P.smoothB).continuous t‖^2 +
      ‖spinPath g (smooth_time_derivative P.Φ P.smoothΦ).continuous t‖^2 := by
  rw [norm_row_sq,norm_spin_sq]
  have h₁ : Continuous (fun x => ∑ j, (velocity P.B (t,x) j)^2) :=
    continuous_finsetSum _ fun j _ => (((contMDiff_pi_module_iff.mp (smooth_velocity P.smoothB) j).continuous.comp
      (continuous_const.prodMk continuous_id)).pow 2)
  have h₂ : ContMDiff I 𝓘(ℝ,Spinor) ∞ (fun x => spinVelocity P.Φ (t,x)) :=
    (smooth_time_derivative P.Φ P.smoothΦ).comp (contMDiff_const.prodMk contMDiff_id)
  have hs : Continuous (fun x => realPair (spinVelocity P.Φ (t,x)) (spinVelocity P.Φ (t,x))) := by
    simpa only [spinPair_value] using (spinPair_smooth h₂ h₂).continuous
  exact integral_add (h₁.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hs.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem rate_continuous : Continuous (rate g P.B P.Φ) := by
  rw [funext (rate_eq g P)]
  exact ((row g _).continuous.norm.pow 2).add ((spinPath g _).continuous.norm.pow 2)

theorem kinetic {s t : ℝ} (hst : s ≤ t) :
    (∫ u in s..t, ‖row g (smooth_velocity P.smoothB).continuous u‖^2) ≤ K ∧
    (∫ u in s..t, ‖spinPath g (smooth_time_derivative P.Φ P.smoothΦ).continuous u‖^2) ≤ K := by
  let T := |s|+|t|
  have hT : 0 ≤ T := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hs : -T ≤ s := by dsimp [T]; linarith only [neg_abs_le s,abs_nonneg t]
  have ht : t ≤ T := by dsimp [T]; linarith only [le_abs_self t,abs_nonneg s]
  have he := (intervalIntegral.integral_mono_interval hs hst ht (f := rate g P.B P.Φ) (μ := volume)
    (.of_forall fun u => by rw [rate_eq]; positivity) ((rate_continuous g P).intervalIntegrable ..)).trans (P.energy T hT)
  constructor
  · exact (intervalIntegral.integral_mono_on hst (((row g _).continuous.norm.pow 2).intervalIntegrable ..)
      ((rate_continuous g P).intervalIntegrable ..) (fun t _ => (rate_eq g P t) ▸ le_add_of_nonneg_right (sq_nonneg _))).trans he
  · exact (intervalIntegral.integral_mono_on hst (((spinPath g _).continuous.norm.pow 2).intervalIntegrable ..)
      ((rate_continuous g P).intervalIntegrable ..) (fun t _ => (rate_eq g P t) ▸ le_add_of_nonneg_left (sq_nonneg _))).trans he

theorem displacement (s t : ℝ) :
    dist (row g P.smoothB.continuous t) (row g P.smoothB.continuous s)^2 ≤ |t-s| * K := by
  wlog hst : s ≤ t generalizing s t
  · simpa only [dist_comm (row g P.smoothB.continuous s),abs_sub_comm s t] using this t s (le_of_not_ge hst)
  rw [abs_of_nonneg (sub_nonneg.mpr hst)]
  exact (KineticCompact.dist_sq (deriv_row g P.smoothB) (row g _).continuous hst).trans
    (mul_le_mul_of_nonneg_left (kinetic g P hst).1 (sub_nonneg.mpr hst))

theorem equicontinuity {e : ℕ → ℝ} (F : (n : ℕ) → Trajectory g h ρ K (e n)) :
    UniformEquicontinuous (fun n => (row g (F n).smoothB.continuous : ℝ → Lp Fiber 2 g.vol)) ∧
    UniformEquicontinuous (fun n => (spinPath g (F n).smoothΦ.continuous : ℝ → Lp SpinFiber 2 g.vol)) :=
  ⟨KineticCompact.uniform_time (fun n => deriv_row g (F n).smoothB) (fun _ => (row g _).continuous)
      (fun n T hT => (kinetic g (F n) (neg_le_self hT)).1),
   KineticCompact.uniform_time (fun n => spin_deriv g (F n).smoothΦ) (fun _ => (spinPath g _).continuous)
      (fun n T hT => (kinetic g (F n) (neg_le_self hT)).2)⟩

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ApproximateRamp
