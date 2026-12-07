import Submission.Obl.Weinstein__chargeBoundInFixedGrading.GaugeReflection
import Submission.Lib.GaugePatching.ExactGauge

-- Adapted from o008, origin/split/s005, UnitaryGauge.lean and ExteriorForm.lean.

/-! # The connection of a unitary phase -/

namespace Submission.Obl.Weinstein__chargeBoundInFixedGrading

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.GaugePatching (gaugeDifferential)
open scoped Manifold ContDiff

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- Product of a smooth function and a smooth one-form. -/
def scaleCovector {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ) ∞ b) (P : OneForm I (M := M)) :
    OneForm I (M := M) := ⟨fun x => b x • P x, hb.smul_section P.contMDiff⟩

omit [IsManifold I ∞ M] in
private theorem phaseReal_smooth {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y => (q y).re) := Complex.reCLM.contDiff.contMDiff.comp hq

omit [IsManifold I ∞ M] in
private theorem phaseImag_smooth {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y => (q y).im) := Complex.imCLM.contDiff.contMDiff.comp hq

/-- The real connection −Im(conj(q) dq) of a smooth unitary change of phase. -/
def phaseConnection {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) : OneForm I (M := M) :=
  scaleCovector (phaseImag_smooth hq) (gaugeDifferential (phaseReal_smooth hq)) -
    scaleCovector (phaseReal_smooth hq) (gaugeDifferential (phaseImag_smooth hq))

theorem phaseConnection_apply {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (x : M) (v : TangentSpace I x) :
    phaseConnection hq x v = (q x).im * mvfderiv I (fun y => (q y).re) x v -
      (q x).re * mvfderiv I (fun y => (q y).im) x v := rfl

omit [IsManifold I ∞ M] in
private theorem scalar_deriv_mul {s z : M → ℝ} (hs : ContMDiff I 𝓘(ℝ) ∞ s) (hz : ContMDiff I 𝓘(ℝ) ∞ z)
    (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => s y * z y) x v = s x * mvfderiv I z x v + z x * mvfderiv I s x v :=
  DFunLike.congr_fun (mvfderiv_fun_mul (hs.mdifferentiable (by simp) x) (hz.mdifferentiable (by simp) x)) v

omit [IsManifold I ∞ M] in
private theorem scalar_deriv_add {s z : M → ℝ} (hs : ContMDiff I 𝓘(ℝ) ∞ s) (hz : ContMDiff I 𝓘(ℝ) ∞ z)
    (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => s y + z y) x v = mvfderiv I s x v + mvfderiv I z x v :=
  DFunLike.congr_fun (((hs.mdifferentiable (by simp) x).hasMFDerivAt.add (hz.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv) v

/-- Both component derivatives of a unit phase are determined by its real connection. -/
theorem unit_phase_component_derivatives {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (h1 : ∀ x, q x * star (q x) = 1) (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => (q y).re) x v = (q x).im * phaseConnection hq x v ∧
    mvfderiv I (fun y => (q y).im) x v = -(q x).re * phaseConnection hq x v := by
  let s (y : M) := (q y).re
  let z (y : M) := (q y).im
  have hs : ContMDiff I 𝓘(ℝ) ∞ s := phaseReal_smooth hq
  have hz : ContMDiff I 𝓘(ℝ) ∞ z := phaseImag_smooth hq
  have hid (y : M) : s y * s y + z y * z y = 1 := by
    simpa [s,z,Complex.mul_re] using congrArg Complex.re (h1 y)
  have hnorm := hid x
  have hzero : mvfderiv I (fun y => s y*s y + z y*z y) x v = 0 := by
    rw [funext hid, mvfderiv_const]; rfl
  have hsum := scalar_deriv_add (hs.mul hs) (hz.mul hz) x v
  change mvfderiv I (fun y => s y*s y + z y*z y) x v =
    mvfderiv I (fun y => s y*s y) x v + mvfderiv I (fun y => z y*z y) x v at hsum
  rw [hsum, scalar_deriv_mul hs hs, scalar_deriv_mul hz hz] at hzero
  let ds := mvfderiv I s x v
  let dz := mvfderiv I z x v
  have ht : s x * ds + z x * dz = 0 := by dsimp only [ds,dz]; linarith only [hzero]
  change ds = z x * (z x * ds - s x * dz) ∧ dz = -(s x) * (z x * ds - s x * dz)
  constructor
  · linear_combination -ds * hnorm + s x * ht
  · linear_combination -dz * hnorm + z x * ht

theorem unit_phase_derivative {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (h1 : ∀ x, q x * star (q x) = 1) (x : M) (v : TangentSpace I x) :
    mvfderiv I q x v = -(Complex.I * (phaseConnection hq x v : ℂ)) * q x := by
  have hR : (mvfderiv I q x v).re = mvfderiv I (fun y => (q y).re) x v :=
    (DFunLike.congr_fun ((Complex.reCLM.hasFDerivAt.hasMFDerivAt.comp x
      (hq.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv) v).symm
  have hI : (mvfderiv I q x v).im = mvfderiv I (fun y => (q y).im) x v :=
    (DFunLike.congr_fun ((Complex.imCLM.hasFDerivAt.hasMFDerivAt.comp x
      (hq.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv) v).symm
  obtain ⟨hr,hi⟩ := unit_phase_component_derivatives hq h1 x v
  apply Complex.ext
  · simp [hR,hr,Complex.mul_re,Complex.mul_im,mul_comm]
  · simp [hI,hi,Complex.mul_re,Complex.mul_im,mul_comm]

/-- The real inner product of spinors is invariant under a common unit phase. -/
theorem realPair_unit_phase {z : ℂ} (hz : z * star z = 1) (s w : Spinor) :
    realPair (z • s) (z • w) = realPair s w := by
  have h : star (z * s.1) * (z * w.1) + star (z * s.2) * (z * w.2) =
      (z * star z) * (star s.1 * w.1 + star s.2 * w.2) := by simp only [star_mul]; ring
  rw [hz, one_mul] at h
  exact congrArg Complex.re h

/-- A global change of trivialization by a smooth phase. -/
def gaugeChange {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (u : Configuration I M) : Configuration I M :=
  ⟨u.potential + phaseConnection hq, u.curvature, fun x => q x • u.spinor x⟩

end

end Submission.Obl.Weinstein__chargeBoundInFixedGrading
