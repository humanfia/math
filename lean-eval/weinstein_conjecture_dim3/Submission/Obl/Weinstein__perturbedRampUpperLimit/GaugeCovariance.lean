import Submission.Obl.Weinstein__perturbedRampUpperLimit.Lorenz
import Submission.Obl.Weinstein__hessianSpectralWindows.UnitaryGauge
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.PhaseSobolev

/-! # Covariant time derivatives and the unitary gauge of a temporal cylinder -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.Lorenz.Angle

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleActionHalfArcs
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [I.Boundaryless] (Q : Angle I M)

def phase (p : ℝ × M) := circlePhase (-Q.θ p)
def rotate (S : ℝ × M → Spinor) (p : ℝ × M) := Q.phase p • S p

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] in
theorem norm_phase (p : ℝ × M) : ‖Q.phase p‖ = 1 := Complex.norm_exp_ofReal_mul_I _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] in
theorem unit_phase (p : ℝ × M) : Q.phase p * star (Q.phase p) = 1 := by
  change Q.phase p * (starRingEnd ℂ) (Q.phase p) = 1
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Q.norm_phase]
  norm_num

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] in
theorem smooth_phase : TimePath.Smooth I Q.phase := circlePhase_smooth.contMDiff.comp Q.hθ.neg

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] in
theorem smooth_rotate {S : ℝ × M → Spinor} (hS : TimePath.Smooth I S) :
    TimePath.Smooth I (Q.rotate S) :=
  (ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor)).isBoundedBilinearMap.contDiff.contMDiff.comp
    (Q.smooth_phase.prodMk_space hS)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] in
theorem rotate_length (S : ℝ × M → Spinor) (p : ℝ × M) :
    realPair (Q.rotate S p) (Q.rotate S p) = realPair (S p) (S p) :=
  realPair_unit_phase (Q.unit_phase p) _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] in
theorem rotate_moment (S : ℝ × M → Spinor) (p : ℝ × M) (j : Fin 3) :
    moment j (Q.rotate S p) = moment j (S p) := moment_unit_phase (Q.unit_phase p) _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] in
theorem phase_derivative (t : ℝ) (x : M) :
    HasDerivAt (fun r => Q.phase (r,x)) (-(Complex.I * (Q.z (t,x) : ℂ)) * Q.phase (t,x)) t := by
  have h := ((Q.derivative t x).neg.ofReal_comp.mul_const Complex.I).cexp
  apply h.congr_deriv
  simp only [phase,circlePhase,Pi.neg_apply]
  push_cast
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] in
theorem spin_velocity {S : ℝ × M → Spinor} (hS : TimePath.Smooth I S) (t : ℝ) (x : M) :
    TimePath.dt (Q.rotate S) (t,x) + (Complex.I * (Q.z (t,x) : ℂ)) • Q.rotate S (t,x) =
      Q.phase (t,x) • TimePath.dt S (t,x) := by
  have h := (Q.phase_derivative t x).smul (TimePath.hasDerivAt_slice hS t x)
  change deriv (fun s => Q.phase (s,x) • S (s,x)) t + _ = _
  change HasDerivAt (fun s => Q.phase (s,x) • S (s,x)) _ t at h
  rw [h.deriv]
  simp only [rotate,smul_smul,neg_mul,neg_smul]
  abel

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem dirac_rotate (f : Frame I M) (B : ℝ × M → Fin 3 → ℝ) {S : ℝ × M → Spinor}
    (hS : TimePath.Smooth I S) (t : ℝ) (x : M) :
    f.dirac (fun y => Q.translate f B (t,y)) (fun y => Q.rotate S (t,y)) x =
      Q.phase (t,x) • f.dirac (fun y => B (t,y)) (fun y => S (t,y)) x := by
  have hθ : ContMDiff I 𝓘(ℝ) ∞ (fun y => Q.θ (t,y)) := Q.hθ.comp (contMDiff_const.prodMk contMDiff_id)
  apply dirac_phase f (fun y j => f.deriv j (fun w => Q.θ (t,w)) y)
    (fun y => B (t,y)) (Q.smooth_phase.comp (contMDiff_const.prodMk contMDiff_id))
    (hS.comp (contMDiff_const.prodMk contMDiff_id))
  intro j y
  have eq : f.deriv j (fun w => -Q.θ (t,w)) y = -f.deriv j (fun w => Q.θ (t,w)) y :=
    frame_deriv_linear f (-ContinuousLinearMap.id ℝ ℝ) hθ j y
  change f.deriv j (fun w => circlePhase (-Q.θ (t,w))) y = _
  rw [circlePhase_frame_deriv f hθ.neg,eq,Complex.real_smul]
  simp only [Function.comp_apply,id_eq,phase]
  push_cast
  ring

theorem curl_translate (f : Frame I M) {B : ℝ × M → Fin 3 → ℝ} (hB : TimePath.Smooth I B)
    (t : ℝ) (x : M) (j : Fin 3) :
    f.curl (fun y => Q.translate f B (t,y)) x j = f.curl (fun y => B (t,y)) x j := by
  let θ (y : M) := Q.θ (t,y)
  have hθ : ContMDiff I 𝓘(ℝ) ∞ θ := Q.hθ.comp (contMDiff_const.prodMk contMDiff_id)
  have h (i : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun y => B (t,y) i) :=
    (contMDiff_pi_module_iff.mp hB i).comp (contMDiff_const.prodMk contMDiff_id)
  have comm := frame_deriv_commutator f hθ (j+1) (j+2) x
  simp only [smul_eq_mul] at comm
  change f.curl (fun y i => B (t,y) i+f.deriv i θ y) x j = _
  simp only [Frame.curl,frame_deriv_add f (h _) (frame_deriv_smooth f hθ _),mul_add,Finset.sum_add_distrib]
  linarith only [comm]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
theorem form_dt_apply {B : ℝ × M → Fin 3 → ℝ} (hB : TimePath.Smooth I B) (t : ℝ) (x : M) (j : Fin 3) :
    deriv (fun s => B (s,x) j) t = TimePath.dt B (t,x) j :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt.comp_hasDerivAt t
    (TimePath.hasDerivAt_slice hB t x)).deriv

omit [FiniteDimensional ℝ E] in
theorem form_velocity (f : Frame I M) {B : ℝ × M → Fin 3 → ℝ} (hB : TimePath.Smooth I B)
    (t : ℝ) (x : M) (j : Fin 3) :
    deriv (fun s => Q.translate f B (s,x) j) t - f.deriv j (fun y => Q.z (t,y)) x =
      deriv (fun s => B (s,x) j) t := by
  have ht := Submission.Lib.FramedRampEstimate.hasDerivAt_frame_deriv_time f j Q.θ Q.z Q.hθ
    (fun s => Q.hz.comp (contMDiff_const.prodMk contMDiff_id)) Q.derivative t x
  have hb := TimePath.hasDerivAt_slice ((contMDiff_pi_module_iff.mp hB) j) t x
  change deriv (fun s => B (s,x) j + f.deriv j (fun y => Q.θ (s,y)) x) t - _ = _
  have h := hb.add ht
  change HasDerivAt (fun s => B (s,x) j + f.deriv j (fun y => Q.θ (s,y)) x) _ t at h
  rw [h.deriv,add_sub_cancel_right]
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The full spinor defect is rotated unitarily. -/
theorem spin_defect (f : Frame I M) (B : ℝ × M → Fin 3 → ℝ) {S : ℝ × M → Spinor}
    (hS : TimePath.Smooth I S) (t : ℝ) (x : M) :
    ‖TimePath.dt (Q.rotate S) (t,x) +
        f.dirac (fun y => Q.translate f B (t,y)) (fun y => Q.rotate S (t,y)) x +
        (Complex.I * (Q.z (t,x) : ℂ)) • Q.rotate S (t,x)‖ =
      ‖TimePath.dt S (t,x) + f.dirac (fun y => B (t,y)) (fun y => S (t,y)) x‖ := by
  rw [Q.dirac_rotate f B hS,add_right_comm,Q.spin_velocity hS,← smul_add,norm_smul,Q.norm_phase,one_mul]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.Lorenz.Angle
