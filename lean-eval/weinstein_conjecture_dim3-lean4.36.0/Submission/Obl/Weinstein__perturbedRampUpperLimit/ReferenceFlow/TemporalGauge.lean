-- Adapted from this LOT tree, o058/x0145 at 0423559, TemporalGauge.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.TimePrimitive
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderSpatial
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.PhaseSobolev
import Submission.Obl.Weinstein__hessianSpectralWindows.UnitaryGauge
import Submission.Lib.FramedFloerTransport

/-! # Temporal gauge for a smooth extended monopole trajectory -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.TemporalGauge

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedFloerTransport
open Submission.Lib.FramedWeitzenbock Submission.Lib.FramedRampEstimate
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleActionHalfArcs (circlePhase circlePhase_smooth circlePhase_frame_deriv)
open MeasureTheory Set
open scoped Manifold ContDiff Interval

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [I.Boundaryless]

theorem curl_sub_gradient (f : Frame I M) {B : M → Fin 3 → ℝ} {θ : M → ℝ}
    (hB : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ B) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (x : M) (j : Fin 3) :
    f.curl (fun y k => B y k - f.deriv k θ y) x j = f.curl B x j := by
  have hd (i k : Fin 3) :
      f.deriv i (fun y => B y k - f.deriv k θ y) x =
      f.deriv i (fun y => B y k) x - f.deriv i (f.deriv k θ) x := by
    have hb := (ContinuousLinearMap.proj k : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contMDiff.comp hB
    exact DFunLike.congr_fun (((hb.mdifferentiable (by simp) x).hasMFDerivAt.sub
      ((frame_deriv_smooth f hθ k).mdifferentiable (by simp) x).hasMFDerivAt).mfderiv) (f.vec i x)
  have he := frame_deriv_commutator f hθ (j+1) (j+2) x
  simp only [Frame.curl,hd,mul_sub,Finset.sum_sub_distrib]
  simp only [smul_eq_mul] at he
  linarith only [he]

private theorem unit (s : ℝ) : circlePhase s * star (circlePhase s) = 1 := by
  change circlePhase s * (starRingEnd ℂ) (circlePhase s) = 1
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,show ‖circlePhase s‖ = 1 from Complex.norm_exp_ofReal_mul_I _]
  norm_num

/-- Removing a time component preserves the trajectory's spatial curvature,
cancels its scalar spinor velocity, and preserves its spinor mass. -/
theorem to_temporal (f : Frame I M) {B : ℝ × M → Fin 3 → ℝ} {Φ : ℝ × M → Spinor} {z : ℝ × M → ℝ}
    (hB : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,Fin 3 → ℝ) ∞ B)
    (hΦ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,Spinor) ∞ Φ)
    (hz : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ z)
    (hs : ∀ t x, HasDerivAt (fun s => Φ (s,x))
      (-f.dirac (fun y => B (t,y)) (fun y => Φ (t,y)) x - (Complex.I * (z (t,x):ℂ)) • Φ (t,x)) t) :
    ∃ (P : ℝ × M → Fin 3 → ℝ) (ψ : ℝ × M → Spinor),
      ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,Fin 3 → ℝ) ∞ P ∧ ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,Spinor) ∞ ψ ∧
      (∀ t x j, f.curl (fun y => P (t,y)) x j = f.curl (fun y => B (t,y)) x j) ∧
      (∀ t x j, deriv (fun s => P (s,x) j) t =
        deriv (fun s => B (s,x) j) t - f.deriv j (fun y => z (t,y)) x) ∧
      (∀ t x, deriv (fun s => ψ (s,x)) t = -f.dirac (fun y => P (t,y)) (fun y => ψ (t,y)) x) ∧
      (∀ p, realPair (ψ p) (ψ p) = realPair (Φ p) (Φ p)) ∧
      (∀ p j, moment j (ψ p) = moment j (Φ p)) := by
  let θ := TimePrimitive.primitive z
  have smoothθ := TimePrimitive.smooth hz
  have spatial (t : ℝ) : ContMDiff I 𝓘(ℝ) ∞ (fun x => θ (t,x)) :=
    smoothθ.comp (contMDiff_const.prodMk contMDiff_id)
  let q (p : ℝ × M) := circlePhase (θ p)
  let ψ (p : ℝ × M) := q p • Φ p
  let P (p : ℝ × M) (j : Fin 3) := B p j - f.deriv j (fun y => θ (p.1,y)) p.2
  have smoothq : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,ℂ) ∞ q := circlePhase_smooth.contMDiff.comp smoothθ
  have smoothP : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,Fin 3 → ℝ) ∞ P := by
    apply contMDiff_pi_module_iff.mpr
    intro j
    exact ((ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contMDiff.comp hB).sub
      (smooth_spatial_derivative f j smoothθ)
  refine ⟨P,ψ,smoothP,((ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor)).contDiff.contMDiff.comp smoothq).clm_apply hΦ,fun t x j => curl_sub_gradient f
    (hB.comp (contMDiff_const.prodMk contMDiff_id)) (spatial t) x j,?_,?_,
    fun p => realPair_unit_phase (unit (θ p)) _ _,fun p j => moment_unit_phase (unit (θ p)) j _⟩
  · intro t x j
    have hb : ContDiff ℝ ∞ (fun s => B (s,x) j) :=
      ((ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contMDiff.comp
        (hB.comp (contMDiff_id.prodMk contMDiff_const))).contDiff
    have ht := hasDerivAt_frame_deriv_time f j θ z smoothθ
      (fun t => hz.comp (contMDiff_const.prodMk contMDiff_id)) (TimePrimitive.hasDerivAt hz.continuous) t x
    exact (((hb.differentiable (by simp) t).hasDerivAt).sub ht).deriv
  · intro t x
    let A (y : M) (j : Fin 3) := -f.deriv j (fun y => θ (t,y)) y
    have hA (j : Fin 3) (y : M) :
        f.deriv j (fun y => q (t,y)) y = -(Complex.I * (A y j:ℂ)) * q (t,y) := by
      have hi := circlePhase_frame_deriv f (spatial t) j y
      change _ = ((f.deriv j (fun y => θ (t,y)) y:ℝ):ℂ) * (Complex.I * q (t,y)) at hi
      rw [hi]
      dsimp only [A]
      push_cast
      ring
    have dir := dirac_phase (q := fun y => q (t,y)) (s := fun y => Φ (t,y)) f A (fun y => B (t,y)) (smoothq.comp (contMDiff_const.prodMk contMDiff_id))
      (hΦ.comp (contMDiff_const.prodMk contMDiff_id)) hA x
    have hd : f.dirac (fun y => P (t,y)) (fun y => ψ (t,y)) x =
        q (t,x) • f.dirac (fun y => B (t,y)) (fun y => Φ (t,y)) x := by
      simpa only [P,A,sub_eq_add_neg,ψ] using dir
    rw [hd]
    have diffθ := TimePrimitive.hasDerivAt hz.continuous t x
    have dq : HasDerivAt (fun s => q (s,x)) (q (t,x) * ((z (t,x):ℂ) * Complex.I)) t :=
      ((diffθ.ofReal_comp).mul_const Complex.I).cexp
    have dψ := (dq.smul (hs t x)).deriv
    simp only [Pi.smul_def'] at dψ
    change deriv (fun s => q (s,x) • Φ (s,x)) t = _ 
    rw [dψ,smul_sub,smul_neg,smul_smul,show q (t,x) * ((z (t,x):ℂ) * Complex.I) =
      q (t,x) * (Complex.I * (z (t,x):ℂ)) by ring]
    abel

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- The action gain read in the original gauge, with the covariant time
derivative of the connection. -/
def gain (ρ : ℝ → ℝ) (B : ℝ × M → Fin 3 → ℝ) (z : ℝ × M → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, ∫ x,
    -(∑ j, (deriv (fun s => B (s,x) j) t - g.frame.deriv j (fun y => z (t,y)) x)^2) +
    deriv ρ t / 2 * ∑ j, g.frame.components a x j * g.frame.curl (fun y => B (t,y)) x j ∂g.vol

/-- A smooth extended continuation trajectory determines an actual member of
the frozen ramp-gain set at its prescribed ends. -/
theorem gain_mem {h : OneForm I (M := M)} {ρ : ℝ → ℝ} {p q : ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (left : ∀ t ≤ 0, ρ t = p) (right : ∀ t ≥ 1, ρ t = q)
    (speed : ∀ t, ρ t ∈ uIcc p q ∧ |deriv ρ t| ≤ 2*|p-q|)
    {B : ℝ × M → Fin 3 → ℝ} {Φ : ℝ × M → Spinor} {z : ℝ × M → ℝ}
    (hB : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,Fin 3 → ℝ) ∞ B)
    (hΦ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,Spinor) ∞ Φ)
    (hz : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ z)
    (bound : ∃ K : ℝ, ∀ v, realPair (Φ v) (Φ v) ≤ K)
    (hb : ∀ t x j, deriv (fun s => B (s,x) j) t = -g.frame.curl (fun y => B (t,y)) x j +
      moment j (Φ (t,x))/2 - ρ t * g.frame.components a x j + g.frame.curl (g.frame.components h) x j +
      g.frame.deriv j (fun y => z (t,y)) x)
    (hs : ∀ t x, HasDerivAt (fun s => Φ (s,x))
      (-g.frame.dirac (fun y => B (t,y)) (fun y => Φ (t,y)) x - (Complex.I * (z (t,x):ℂ)) • Φ (t,x)) t) :
    gain g ρ B z ∈ rampGains g h p q := by
  obtain ⟨P,ψ,hP,hψ,hc,hd,ht,hm,hn⟩ := to_temporal g.frame hB hΦ hz hs
  refine ⟨ρ,P,ψ,hρ,left,right,speed,hP,hψ,bound.imp (fun K b v => (hm v).le.trans (b v)),?_,ht,?_⟩
  · intro t x j
    rw [hd,hb,hc,hn]
    ring
  · simp only [gain,hd,hc]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.TemporalGauge
