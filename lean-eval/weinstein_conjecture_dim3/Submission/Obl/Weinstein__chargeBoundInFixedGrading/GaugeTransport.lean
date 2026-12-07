import Submission.Obl.Weinstein__chargeBoundInFixedGrading.WindowTransport
import Submission.Obl.Weinstein__chargeBoundInFixedGrading.UnitaryGauge

/-! # Real window gradings of gauge-equivalent zero-spinor configurations -/

namespace Submission.Obl.Weinstein__chargeBoundInFixedGrading

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M]

/-- Recover the global phase connection from the local logarithms of a gauge. -/
private theorem phase_of_unitaryGauge {A P : OneForm I (M := M)} {z : M → ℂ}
    (hz : UnitaryGauge A P z) :
    ∃ h : ContMDiff I 𝓘(ℝ,ℂ) ∞ z, (∀ x, z x * star (z x) = 1) ∧ P = A + phaseConnection h := by
  have hs : ContMDiff I 𝓘(ℝ,ℂ) ∞ z := by
    intro x
    obtain ⟨f,hf,hlog⟩ := hz x
    have he : ContDiff ℝ ∞ (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) :=
      (Complex.contDiff_exp (𝕜 := ℝ)).comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
    exact ((he.contMDiff.comp hf) x).congr_of_eventuallyEq (hlog.mono fun _ hy ↦ hy.1)
  refine ⟨hs, ?_, ?_⟩
  · intro x
    obtain ⟨f,_,hlog⟩ := hz x
    rw [hlog.self_of_nhds.1, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  · ext x v
    obtain ⟨f,hf,hlog⟩ := hz x
    have hc : (fun y ↦ (z y).re) =ᶠ[𝓝 x] Real.cos ∘ f :=
      hlog.mono fun y hy ↦ (congrArg Complex.re hy.1).trans (Complex.exp_ofReal_mul_I_re _)
    have hi : (fun y ↦ (z y).im) =ᶠ[𝓝 x] Real.sin ∘ f :=
      hlog.mono fun y hy ↦ (congrArg Complex.im hy.1).trans (Complex.exp_ofReal_mul_I_im _)
    have hdf := (hf.mdifferentiable (by simp) x).hasMFDerivAt
    have dc := DFunLike.congr_fun
      (((Real.hasDerivAt_cos (f x)).hasFDerivAt.hasMFDerivAt.comp x hdf).mfderiv) v
    have ds := DFunLike.congr_fun
      (((Real.hasDerivAt_sin (f x)).hasFDerivAt.hasMFDerivAt.comp x hdf).mfderiv) v
    have hre : mvfderiv I (fun y ↦ (z y).re) x v = mvfderiv I f x v * -Real.sin (f x) := calc
      _ = (mfderiv I 𝓘(ℝ) (Real.cos ∘ f) x v : ℝ) := DFunLike.congr_fun hc.mfderiv_eq v
      _ = _ := dc
    have him : mvfderiv I (fun y ↦ (z y).im) x v = mvfderiv I f x v * Real.cos (f x) := calc
      _ = (mfderiv I 𝓘(ℝ) (Real.sin ∘ f) x v : ℝ) := DFunLike.congr_fun hi.mfderiv_eq v
      _ = _ := ds
    change P x v = A x v + phaseConnection hs x v
    rw [hlog.self_of_nhds.2, phaseConnection_apply, hre, him, hlog.self_of_nhds.1,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
    change A x v - mvfderiv I f x v = A x v +
      (Real.sin (f x) * (mvfderiv I f x v * -Real.sin (f x)) -
      Real.cos (f x) * (mvfderiv I f x v * Real.cos (f x)))
    linear_combination (mvfderiv I f x v) * Real.sin_sq_add_cos_sq (f x)

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- Local symmetric cuts give a finite window grading of the bare connection path. -/
theorem exists_zero_spinor_grading (r : ℝ) (A : OneForm I (M := M)) (F : TwoForm I (M := M)) :
    ∃ k : ℤ, HasGrading g r ⟨A,F,0⟩ k := by
  let u : Configuration I M := ⟨A,F,0⟩
  have square := regular_hessian_square g r (fun _ ↦ u) Prod.snd (fun _ ↦ contMDiff_const)
    ((frame_components_continuous g A).comp continuous_snd) continuous_const continuous_snd
  obtain ⟨_,_,k,_,_,_,hk,_,_⟩ := square.indices
  exact ⟨k, (hasGrading_iff_windowIndex g r u k).mpr hk⟩

/-- The circle gauge supplied by the bounded primitive construction preserves the
real grading, with the fixed reference and the same convention at zero. -/
theorem zero_spinor_grading_of_gauge (r : ℝ) {A P : OneForm I (M := M)} {z : M → ℂ}
    {F : TwoForm I (M := M)} {k : ℤ} (hz : UnitaryGauge A P z)
    (hk : HasGrading g r ⟨A,F,0⟩ k) : HasGrading g r ⟨P,F,0⟩ k := by
  obtain ⟨hs,h1,hP⟩ := phase_of_unitaryGauge hz
  let u : Configuration I M := ⟨A,F,0⟩
  have square : WindowData.RegularSquare (gaugeSquareWindow g hs r u) := by
    apply regular_hessian_square g r (fun p ↦ gaugeSquare hs u p.1 p.2) (fun _ ↦ 1)
    · intro p
      simpa [gaugeSquare, u] using (contMDiff_const (c := (0 : Spinor)) :
        ContMDiff I 𝓘(ℝ,Spinor) ∞ (fun _ : M ↦ (0 : Spinor)))
    · change Continuous (fun p : (ℝ × ℝ) × M ↦ p.1.2 • g.frame.components A p.2 +
        (p.1.2 + p.1.1*(1-p.1.2)) • g.frame.components (phaseConnection hs) p.2)
      have hA := frame_components_continuous g A
      have hG := frame_components_continuous g (phaseConnection hs)
      fun_prop
    · simpa [gaugeSquare, u] using
        (continuous_const : Continuous (fun _ : (ℝ × ℝ) × M ↦ (0 : Spinor)))
    · exact continuous_const
  have h := (hasGrading_gaugeChange g hs h1 r u square k).mpr hk
  simpa only [gaugeChange, u, Pi.zero_def, smul_zero, ← hP] using h

end
end Submission.Obl.Weinstein__chargeBoundInFixedGrading
