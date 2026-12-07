import Submission.Obl.Weinstein__boundedCoulombGauge.UnitaryGauge
import Submission.Lib.MonopoleCoulomb

/-! # From local real logarithms to a global change of configuration -/

noncomputable section

namespace Submission.Obl.Weinstein__boundedCoulombGauge

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.MonopoleCoulomb
open Submission.Lib.GaugePatching (gaugeDifferential)
open Submission.Obl.Weinstein__smallCurvaturePrimitive (df)
open Filter
open scoped Topology Manifold ContDiff ComplexConjugate

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- Adding an exact form to the target multiplies the phase by the negative exponential. -/
theorem UnitaryGauge.add_exact {P Q : OneForm I (M := M)} {z : M → ℂ} (hz : UnitaryGauge P Q z)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    UnitaryGauge P (Q + gaugeDifferential hφ)
      (fun y => z y * Complex.exp (-(φ y : ℂ) * Complex.I)) := by
  intro x
  obtain ⟨f,hf,he⟩ := hz x
  refine ⟨f - φ, hf.sub hφ, ?_⟩
  filter_upwards [he] with y hy
  constructor
  · rw [hy.1, ← Complex.exp_add]
    congr 1
    simp only [Pi.sub_apply, Complex.ofReal_sub]
    ring
  · ext X
    have hd := DFunLike.congr_fun (mvfderiv_sub (hf.mdifferentiable (by simp) y)
      (hφ.mdifferentiable (by simp) y)) X
    change Q y X + mvfderiv I φ y X = P y X - mvfderiv I (f - φ) y X
    rw [hy.2, hd]
    change P y X - df I f y X + mvfderiv I φ y X =
      P y X - (df I f y X - mvfderiv I φ y X)
    ring

/-- The local logarithms differentiate to the real phase connection required
by the configuration relation. -/
theorem configuration_of_logs (w : Configuration I M) (Q : OneForm I (M := M))
    {q : M → ℂ} (h : UnitaryGauge w.potential Q q) :
    ∃ v : Configuration I M, PhaseRelated w v ∧ v.potential = Q := by
  let v : Configuration I M := ⟨Q,w.curvature,fun x => q x • w.spinor x⟩
  have smoothExp : ContDiff ℝ ∞ (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)) :=
    (Complex.ofRealCLM.contDiff.mul (contDiff_const (c := Complex.I))).cexp
  refine ⟨v, ⟨q, ?_, ?_, rfl, fun _ => rfl, ?_⟩, rfl⟩
  · intro x
    obtain ⟨f,hf,he⟩ := h x
    exact ((smoothExp.contMDiff.comp hf) x).congr_of_eventuallyEq (he.mono fun y hy => hy.1)
  · intro x
    obtain ⟨f,_,he⟩ := h x
    have hq : q x = Complex.exp ((f x : ℂ) * Complex.I) := (mem_of_mem_nhds he).1
    change q x * conj (q x) = 1
    rw [hq,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.norm_exp_ofReal_mul_I]
    norm_num
  · intro x X
    obtain ⟨f,hf,he⟩ := h x
    have hq : q =ᶠ[𝓝 x] fun y => Complex.exp ((f y : ℂ) * Complex.I) := he.mono fun _ hy => hy.1
    have hQ : Q x = w.potential x - df I f x := (mem_of_mem_nhds he).2
    have hr : (fun y => (q y).re) =ᶠ[𝓝 x] Real.cos ∘ f :=
      hq.mono fun y hy => (congrArg Complex.re hy).trans (Complex.exp_ofReal_mul_I_re _)
    have hi : (fun y => (q y).im) =ᶠ[𝓝 x] Real.sin ∘ f :=
      hq.mono fun y hy => (congrArg Complex.im hy).trans (Complex.exp_ofReal_mul_I_im _)
    have dcos := (Real.hasDerivAt_cos (f x)).hasFDerivAt.hasMFDerivAt.comp x
      (hf.mdifferentiable (by simp) x).hasMFDerivAt
    have dsin := (Real.hasDerivAt_sin (f x)).hasFDerivAt.hasMFDerivAt.comp x
      (hf.mdifferentiable (by simp) x).hasMFDerivAt
    have dr : mvfderiv I (fun y => (q y).re) x X = df I f x X * (-Real.sin (f x)) :=
      (DFunLike.congr_fun (hr.mfderiv_eq (I := I) (I' := 𝓘(ℝ))) X).trans (DFunLike.congr_fun dcos.mfderiv X)
    have di : mvfderiv I (fun y => (q y).im) x X = df I f x X * Real.cos (f x) :=
      (DFunLike.congr_fun (hi.mfderiv_eq (I := I) (I' := 𝓘(ℝ))) X).trans (DFunLike.congr_fun dsin.mfderiv X)
    change Q x X = _
    rw [hQ,dr,di,show (q x).re = Real.cos (f x) from hr.eq_of_nhds,
      show (q x).im = Real.sin (f x) from hi.eq_of_nhds]
    change w.potential x X - df I f x X = _
    linear_combination df I f x X * Real.sin_sq_add_cos_sq (f x)

end Submission.Obl.Weinstein__boundedCoulombGauge
