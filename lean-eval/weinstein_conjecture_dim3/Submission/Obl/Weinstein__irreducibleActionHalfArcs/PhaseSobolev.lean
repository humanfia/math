import Submission.Obl.Weinstein__irreducibleActionHalfArcs.SpectralSobolev

/-! # Sobolev bounds for exponentiating real gauge angles -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__coulombMonopoleChartBounds
open MeasureTheory
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

theorem circlePhase_smooth : ContDiff ℝ ∞ circlePhase :=
  (Complex.ofRealCLM.contDiff.mul (contDiff_const (c := Complex.I))).cexp

private def phaseJet : ℂ →L[ℝ] ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.lsmul ℝ (E := ℂ) ℝ).flip.comp
    ((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)

private theorem phase_frame_deriv (f : Frame I M) {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (j : Fin 3) (x : M) :
    f.deriv j (fun y => circlePhase (v y)) x = phaseJet (circlePhase (v x)) (f.deriv j v x) := by
  have hd (s : ℝ) : HasDerivAt circlePhase (circlePhase s * Complex.I) s := by
    change HasDerivAt (fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I)) _ _
    simpa only [circlePhase,id_eq,Complex.ofReal_one,one_mul] using
      ((hasDerivAt_id s).ofReal_comp.mul_const Complex.I).cexp
  have h := (hd (v x)).hasFDerivAt.hasMFDerivAt.comp x
    (hv.mdifferentiable (by simp) x).hasMFDerivAt
  have hh := DFunLike.congr_fun h.mfderiv (f.vec j x)
  change f.deriv j (fun y => circlePhase (v y)) x = f.deriv j v x • (Complex.I * circlePhase (v x))
  rw [mul_comm Complex.I]
  exact hh

/-- Directed derivative of a smooth exponential gauge. -/
theorem circlePhase_frame_deriv (f : Frame I M) {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (j : Fin 3) (x : M) : f.deriv j (fun y => circlePhase (v y)) x =
      f.deriv j v x • (Complex.I * circlePhase (v x)) := phase_frame_deriv f hv j x

variable [FiniteDimensional ℝ E] [MeasurableSpace M] [CompactSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- An order-(m+1) bound on the angles controls order m of their phases.
The single spare derivative gives a uniform gradient bound in the H² step. -/
theorem uniformOrder_circlePhase (m : ℕ) {v : ℕ → M → ℝ}
    (hv : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (v n)) (h : UniformOrder g.frame g.vol (m+1) v) :
    UniformOrder g.frame g.vol m (fun n x => circlePhase (v n x)) := by
  let := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let P := fun n x => circlePhase (v n x)
  have hP n : ContMDiff I 𝓘(ℝ,ℂ) ∞ (P n) := circlePhase_smooth.contMDiff.comp (hv n)
  have hnorm (n x) : ‖P n x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hs : ∃ C : ℝ, ∀ n x, ‖P n x‖ ≤ C := ⟨1,fun n x => (hnorm n x).le⟩
  have hr j n : g.frame.deriv j (P n) = fun x => phaseJet (P n x) (g.frame.deriv j (v n) x) :=
    funext (phase_frame_deriv _ (hv n) j)
  change UniformOrder _ _ m P
  induction m with
  | zero =>
    refine ⟨∫ x : M, (1:ℝ) ∂g.vol,fun n => ?_⟩
    simp only [hnorm,one_pow,le_refl]
  | succ m ih =>
    have hp := ih h.1
    refine ⟨hp,fun j => ?_⟩
    simp only [hr]
    have hd n := frame_deriv_smooth g.frame (hv n) j
    match m with
    | 0 =>
      exact uniformOrder_zero_bilinear_sup _ _ phaseJet (fun n => (hP n).continuous)
        (fun n => (hd n).continuous) hs (h.2 j).1
    | 1 =>
      have he : ProductEmbeddings g.frame g.vol ℝ := productEmbeddings g
      exact uniformOrder_one_bilinear_sup _ _ phaseJet hP hd hs (he.sup _ hd (h.2 j)) hp (h.2 j).1
    | k+2 =>
      exact uniformOrder_bilinear _ _ phaseJet (productEmbeddings g) (productEmbeddings g)
        k hP hd hp (h.2 j).1

end Submission.Obl.Weinstein__irreducibleActionHalfArcs
