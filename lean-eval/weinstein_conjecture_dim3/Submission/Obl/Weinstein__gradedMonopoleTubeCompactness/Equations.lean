import Submission.Obl.Weinstein__hessianSpectralWindows.ContactSpinConnection
import Submission.Lib.MonopoleCurve

/-! # Passing the framed equations to a limit of the potential and spinor -/

noncomputable section

namespace Submission.Obl.Weinstein__gradedMonopoleTubeCompactness

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleCurve
open Submission.Lib.SpinorFrame (cliffL cliffL_apply)
open Submission.Lib.ReebFlow (contMDiff_oneForm_apply)
open Submission.Obl.Weinstein__hessianSpectralWindows
  (frameExterior frameExterior_derivative frame_magnetic_of_exterior)
open Submission.Obl.Weinstein__hessianSpectralWindows.ContactSpinConnection
  (oneFormOfComponents components_oneFormOfComponents)
open Filter
open scoped Manifold ContDiff Topology

abbrev CoefficientPair := (Fin 3 → ℝ) × Spinor

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

def fieldCoefficients (f : Frame I M) (w : Configuration I M) (x : M) : CoefficientPair :=
  (f.components w.potential x, w.spinor x)

theorem smooth_fieldCoefficients (f : Frame I M) (w : Configuration I M)
    (hw : ContMDiff I 𝓘(ℝ, Spinor) ∞ w.spinor) :
    ContMDiff I 𝓘(ℝ, CoefficientPair) ∞ (fieldCoefficients f w) := by
  exact (contMDiff_pi_module_iff.mpr (fun j => contMDiff_oneForm_apply w.potential (f.vec j))).prodMk_space hw

private theorem deriv_projection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (frame : Frame I M) (L : CoefficientPair →L[ℝ] V)
    {F : M → CoefficientPair} (hF : ContMDiff I 𝓘(ℝ, CoefficientPair) ∞ F) (i : Fin 3) (x : M) :
    frame.deriv i (L ∘ F) x = L (mfderiv I 𝓘(ℝ, CoefficientPair) F x (frame.vec i x)) :=
  DFunLike.congr_fun (L.hasFDerivAt.hasMFDerivAt.comp x
    (hF.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv (frame.vec i x)

private theorem tendsto_cliff {z : ℕ → Spinor} {u : Spinor}
    (h : Tendsto z atTop (𝓝 u)) (j : Fin 3) :
    Tendsto (fun n => cliff j (z n)) atTop (𝓝 (cliff j u)) := by
  simpa only [Function.comp_def, cliffL_apply] using ((cliffL j).continuous.tendsto u).comp h

private theorem tendsto_moment {z : ℕ → Spinor} {u : Spinor}
    (h : Tendsto z atTop (𝓝 u)) (j : Fin 3) :
    Tendsto (fun n => moment j (z n)) atTop (𝓝 (moment j u)) := by
  have hc : Continuous (moment j) := by
    unfold moment realPair
    simp only [← cliffL_apply]
    fun_prop
  exact (hc.tendsto _).comp h

variable [FiniteDimensional ℝ E] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- The limit one-form is reconstructed from its three coefficients. Both equations are
closed under pointwise convergence of first derivatives and uniform convergence of values. -/
theorem solution_of_coefficient_limit (h : OneForm I (M := M)) {s : ℕ → ℝ} {r : ℝ}
    (hs : Tendsto s atTop (𝓝 r)) (w : ℕ → Configuration I M)
    (hw : ∀ n, Solves g h (s n) (w n)) {F : M → CoefficientPair}
    (hF : ContMDiff I 𝓘(ℝ, CoefficientPair) ∞ F)
    (hc : TendstoUniformly (fun n => fieldCoefficients g.frame (w n)) F atTop)
    (hd : ∀ x, Tendsto (fun n => mfderiv I 𝓘(ℝ, CoefficientPair)
      (fieldCoefficients g.frame (w n)) x) atTop (𝓝 (mfderiv I 𝓘(ℝ, CoefficientPair) F x))) :
    ∃ u : Configuration I M, Solves g h r u ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, InTube g.frame u (w n) ε := by
  let b (x : M) := (F x).1
  let ψ (x : M) := (F x).2
  let B (j : Fin 3) : CoefficientPair →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)
  let S := ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) Spinor
  have hb (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j) := (B j).contDiff.contMDiff.comp hF
  have hψ : ContMDiff I 𝓘(ℝ, Spinor) ∞ ψ := S.contDiff.contMDiff.comp hF
  let P := oneFormOfComponents g.frame b hb
  have hP : g.frame.components P = b := components_oneFormOfComponents _ _ _
  let u : Configuration I M := ⟨P, frameExterior g.frame P, ψ⟩
  have hPot : g.frame.components u.potential = b := hP
  have hExt : IsExteriorDerivative I u.potential u.curvature := frameExterior_derivative _ _
  have db {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (L : CoefficientPair →L[ℝ] V) (i : Fin 3) (x : M) :
      Tendsto (fun n => g.frame.deriv i (L ∘ fieldCoefficients g.frame (w n)) x) atTop
        (𝓝 (g.frame.deriv i (L ∘ F) x)) := by
    simp_rw [deriv_projection _ L (smooth_fieldCoefficients _ _ (hw _).1),
      deriv_projection _ L hF]
    exact (L.continuous.tendsto _).comp (((continuous_eval_const (g.frame.vec i x)).tendsto _).comp (hd x))
  have vb (x : M) (j : Fin 3) :
      Tendsto (fun n => g.frame.components (w n).potential x j) atTop (𝓝 (b x j)) :=
    ((B j).continuous.tendsto _).comp (hc.tendsto_at x)
  have vs (x : M) : Tendsto (fun n => (w n).spinor x) atTop (𝓝 (ψ x)) :=
    (S.continuous.tendsto _).comp (hc.tendsto_at x)
  refine ⟨u, ⟨hψ, hExt, ?_, ?_⟩, ?_⟩
  · intro x
    rw [hPot]
    have ht : Tendsto (fun n => g.frame.dirac (g.frame.components (w n).potential) (w n).spinor x)
        atTop (𝓝 (g.frame.dirac b ψ x)) := by
      unfold Frame.dirac
      apply tendsto_finsetSum
      intro j _
      apply tendsto_cliff
      apply Tendsto.add
      · apply Tendsto.add (db S j x)
        exact (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp (vb x j))).smul (vs x)
      · exact tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ =>
          tendsto_const_nhds.smul (tendsto_cliff (tendsto_cliff (vs x) l) k)
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr (fun n => ((hw n).2.2.1 x).symm))
  · intro x j
    rw [frame_magnetic_of_exterior _ hExt, hPot]
    have ht : Tendsto (fun n => g.frame.curl (g.frame.components (w n).potential) x j)
        atTop (𝓝 (g.frame.curl b x j)) := by
      unfold Frame.curl
      exact ((db (B (j+2)) (j+1) x).sub (db (B (j+1)) (j+2) x)).sub
        (tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (vb x k))
    have he (n : ℕ) : g.frame.curl (g.frame.components (w n).potential) x j =
        s n * (moment j ((w n).spinor x) - g.frame.components a x j) + g.frame.curl (g.frame.components h) x j := by
      rw [← frame_magnetic_of_exterior _ (hw n).2.1]
      exact (hw n).2.2.2 x j
    exact tendsto_nhds_unique (ht.congr he)
      ((hs.mul ((tendsto_moment (vs x) j).sub tendsto_const_nhds)).add tendsto_const_nhds)
  · intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hc ε hε] with n hn x
    have hx := hn x
    rw [dist_comm, dist_eq_norm, Prod.norm_def, max_lt_iff] at hx
    rw [hPot]
    exact hx

end Submission.Obl.Weinstein__gradedMonopoleTubeCompactness
