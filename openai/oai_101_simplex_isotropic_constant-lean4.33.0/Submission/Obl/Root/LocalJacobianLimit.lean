import Submission.Obl.Root.CutoffJacobianLimit
import Submission.Obl.Root.LogDetSpectralBounds

open MeasureTheory Filter Topology Metric
open scoped Matrix.Norms.L2Operator

namespace Submission.Obl.Root

/-- Local convergence of maps and Jacobian log determinants implies local strong
convergence of the positive Jacobians, under fixed ellipticity bounds. -/
theorem local_jacobian_LTwo_of_locallyUniform
    {m : ℕ} {α : Type*} {l : Filter α}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Fn : α → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hF : ContDiff ℝ 1 F) (hFn : ∀ n, ContDiff ℝ 1 (Fn n))
    (hA : ∀ x, (coordinateJacobian F x).PosDef)
    (hC : ∀ n x, (coordinateJacobian (Fn n) x).PosDef)
    (hAs : ∀ x, spectrum ℝ (coordinateJacobian F x) ⊆ Set.Icc a b)
    (hCs : ∀ n x, spectrum ℝ (coordinateJacobian (Fn n) x) ⊆ Set.Icc a b)
    (hInv : ∀ i j, ContDiff ℝ 1 (fun x => (coordinateJacobian F x)⁻¹ i j))
    (hlim : TendstoLocallyUniformly Fn F l)
    (hlog : TendstoLocallyUniformly
      (fun n x => Real.log (coordinateJacobian (Fn n) x).det)
      (fun x => Real.log (coordinateJacobian F x).det) l) (r : ℝ) :
    (∀ n, IntegrableOn
      (fun x => frobSq (coordinateJacobian (Fn n) x - coordinateJacobian F x))
        (closedBall 0 r) volume) ∧
      Tendsto (fun n => ∫ x in closedBall 0 r,
        frobSq (coordinateJacobian (Fn n) x - coordinateJacobian F x)) l (𝓝 0) := by
  let A := coordinateJacobian F
  let C := fun n => coordinateJacobian (Fn n)
  let η : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) :=
    ⟨max r 0 + 1, max r 0 + 2, by positivity, by linarith⟩
  have hAc : Continuous A := continuous_coordinateJacobian hF
  have hCc (n) : Continuous (C n) := continuous_coordinateJacobian (hFn n)
  have hAi : Continuous (fun x => (A x)⁻¹) :=
    continuous_pi fun i => continuous_pi fun j => (hInv i j).continuous
  have hgapc (n) : Continuous (fun x => logDetGap (A x) (C n x)) :=
    (((hAi.matrix_mul ((hCc n).sub hAc)).matrix_trace).sub
      ((hCc n).matrix_det.log fun x => (hC n x).det_pos.ne')).add
      (hAc.matrix_det.log fun x => (hA x).det_pos.ne')
  have htrace (x) : (A x).trace ≤ b * (m : ℝ) := by
    have h := matrix_trace_mono
      (matrix_order_bounds_of_spectrum (hA x).isHermitian (hAs x)).2
    simpa only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] using h
  have hrelative (n x) : ((A x)⁻¹ * C n x).trace ≤ (b / a) * (m : ℝ) := by
    simpa only [Fintype.card_fin] using (trace_bounds_of_spectral_interval (hA x) ha hb
      (matrix_order_bounds_of_spectrum (hA x).isHermitian (hAs x)).1
      (matrix_order_bounds_of_spectrum (hA x).isHermitian (hAs x)).2
      (matrix_order_bounds_of_spectrum (hC n x).isHermitian (hCs n x)).2).2
  apply local_frobSq_limit_of_cutoff_gap hA hC hAc hCc hgapc htrace hrelative
    η.continuous η.hasCompactSupport η.nonneg' ?_ isClosed_closedBall.measurableSet
    (cutoff_jacobian_logDetGap_tendsto hF hFn hA hC hInv η.contDiff η.hasCompactSupport hlim hlog)
  intro x hx
  apply η.one_of_mem_closedBall
  exact (show dist x 0 ≤ r from hx).trans (by dsimp [η]; linarith [le_max_left r 0])

end Submission.Obl.Root
