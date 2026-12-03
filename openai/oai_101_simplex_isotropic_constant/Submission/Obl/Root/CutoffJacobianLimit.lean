import Submission.Obl.Root.WeakJacobianLimit
import Submission.Obl.Root.WeightedLogDetLimit

open MeasureTheory Filter Topology
open scoped BigOperators

namespace Submission.Obl.Root

/-- Locally uniform maps and log determinants make every compactly cut off
Jacobian tangent gap vanish. The inverse limiting Jacobian is tested entrywise. -/
theorem cutoff_jacobian_logDetGap_tendsto
    {m : ℕ} {α : Type*} {l : Filter α}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Fn : α → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {η : EuclideanSpace ℝ (Fin m) → ℝ}
    (hF : ContDiff ℝ 1 F) (hFn : ∀ n, ContDiff ℝ 1 (Fn n))
    (hA : ∀ x, (coordinateJacobian F x).PosDef)
    (hC : ∀ n x, (coordinateJacobian (Fn n) x).PosDef)
    (hInv : ∀ i j, ContDiff ℝ 1 (fun x => (coordinateJacobian F x)⁻¹ i j))
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hlim : TendstoLocallyUniformly Fn F l)
    (hlog : TendstoLocallyUniformly
      (fun n x => Real.log (coordinateJacobian (Fn n) x).det)
      (fun x => Real.log (coordinateJacobian F x).det) l) :
    Tendsto (fun n => ∫ x, η x * logDetGap (coordinateJacobian F x)
      (coordinateJacobian (Fn n) x)) l (𝓝 0) := by
  let A := coordinateJacobian F
  let C := fun n => coordinateJacobian (Fn n)
  let Ψ := fun x => η x • (A x)⁻¹
  have hAc : Continuous A := continuous_coordinateJacobian hF
  have hCc (n) : Continuous (C n) := continuous_coordinateJacobian (hFn n)
  have hAi : Continuous (fun x => (A x)⁻¹) :=
    continuous_pi fun i => continuous_pi fun j => (hInv i j).continuous
  have hΨ (i j : Fin m) : ContDiff ℝ 1 (fun x => Ψ x i j) := hη.mul (hInv i j)
  have hΨc (i j : Fin m) : HasCompactSupport (fun x => Ψ x i j) := hηc.mul_right
  have ht := tendsto_integral_jacobian_trace_of_locallyUniform hF hFn hΨ hΨc hlim
  change Tendsto (fun n => ∫ x, (Ψ x * C n x).trace) l
    (𝓝 (∫ x, (Ψ x * A x).trace)) at ht
  have hIw (n) : Integrable (fun x => η x * ((A x)⁻¹ * (C n x - A x)).trace) volume :=
    (hη.continuous.mul ((hAi.matrix_mul ((hCc n).sub hAc)).matrix_trace)).integrable_of_hasCompactSupport
      hηc.mul_right
  have hIt (n) : Integrable (fun x => η x * ((A x)⁻¹ * C n x).trace) volume :=
    (hη.continuous.mul ((hAi.matrix_mul (hCc n)).matrix_trace)).integrable_of_hasCompactSupport
      hηc.mul_right
  have hIa : Integrable (fun x => η x * ((A x)⁻¹ * A x).trace) volume :=
    (hη.continuous.mul ((hAi.matrix_mul hAc).matrix_trace)).integrable_of_hasCompactSupport
      hηc.mul_right
  have hew (n) : (∫ x, η x * ((A x)⁻¹ * (C n x - A x)).trace) =
      (∫ x, (Ψ x * C n x).trace) - ∫ x, (Ψ x * A x).trace := by
    simp only [Ψ, Matrix.trace_sub, mul_sub,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    exact integral_sub (hIt n) hIa
  have hweak : Tendsto (fun n => ∫ x, η x * ((A x)⁻¹ * (C n x - A x)).trace) l (𝓝 0) := by
    simp_rw [hew]
    simpa using ht.sub_const (∫ x, (Ψ x * A x).trace)
  have hlogA : Continuous (fun x => Real.log (A x).det) :=
    hAc.matrix_det.log fun x => (hA x).det_pos.ne'
  have hlogC (n) : Continuous (fun x => Real.log (C n x).det) :=
    (hCc n).matrix_det.log fun x => (hC n x).det_pos.ne'
  have hL := tendsto_integral_mul_of_uniformOn_support (μ := volume)
    hlogC hlogA hη.continuous hηc
    ((tendstoLocallyUniformly_iff_forall_isCompact.1 hlog) _ hηc.isCompact)
  have hlogpair : Tendsto (fun n => ∫ x, η x * Real.log (C n x).det) l
      (𝓝 (∫ x, η x * Real.log (A x).det)) := by
    simpa only [mul_comm] using hL
  have hiLA : Integrable (fun x => η x * Real.log (A x).det) volume :=
    (hη.continuous.mul hlogA).integrable_of_hasCompactSupport hηc.mul_right
  have hiLC (n) : Integrable (fun x => η x * Real.log (C n x).det) volume :=
    (hη.continuous.mul (hlogC n)).integrable_of_hasCompactSupport hηc.mul_right
  have heg (n) : (∫ x, η x * logDetGap (A x) (C n x)) =
      (∫ x, η x * ((A x)⁻¹ * (C n x - A x)).trace) -
      (∫ x, η x * Real.log (C n x).det) + ∫ x, η x * Real.log (A x).det := by
    have hex (x) : η x * logDetGap (A x) (C n x) =
        η x * ((A x)⁻¹ * (C n x - A x)).trace -
        η x * Real.log (C n x).det + η x * Real.log (A x).det := by
      unfold logDetGap
      ring
    simp_rw [hex]
    have h := integral_add ((hIw n).sub (hiLC n)) hiLA
    simp only [Pi.sub_apply] at h
    rw [h, integral_sub (hIw n) (hiLC n)]
  change Tendsto (fun n => ∫ x, η x * logDetGap (A x) (C n x)) l (𝓝 0)
  simp_rw [heg]
  simpa using (hweak.sub hlogpair).add_const (∫ x, η x * Real.log (A x).det)

end Submission.Obl.Root
