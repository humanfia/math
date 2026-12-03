import Submission.Obl.br3_measurable_endpoint_sampling.Geometry
import Submission.Lib.BR3Phase

/-!
Amplitude slices and elementary input/output bounds for the sampling argument.
-/

open MeasureTheory Set Metric
open scoped ContDiff ENNReal

namespace Submission.Obl.br3_measurable_endpoint_sampling

abbrev Parameters := ℝ × Plane × Plane

/-- A fixed output slice of a smooth amplitude is smooth. -/
theorem contDiff_amplitude_slice {B : Parameters → ℂ} (hB : ContDiff ℝ ∞ B)
    (q : Output) : ContDiff ℝ ∞ (fun v => B (q.1, q.2, v)) :=
  hB.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

/-- Restricting to the input coordinates does not enlarge any derivative norm. -/
theorem norm_iteratedFDeriv_amplitude_slice_le {B : Parameters → ℂ}
    (hB : ContDiff ℝ ∞ B) (q : Output) (n : ℕ) (v : Plane) :
    ‖iteratedFDeriv ℝ n (fun w => B (q.1, q.2, w)) v‖ ≤
      ‖iteratedFDeriv ℝ n B (q.1, q.2, v)‖ := by
  let L : Plane →L[ℝ] Parameters :=
    (ContinuousLinearMap.inr ℝ ℝ (Plane × Plane)).comp
      (ContinuousLinearMap.inr ℝ Plane Plane)
  let b : Parameters := (q.1, q.2, 0)
  have hL (w : Plane) : L w = (0, 0, w) := rfl
  have hLnorm : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro w
    simp [hL, Prod.norm_def]
  have heq : (fun w => B (q.1, q.2, w)) = (fun z => B (z + b)) ∘ L := by
    funext w
    simp [hL, b]
  have hshift : ContDiff ℝ ∞ (fun z => B (z + b)) :=
    hB.comp (contDiff_id.add contDiff_const)
  rw [heq, L.iteratedFDeriv_comp_right (f := fun z => B (z + b)) hshift
    v (i := n) (by simp), iteratedFDeriv_comp_add_right]
  have hcomp := (iteratedFDeriv ℝ n B (L v + b)).norm_compContinuousLinearMap_le
    (fun _ : Fin n => L)
  have hprod : (∏ _ : Fin n, ‖L‖) ≤ 1 := by
    simpa using pow_le_one₀ (norm_nonneg L) hLnorm (n := n)
  apply hcomp.trans
  simpa [hL, b] using mul_le_mul_of_nonneg_left hprod
    (norm_nonneg (iteratedFDeriv ℝ n B (L v + b)))

/-- An L3 input supported on a bounded set is integrable. -/
theorem integrable_input {Kv : Set Plane} (hKv : Bornology.IsBounded Kv)
    {f : Plane → ℂ} (hf : MemLp f 3 volume)
    (hsupp : ∀ v, v ∉ Kv → f v = 0) : Integrable f := by
  obtain ⟨R, hR, hbound⟩ := hKv.exists_pos_norm_le
  apply (hf.locallyIntegrable (by norm_num)).integrableOn_isCompact
    (isCompact_closedBall (0 : Plane) R) |>.integrable_of_forall_notMem_eq_zero
  intro v hv
  apply hsupp
  intro hvK
  exact hv (by simpa using hbound v hvK)

/-- A bounded amplitude and an integrable input give a uniform pointwise
bound for every oscillatory output, without any phase regularity premise. -/
theorem norm_oscillatoryIntegral_le (Φ : ℝ → Plane → Plane → ℝ)
    (B : Parameters → ℂ) {b : ℝ} (hB : ∀ q, ‖B q‖ ≤ b)
    {f : Plane → ℂ} (hf : Integrable f) (lam : ℝ) (q : Output) :
    ‖∫ v, Complex.exp (Complex.I * ((lam * Φ q.1 q.2 v : ℝ) : ℂ)) *
      B (q.1, q.2, v) * f v‖ ≤ b * ∫ v, ‖f v‖ := by
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ v, b * ‖f v‖ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => norm_nonneg _)
        (hf.norm.const_mul b)
      exact Filter.Eventually.of_forall fun v => by
        simp only [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
        exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

/-- The amplitudes force the output to vanish away from their output support. -/
theorem oscillatoryIntegral_eq_zero {Kv Kx : Set Plane}
    (B : Parameters → ℂ)
    (hsupp : ∀ q, B q ≠ 0 → q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2.1 ∈ Kx ∧ q.2.2 ∈ Kv)
    (Φ : ℝ → Plane → Plane → ℝ) (f : Plane → ℂ) (lam : ℝ)
    (q : Output) (hq : ¬ (q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Kx)) :
    (∫ v, Complex.exp (Complex.I * ((lam * Φ q.1 q.2 v : ℝ) : ℂ)) *
      B (q.1, q.2, v) * f v) = 0 := by
  have hB (v : Plane) : B (q.1, q.2, v) = 0 := by
    by_contra hne
    exact hq ⟨(hsupp _ hne).1, (hsupp _ hne).2.1⟩
  simp [hB]

/-- Normalizing the input phase at zero preserves each output's norm. -/
theorem norm_integral_phase_normalization (φ ψ : Plane → ℝ)
    (hψ : ∀ v, ψ v = φ v - φ 0) (a f : Plane → ℂ) (lam : ℝ) :
    ‖∫ v, Complex.exp (Complex.I * ((lam * φ v : ℝ) : ℂ)) * a v * f v‖ =
      ‖∫ v, Complex.exp (Complex.I * ((lam * ψ v : ℝ) : ℂ)) * a v * f v‖ := by
  have heq := Submission.Lib.BR3Phase.oscillatoryIntegral_phase_offset
    (μ := volume) (Q := Unit)
    (fun qv => φ qv.2) (fun qv => ψ qv.2) (fun _ => φ 0)
    (fun qv => a qv.2) f lam (fun q v hv => by rw [hψ]; ring) ()
  rw [heq, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

end Submission.Obl.br3_measurable_endpoint_sampling
