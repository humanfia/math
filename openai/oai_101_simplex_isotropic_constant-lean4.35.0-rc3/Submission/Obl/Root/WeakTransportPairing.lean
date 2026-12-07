import Mathlib
import Submission.Obl.Root.LipschitzDensityMoments

/-! The weak Jacobian pairing for a translated bi-Lipschitz transport. -/

open Set MeasureTheory Filter
open scoped Topology BigOperators Matrix

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.WeakTransportPairing

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "e" => fun i : Fin m => (PiLp.single 2 i (1 : ℝ) : E)

def translatedField (F : E ≃ₜ E) (h : E) (y : E) : E := F (F.symm y + h)

/-- A pointwise chain rule for translation conjugated by a homeomorphism. -/
theorem hasFDerivAt_translatedField (F : E ≃ₜ E) (h x : E) {A B : Mat}
    (hA : IsUnit A) (hx : HasFDerivAt F ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) A) x)
    (hh : HasFDerivAt F ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) B) (x+h))
    (hi : DifferentiableAt ℝ F.symm (F x)) :
    HasFDerivAt (translatedField F h) ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) (B*A⁻¹)) (F x) := by
  have hc : (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) A * fderiv ℝ F.symm (F x) = 1 := by
    have hx' : HasFDerivAt F (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) A)
        (F.symm (F x)) := by
      simpa only [F.symm_apply_apply] using hx
    have hd := hx'.comp (F x) hi.hasFDerivAt
    have hd' : HasFDerivAt id
        ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) A).comp
          (fderiv ℝ F.symm (F x))) (F x) := by
      convert! hd using 1
      ext y
      simp
    exact hd'.unique (hasFDerivAt_id (F x))
  have hIA : (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) A⁻¹ * (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) A = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA), map_one]
  have hinv : fderiv ℝ F.symm (F x) = (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) A⁻¹ := by
    calc
      _ = ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) A⁻¹ * (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) A) *
          fderiv ℝ F.symm (F x) := by rw [hIA, one_mul]
      _ = _ := by rw [mul_assoc, hc, mul_one]
  have hh' : HasFDerivAt F (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) B)
      (F.symm (F x) + h) := by
    simpa only [F.symm_apply_apply] using hh
  have hd := hh'.comp (F x) (hi.hasFDerivAt.add_const h)
  rw [hinv] at hd
  rw [map_mul]
  convert! hd using 1

set_option synthInstance.maxHeartbeats 200000 in
/-- Pullback of the target divergence identity. All derivatives of the transport
are only required almost everywhere. -/
theorem translated_jacobian_pairing (F : E ≃ₜ E) {K D : NNReal}
    (hF : LipschitzWith K F) (hFi : LipschitzWith D F.symm)
    {V : E → ℝ} (hV : ContDiff ℝ 1 V)
    (hρi : Integrable (fun y => Real.exp (-V y)) volume)
    (μ : Measure E) (hμ : μ ≪ volume)
    (hlaw : Measure.map F μ = volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y))))
    {J : E → Mat}
    (hJ : ∀ᵐ x ∂volume, HasFDerivAt F ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) (J x)) x ∧ IsUnit (J x))
    (h : E)
    (hHρ : ∀ i, Integrable
      (fun y => translatedField F h y i * Real.exp (-V y)) volume)
    (hscore : ∀ i, Integrable (fun y => Real.exp (-V y) *
      translatedField F h y i * fderiv ℝ V y (e i)) volume) :
    (∫ x, ((J x)⁻¹ * J (x+h)).trace ∂μ) =
      ∫ x, fderiv ℝ V (F x) (F (x+h)) ∂μ := by
  let H := translatedField F h
  have hHLip : LipschitzWith (K * (1 * D)) H :=
    hF.comp ((isometry_add_right h).lipschitz.comp hFi)
  have hJi : ∀ᵐ x ∂μ, DifferentiableAt ℝ F.symm (F x) := by
    apply ae_of_ae_map F.continuous.measurable.aemeasurable
    rw [hlaw]
    exact (withDensity_absolutelyContinuous _ _) (hFi.ae_differentiableAt (μ := volume))
  have hshift : ∀ᵐ x ∂μ, HasFDerivAt F ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) (J (x+h))) (x+h) ∧
      IsUnit (J (x+h)) := by
    exact hμ ((measurePreserving_add_right volume h).quasiMeasurePreserving.ae hJ)
  have hd : ∀ᵐ x ∂μ, (∑ i, fderiv ℝ H (F x) (e i) i) = ((J x)⁻¹ * J (x+h)).trace := by
    filter_upwards [hμ hJ, hshift, hJi] with x hx hh hi
    have ht := hasFDerivAt_translatedField F h x hx.2 hx.1 hh.1 hi
    change HasFDerivAt H _ _ at ht
    rw [ht.fderiv, Matrix.trace_mul_comm]
    change (∑ i, ((J (x+h) * (J x)⁻¹) *ᵥ (e i).ofLp) i) = _
    simp [Matrix.trace, Matrix.mulVec, dotProduct]
  have hweight (g : E → ℝ) :
      (∫ y, g y ∂volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y)))) =
        ∫ y, Real.exp (-V y)*g y := by
    have hm : Measurable (fun y => ENNReal.ofReal (Real.exp (-V y))) := by
      exact hV.continuous.neg.rexp.measurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  have hmap (g : E → ℝ) :
      (∫ x, g (F x) ∂μ) = ∫ y, Real.exp (-V y)*g y := by
    calc
      _ = ∫ y, g y ∂Measure.map F μ :=
        (integral_map_equiv (μ := μ) F.toMeasurableEquiv g).symm
      _ = _ := by rw [hlaw, hweight]
  calc
    _ = ∫ x, ∑ i, fderiv ℝ H (F x) (e i) i ∂μ :=
      integral_congr_ae (Filter.EventuallyEq.symm hd)
    _ = ∫ y, Real.exp (-V y) * ∑ i, fderiv ℝ H y (e i) i :=
      hmap (fun y => ∑ i, fderiv ℝ H y (e i) i)
    _ = ∫ y, Real.exp (-V y) * fderiv ℝ V y (H y) :=
      LipschitzDensityIBP.vector_potential_ibp hHLip hV hρi hHρ hscore
    _ = ∫ x, fderiv ℝ V (F x) (H (F x)) ∂μ := (hmap _).symm
    _ = _ := by simp only [H, translatedField, F.symm_apply_apply]

/-- Finite second moments and a Lipschitz score discharge every integrability
condition in the translated pairing identity. -/
theorem translated_jacobian_pairing_of_secondMoment (F : E ≃ₜ E) {K D B : NNReal}
    (hF : LipschitzWith K F) (hFi : LipschitzWith D F.symm)
    {V : E → ℝ} (hV : ContDiff ℝ 1 V) (hDV : LipschitzWith B (fderiv ℝ V))
    (μ : Measure E) [IsFiniteMeasure μ] (hμ : μ ≪ volume)
    (h2 : MemLp (fun x : E => x) 2 μ)
    (hlaw : Measure.map F μ = volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y))))
    {J : E → Mat}
    (hJ : ∀ᵐ x ∂volume,
      HasFDerivAt F (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (J x)) x ∧ IsUnit (J x))
    (h : E) :
    (∫ x, ((J x)⁻¹ * J (x+h)).trace ∂μ) =
      ∫ x, fderiv ℝ V (F x) (F (x+h)) ∂μ := by
  have hν : IsFiniteMeasure
      (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y)))) := by
    rw [← hlaw]
    infer_instance
  have ht2 : MemLp (fun y : E => y) 2
      (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y)))) := by
    rw [← hlaw]
    apply (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      F.continuous.measurable.aemeasurable).mpr
    exact LipschitzDensityIBP.memLp_of_lipschitz hF h2
  have hHLip : LipschitzWith (K * (1 * D)) (translatedField F h) :=
    hF.comp ((isometry_add_right h).lipschitz.comp hFi)
  obtain ⟨hρ,hHρ,hscore⟩ :=
    LipschitzDensityIBP.weighted_integrability hHLip hV hDV hν ht2
  exact translated_jacobian_pairing F hF hFi hV hρ μ hμ hlaw hJ h hHρ hscore

end Submission.Obl.Root.WeakTransportPairing
