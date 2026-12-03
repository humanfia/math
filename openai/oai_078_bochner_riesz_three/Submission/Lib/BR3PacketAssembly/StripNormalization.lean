/-
Adapted from: here:o033
Finite packet assembly developed by session x0111.
-/

import Mathlib

/-!
Normal-position integration for the continuous strip coherence estimate.
The tangent estimate is uniform in the normal position. Fubini then supplies
the normal width, and the packet normalization gives exactly sigma/s.
-/

open MeasureTheory Set

namespace Submission.Lib.BR3PacketAssembly

noncomputable def stripCoordinates
    (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  b.measurableEquiv.trans
    ((PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).toMeasurableEquiv.trans
      MeasurableEquiv.finTwoArrow)

theorem stripCoordinates_apply
    (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    stripCoordinates b x = ((b.repr x) 0, (b.repr x) 1) := rfl

theorem stripCoordinates_symm_apply
    (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (n t : ℝ) :
    (stripCoordinates b).symm (n, t) = n • b 0 + t • b 1 := by
  change b.repr.symm (WithLp.toLp 2 ![n, t]) = _
  simpa [Fin.sum_univ_two] using (b.sum_repr_symm (WithLp.toLp 2 ![n, t])).symm

theorem measurePreserving_stripCoordinates
    (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    MeasurePreserving (stripCoordinates b) volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    ((PiLp.volume_preserving_ofLp (Fin 2)).comp b.measurePreserving_measurableEquiv)

theorem integral_orthogonal_strip
    (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) (C σ : ℝ) :
    (∫ x in (stripCoordinates b).symm '' (Icc (-C * σ) (C * σ) ×ˢ (univ : Set ℝ)), F x) =
      ∫ p, F ((stripCoordinates b).symm p)
        ∂(volume.restrict (Icc (-C * σ) (C * σ))).prod volume := by
  rw [(measurePreserving_stripCoordinates b).symm.setIntegral_image_emb
    (stripCoordinates b).symm.measurableEmbedding]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-- Integrating a uniform tangent estimate over the normal strip supplies
exactly its length; all integrability requirements are explicit. -/
theorem integral_normal_strip_le (F : ℝ × ℝ → ℝ) {C σ K : ℝ}
    (hC : 0 ≤ C) (hσ : 0 ≤ σ)
    (hF : Integrable F ((volume.restrict (Icc (-C * σ) (C * σ))).prod volume))
    (hslice : ∀ n ∈ Icc (-C * σ) (C * σ), (∫ t, F (n, t)) ≤ K) :
    (∫ p, F p ∂(volume.restrict (Icc (-C * σ) (C * σ))).prod volume) ≤
      2 * C * σ * K := by
  rw [integral_prod _ hF]
  calc
    _ ≤ ∫ _n : ℝ, K ∂volume.restrict (Icc (-C * σ) (C * σ)) :=
      integral_mono_ae hF.integral_prod_left (integrable_const K)
        (ae_restrict_of_forall_mem measurableSet_Icc hslice)
    _ = _ := by
      rw [integral_const, Measure.real, Measure.restrict_apply_univ,
        Real.volume_Icc, ENNReal.toReal_ofReal (by nlinarith : 0 ≤ C * σ - -C * σ)]
      simp only [smul_eq_mul]
      ring

/-- A tangent synthesis bound `K*s^3*energy` and the exterior factor `s^-4`
give the strip saving `sigma/s`. -/
theorem normalized_strip_integral_le (F : ℝ × ℝ → ℝ) {C σ s K energy : ℝ}
    (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hs : 0 < s)
    (hF : Integrable F ((volume.restrict (Icc (-C * σ) (C * σ))).prod volume))
    (hslice : ∀ n ∈ Icc (-C * σ) (C * σ),
      (∫ t, F (n, t)) ≤ K * s ^ 3 * energy) :
    (s ^ 4)⁻¹ *
      (∫ p, F p ∂(volume.restrict (Icc (-C * σ) (C * σ))).prod volume) ≤
        2 * C * K * (σ / s) * energy := by
  have hb := mul_le_mul_of_nonneg_left
    (integral_normal_strip_le F hC hσ hF hslice) (by positivity : 0 ≤ (s ^ 4)⁻¹)
  calc
    _ ≤ (s ^ 4)⁻¹ * (2 * C * σ * (K * s ^ 3 * energy)) := hb
    _ = _ := by field_simp

/-- In the actual packet depth units, both the exterior normalization and
the strip saving are exact: rho^-2 sigma^-2 = s^-4 and sigma/s = e^h. -/
theorem packet_strip_integral_le (F : ℝ × ℝ → ℝ) {e u h C K energy : ℝ}
    (he : 0 < e) (hC : 0 ≤ C)
    (hF : Integrable F ((volume.restrict
      (Icc (-C * e ^ (u + 2 * h)) (C * e ^ (u + 2 * h)))).prod volume))
    (hslice : ∀ n ∈ Icc (-C * e ^ (u + 2 * h)) (C * e ^ (u + 2 * h)),
      (∫ t, F (n, t)) ≤ K * (e ^ (u + h)) ^ 3 * energy) :
    ((e ^ u) ^ 2 * (e ^ (u + 2 * h)) ^ 2)⁻¹ *
      (∫ p, F p ∂(volume.restrict
        (Icc (-C * e ^ (u + 2 * h)) (C * e ^ (u + 2 * h)))).prod volume) ≤
      2 * C * K * e ^ h * energy := by
  have hprod : e ^ u * e ^ (u + 2 * h) = (e ^ (u + h)) ^ 2 := by
    rw [← Real.rpow_add he, ← Real.rpow_natCast (e ^ (u + h)) 2,
      ← Real.rpow_mul he.le]
    congr 1
    ring
  have hnorm : (e ^ u) ^ 2 * (e ^ (u + 2 * h)) ^ 2 = (e ^ (u + h)) ^ 4 := by
    calc
      _ = (e ^ u * e ^ (u + 2 * h)) ^ 2 := by ring
      _ = _ := by rw [hprod]; ring
  have hratio : e ^ (u + 2 * h) / e ^ (u + h) = e ^ h := by
    rw [← Real.rpow_sub he]
    congr 1
    ring
  rw [hnorm]
  simpa only [hratio] using normalized_strip_integral_le F hC
    (Real.rpow_pos_of_pos he _).le (Real.rpow_pos_of_pos he _) hF hslice

/-- The same exact saving for the actual plane integral in any orthonormal
normal/tangent coordinates. The orientation is arbitrary and has Jacobian one. -/
theorem packet_orthogonal_strip_integral_le
    (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) {e u h C K energy : ℝ}
    (he : 0 < e) (hC : 0 ≤ C)
    (hF : Integrable (fun p => F ((stripCoordinates b).symm p)) ((volume.restrict
      (Icc (-C * e ^ (u + 2 * h)) (C * e ^ (u + 2 * h)))).prod volume))
    (hslice : ∀ n ∈ Icc (-C * e ^ (u + 2 * h)) (C * e ^ (u + 2 * h)),
      (∫ t, F ((stripCoordinates b).symm (n, t))) ≤ K * (e ^ (u + h)) ^ 3 * energy) :
    ((e ^ u) ^ 2 * (e ^ (u + 2 * h)) ^ 2)⁻¹ *
      (∫ x in (stripCoordinates b).symm ''
        (Icc (-C * e ^ (u + 2 * h)) (C * e ^ (u + 2 * h)) ×ˢ (univ : Set ℝ)), F x) ≤
      2 * C * K * e ^ h * energy := by
  rw [integral_orthogonal_strip]
  exact packet_strip_integral_le _ he hC hF hslice

end Submission.Lib.BR3PacketAssembly
