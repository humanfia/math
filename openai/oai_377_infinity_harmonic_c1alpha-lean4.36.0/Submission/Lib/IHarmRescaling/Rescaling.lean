import Submission.Lib.IHarmRescaling.Frame

/-! Adapted from: here:o033 -/

namespace Submission.Lib.IHarmRescaling

/-- The anisotropic normalization (3.14), using the bad parameter `η`. -/
noncomputable def rescale {m : ℕ} (U : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin (m + 1))) (r c η : ℝ) (O : OrthoFrame m)
    (X : EuclideanSpace ℝ (Fin m) × ℝ) : ℝ :=
  (U (z + r • O.map (Real.sqrt η • X.1, X.2)) - U z - r * c * X.2) /
    (r * c * η)

/-- The normalization in the moving frame selected by a fitted unit axis. -/
noncomputable def nv {m : ℕ} (U : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin (m + 1))) (r c η : ℝ)
    (N : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin m) × ℝ → ℝ :=
  rescale U z r c η (fittedFrame N)

@[simp] lemma rescale_zero {m : ℕ} (U : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin (m + 1))) (r c η : ℝ) (O : OrthoFrame m) :
    rescale U z r c η O (0, 0) = 0 := by
  have hzero : O.map (0, 0) = 0 := O.map.map_zero
  simp [rescale, hzero]

@[simp] lemma nv_zero {m : ℕ} (U : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin (m + 1))) (r c η : ℝ)
    (N : EuclideanSpace ℝ (Fin (m + 1))) : nv U z r c η N (0, 0) = 0 := by
  simp [nv]

/-- Transverse coefficient of a fitted slope after the anisotropic rescaling. -/
noncomputable def normalizedP {m : ℕ} (O : OrthoFrame m) (c η : ℝ)
    (P : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin m) :=
  (c * Real.sqrt η)⁻¹ • (O.map.symm P).1

/-- Longitudinal coefficient of a fitted slope after subtracting the base slope. -/
noncomputable def normalizedQ {m : ℕ} (O : OrthoFrame m) (c η : ℝ)
    (P : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  ((O.map.symm P).2 / c - 1) / η

lemma normalized_reconstruct {m : ℕ} (O : OrthoFrame m) {c η : ℝ}
    (hc : c ≠ 0) (hη : 0 < η) (P : EuclideanSpace ℝ (Fin (m + 1))) :
    O.map ((c * Real.sqrt η) • normalizedP O c η P,
      c * (1 + η * normalizedQ O c η P)) = P := by
  have hs : Real.sqrt η ≠ 0 := (Real.sqrt_pos.2 hη).ne'
  have hpair : ((c * Real.sqrt η) • normalizedP O c η P,
      c * (1 + η * normalizedQ O c η P)) = O.map.symm P := by
    apply Prod.ext
    · simp only [normalizedP, smul_smul, mul_inv_cancel₀ (mul_ne_zero hc hs), one_smul]
    · simp only [normalizedQ]
      field_simp [hc, hη.ne']
      <;> ring
  rw [hpair, O.map.apply_symm_apply]

end Submission.Lib.IHarmRescaling
