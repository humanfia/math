/-
Adapted from: here:o204
Original o204 sources and file-level provenance are recorded below.
-/
/- Original provenance: here:o204, session x0706, commit d013eb32;
   original file Submission/Obl/k4_uniform_sampled_isotropic_branches/OrthogonalSupportFrames.lean. -/
import Mathlib
import Submission.Lib.K4VelocityStrips

/-!
Rotate planar counting coordinates before covering fine entries by axis
boxes. Orthogonal inverse rows retain the actual determinant, so skew old
charts do not introduce an extra narrowing power into support counts.
-/

namespace Submission.Lib.K4OriginalGeometricReference

open Matrix

noncomputable section

def planarRowL1 (A : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) : ℝ :=
  ∑ j, |A i j|


/-- The selected unitary matrix acts by an actual planar linear isometry. -/
def planarSupportIsometry (O : Matrix.unitaryGroup (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Unitary.linearIsometryEquiv
    ⟨(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)) (O : Matrix (Fin 2) (Fin 2) ℝ),
      Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)) O.property⟩

theorem planarSupportIsometry_apply (O : Matrix.unitaryGroup (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    planarSupportIsometry O v = Matrix.toEuclideanLin (O : Matrix (Fin 2) (Fin 2) ℝ) v := rfl

/-- Rotating the counting axes preserves every original velocity-strip
test, with the same width, bias and original incidence law. -/
theorem planarSupportIsometry_strip_iff (O : Matrix.unitaryGroup (Fin 2) ℝ)
    (v n : EuclideanSpace ℝ (Fin 2)) (c radius : ℝ) :
    planarSupportIsometry O v ∈ Submission.Lib.K4VelocityStrips.affineStrip n c radius ↔
      v ∈ Submission.Lib.K4VelocityStrips.affineStrip
        ((planarSupportIsometry O).symm n) c radius := by
  have hh := (planarSupportIsometry O).inner_map_map v ((planarSupportIsometry O).symm n)
  rw [(planarSupportIsometry O).apply_symm_apply] at hh
  change |inner ℝ (planarSupportIsometry O v) n - c| ≤ radius ↔
    |inner ℝ v ((planarSupportIsometry O).symm n) - c| ≤ radius
  rw [hh]

/-- Orthogonal planar rows have their product of coordinate radii bounded
by twice the determinant. -/
theorem planar_row_l1_product_le_det
    (A : Matrix (Fin 2) (Fin 2) ℝ)
    (horth : A 0 0 * A 1 0 + A 0 1 * A 1 1 = 0) :
    planarRowL1 A 0 * planarRowL1 A 1 ≤ 2 * |A.det| := by
  let s₀ := |A 0 0| + |A 0 1|
  let s₁ := |A 1 0| + |A 1 1|
  let t₀ := (A 0 0) ^ 2 + (A 0 1) ^ 2
  let t₁ := (A 1 0) ^ 2 + (A 1 1) ^ 2
  have ht₀ : 0 ≤ t₀ := by dsimp [t₀]; positivity
  have ht₁ : 0 ≤ t₁ := by dsimp [t₁]; positivity
  have hs₀ : 0 ≤ s₀ := by dsimp [s₀]; positivity
  have hs₁ : 0 ≤ s₁ := by dsimp [s₁]; positivity
  have hrow₀ : s₀ ^ 2 ≤ 2 * t₀ := by
    dsimp [s₀, t₀]
    nlinarith [sq_abs (A 0 0), sq_abs (A 0 1), sq_nonneg (|A 0 0| - |A 0 1|)]
  have hrow₁ : s₁ ^ 2 ≤ 2 * t₁ := by
    dsimp [s₁, t₁]
    nlinarith [sq_abs (A 1 0), sq_abs (A 1 1), sq_nonneg (|A 1 0| - |A 1 1|)]
  have hgram : t₀ * t₁ = A.det ^ 2 := by
    dsimp [t₀, t₁]
    calc
      _ = (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 +
          (A 0 0 * A 1 0 + A 0 1 * A 1 1) ^ 2 := by ring
      _ = _ := by rw [horth, zero_pow (by decide : 2 ≠ 0), add_zero, Matrix.det_fin_two]
  have hp := mul_le_mul hrow₀ hrow₁ (sq_nonneg s₁) (mul_nonneg (by norm_num) ht₀)
  have hprod : (s₀ * s₁) ^ 2 ≤ 4 * A.det ^ 2 := by nlinarith [hgram]
  have hresult : s₀ * s₁ ≤ 2 * |A.det| := by
    nlinarith [mul_nonneg hs₀ hs₁, abs_nonneg A.det, sq_abs A.det]
  simpa only [planarRowL1, Fin.sum_univ_two] using hresult

/-- Spectral diagonalization of the row Gram matrix supplies a real
unitary rotation whose coordinate-radius product costs only the actual
determinant. No condition-number or coefficient envelope is assumed. -/
theorem exists_unitary_planar_support_axes (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ O : Matrix.unitaryGroup (Fin 2) ℝ,
      ((O : Matrix (Fin 2) (Fin 2) ℝ) * A) 0 0 *
          ((O : Matrix (Fin 2) (Fin 2) ℝ) * A) 1 0 +
        ((O : Matrix (Fin 2) (Fin 2) ℝ) * A) 0 1 *
          ((O : Matrix (Fin 2) (Fin 2) ℝ) * A) 1 1 = 0 ∧
      planarRowL1 ((O : Matrix (Fin 2) (Fin 2) ℝ) * A) 0 *
        planarRowL1 ((O : Matrix (Fin 2) (Fin 2) ℝ) * A) 1 ≤ 2 * |A.det| := by
  let G := A * A.conjTranspose
  have hG : G.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self A
  let U := hG.eigenvectorUnitary
  let O : Matrix.unitaryGroup (Fin 2) ℝ := star U
  have hdiag : ((O : Matrix (Fin 2) (Fin 2) ℝ) * A) *
      (((O : Matrix (Fin 2) (Fin 2) ℝ) * A).conjTranspose) =
      Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues) := by
    have hh : star (U : Matrix (Fin 2) (Fin 2) ℝ) * G * (U : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues) := by
      simpa only [Unitary.conjStarAlgAut_star_apply] using hG.conjStarAlgAut_star_eigenvectorUnitary
    change (star (U : Matrix (Fin 2) (Fin 2) ℝ) * A) *
      (star (U : Matrix (Fin 2) (Fin 2) ℝ) * A).conjTranspose = _
    rw [Matrix.conjTranspose_mul]
    simp only [← Matrix.star_eq_conjTranspose, star_star]
    simpa only [G, ← Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using hh
  have horth : ((O : Matrix (Fin 2) (Fin 2) ℝ) * A) 0 0 *
          ((O : Matrix (Fin 2) (Fin 2) ℝ) * A) 1 0 +
        ((O : Matrix (Fin 2) (Fin 2) ℝ) * A) 0 1 *
          ((O : Matrix (Fin 2) (Fin 2) ℝ) * A) 1 1 = 0 := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hdiag
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using hh
  have hdet := congrArg Matrix.det (Unitary.coe_star_mul_self O)
  have hdetSq : ((O : Matrix (Fin 2) (Fin 2) ℝ).det) ^ 2 = 1 := by
    simpa only [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
      star_trivial, Matrix.det_one, pow_two] using hdet
  have hdetAbs : |(O : Matrix (Fin 2) (Fin 2) ℝ).det| = 1 := by
    nlinarith [abs_nonneg (O : Matrix (Fin 2) (Fin 2) ℝ).det,
      sq_abs (O : Matrix (Fin 2) (Fin 2) ℝ).det]
  refine ⟨O, horth, ?_⟩
  have hh := planar_row_l1_product_le_det ((O : Matrix (Fin 2) (Fin 2) ℝ) * A) horth
  simpa only [Matrix.det_mul, abs_mul, hdetAbs, one_mul] using hh

/-- The arbitrary old inverse admits counting axes whose two-radius
product is bounded by the reciprocal ORIGINAL determinant, with no extra
narrowing exponent. -/
theorem exists_inverse_support_axes (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ O : Matrix.unitaryGroup (Fin 2) ℝ,
      (∏ i, planarRowL1 ((O : Matrix (Fin 2) (Fin 2) ℝ) * Q⁻¹) i) ≤ 2 * |Q.det|⁻¹ := by
  obtain ⟨O, _, hO⟩ := exists_unitary_planar_support_axes Q⁻¹
  refine ⟨O, ?_⟩
  simpa only [Fin.prod_univ_two, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv] using hO

/-- In these axes, the actual time radius and two planar radii have the
fine-time/fine-determinant volume budget used by original joint support.
The only isotropy cost is the displayed fine-packet square/determinant
comparison; the old narrowing determinant occurs exactly once. -/
theorem exists_anisotropic_support_volume_axes
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q.det ≠ 0) :
    ∃ O : Matrix.unitaryGroup (Fin 2) ℝ,
      ∀ (oldTime fineTime fineDet cBase Kiso : ℝ),
      0 < oldTime → 0 ≤ fineTime → fineTime ^ 2 ≤ Kiso * fineDet →
      (fineTime / oldTime) *
        (∏ i, cBase * fineTime * planarRowL1 ((O : Matrix (Fin 2) (Fin 2) ℝ) * Q⁻¹) i) ≤
          (2 * cBase ^ 2 * Kiso) * fineTime * fineDet / (oldTime * |Q.det|) := by
  obtain ⟨O, hO⟩ := exists_inverse_support_axes Q
  refine ⟨O, ?_⟩
  intro oldTime fineTime fineDet cBase Kiso hold hfine hisotropic
  have hdet : 0 < |Q.det| := abs_pos.mpr hQ
  calc
    _ = (cBase ^ 2 * fineTime ^ 3 / oldTime) *
        (∏ i, planarRowL1 ((O : Matrix (Fin 2) (Fin 2) ℝ) * Q⁻¹) i) := by
      simp only [Fin.prod_univ_two]
      ring
    _ ≤ (cBase ^ 2 * fineTime ^ 3 / oldTime) * (2 * |Q.det|⁻¹) :=
      mul_le_mul_of_nonneg_left hO (by positivity)
    _ = (2 * cBase ^ 2 * fineTime / (oldTime * |Q.det|)) * fineTime ^ 2 := by
      simp only [div_eq_mul_inv, _root_.mul_inv_rev]
      ring
    _ ≤ (2 * cBase ^ 2 * fineTime / (oldTime * |Q.det|)) * (Kiso * fineDet) :=
      mul_le_mul_of_nonneg_left hisotropic (by positivity)
    _ = _ := by ring

end

end Submission.Lib.K4OriginalGeometricReference
