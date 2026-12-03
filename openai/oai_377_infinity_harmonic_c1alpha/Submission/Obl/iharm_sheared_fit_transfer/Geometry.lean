import Mathlib
import Submission.Lib.IHarmRegularityTail

namespace Submission.Obl.iharm_sheared_fit_transfer

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma coordinate_norm_le (Q : (E × ℝ) ≃L[ℝ] F)
    (hQ : ∀ x t, ‖Q (x, t)‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2) (x : E) (t : ℝ) :
    ‖Q (x, t)‖ ≤ ‖x‖ + |t| := by
  have h := hQ x t
  nlinarith [norm_nonneg (Q (x, t)), norm_nonneg x, abs_nonneg t,
    sq_abs t, mul_nonneg (norm_nonneg x) (abs_nonneg t)]

lemma coordinate_inner (Q : (E × ℝ) ≃L[ℝ] F)
    (hQ : ∀ x t, ‖Q (x, t)‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2)
    (x y : E) (s t : ℝ) :
    inner ℝ (Q (x, s)) (Q (y, t)) = inner ℝ x y + s * t := by
  have h := hQ (x + y) (s + t)
  have hmap : Q (x + y, s + t) = Q (x, s) + Q (y, t) := by
    rw [← map_add]
    rfl
  rw [hmap, norm_add_sq_real, norm_add_sq_real, hQ, hQ] at h
  nlinarith

/-- The exact shear box maps into a cylinder of twice its axial radius. -/
lemma sheared_increment_in_cylinder (Q : (E × ℝ) ≃L[ℝ] F)
    (hQ : ∀ x t, ‖Q (x, t)‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2)
    {l B S c d : ℝ} {p h : E} {q ell : ℝ} {N : F}
    (hl : 0 ≤ l) (hB : 0 ≤ B) (hS : 0 ≤ S) (hc : c ≠ 0)
    (hsmall : Real.sqrt l * (B + 1) ≤ 1)
    (hN : ‖N‖ = 1)
    (hslope : d • N = c • Q (Real.sqrt l • p, 1 + l * q))
    (hpq : ‖p‖ + |q| ≤ B) (hell : |ell| ≤ S) (hh : ‖h - ell • p‖ ≤ S) :
    |inner ℝ N (Q (Real.sqrt l • h, ell))| ≤ 2 * S ∧
      ‖Q (Real.sqrt l • h, ell) -
        inner ℝ N (Q (Real.sqrt l • h, ell)) • N‖ ≤ Real.sqrt (32 * l) * (2 * S) := by
  have hs := Real.sqrt_nonneg l
  have hsq := Real.sq_sqrt hl
  have hp : ‖p‖ ≤ B := le_trans (le_add_of_nonneg_right (abs_nonneg q)) hpq
  have hq : |q| ≤ B := le_trans (le_add_of_nonneg_left (norm_nonneg p)) hpq
  have hsB : Real.sqrt l * B ≤ 1 := by nlinarith
  have hlB : l * B ≤ Real.sqrt l := by nlinarith
  have hh' : ‖h‖ ≤ S + S * B := by
    calc
      ‖h‖ = ‖(h - ell • p) + ell • p‖ := by congr 1; abel
      _ ≤ ‖h - ell • p‖ + ‖ell • p‖ := norm_add_le _ _
      _ ≤ S + S * B := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add hh (mul_le_mul hell hp (norm_nonneg p) hS)
  have hnorm : ‖Q (Real.sqrt l • h, ell)‖ ≤ 2 * S := by
    calc
      ‖Q (Real.sqrt l • h, ell)‖ ≤ ‖Real.sqrt l • h‖ + |ell| :=
        coordinate_norm_le Q hQ _ _
      _ = Real.sqrt l * ‖h‖ + |ell| := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
      _ ≤ Real.sqrt l * (S + S * B) + S :=
        add_le_add (mul_le_mul_of_nonneg_left hh' hs) hell
      _ ≤ 2 * S := by nlinarith [mul_le_mul_of_nonneg_left hsmall hS]
  refine ⟨?_, ?_⟩
  · calc
      |inner ℝ N (Q (Real.sqrt l • h, ell))| ≤ ‖N‖ * ‖Q (Real.sqrt l • h, ell)‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ 2 * S := by simpa [hN] using hnorm
  · let W : F := Q (Real.sqrt l • (h - ell • p), -(l * q * ell))
    have hP : Q (Real.sqrt l • p, 1 + l * q) = (d / c) • N := by
      apply (smul_right_injective F hc)
      change c • Q (Real.sqrt l • p, 1 + l * q) = c • ((d / c) • N)
      rw [← hslope, smul_smul]
      congr 1
      field_simp
    have hdecomp : Q (Real.sqrt l • h, ell) = (ell * (d / c)) • N + W := by
      rw [← smul_smul, ← hP, ← map_smul, ← map_add]
      congr 1
      ext
      · simp [smul_sub, smul_smul]
        module
      · simp
        ring
    have hperp : Q (Real.sqrt l • h, ell) -
        inner ℝ N (Q (Real.sqrt l • h, ell)) • N = W - inner ℝ N W • N := by
      rw [hdecomp, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hN]
      simp only [one_pow, mul_one, add_smul]
      abel
    have hW : ‖W‖ ≤ 2 * Real.sqrt l * S := by
      calc
        ‖W‖ ≤ ‖Real.sqrt l • (h - ell • p)‖ + |-(l * q * ell)| :=
          coordinate_norm_le Q hQ _ _
        _ = Real.sqrt l * ‖h - ell • p‖ + l * |q| * |ell| := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, abs_neg, abs_mul,
            abs_mul, abs_of_nonneg hl]
        _ ≤ Real.sqrt l * S + (l * B) * S := by
          gcongr
        _ ≤ 2 * Real.sqrt l * S := by nlinarith [mul_le_mul_of_nonneg_right hlB hS]
    rw [hperp, real_inner_comm W N]
    calc
      ‖W - inner ℝ W N • N‖ ≤ ‖W‖ :=
        Submission.Lib.IHarmRegularityTail.norm_orthogonal_component_le hN W
      _ ≤ 2 * Real.sqrt l * S := hW
      _ ≤ Real.sqrt (32 * l) * (2 * S) := by
        have hle : Real.sqrt l ≤ Real.sqrt (32 * l) := Real.sqrt_le_sqrt (by nlinarith)
        nlinarith [mul_le_mul_of_nonneg_right hle hS]

end Submission.Obl.iharm_sheared_fit_transfer
