import Mathlib
import Submission.QuatSpin

/-!
# Surjectivity of the double cover `SpinOne → SO(3)`

Every special orthogonal 3×3 matrix is the rotation matrix of some unit quaternion:
`Submission.spinToSO_surjective`.

Strategy: for `A ∈ SO(3)`, conjugate the third column (a unit vector, viewed as a pure
imaginary quaternion) to `k` using at most two "great-arc" pure quaternion rotations
(`exists_conj_pure`).  The resulting matrix `B = rotMatrix q₀ * A` fixes `e₃`, hence is a
rotation about the `z`-axis, which is `rotMatrix` of an explicit half-angle quaternion
`cos (θ/2) + sin (θ/2) k`.
-/

noncomputable section

open Quaternion Metric
open scoped Matrix

namespace Submission

theorem star_of_re_eq_zero {q : ℍ} (h : q.re = 0) : star q = -q := by
  ext <;> simp [h]

/-- Sandwich identity for pure-imaginary quaternions: purely polynomial, no norm
hypotheses needed. -/
theorem sandwich_pure {u w : ℍ} (hu : u.re = 0) (hw : w.re = 0) :
    (u + w) * u * (u + w) =
      ((normSq w - normSq u : ℝ) : ℍ) * u
        - ((2 * normSq u + 2 * (u * star w).re : ℝ) : ℍ) * w := by
  ext <;>
    simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      hu, hw] <;>
    (try simp only [Quaternion.normSq_def', hu, hw]) <;>
    ring

/-- If `w ≠ -u` are pure unit quaternions, conjugation by the normalized `u + w`
takes `u` to `w`. -/
theorem conj_of_ne_neg {u w : ℍ} (hu : u.re = 0) (hw : w.re = 0)
    (hu1 : normSq u = 1) (hw1 : normSq w = 1) (hne : w ≠ -u) :
    ∃ n : ℍ, normSq n = 1 ∧ n * u * star n = w := by
  set s : ℍ := u + w with hs_def
  have hs0 : s ≠ 0 := by
    intro h
    exact hne (eq_neg_of_add_eq_zero_right h)
  have hsre : s.re = 0 := by simp [hs_def, hu, hw]
  have hstar_s : star s = -s := star_of_re_eq_zero hsre
  have hnorm0 : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs0
  have hnsq : normSq s = ‖s‖ * ‖s‖ := Quaternion.normSq_eq_norm_mul_self s
  have hnsq0 : normSq s ≠ 0 := by rw [hnsq]; exact mul_ne_zero hnorm0 hnorm0
  set c : ℝ := (u * star w).re with hc_def
  have hsq : normSq s = 2 + 2 * c := by
    rw [hs_def, Quaternion.normSq_add, hu1, hw1]; ring
  set r : ℝ := ‖s‖⁻¹ with hr_def
  have hrr : r * r * normSq s = 1 := by
    rw [hnsq, hr_def]
    field_simp
  refine ⟨r • s, ?_, ?_⟩
  · rw [Quaternion.normSq_eq_norm_mul_self, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by rw [hr_def]; positivity : (0 : ℝ) ≤ r)]
    calc r * ‖s‖ * (r * ‖s‖) = r * r * (‖s‖ * ‖s‖) := by ring
      _ = r * r * normSq s := by rw [← hnsq]
      _ = 1 := hrr
  · have key : s * u * s = -(((2 + 2 * c : ℝ) : ℍ) * w) := by
      have h := sandwich_pure hu hw
      rw [hu1, hw1, ← hc_def] at h
      rw [hs_def]
      rw [h]
      have h0 : ((1 - 1 : ℝ) : ℍ) = 0 := by norm_num
      have h2 : ((2 * 1 + 2 * c : ℝ) : ℍ) = ((2 + 2 * c : ℝ) : ℍ) := by norm_num
      rw [h0, h2, zero_mul, zero_sub]
    have hstar_n : star (r • s) = r • (-s) := by
      rw [Quaternion.star_smul, hstar_s]
    calc r • s * u * star (r • s)
        = r • s * u * (r • (-s)) := by rw [hstar_n]
      _ = r • (s * u) * (r • (-s)) := by rw [smul_mul_assoc]
      _ = r • (s * u * (r • (-s))) := by rw [smul_mul_assoc]
      _ = r • (r • (s * u * (-s))) := by rw [mul_smul_comm]
      _ = (r * r) • (s * u * (-s)) := by rw [smul_smul]
      _ = (r * r) • (-(s * u * s)) := by rw [mul_neg]
      _ = (r * r) • (((2 + 2 * c : ℝ) : ℍ) * w) := by rw [key, neg_neg]
      _ = (r * r) • ((2 + 2 * c) • w) := by rw [Quaternion.coe_mul_eq_smul]
      _ = (r * r * (2 + 2 * c)) • w := by rw [smul_smul]
      _ = (1 : ℝ) • w := by rw [← hsq, hrr]
      _ = w := one_smul _ _

/-- Any two pure unit quaternions are conjugate by a unit quaternion. -/
theorem exists_conj_pure {u w : ℍ} (hu : u.re = 0) (hw : w.re = 0)
    (hu1 : normSq u = 1) (hw1 : normSq w = 1) :
    ∃ q : ℍ, normSq q = 1 ∧ q * u * star q = w := by
  -- pick an auxiliary pure unit quaternion `v` with `v ≠ -u` and `w ≠ -v`
  obtain ⟨v, hvre, hv1, hvu, hvw⟩ :
      ∃ v : ℍ, v.re = 0 ∧ normSq v = 1 ∧ v ≠ -u ∧ w ≠ -v := by
    have hik : (⟨0, 1, 0, 0⟩ : ℍ) ≠ ⟨0, 0, 0, 1⟩ := by
      simp [Quaternion.ext_iff]
    have hjk : (⟨0, 0, 1, 0⟩ : ℍ) ≠ ⟨0, 0, 0, 1⟩ := by
      simp [Quaternion.ext_iff]
    have hij : (⟨0, 1, 0, 0⟩ : ℍ) ≠ ⟨0, 0, 1, 0⟩ := by
      simp [Quaternion.ext_iff]
    have hnsq : ∀ x y z : ℝ, normSq (⟨0, x, y, z⟩ : ℍ) = x ^ 2 + y ^ 2 + z ^ 2 := by
      intro x y z
      rw [Quaternion.normSq_def']
      norm_num
    by_cases h1 : (⟨0, 1, 0, 0⟩ : ℍ) ≠ -u ∧ w ≠ -(⟨0, 1, 0, 0⟩ : ℍ)
    · exact ⟨_, rfl, by rw [hnsq]; norm_num, h1.1, h1.2⟩
    by_cases h2 : (⟨0, 0, 1, 0⟩ : ℍ) ≠ -u ∧ w ≠ -(⟨0, 0, 1, 0⟩ : ℍ)
    · exact ⟨_, rfl, by rw [hnsq]; norm_num, h2.1, h2.2⟩
    · rw [not_and_or, not_not, not_not] at h1 h2
      refine ⟨⟨0, 0, 0, 1⟩, rfl, by rw [hnsq]; norm_num, ?_, ?_⟩
      · -- k ≠ -u
        intro hk
        rcases h1 with h1u | h1w
        · exact hik (h1u.trans hk.symm)
        · rcases h2 with h2u | h2w
          · exact hjk (h2u.trans hk.symm)
          · exact hij (neg_injective (h1w.symm.trans h2w))
      · -- w ≠ -k
        intro hk
        rcases h1 with h1u | h1w
        · rcases h2 with h2u | h2w
          · exact hij (h1u.trans h2u.symm)
          · exact hjk (neg_injective (h2w.symm.trans hk))
        · exact hik (neg_injective (h1w.symm.trans hk))
  obtain ⟨n₁, hn₁, hc₁⟩ := conj_of_ne_neg hu hvre hu1 hv1 hvu
  obtain ⟨n₂, hn₂, hc₂⟩ := conj_of_ne_neg hvre hw hv1 hw1 hvw
  refine ⟨n₂ * n₁, ?_, ?_⟩
  · rw [map_mul normSq, hn₂, hn₁, mul_one]
  · rw [star_mul]
    calc n₂ * n₁ * u * (star n₁ * star n₂)
        = n₂ * (n₁ * u * star n₁) * star n₂ := by simp only [mul_assoc]
      _ = n₂ * v * star n₂ := by rw [hc₁]
      _ = w := hc₂

/-- Surjectivity of the double cover: every element of `SO(3)` is the rotation of a
unit quaternion. -/
theorem spinToSO_surjective : Function.Surjective spinToSO := by
  intro M
  have hM := M.2
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hM
  obtain ⟨hAorth, hAdet⟩ := hM
  set A : Matrix (Fin 3) (Fin 3) ℝ := (M : Matrix (Fin 3) (Fin 3) ℝ) with hA_def
  have hAAT : A * Aᵀ = 1 := by
    have h := hAorth
    rwa [Matrix.mem_orthogonalGroup_iff] at h
  have hATA : Aᵀ * A = 1 := by
    have h := hAorth
    rwa [Matrix.mem_orthogonalGroup_iff'] at h
  -- the third column is a pure unit quaternion
  have hu1 : normSq (fromIm fun i => A i 2) = 1 := by
    have h22 := congr_fun (congr_fun hATA 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply]
      at h22
    rw [normSq_fromIm]
    linear_combination h22
  -- conjugate it to `k`
  obtain ⟨q₀, hq₀, hconj⟩ := exists_conj_pure (fromIm_re _)
    (show (⟨0, 0, 0, 1⟩ : ℍ).re = 0 from rfl) hu1
    (by rw [Quaternion.normSq_def']; norm_num)
  have hMMT : rotMatrix q₀ * (rotMatrix q₀)ᵀ = 1 := rotMatrix_mul_transpose hq₀
  have hMTM : (rotMatrix q₀)ᵀ * rotMatrix q₀ = 1 := mul_eq_one_comm.mp hMMT
  set B : Matrix (Fin 3) (Fin 3) ℝ := rotMatrix q₀ * A with hB_def
  -- the third column of `B` is `e₃`
  have hcol : fromIm (fun i => B i 2) = (⟨0, 0, 0, 1⟩ : ℍ) := by
    have h1 : (fun i => B i 2) = rotMatrix q₀ *ᵥ (fun i => A i 2) := by
      funext i
      simp [hB_def, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [h1, ← conj_fromIm, hconj]
  have hB02 : B 0 2 = 0 := congr_arg (fun t : ℍ => t.imI) hcol
  have hB12 : B 1 2 = 0 := congr_arg (fun t : ℍ => t.imJ) hcol
  have hB22 : B 2 2 = 1 := congr_arg (fun t : ℍ => t.imK) hcol
  -- orthogonality data for `B`
  have hBBT : B * Bᵀ = 1 := by
    rw [hB_def, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc A Aᵀ (rotMatrix q₀)ᵀ, hAAT, Matrix.one_mul, hMMT]
  have hBTB : Bᵀ * B = 1 := by
    rw [hB_def, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (rotMatrix q₀)ᵀ (rotMatrix q₀) A, hMTM, Matrix.one_mul, hATA]
  have hBdet : B.det = 1 := by
    rw [hB_def, Matrix.det_mul, hAdet, mul_one, det_rotMatrix, hq₀, one_pow]
  -- third row of `B` is `e₃ᵀ`
  have hrow := congr_fun (congr_fun hBBT 2) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply, hB22]
    at hrow
  have hB20 : B 2 0 = 0 := by nlinarith [sq_nonneg (B 2 0), sq_nonneg (B 2 1)]
  have hB21 : B 2 1 = 0 := by nlinarith [sq_nonneg (B 2 0), sq_nonneg (B 2 1)]
  -- the 2×2 block is a rotation
  have hpq : B 0 0 * B 0 0 + B 1 0 * B 1 0 = 1 := by
    have h00 := congr_fun (congr_fun hBTB 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply,
      hB20] at h00
    linear_combination h00
  have hprs : B 0 0 * B 0 1 + B 1 0 * B 1 1 = 0 := by
    have h01 := congr_fun (congr_fun hBTB 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply,
      hB20, hB21] at h01
    linear_combination h01
  have hdet3 : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
    rw [Matrix.det_fin_three] at hBdet
    rw [hB02, hB12, hB20, hB21, hB22] at hBdet
    linear_combination hBdet
  have hr : B 0 1 = -(B 1 0) := by
    linear_combination -(B 0 1 * hpq) + B 0 0 * hprs - B 1 0 * hdet3
  have hs : B 1 1 = B 0 0 := by
    linear_combination -(B 1 1 * hpq) + B 1 0 * hprs + B 0 0 * hdet3
  -- the rotation angle
  set z : ℂ := ⟨B 0 0, B 1 0⟩ with hz_def
  have hznorm : ‖z‖ = 1 := by
    have h1 : Complex.normSq z = 1 := by
      rw [Complex.normSq_apply]
      exact hpq
    have h2 : ‖z‖ * ‖z‖ = 1 := by
      have := Complex.normSq_eq_norm_sq z
      rw [h1] at this
      nlinarith
    rcases mul_self_eq_one_iff.mp h2 with h | h
    · exact h
    · nlinarith [norm_nonneg z]
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hznorm
    norm_num at hznorm
  have hcosθ : Real.cos z.arg = B 0 0 := by
    rw [Complex.cos_arg hz0, hznorm, div_one]
  have hsinθ : Real.sin z.arg = B 1 0 := by
    rw [Complex.sin_arg, hznorm, div_one]
  -- half-angle quaternion
  set a : ℝ := Real.cos (z.arg / 2) with ha_def
  set d : ℝ := Real.sin (z.arg / 2) with hd_def
  have had : d ^ 2 + a ^ 2 = 1 := Real.sin_sq_add_cos_sq (z.arg / 2)
  have hcosd : a ^ 2 - d ^ 2 = B 0 0 := by
    have h1 := Real.cos_two_mul (z.arg / 2)
    rw [show 2 * (z.arg / 2) = z.arg by ring, hcosθ] at h1
    linarith
  have hsind : 2 * (a * d) = B 1 0 := by
    have h1 := Real.sin_two_mul (z.arg / 2)
    rw [show 2 * (z.arg / 2) = z.arg by ring, hsinθ] at h1
    linarith
  -- Make the `set`-bound locals opaque: their definitional bodies (`Real.cos`,
  -- matrix products) must not be unfolded by `whnf` during later unifications.
  clear_value B z a d
  -- the half-angle quaternion, immediately made opaque as well: the raw `⟨a,0,0,d⟩`
  -- literal lives at type `QuaternionAlgebra ℝ (-1) 0 (-1)` and unifying several
  -- copies of it inside compound terms is pathologically slow
  set qz : ℍ := (⟨a, 0, 0, d⟩ : ℍ) with hqz_def
  have hqz1 : normSq qz = 1 := by
    rw [hqz_def, Quaternion.normSq_def']
    norm_num
    linarith
  -- `rotMatrix` of the half-angle quaternion is `B`
  have hrot : rotMatrix qz = B := by
    rw [hqz_def]
    have hB' : B = !![B 0 0, -(B 1 0), 0; B 1 0, B 0 0, 0; 0, 0, 1] := by
      conv_lhs => rw [Matrix.eta_fin_three B]
      rw [hB02, hB12, hB20, hB21, hB22, hr, hs]
    rw [hB']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotMatrix] <;>
      linarith [hcosd, hsind, had]
  clear_value qz
  -- assemble the preimage
  have hfinal : normSq (star q₀ * qz) = 1 := by
    rw [map_mul normSq, Quaternion.normSq_star, hq₀, hqz1, mul_one]
  refine ⟨⟨star q₀ * qz, mem_sphere_of_normSq hfinal⟩, ?_⟩
  apply Subtype.ext
  rw [spinToSO_apply_coe]
  show rotMatrix (star q₀ * qz) = A
  rw [rotMatrix_mul, rotMatrix_star, hrot, hB_def, ← Matrix.mul_assoc, hMTM, Matrix.one_mul]

end Submission
