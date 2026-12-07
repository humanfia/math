import Submission.Obl.k4_finite_positive_mixed_cover_realization.DeepStrips
import Submission.Lib.K4ChartLifting.Bounds

namespace Submission.Obl.k4_finite_affine_candidate_return

open Matrix
open scoped RealInnerProductSpace

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Frame := Matrix (Fin 2) (Fin 2) ℝ

/-- A bounded native coordinate and a thin native strip pull back to a
parallelogram. Its area, rather than the condition number of the affine
change of coordinates, controls an old-frame unit-normal strip. -/
theorem strip_of_native_rectangle {Ω : Type*}
    (M : Frame) (hM : M.det ≠ 0) (b : Plane)
    (w native : Ω → Plane) (S : Set Ω)
    {J E a : ℝ} (hJ : 0 < J) (hE : 0 < E) (ha : 0 < a)
    (z₀ z₁ : ℝ) (harea : J * E ≤ |M.det| * a ^ 2)
    (hcoords : ∀ p ∈ S, native p = b + Matrix.toEuclideanLin M (w p))
    (hmajor : ∀ p ∈ S, |native p 0| ≤ J)
    (hminor : ∀ p ∈ S, |native p 1 - z₀ - z₁ * native p 0| ≤ E) :
    ∃ (n : Plane) (β : ℝ), ‖n‖ = 1 ∧
      |β| ≤ ‖Matrix.toEuclideanLin M⁻¹ (WithLp.toLp 2 ![0, z₀] - b)‖ ∧
      ∀ p ∈ S, |inner ℝ (w p) n - β| ≤ 2 * a := by
  let B : Frame := !![J, 0; z₁ * J, E]
  let F : Frame := M⁻¹ * B
  let center : Plane := Matrix.toEuclideanLin M⁻¹ (WithLp.toLp 2 ![0, z₀] - b)
  have hB : B.det = J * E := by simp [B, Matrix.det_fin_two]
  have hF : F.det ≠ 0 := by
    dsimp [F]
    rw [Matrix.det_mul, Submission.Lib.K4XInterface.det_inv_fin2, hB]
    exact mul_ne_zero (inv_ne_zero hM) (mul_ne_zero hJ.ne' hE.ne')
  have hdet : |F.det| ≤ a ^ 2 := by
    dsimp [F]
    rw [Matrix.det_mul, Submission.Lib.K4XInterface.det_inv_fin2, hB, abs_mul, abs_inv,
      abs_of_pos (mul_pos hJ hE)]
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ (abs_pos.mpr hM)).mpr (by simpa only [mul_comm] using harea)
  obtain ⟨n, hn, hthin⟩ :=
    Submission.Obl.k4_finite_positive_mixed_cover_realization.exists_thin_frame_normal
      F hF ha hdet
  refine ⟨n, inner ℝ center n, hn, ?_, ?_⟩
  · exact (abs_real_inner_le_norm center n).trans_eq (by rw [hn, mul_one])
  · intro p hp
    let v : Plane := WithLp.toLp 2
      ![native p 0 / J, (native p 1 - z₀ - z₁ * native p 0) / E]
    have hv0 : |v 0| ≤ 1 := by
      change |native p 0 / J| ≤ 1
      rw [abs_div, abs_of_pos hJ]
      exact (div_le_one hJ).mpr (hmajor p hp)
    have hv1 : |v 1| ≤ 1 := by
      change |(native p 1 - z₀ - z₁ * native p 0) / E| ≤ 1
      rw [abs_div, abs_of_pos hE]
      exact (div_le_one hE).mpr (hminor p hp)
    have hv : ‖v‖ ≤ 2 := by
      have h := Submission.Lib.K4XInterface.norm_le_of_rows
        (1 : Frame) v (a := 1) (b := 1) (by simpa using hv0) (by simpa using hv1)
      norm_num at h ⊢
      exact h
    have hBv : Matrix.toEuclideanLin B v = native p - WithLp.toLp 2 ![0, z₀] := by
      ext i
      fin_cases i <;>
        simp [B, v, Matrix.toLpLin_apply, Fin.sum_univ_two] <;> field_simp <;> ring
    have hcancel : Matrix.toEuclideanLin M⁻¹ (Matrix.toEuclideanLin M (w p)) = w p := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM)]
      simp
    have hw : w p = center + Matrix.toEuclideanLin F v := by
      dsimp [center, F]
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hBv, ← map_add]
      rw [hcoords p hp]
      convert hcancel.symm using 2 <;> abel
    rw [hw, inner_add_left, add_sub_cancel_left]
    exact (hthin v).trans (by nlinarith)

/-- The strip returned from the native velocity variables uses precisely the
old child frame and velocity center. The bias has a bound depending only on
the recorded affine data. -/
theorem native_velocity_strip {Ω : Type*}
    (velocity : Ω → Plane) (S : Set Ω)
    (q₀ q₁ : ℝ) (hq₀ : q₀ ≠ 0) (hq₁ : q₁ ≠ 0)
    (D Q : Frame) (hD : D.det ≠ 0) (hQ : Q.det ≠ 0)
    (u₀ u₁ : Plane) {J E a : ℝ}
    (hJ : 0 < J) (hE : 0 < E) (ha : 0 < a)
    (z₀ z₁ : ℝ)
    (harea : J * E ≤ |((q₀ / q₁) • (D⁻¹ * Q)).det| * a ^ 2)
    (hmajor : ∀ p ∈ S, |(q₀ • Matrix.toEuclideanLin D⁻¹ (velocity p - u₀)) 0| ≤ J)
    (hminor : ∀ p ∈ S,
      |(q₀ • Matrix.toEuclideanLin D⁻¹ (velocity p - u₀)) 1 - z₀ -
        z₁ * (q₀ • Matrix.toEuclideanLin D⁻¹ (velocity p - u₀)) 0| ≤ E) :
    ∃ (n : Plane) (β : ℝ), ‖n‖ = 1 ∧
      |β| ≤ ‖q₁ • Matrix.toEuclideanLin Q⁻¹
        (u₀ - u₁ + q₀⁻¹ • Matrix.toEuclideanLin D (WithLp.toLp 2 ![0, z₀]))‖ ∧
      ∀ p ∈ S,
        |inner ℝ (q₁ • Matrix.toEuclideanLin Q⁻¹ (velocity p - u₁)) n - β| ≤ 2 * a := by
  let M := Submission.Obl.k4_finite_positive_mixed_cover_realization.relativeVelocityFrame
    q₀ q₁ D Q
  have hM : M.det ≠ 0 :=
    Submission.Obl.k4_finite_positive_mixed_cover_realization.relativeVelocityFrame_det_ne_zero
      hq₀ hq₁ hD hQ
  let b := q₀ • Matrix.toEuclideanLin D⁻¹ (u₁ - u₀)
  let target : Plane := WithLp.toLp 2 ![0, z₀]
  let center := q₁ • Matrix.toEuclideanLin Q⁻¹
    (u₀ - u₁ + q₀⁻¹ • Matrix.toEuclideanLin D target)
  have hcoords (v : Plane) :
      q₀ • Matrix.toEuclideanLin D⁻¹ (v - u₀) =
        b + Matrix.toEuclideanLin M (q₁ • Matrix.toEuclideanLin Q⁻¹ (v - u₁)) :=
    Submission.Obl.k4_finite_positive_mixed_cover_realization.relativeVelocityFrame_identity
      hq₁ hQ u₀ u₁ v
  have hcancelD : Matrix.toEuclideanLin D⁻¹ (Matrix.toEuclideanLin D target) = target := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD)]
    simp
  have hnative : q₀ • Matrix.toEuclideanLin D⁻¹
      ((u₀ + q₀⁻¹ • Matrix.toEuclideanLin D target) - u₀) = target := by
    rw [add_sub_cancel_left, map_smul, hcancelD, smul_smul, mul_inv_cancel₀ hq₀, one_smul]
  have hcenter : Matrix.toEuclideanLin M center = target - b := by
    have h := hcoords (u₀ + q₀⁻¹ • Matrix.toEuclideanLin D target)
    rw [hnative] at h
    dsimp [center]
    rw [show u₀ - u₁ + q₀⁻¹ • Matrix.toEuclideanLin D target =
      u₀ + q₀⁻¹ • Matrix.toEuclideanLin D target - u₁ by abel]
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact h.symm
  have hcenter_inv : Matrix.toEuclideanLin M⁻¹ (target - b) = center := by
    rw [← hcenter, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM)]
    simp
  obtain ⟨n, β, hn, hb, hfit⟩ := strip_of_native_rectangle M hM b
    (fun p => q₁ • Matrix.toEuclideanLin Q⁻¹ (velocity p - u₁))
    (fun p => q₀ • Matrix.toEuclideanLin D⁻¹ (velocity p - u₀)) S
    hJ hE ha z₀ z₁ harea (fun p _ => hcoords (velocity p)) hmajor hminor
  refine ⟨n, β, hn, ?_, hfit⟩
  change |β| ≤ ‖center‖
  change |β| ≤ ‖Matrix.toEuclideanLin M⁻¹ (target - b)‖ at hb
  rwa [hcenter_inv] at hb

/-- Polynomial guards for the affine data control the bias of the returned
strip without any bound on the original trajectories' coefficients. -/
theorem native_strip_center_bound
    (q₀ q₁ : ℝ) (D Q : Frame) (u₀ u₁ : Plane) (z₀ K Z : ℝ)
    (hK : 1 ≤ K) (hZ : 1 ≤ Z)
    (hq₁ : |q₁| ≤ 1) (hq₀ : |q₀⁻¹| ≤ K)
    (hD : (∑ i : Fin 2, ∑ j : Fin 2, |D i j|) ≤ K)
    (hQ : (∑ i : Fin 2, ∑ j : Fin 2, |Q⁻¹ i j|) ≤ K)
    (hu₀ : ‖u₀‖ ≤ K) (hu₁ : ‖u₁‖ ≤ K) (hz₀ : |z₀| ≤ Z) :
    ‖q₁ • Matrix.toEuclideanLin Q⁻¹
      (u₀ - u₁ + q₀⁻¹ • Matrix.toEuclideanLin D (WithLp.toLp 2 ![0, z₀]))‖ ≤
      3 * K ^ 3 * Z := by
  have hK₀ : 0 ≤ K := by linarith
  have hZ₀ : 0 ≤ Z := by linarith
  have ht : ‖(WithLp.toLp 2 ![0, z₀] : Plane)‖ ≤ Z := by
    exact (Submission.Lib.K4ChartLifting.plane_norm_le _).trans (by simpa using hz₀)
  have hDv : ‖Matrix.toEuclideanLin D (WithLp.toLp 2 ![0, z₀])‖ ≤ K * Z := by
    exact (Submission.Lib.K4ChartLifting.norm_toEuclideanLin_le _ _).trans
      (mul_le_mul hD ht (norm_nonneg _) hK₀)
  have hvec : ‖u₀ - u₁ + q₀⁻¹ • Matrix.toEuclideanLin D (WithLp.toLp 2 ![0, z₀])‖ ≤
      2 * K + K ^ 2 * Z := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have hsub : ‖u₀ - u₁‖ ≤ 2 * K := (norm_sub_le _ _).trans (by linarith)
    have hmul := mul_le_mul hq₀ hDv (norm_nonneg _) hK₀
    nlinarith
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ 1 * ((∑ i : Fin 2, ∑ j : Fin 2, |Q⁻¹ i j|) *
        ‖u₀ - u₁ + q₀⁻¹ • Matrix.toEuclideanLin D (WithLp.toLp 2 ![0, z₀])‖) :=
      mul_le_mul hq₁ (Submission.Lib.K4ChartLifting.norm_toEuclideanLin_le _ _)
        (norm_nonneg _) (by norm_num)
    _ ≤ K * (2 * K + K ^ 2 * Z) := by
      rw [one_mul]
      exact mul_le_mul hQ hvec (norm_nonneg _) hK₀
    _ ≤ 3 * K ^ 3 * Z := by
      have hKZ : K ≤ K ^ 2 * Z := by nlinarith [sq_nonneg (K - 1)]
      nlinarith

end

end Submission.Obl.k4_finite_affine_candidate_return
