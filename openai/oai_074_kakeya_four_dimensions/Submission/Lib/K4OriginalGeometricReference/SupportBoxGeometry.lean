/-
Adapted from: here:o204
Original o204 sources and file-level provenance are recorded below.
-/
/- Original provenance: here:o204, session x0706, SupportBoxGeometry.lean. -/
import Submission.Lib.K4OriginalGeometricReference.OrthogonalSupportFrames
import Submission.Lib.K4ChartLifting.Bounds
import Submission.Lib.K4ChartLifting.Normalized

/-! Actual coordinate radii and mesh resolution in the determinant axes.
The original old frame enters through its forward size, never its condition number. -/

namespace Submission.Lib.K4OriginalGeometricReference

open Matrix
open Submission.Lib.K4ChartLifting

noncomputable section

theorem planarRowL1_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    0 ≤ planarRowL1 A i := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- A coordinate uses its own row radius, rather than the largest matrix radius. -/
theorem planar_coordinate_le_row (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hv : ∀ j, |v j| ≤ R) (i : Fin 2) :
    |(Matrix.toEuclideanLin A v) i| ≤ planarRowL1 A i * R := by
  rw [toEuclideanLin_apply_two]
  calc
    _ ≤ |A i 0| * |v 0| + |A i 1| * |v 1| := by
      simpa only [abs_mul] using abs_add_le (A i 0 * v 0) (A i 1 * v 1)
    _ ≤ |A i 0| * R + |A i 1| * R := by gcongr; exact hv 0; exact hv 1
    _ = _ := by simp only [planarRowL1, Fin.sum_univ_two]; ring

theorem planarRowL1_mul_le (A Q : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    planarRowL1 (A * Q) i ≤ planarRowL1 A i * ∑ r, planarRowL1 Q r := by
  calc
    _ ≤ ∑ j, ∑ r, |A i r| * |Q r j| := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [Matrix.mul_apply, abs_mul] using
        (Finset.abs_sum_le_sum_abs (fun r => A i r * Q r j) Finset.univ)
    _ = ∑ r, |A i r| * planarRowL1 Q r := by
      rw [Finset.sum_comm]
      simp only [planarRowL1, Finset.mul_sum]
    _ ≤ ∑ r, |A i r| * ∑ k, planarRowL1 Q k := by
      apply Finset.sum_le_sum
      intro r _
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun k _ => planarRowL1_nonneg Q k) (Finset.mem_univ r))
        (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; rfl

theorem unitary_planar_row_one_le (O : Matrix.unitaryGroup (Fin 2) ℝ) (i : Fin 2) :
    1 ≤ planarRowL1 (O : Matrix (Fin 2) (Fin 2) ℝ) i := by
  have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i i)
    (Unitary.coe_mul_star_self O)
  have hsq : (O : Matrix (Fin 2) (Fin 2) ℝ) i 0 ^ 2 +
      (O : Matrix (Fin 2) (Fin 2) ℝ) i 1 ^ 2 = 1 := by
    simpa only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      star_trivial, Fin.sum_univ_two, Matrix.one_apply_eq, ← sq] using hh
  simp only [planarRowL1, Fin.sum_univ_two]
  have h0 := abs_nonneg ((O : Matrix (Fin 2) (Fin 2) ℝ) i 0)
  have h1 := abs_nonneg ((O : Matrix (Fin 2) (Fin 2) ℝ) i 1)
  nlinarith [sq_abs ((O : Matrix (Fin 2) (Fin 2) ℝ) i 0),
    sq_abs ((O : Matrix (Fin 2) (Fin 2) ℝ) i 1), mul_nonneg h0 h1]

/-- Every inverse row has the native time-scale lower bound. Even a very
narrow old determinant does not force an extra fine-mesh loss. -/
theorem rotated_inverse_row_lower (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q.det ≠ 0)
    (O : Matrix.unitaryGroup (Fin 2) ℝ) {Kold oldTime : ℝ}
    (hsize : (∑ r, planarRowL1 Q r) ≤ Kold * oldTime) (i : Fin 2) :
    1 ≤ planarRowL1 ((O : Matrix (Fin 2) (Fin 2) ℝ) * Q⁻¹) i * (Kold * oldTime) := by
  have hid : ((O : Matrix (Fin 2) (Fin 2) ℝ) * Q⁻¹) * Q = O :=
    Matrix.nonsing_inv_mul_cancel_right Q _ (isUnit_iff_ne_zero.mpr hQ)
  calc
    1 ≤ planarRowL1 (O : Matrix (Fin 2) (Fin 2) ℝ) i := unitary_planar_row_one_le O i
    _ = planarRowL1 (((O : Matrix (Fin 2) (Fin 2) ℝ) * Q⁻¹) * Q) i := by rw [hid]
    _ ≤ _ := (planarRowL1_mul_le _ Q i).trans
      (mul_le_mul_of_nonneg_left hsize (planarRowL1_nonneg _ _))

/-- The physical base mesh resolves BOTH planar radii using only the old
forward-frame bound. The same bound resolves the native time radius. -/
theorem rotated_support_mesh_resolves (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q.det ≠ 0)
    (O : Matrix.unitaryGroup (Fin 2) ℝ) {Kold oldTime fineTime mesh cBase : ℝ}
    (hKold : 1 ≤ Kold) (hold : 0 < oldTime) (hfine : 0 ≤ fineTime) (hc : 1 ≤ cBase)
    (hsize : (∑ r, planarRowL1 Q r) ≤ Kold * oldTime)
    (hmesh : mesh ≤ fineTime / (Kold * oldTime)) :
    mesh ≤ fineTime / oldTime ∧ ∀ i,
      mesh ≤ cBase * fineTime * planarRowL1 ((O : Matrix (Fin 2) (Fin 2) ℝ) * Q⁻¹) i := by
  have hK : 0 < Kold := zero_lt_one.trans_le hKold
  constructor
  · exact hmesh.trans (div_le_div_of_nonneg_left hfine hold (by nlinarith))
  · intro i
    have hlower := rotated_inverse_row_lower Q hQ O hsize i
    have hrow := planarRowL1_nonneg ((O : Matrix (Fin 2) (Fin 2) ℝ) * Q⁻¹) i
    have hfirst : fineTime / (Kold * oldTime) ≤
        fineTime * planarRowL1 ((O : Matrix (Fin 2) (Fin 2) ℝ) * Q⁻¹) i := by
      apply (div_le_iff₀ (mul_pos hK hold)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hlower hfine]
    calc
      mesh ≤ _ := hmesh.trans hfirst
      _ ≤ _ := by nlinarith [mul_nonneg hfine hrow]

/-- Two original positions in the SAME fine chart are physically close.
The forward fine-frame entry bound gives the actual fine-time radius. -/
theorem fine_chart_position_pair (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q.det ≠ 0)
    (y yAnchor center drift : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    {κ fineTime : ℝ} (hκ : 0 ≤ κ) (hfine : 0 ≤ fineTime)
    (hsize : (∑ r, planarRowL1 Q r) ≤ κ * fineTime)
    (hy : ‖Matrix.toEuclideanLin Q⁻¹ (y - center - t • drift)‖ ≤ κ)
    (hanchor : ‖Matrix.toEuclideanLin Q⁻¹ (yAnchor - center - t • drift)‖ ≤ κ) :
    ‖y - yAnchor‖ ≤ 2 * κ ^ 2 * fineTime := by
  have hid : Matrix.toEuclideanLin Q (Matrix.toEuclideanLin Q⁻¹ (y - yAnchor)) = y - yAnchor := by
    change (Matrix.toLpLin 2 2 Q) ((Matrix.toLpLin 2 2 Q⁻¹) (y - yAnchor)) = _
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ), Matrix.toLpLin_one]
    rfl
  have heq : y - yAnchor = (y - center - t • drift) - (yAnchor - center - t • drift) := by abel
  have hnorm : ‖Matrix.toEuclideanLin Q⁻¹ (y - yAnchor)‖ ≤ 2 * κ := by
    rw [heq, map_sub]
    exact (norm_sub_le _ _).trans (by linarith)
  calc
    ‖y - yAnchor‖ = ‖Matrix.toEuclideanLin Q (Matrix.toEuclideanLin Q⁻¹ (y - yAnchor))‖ := by rw [hid]
    _ ≤ (∑ r, ∑ j, |Q r j|) * ‖Matrix.toEuclideanLin Q⁻¹ (y - yAnchor)‖ :=
      norm_toEuclideanLin_le _ _
    _ ≤ (κ * fineTime) * (2 * κ) :=
      mul_le_mul hsize hnorm (norm_nonneg _) (mul_nonneg hκ hfine)
    _ = _ := by ring

/-- An actual anchor trajectory controls the old-frame drift of a fine
entry. Both planar radii keep their own inverse-row size. -/
theorem rotated_anchor_packet_box
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q.det ≠ 0)
    (O : Matrix.unitaryGroup (Fin 2) ℝ)
    (y anchorAtTime anchorAtStart anchorVelocity oldCenter oldDrift : EuclideanSpace ℝ (Fin 2))
    {t fineStart Kold oldTime fineTime fineError oldSpeed : ℝ}
    (hold : 0 < oldTime) (hfine : 0 ≤ fineTime)
    (_herror : 0 ≤ fineError) (hspeed : 0 ≤ oldSpeed)
    (hsize : (∑ r, planarRowL1 Q r) ≤ Kold * oldTime)
    (ht : |t - fineStart| ≤ fineTime)
    (hanchor : anchorAtTime = anchorAtStart + (t - fineStart) • anchorVelocity)
    (hpair : ∀ j, |(y - anchorAtTime) j| ≤ fineError * fineTime)
    (hvelocity : ∀ i,
      |(Matrix.toEuclideanLin ((O : Matrix (Fin 2) (Fin 2) ℝ) * Q⁻¹)
        (anchorVelocity - oldDrift)) i| ≤ oldSpeed / oldTime) :
    ∀ i, |(Matrix.toEuclideanLin ((O : Matrix (Fin 2) (Fin 2) ℝ) * Q⁻¹)
          (y - oldCenter - t • oldDrift)) i -
        (Matrix.toEuclideanLin ((O : Matrix (Fin 2) (Fin 2) ℝ) * Q⁻¹)
          (anchorAtStart - oldCenter - fineStart • oldDrift)) i| ≤
      (fineError + oldSpeed * Kold) * fineTime *
        planarRowL1 ((O : Matrix (Fin 2) (Fin 2) ℝ) * Q⁻¹) i := by
  let A := (O : Matrix (Fin 2) (Fin 2) ℝ) * Q⁻¹
  intro i
  have hrow := planarRowL1_nonneg A i
  have hlower := rotated_inverse_row_lower Q hQ O hsize i
  have hrecip : oldTime⁻¹ ≤ planarRowL1 A i * Kold := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hold).mpr
    nlinarith only [hlower]
  have hposition := planar_coordinate_le_row A (y - anchorAtTime) hpair i
  have heq : y - oldCenter - t • oldDrift -
      (anchorAtStart - oldCenter - fineStart • oldDrift) =
      (y - anchorAtTime) + (t - fineStart) • (anchorVelocity - oldDrift) := by
    rw [hanchor]
    module
  change |(Matrix.toEuclideanLin A _) i - (Matrix.toEuclideanLin A _) i| ≤ _
  rw [← PiLp.sub_apply, ← map_sub, heq, map_add, map_smul]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc
    _ ≤ |(Matrix.toEuclideanLin A (y - anchorAtTime)) i| +
        |t - fineStart| * |(Matrix.toEuclideanLin A (anchorVelocity - oldDrift)) i| := by
      simpa only [abs_mul] using abs_add_le
        ((Matrix.toEuclideanLin A (y - anchorAtTime)) i)
        ((t - fineStart) * (Matrix.toEuclideanLin A (anchorVelocity - oldDrift)) i)
    _ ≤ planarRowL1 A i * (fineError * fineTime) + fineTime * (oldSpeed / oldTime) :=
      add_le_add hposition (mul_le_mul ht (hvelocity i) (abs_nonneg _) hfine)
    _ ≤ planarRowL1 A i * (fineError * fineTime) +
        fineTime * (oldSpeed * (planarRowL1 A i * Kold)) := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hfine
      simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hrecip hspeed
    _ = _ := by ring

/-- A rotation changes none of the native velocity norms. -/
theorem rotated_inverse_norm (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (O : Matrix.unitaryGroup (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanLin ((O : Matrix (Fin 2) (Fin 2) ℝ) * Q⁻¹) v‖ =
      ‖Matrix.toEuclideanLin Q⁻¹ v‖ := by
  have heq : Matrix.toEuclideanLin ((O : Matrix (Fin 2) (Fin 2) ℝ) * Q⁻¹) v =
      planarSupportIsometry O (Matrix.toEuclideanLin Q⁻¹ v) := by
    rw [planarSupportIsometry_apply]
    change Matrix.toLpLin 2 2 _ v = Matrix.toLpLin 2 2 _ (Matrix.toLpLin 2 2 _ v)
    rw [Matrix.toLpLin_mul_same]
    rfl
  rw [heq, (planarSupportIsometry O).norm_map]

/-- The actual whole-block chart fit bounds an original trajectory's
native velocity. A pointwise incidence fit alone would not suffice. -/
theorem whole_chart_native_velocity
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (l : Trajectory)
    (center drift : EuclideanSpace ℝ (Fin 2)) {t₀ q κ : ℝ} (hq : 0 < q)
    (hfit : ∀ t ∈ Set.Icc t₀ (t₀ + q),
      ‖Matrix.toEuclideanLin Q⁻¹ (planarPoint l t - center - t • drift)‖ ≤ κ) :
    ‖Matrix.toEuclideanLin Q⁻¹ (velocity l - drift)‖ ≤ 2 * κ / q := by
  have h0 := hfit t₀ ⟨le_rfl, by linarith⟩
  have h1 := hfit (t₀ + q) ⟨by linarith, le_rfl⟩
  have heq : q • Matrix.toEuclideanLin Q⁻¹ (velocity l - drift) =
      Matrix.toEuclideanLin Q⁻¹ (planarPoint l (t₀ + q) - center - (t₀ + q) • drift) -
        Matrix.toEuclideanLin Q⁻¹ (planarPoint l t₀ - center - t₀ • drift) := by
    rw [← map_smul, ← map_sub]
    congr 1
    ext j
    fin_cases j <;> simp [planarPoint, velocity, PiLp.sub_apply, PiLp.smul_apply] <;> ring
  have hnorm : q * ‖Matrix.toEuclideanLin Q⁻¹ (velocity l - drift)‖ ≤ 2 * κ := by
    calc
      _ = ‖q • Matrix.toEuclideanLin Q⁻¹ (velocity l - drift)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq]
      _ ≤ _ := by
        rw [heq]
        exact (norm_sub_le _ _).trans (by linarith)
  apply (le_div_iff₀ hq).mpr
  nlinarith only [hnorm]

/-- ORIGINAL whole-chart fits supply the actual fine-entry box in the
single old counting rotation. No input-format inverse bound is charged. -/
theorem original_fine_entry_planar_box
    (Qold Qfine : Matrix (Fin 2) (Fin 2) ℝ)
    (hQold : Qold.det ≠ 0) (hQfine : Qfine.det ≠ 0)
    (O : Matrix.unitaryGroup (Fin 2) ℝ) (l anchor : Trajectory)
    (oldCenter oldDrift fineCenter fineDrift : EuclideanSpace ℝ (Fin 2))
    {t oldStart fineStart oldTime fineTime κold κfine : ℝ}
    (hold : 0 < oldTime) (hfine : 0 ≤ fineTime)
    (hκold : 0 ≤ κold) (hκfine : 0 ≤ κfine)
    (hsizeOld : (∑ r, planarRowL1 Qold r) ≤ κold * oldTime)
    (hsizeFine : (∑ r, planarRowL1 Qfine r) ≤ κfine * fineTime)
    (ht : |t - fineStart| ≤ fineTime)
    (hOldAnchor : ∀ s ∈ Set.Icc oldStart (oldStart + oldTime),
      ‖Matrix.toEuclideanLin Qold⁻¹ (planarPoint anchor s - oldCenter - s • oldDrift)‖ ≤ κold)
    (hFinePoint : ‖Matrix.toEuclideanLin Qfine⁻¹
      (planarPoint l t - fineCenter - t • fineDrift)‖ ≤ κfine)
    (hFineAnchor : ‖Matrix.toEuclideanLin Qfine⁻¹
      (planarPoint anchor t - fineCenter - t • fineDrift)‖ ≤ κfine) :
    ∀ i, |(Matrix.toEuclideanLin ((O : Matrix (Fin 2) (Fin 2) ℝ) * Qold⁻¹)
          (planarPoint l t - oldCenter - t • oldDrift)) i -
        (Matrix.toEuclideanLin ((O : Matrix (Fin 2) (Fin 2) ℝ) * Qold⁻¹)
          (planarPoint anchor fineStart - oldCenter - fineStart • oldDrift)) i| ≤
      (2 * κfine ^ 2 + 2 * κold * κold) * fineTime *
        planarRowL1 ((O : Matrix (Fin 2) (Fin 2) ℝ) * Qold⁻¹) i := by
  have hp := fine_chart_position_pair Qfine hQfine (planarPoint l t) (planarPoint anchor t)
    fineCenter fineDrift t hκfine hfine hsizeFine hFinePoint hFineAnchor
  have hv := whole_chart_native_velocity Qold anchor oldCenter oldDrift hold hOldAnchor
  apply rotated_anchor_packet_box Qold hQold O (planarPoint l t) (planarPoint anchor t)
    (planarPoint anchor fineStart) (velocity anchor) oldCenter oldDrift hold hfine
    (by positivity) (by positivity) hsizeOld ht
  · ext j
    fin_cases j <;> simp [planarPoint, velocity, PiLp.add_apply, PiLp.smul_apply] <;> ring
  · intro j
    exact (plane_abs_le_norm _ j).trans hp
  · intro i
    exact (plane_abs_le_norm _ i).trans ((rotated_inverse_norm Qold O _).le.trans hv)

end

end Submission.Lib.K4OriginalGeometricReference
