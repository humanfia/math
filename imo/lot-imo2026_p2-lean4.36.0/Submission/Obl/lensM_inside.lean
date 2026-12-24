import Mathlib
import ChallengeDeps
import Submission.Obl.iso_angle_conv
import Submission.Obl.iso_side_order
import Submission.Obl.sine_rule_K
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# `Submission.lensM_inside`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.lensM_inside`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/lensM_inside/`
belong to this obligation.
-/

open EuclideanGeometry
open scoped EuclideanGeometry
open scoped InnerProductSpace
open Real

namespace Submission.Obl.lensM_inside

/-! ## The signed area `det2` of two vectors of `Plane = ℝ²` -/

/-- The signed area (determinant) of the two vectors `u`, `v`. -/
def det2 (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

lemma det2_comm (u v : Plane) : det2 u v = -det2 v u := by unfold det2; ring

lemma det2_self (u : Plane) : det2 u u = 0 := by unfold det2; ring

lemma det2_add_left (u v w : Plane) : det2 (u + v) w = det2 u w + det2 v w := by
  unfold det2; simp only [PiLp.add_apply]; ring

lemma det2_add_right (u v w : Plane) : det2 u (v + w) = det2 u v + det2 u w := by
  unfold det2; simp only [PiLp.add_apply]; ring

lemma det2_smul_left (c : ℝ) (u v : Plane) : det2 (c • u) v = c * det2 u v := by
  unfold det2; simp only [PiLp.smul_apply, smul_eq_mul]; ring

lemma det2_smul_right (c : ℝ) (u v : Plane) : det2 u (c • v) = c * det2 u v := by
  unfold det2; simp only [PiLp.smul_apply, smul_eq_mul]; ring

lemma det2_neg_left (u v : Plane) : det2 (-u) v = -det2 u v := by
  have h : (-u : Plane) = (-1 : ℝ) • u := by simp
  rw [h, det2_smul_left]; ring

lemma det2_neg_right (u v : Plane) : det2 u (-v) = -det2 u v := by
  have h : (-v : Plane) = (-1 : ℝ) • v := by simp
  rw [h, det2_smul_right]; ring

lemma det2_sub_left (u v w : Plane) : det2 (u - v) w = det2 u w - det2 v w := by
  rw [sub_eq_add_neg, det2_add_left, det2_neg_left]; ring

lemma det2_sub_right (u v w : Plane) : det2 u (v - w) = det2 u v - det2 u w := by
  rw [sub_eq_add_neg, det2_add_right, det2_neg_right]; ring

/-! ## Coordinates, inner products and norms on `Plane` -/

lemma inner_coord (u v : Plane) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

lemma norm_sq_coord (u : Plane) : ‖u‖ ^ 2 = u 0 * u 0 + u 1 * u 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_coord]

lemma inner_sq_add_det2_sq (u v : Plane) :
    ⟪u, v⟫_ℝ ^ 2 + det2 u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  simp only [norm_sq_coord, inner_coord, det2]
  ring

lemma inner_mul_norm_sq (k x y : Plane) :
    ⟪x, y⟫_ℝ * ‖k‖ ^ 2 = ⟪x, k⟫_ℝ * ⟪y, k⟫_ℝ + det2 k x * det2 k y := by
  simp only [norm_sq_coord, inner_coord, det2]
  ring

/-! ## `det2` and collinearity -/

lemma det2_eq_zero_of_collinear {A X Y : Plane}
    (h : Collinear ℝ ({A, X, Y} : Set Plane)) : det2 (X - A) (Y - A) = 0 := by
  rcases eq_or_ne A X with rfl | hAX
  · simp [det2]
  · obtain ⟨r, hr⟩ := (Submission.Obl.iso_angle_conv.collinear_iff_exists_smul_vadd hAX).mp h
    have hY : Y - A = r • (X - A) := by
      rw [hr]
      simp only [vsub_eq_sub, vadd_eq_add]
      module
    rw [hY, det2_smul_right, det2_self]
    ring

lemma not_collinear_of_det2_ne_zero {A X Y : Plane}
    (h : det2 (X - A) (Y - A) ≠ 0) : ¬ Collinear ℝ ({A, X, Y} : Set Plane) :=
  fun hcol => h (det2_eq_zero_of_collinear hcol)

lemma det2_eq_zero_imp (u v : Plane) (h : det2 u v = 0) :
    u = 0 ∨ ∃ r : ℝ, v = r • u := by
  rcases eq_or_ne u 0 with rfl | hu
  · exact Or.inl rfl
  · right
    set r : ℝ := ⟪v, u⟫_ℝ / ‖u‖ ^ 2 with hr
    refine ⟨r, ?_⟩
    have hnorm : ‖u‖ ^ 2 ≠ 0 := by
      have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      positivity
    have hw1 : ⟪u, v - r • u⟫_ℝ = 0 := by
      rw [real_inner_comm, inner_sub_left, real_inner_smul_left, hr, real_inner_self_eq_norm_sq]
      field_simp
      ring
    have hw2 : det2 u (v - r • u) = 0 := by
      rw [det2_sub_right, det2_smul_right, det2_self, h]
      ring
    have hkey := inner_sq_add_det2_sq u (v - r • u)
    rw [hw1, hw2] at hkey
    have hw : ‖v - r • u‖ ^ 2 = 0 := by
      have h0 : ‖u‖ ^ 2 * ‖v - r • u‖ ^ 2 = 0 := by linarith [hkey]
      exact (mul_eq_zero.mp h0).resolve_left hnorm
    have hw0 : v - r • u = 0 := by
      have h1 : ‖v - r • u‖ = 0 := sq_eq_zero_iff.mp hw
      exact norm_eq_zero.mp h1
    exact sub_eq_zero.mp hw0

/-- `det2 (B - A) (C - A) ≠ 0` for a nondegenerate triangle. -/
lemma det2_bc_ne_zero {A B C : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    det2 (B - A) (C - A) ≠ 0 := by
  intro h0
  rcases det2_eq_zero_imp (B - A) (C - A) h0 with h | ⟨r, hr⟩
  · apply hABC
    have hB : B = A := sub_eq_zero.mp h
    rw [hB]
    simpa using collinear_pair ℝ A C
  · apply hABC
    rw [Submission.Obl.iso_angle_conv.collinear_iff_exists_smul_vadd (X := A) (Y := B) (Z := C) (by
      intro hAB; exact hABC (by rw [hAB]; simpa using collinear_pair ℝ B C))]
    refine ⟨r, ?_⟩
    rw [vsub_eq_sub, vadd_eq_add, ← hr]
    abel

/-! ## Trigonometry of `∠` in terms of `det2` -/

lemma cos_angle_neg_sub (p k : Plane) :
    Real.cos (InnerProductGeometry.angle (-p) (k - p)) * (‖p‖ * ‖k - p‖)
      = ‖p‖ ^ 2 - ⟪p, k⟫_ℝ := by
  have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (-p) (k - p)
  rw [norm_neg] at h
  rw [h]
  rw [inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq]
  ring

lemma sin_angle_neg_sub (p k : Plane) :
    Real.sin (InnerProductGeometry.angle (-p) (k - p)) * (‖p‖ * ‖k - p‖)
      = |det2 k p| := by
  have h := InnerProductGeometry.sin_angle_mul_norm_mul_norm (-p) (k - p)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_neg] at h
  have h1 : ‖p‖ ^ 2 * ‖k - p‖ ^ 2
      - ⟪(-p : Plane), k - p⟫_ℝ * ⟪(-p : Plane), k - p⟫_ℝ = det2 k p ^ 2 := by
    have h2 := inner_sq_add_det2_sq (-p) (k - p)
    have h3 : det2 (-p) (k - p) = det2 k p := by
      rw [det2_sub_right, det2_neg_left, det2_neg_left, det2_self]
      rw [det2_comm p k]
      ring
    rw [norm_neg] at h2
    rw [← h3]
    have h2' := h2
    rw [pow_two, pow_two] at h2'
    linarith [h2']
  rw [h1] at h
  rw [Real.sqrt_sq_eq_abs] at h
  exact h

lemma cos_angle_AMK (A M K : Plane) :
    Real.cos (∠ A M K) * (‖M - A‖ * ‖K - M‖) = ‖M - A‖ ^ 2 - ⟪M - A, K - A⟫_ℝ := by
  rw [EuclideanGeometry.angle]
  simp only [vsub_eq_sub]
  have h1 : A - M = -(M - A) := by abel
  have h2 : K - M = (K - A) - (M - A) := by abel
  rw [h1, h2]
  exact cos_angle_neg_sub (M - A) (K - A)

lemma sin_angle_AMK (A M K : Plane) :
    Real.sin (∠ A M K) * (‖M - A‖ * ‖K - M‖) = |det2 (K - A) (M - A)| := by
  rw [EuclideanGeometry.angle]
  simp only [vsub_eq_sub]
  have h1 : A - M = -(M - A) := by abel
  have h2 : K - M = (K - A) - (M - A) := by abel
  rw [h1, h2]
  exact sin_angle_neg_sub (M - A) (K - A)

lemma cos_angle_ALK (A L K : Plane) :
    Real.cos (∠ A L K) * (‖L - A‖ * ‖K - L‖) = ‖L - A‖ ^ 2 - ⟪L - A, K - A⟫_ℝ := by
  rw [EuclideanGeometry.angle]
  simp only [vsub_eq_sub]
  have h1 : A - L = -(L - A) := by abel
  have h2 : K - L = (K - A) - (L - A) := by abel
  rw [h1, h2]
  exact cos_angle_neg_sub (L - A) (K - A)

lemma sin_angle_ALK (A L K : Plane) :
    Real.sin (∠ A L K) * (‖L - A‖ * ‖K - L‖) = |det2 (K - A) (L - A)| := by
  rw [EuclideanGeometry.angle]
  simp only [vsub_eq_sub]
  have h1 : A - L = -(L - A) := by abel
  have h2 : K - L = (K - A) - (L - A) := by abel
  rw [h1, h2]
  exact sin_angle_neg_sub (L - A) (K - A)

/-! ## The power of `M` with respect to the circle through `A K L` -/

/-- If `O` is equidistant from `A`, `K`, `L`, and `M`, `L` lie on opposite sides of the
line `AK`, then the power of `M` with respect to the circle through `A K L` is
`|det2 (K-A) (M-A)| (cot ∠AMK + cot ∠ALK)`. -/
lemma power_formula {A K L O M : Plane}
    (hO : dist O A = dist O K) (hO' : dist O A = dist O L)
    (hkl : det2 (K - A) (L - A) ≠ 0)
    (hopp : det2 (K - A) (M - A) * det2 (K - A) (L - A) < 0) :
    dist O M ^ 2 - dist O A ^ 2
      = |det2 (K - A) (M - A)| *
        (Real.cos (∠ A M K) / Real.sin (∠ A M K) +
         Real.cos (∠ A L K) / Real.sin (∠ A L K)) := by
  set k : Plane := K - A with hk
  set l : Plane := L - A with hl
  set p : Plane := M - A with hp
  set o : Plane := O - A with ho
  have hdp : det2 k p ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hopp
    exact lt_irrefl 0 hopp
  have hO1 : ‖o‖ = ‖o - k‖ := by
    have h3 := hO
    simp only [dist_eq_norm_vsub, vsub_eq_sub] at h3
    rw [← ho] at h3
    have h4 : O - K = o - k := by rw [ho, hk]; abel
    rw [h4] at h3
    exact h3
  have hO2 : ‖o‖ = ‖o - l‖ := by
    have h3 := hO'
    simp only [dist_eq_norm_vsub, vsub_eq_sub] at h3
    rw [← ho] at h3
    have h4 : O - L = o - l := by rw [ho, hl]; abel
    rw [h4] at h3
    exact h3
  have hok : ⟪o, k⟫_ℝ = ‖k‖ ^ 2 / 2 := by
    have hsq : ‖o - k‖ ^ 2 = ‖o‖ ^ 2 := by rw [← hO1]
    have h3 : ‖o - k‖ ^ 2 = ‖o‖ ^ 2 - 2 * ⟪o, k⟫_ℝ + ‖k‖ ^ 2 := norm_sub_sq_real o k
    rw [h3] at hsq
    linarith
  have hol : ⟪l, o⟫_ℝ = ‖l‖ ^ 2 / 2 := by
    have hsq : ‖o - l‖ ^ 2 = ‖o‖ ^ 2 := by rw [← hO2]
    have h3 : ‖o - l‖ ^ 2 = ‖o‖ ^ 2 - 2 * ⟪o, l⟫_ℝ + ‖l‖ ^ 2 := norm_sub_sq_real o l
    rw [h3] at hsq
    have h4 : ⟪o, l⟫_ℝ = ‖l‖ ^ 2 / 2 := by linarith
    rwa [real_inner_comm] at h4
  have hk2 : ‖k‖ ^ 2 ≠ 0 := by
    intro h0
    apply hkl
    have hk0 : k = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    rw [hk0]; simp [det2]
  have hko : det2 k o = ‖k‖ ^ 2 * (‖l‖ ^ 2 - ⟪l, k⟫_ℝ) / (2 * det2 k l) := by
    have hid := inner_mul_norm_sq k l o
    rw [hol, hok] at hid
    have h2 : det2 k l * det2 k o = ‖k‖ ^ 2 * (‖l‖ ^ 2 - ⟪l, k⟫_ℝ) / 2 := by
      linarith [hid]
    rw [eq_div_iff (show (2:ℝ) * det2 k l ≠ 0 by
      intro h0
      exact hkl (by linarith [h0] : det2 k l = 0))]
    nlinarith [h2]
  have hmain : (dist O M ^ 2 - dist O A ^ 2) * ‖k‖ ^ 2
      = (‖p‖ ^ 2 - ⟪p, k⟫_ℝ - (det2 k p / det2 k l) * (‖l‖ ^ 2 - ⟪l, k⟫_ℝ)) * ‖k‖ ^ 2 := by
    have hdist : dist O M ^ 2 - dist O A ^ 2 = ‖p - o‖ ^ 2 - ‖o‖ ^ 2 := by
      have h1 : dist O M = ‖p - o‖ := by
        rw [dist_eq_norm_vsub (V := Plane), vsub_eq_sub]
        have h5 : O - M = -(p - o) := by rw [ho, hp]; abel
        rw [h5, norm_neg]
      have h2 : dist O A = ‖o‖ := by
        rw [dist_eq_norm_vsub (V := Plane), vsub_eq_sub, ← ho]
      rw [h1, h2]
    rw [hdist, norm_sub_sq_real]
    have hid := inner_mul_norm_sq k p o
    rw [hok, hko] at hid
    have h1 : 2 * (⟪p, o⟫_ℝ * ‖k‖ ^ 2) = ⟪p, k⟫_ℝ * ‖k‖ ^ 2
        + (det2 k p / det2 k l) * (‖l‖ ^ 2 - ⟪l, k⟫_ℝ) * ‖k‖ ^ 2 := by
      rw [hid]
      field_simp
    nlinarith [h1]
  have hpow : dist O M ^ 2 - dist O A ^ 2
      = ‖p‖ ^ 2 - ⟪p, k⟫_ℝ - (det2 k p / det2 k l) * (‖l‖ ^ 2 - ⟪l, k⟫_ℝ) :=
    mul_right_cancel₀ hk2 hmain
  have hsinM := sin_angle_AMK A M K
  have hcosM := cos_angle_AMK A M K
  have hsinL := sin_angle_ALK A L K
  have hcosL := cos_angle_ALK A L K
  have hpne : ‖M - A‖ * ‖K - M‖ ≠ 0 := by
    have h1 : M - A ≠ 0 := by
      intro h0
      apply hdp
      rw [hp, h0]
      simp [det2]
    have h2 : K - M ≠ 0 := by
      intro h0
      apply hdp
      have hKM : K = M := sub_eq_zero.mp h0
      have hkp : k = p := by rw [hk, hp, hKM]
      rw [hkp]
      exact det2_self _
    exact mul_ne_zero (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2)
  have hlne : ‖L - A‖ * ‖K - L‖ ≠ 0 := by
    have h1 : L - A ≠ 0 := by
      intro h0
      apply hkl
      rw [hl, h0]
      simp [det2]
    have h2 : K - L ≠ 0 := by
      intro h0
      apply hkl
      have hKL' : K = L := sub_eq_zero.mp h0
      have hkl' : k = l := by rw [hk, hl, hKL']
      rw [hkl']
      exact det2_self _
    exact mul_ne_zero (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2)
  have hsinM_ne : Real.sin (∠ A M K) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hsinM
    exact (abs_ne_zero.mpr hdp) hsinM.symm
  have hsinL_ne : Real.sin (∠ A L K) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hsinL
    exact (abs_ne_zero.mpr hkl) hsinL.symm
  have hcotM : Real.cos (∠ A M K) / Real.sin (∠ A M K)
      = (‖p‖ ^ 2 - ⟪p, k⟫_ℝ) / |det2 k p| := by
    rw [div_eq_div_iff hsinM_ne (abs_ne_zero.mpr hdp)]
    rw [show ‖p‖ ^ 2 - ⟪p, k⟫_ℝ = ‖M - A‖ ^ 2 - ⟪M - A, K - A⟫_ℝ by rw [hp, hk]]
    calc Real.cos (∠ A M K) * |det2 k p|
        = Real.cos (∠ A M K) * (Real.sin (∠ A M K) * (‖M - A‖ * ‖K - M‖)) := by rw [hsinM]
      _ = (Real.cos (∠ A M K) * (‖M - A‖ * ‖K - M‖)) * Real.sin (∠ A M K) := by ring
      _ = (‖M - A‖ ^ 2 - ⟪M - A, K - A⟫_ℝ) * Real.sin (∠ A M K) := by rw [hcosM]
  have hcotL : Real.cos (∠ A L K) / Real.sin (∠ A L K)
      = (‖l‖ ^ 2 - ⟪l, k⟫_ℝ) / |det2 k l| := by
    rw [div_eq_div_iff hsinL_ne (abs_ne_zero.mpr hkl)]
    rw [show ‖l‖ ^ 2 - ⟪l, k⟫_ℝ = ‖L - A‖ ^ 2 - ⟪L - A, K - A⟫_ℝ by rw [hl, hk]]
    calc Real.cos (∠ A L K) * |det2 k l|
        = Real.cos (∠ A L K) * (Real.sin (∠ A L K) * (‖L - A‖ * ‖K - L‖)) := by rw [hsinL]
      _ = (Real.cos (∠ A L K) * (‖L - A‖ * ‖K - L‖)) * Real.sin (∠ A L K) := by ring
      _ = (‖L - A‖ ^ 2 - ⟪L - A, K - A⟫_ℝ) * Real.sin (∠ A L K) := by rw [hcosL]
  have hratio : (det2 k p / det2 k l) * |det2 k l| = -|det2 k p| := by
    rcases lt_or_gt_of_ne hkl with hneg | hpos
    · have hdppos : 0 < det2 k p := by nlinarith [hopp]
      rw [abs_of_neg hneg, abs_of_pos hdppos]
      field_simp
    · have hdpneg : det2 k p < 0 := by nlinarith [hopp]
      rw [abs_of_pos hpos, abs_of_neg hdpneg]
      field_simp
  have e1 : ‖p‖ ^ 2 - ⟪p, k⟫_ℝ = |det2 k p| * (Real.cos (∠ A M K) / Real.sin (∠ A M K)) := by
    rw [hcotM]
    field_simp [abs_ne_zero.mpr hdp]
  have e2 : ‖l‖ ^ 2 - ⟪l, k⟫_ℝ = |det2 k l| * (Real.cos (∠ A L K) / Real.sin (∠ A L K)) := by
    rw [hcotL]
    field_simp [abs_ne_zero.mpr hkl]
  have hr2 : det2 k p / det2 k l * (|det2 k l| * (Real.cos (∠ A L K) / Real.sin (∠ A L K)))
      = -|det2 k p| * (Real.cos (∠ A L K) / Real.sin (∠ A L K)) := by
    rw [← mul_assoc, hratio]
  rw [hpow, e1, e2, hr2]
  ring

end Submission.Obl.lensM_inside

open Submission.Obl.lensM_inside

theorem Submission.lensM_inside : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → dist O M < dist O A := by
  intro A B C K L O M N hABC hM hN hKtri hLtri hKa hLa h1 hO hne hE2 hE3
  obtain ⟨hAB, hAC, hBC⟩ := Submission.Obl.iso_angle_conv.ne_of_not_collinear_abc hABC
  obtain ⟨kA, kB, kC, hkA, hkB, hkC, hsumK, hKr⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint hM hKtri
  obtain ⟨lA, lB, lC, hlA, hlB, hlC, hsumL, hLr⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint_right hN hLtri
  obtain ⟨sKa, tKa, hsKa, htKa, hKad⟩ := hKa
  obtain ⟨sLa, tLa, hsLa, htLa, hLad⟩ := hLa
  -- barycentric triangles
  have hTriK : InsideTriangle A B C K := ⟨kA, kB, kC, hkA, hkB, hkC, hsumK, hKr⟩
  have hTriL : InsideTriangle A B C L := ⟨lA, lB, lC, hlA, hlB, hlC, hsumL, hLr⟩
  -- non-collinearity
  have ncolABK : ¬ Collinear ℝ ({A, B, K} : Set Plane) :=
    Submission.Obl.iso_angle_conv.not_collinear_of_affine_comb hABC hsumK (ne_of_gt hkC) hKr
  have ncolABL : ¬ Collinear ℝ ({A, B, L} : Set Plane) :=
    Submission.Obl.iso_angle_conv.not_collinear_of_affine_comb hABC hsumL (ne_of_gt hlC) hLr
  have ncolACB : ¬ Collinear ℝ ({A, C, B} : Set Plane) :=
    Submission.Obl.iso_angle_conv.not_collinear_swap hABC
  have ncolACK : ¬ Collinear ℝ ({A, C, K} : Set Plane) := by
    have h' : K = kA • A + kC • C + kB • B := by rw [hKr]; module
    have hsum' : kA + kC + kB = 1 := by linarith
    exact Submission.Obl.iso_angle_conv.not_collinear_of_affine_comb ncolACB hsum' (ne_of_gt hkB) h'
  have ncolACL : ¬ Collinear ℝ ({A, C, L} : Set Plane) := by
    have h' : L = lA • A + lC • C + lB • B := by rw [hLr]; module
    have hsum' : lA + lC + lB = 1 := by linarith
    exact Submission.Obl.iso_angle_conv.not_collinear_of_affine_comb ncolACB hsum' (ne_of_gt hlB) h'
  obtain ⟨-, hAL, hBL⟩ := Submission.Obl.iso_angle_conv.ne_of_not_collinear_abc ncolABL
  obtain ⟨-, hAK, hCK⟩ := Submission.Obl.iso_angle_conv.ne_of_not_collinear_abc ncolACK
  obtain ⟨-, -, hCL⟩ := Submission.Obl.iso_angle_conv.ne_of_not_collinear_abc ncolACL
  -- barycentric vector identities
  have hK_A : K - A = kB • (B - A) + kC • (C - A) := by
    rw [hKr]
    have h1 : kA = 1 - kB - kC := by linarith
    rw [h1]
    module
  have hL_A : L - A = lB • (B - A) + lC • (C - A) := by
    rw [hLr]
    have h1 : lA = 1 - lB - lC := by linarith
    rw [h1]
    module
  have hK_B : K - B = kA • (A - B) + kC • (C - B) := by
    rw [hKr]
    have h1 : kB = 1 - kA - kC := by linarith
    rw [h1]
    module
  have hL_B : L - B = lA • (A - B) + lC • (C - B) := by
    rw [hLr]
    have h1 : lB = 1 - lA - lC := by linarith
    rw [h1]
    module
  have hK_C : K - C = kA • (A - C) + kB • (B - C) := by
    rw [hKr]
    have h1 : kC = 1 - kA - kB := by linarith
    rw [h1]
    module
  have hL_C : L - C = lA • (A - C) + lB • (B - C) := by
    rw [hLr]
    have h1 : lC = 1 - lA - lB := by linarith
    rw [h1]
    module
  -- coefficient comparisons
  have hcoefK : kA = sKa * lA + tKa ∧ kC = sKa * lC := by
    have h1 : K - B = (sKa * lA + tKa) • (A - B) + (sKa * lC) • (C - B) := by
      rw [hKad, hL_B, smul_add, smul_smul, smul_smul]; module
    have h3 : kA • (A - B) + kC • (C - B)
        = (sKa * lA + tKa) • (A - B) + (sKa * lC) • (C - B) := by rw [← hK_B, h1]
    have hzero : (kA - (sKa * lA + tKa)) • (A - B) + (kC - sKa * lC) • (C - B) = 0 := by
      rw [show (kA - (sKa * lA + tKa)) • (A - B) + (kC - sKa * lC) • (C - B)
          = (kA • (A - B) + kC • (C - B)) - ((sKa * lA + tKa) • (A - B) + (sKa * lC) • (C - B)) by module,
        h3, sub_self]
    have hz := Submission.Obl.iso_side_order.coeffs_eq_zero_of_smul_add_smul_eq_zero hABC hzero
    constructor <;> linarith [hz.1, hz.2]
  have hcoefL : lA = tLa * kA + sLa ∧ lB = tLa * kB := by
    have h1 : L - C = (tLa * kA + sLa) • (A - C) + (tLa * kB) • (B - C) := by
      rw [hLad, hK_C, smul_add, smul_smul, smul_smul]; module
    have h3 : lA • (A - C) + lB • (B - C)
        = (tLa * kA + sLa) • (A - C) + (tLa * kB) • (B - C) := by rw [← hL_C, h1]
    have hzero : (lA - (tLa * kA + sLa)) • (A - C) + (lB - tLa * kB) • (B - C) = 0 := by
      rw [show (lA - (tLa * kA + sLa)) • (A - C) + (lB - tLa * kB) • (B - C)
          = (lA • (A - C) + lB • (B - C)) - ((tLa * kA + sLa) • (A - C) + (tLa * kB) • (B - C)) by module,
        h3, sub_self]
    have hz := Submission.Obl.iso_side_order.coeffs_eq_zero_of_smul_add_smul_eq_zero ncolACB hzero
    constructor <;> linarith [hz.1, hz.2]
  have hP : 0 < kA * lC - kC * lA := by
    have h1 : kA * lC - kC * lA = tKa * lC := by rw [hcoefK.1, hcoefK.2]; ring
    rw [h1]; positivity
  have hQ : 0 < lA * kB - kA * lB := by
    have h1 : lA * kB - kA * lB = sLa * kB := by rw [hcoefL.1, hcoefL.2]; ring
    rw [h1]; positivity
  have hR : 0 < kB * lC - kC * lB := by
    have hkey : kA * (kB * lC - kC * lB)
        = kB * (kA * lC - kC * lA) + kC * (lA * kB - kA * lB) := by ring
    have hpos : 0 < kB * (kA * lC - kC * lA) + kC * (lA * kB - kA * lB) := by
      nlinarith [hP, hQ, hkB, hkC]
    have h1 : 0 < kA * (kB * lC - kC * lB) := by rw [hkey]; exact hpos
    nlinarith [h1, hkA]
  -- `det2` of the chord `AK` and of `AM`
  have hbc : det2 (B - A) (C - A) ≠ 0 := det2_bc_ne_zero hABC
  have hdl_eq : det2 (K - A) (L - A) = (kB * lC - kC * lB) * det2 (B - A) (C - A) := by
    have h1 : det2 (B - A) (B - A) = 0 := det2_self _
    have h2 : det2 (C - A) (C - A) = 0 := det2_self _
    have h3 : det2 (C - A) (B - A) = -det2 (B - A) (C - A) := det2_comm _ _
    rw [hK_A, hL_A]
    simp only [det2_add_left, det2_add_right, det2_smul_left, det2_smul_right, h1, h2, h3]
    ring
  have hdl_ne : det2 (K - A) (L - A) ≠ 0 := by
    rw [hdl_eq]
    exact mul_ne_zero (ne_of_gt hR) hbc
  have hKL : K ≠ L := by
    intro h
    apply hdl_ne
    rw [← h]
    exact det2_self _
  -- `M` lies on the `B` side: `det2 (K-A) (M-A)`
  have hM_A : M - A = (2:ℝ)⁻¹ • (B - A) := Submission.Obl.iso_side_order.midpoint_sub_right hM
  have hdp_eq : det2 (K - A) (M - A) = -(kC / 2) * det2 (B - A) (C - A) := by
    have h1 : det2 (B - A) (B - A) = 0 := det2_self _
    have h3 : det2 (C - A) (B - A) = -det2 (B - A) (C - A) := det2_comm _ _
    rw [hK_A, hM_A]
    simp only [det2_add_left, det2_add_right, det2_smul_left, det2_smul_right, h1, h3]
    ring
  have hdp_ne : det2 (K - A) (M - A) ≠ 0 := by
    rw [hdp_eq]
    have h1 : (-(kC / 2) : ℝ) ≠ 0 := by linarith
    exact mul_ne_zero h1 hbc
  -- the angle at `L`: `K` lies inside `∠ALB`
  have hInALK : InsideAngle A L B K := by
    have hKsub : K - L = (kB - lB) • (B - A) + (kC - lC) • (C - A) := by
      have h1 : K - L = (K - A) - (L - A) := by abel
      rw [h1, hK_A, hL_A]; module
    have hAsub : A - L = -(lB • (B - A)) - lC • (C - A) := by
      have h1 : A - L = -(L - A) := by abel
      rw [h1, hL_A]
      module
    have hBsub : B - L = (1 - lB) • (B - A) - lC • (C - A) := by
      have h1 : B - L = (B - A) - (L - A) := by abel
      rw [h1, hL_A]; module
    have hmul : lC • (K - L)
        = (kA * lC - kC * lA) • (A - L) + (kB * lC - kC * lB) • (B - L) := by
      rw [hKsub, hAsub, hBsub]
      have h1 : kA = 1 - kB - kC := by linarith
      have h2 : lA = 1 - lB - lC := by linarith
      rw [h1, h2]; module
    have hgoal : K - L = ((kA * lC - kC * lA) / lC) • (A - L) + ((kB * lC - kC * lB) / lC) • (B - L) := by
      have hc1 : lC * ((kA * lC - kC * lA) / lC) = kA * lC - kC * lA := by field_simp
      have hc2 : lC * ((kB * lC - kC * lB) / lC) = kB * lC - kC * lB := by field_simp
      have h2 : lC • (K - L)
          = lC • (((kA * lC - kC * lA) / lC) • (A - L) + ((kB * lC - kC * lB) / lC) • (B - L)) := by
        rw [hmul, smul_add, smul_smul, smul_smul, hc1, hc2]
      have h4 := congrArg (fun z => (lC⁻¹) • z) h2
      have h5 : lC⁻¹ • (lC • (K - L)) = K - L := by
        rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hlC), one_smul]
      have h6 : lC⁻¹ • (lC • (((kA * lC - kC * lA) / lC) • (A - L)
            + ((kB * lC - kC * lB) / lC) • (B - L)))
          = ((kA * lC - kC * lA) / lC) • (A - L) + ((kB * lC - kC * lB) / lC) • (B - L) := by
        rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hlC), one_smul]
      rw [h5, h6] at h4
      exact h4
    refine ⟨(kA * lC - kC * lA) / lC, (kB * lC - kC * lB) / lC,
      div_pos hP hlC, div_pos hR hlC, hgoal⟩
  -- the angle at `L`: `B` lies inside `∠KLC`
  have hInKLC : InsideAngle K L C B := by
    have hKsub : K - L = (kB - lB) • (B - A) + (kC - lC) • (C - A) := by
      have h1 : K - L = (K - A) - (L - A) := by abel
      rw [h1, hK_A, hL_A]; module
    have hBsub : B - L = (1 - lB) • (B - A) - lC • (C - A) := by
      have h1 : B - L = (B - A) - (L - A) := by abel
      rw [h1, hL_A]; module
    have hCsub : C - L = -(lB • (B - A)) + (1 - lC) • (C - A) := by
      have h1 : C - L = (C - A) - (L - A) := by abel
      rw [h1, hL_A]; module
    have hmul2 : (lA * kB - kA * lB) • (B - L)
        = lA • (K - L) + (kA * lC - lA * kC) • (C - L) := by
      rw [hKsub, hBsub, hCsub]
      have h1 : kA = 1 - kB - kC := by linarith
      have h2 : lA = 1 - lB - lC := by linarith
      rw [h1, h2]; module
    have hgoal : B - L = (lA / (lA * kB - kA * lB)) • (K - L)
        + ((kA * lC - lA * kC) / (lA * kB - kA * lB)) • (C - L) := by
      have hc1 : (lA * kB - kA * lB) * (lA / (lA * kB - kA * lB)) = lA := by field_simp
      have hc2 : (lA * kB - kA * lB) * ((kA * lC - lA * kC) / (lA * kB - kA * lB))
          = kA * lC - lA * kC := by field_simp
      have h2 : (lA * kB - kA * lB) • (B - L)
          = (lA * kB - kA * lB) • ((lA / (lA * kB - kA * lB)) • (K - L)
            + ((kA * lC - lA * kC) / (lA * kB - kA * lB)) • (C - L)) := by
        rw [hmul2, smul_add, smul_smul, smul_smul, hc1, hc2]
      have h4 := congrArg (fun z => ((lA * kB - kA * lB)⁻¹) • z) h2
      have h5 : (lA * kB - kA * lB)⁻¹ • ((lA * kB - kA * lB) • (B - L)) = B - L := by
        rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hQ), one_smul]
      have h6 : (lA * kB - kA * lB)⁻¹ • ((lA * kB - kA * lB) • ((lA / (lA * kB - kA * lB)) • (K - L)
            + ((kA * lC - lA * kC) / (lA * kB - kA * lB)) • (C - L)))
          = (lA / (lA * kB - kA * lB)) • (K - L) + ((kA * lC - lA * kC) / (lA * kB - kA * lB)) • (C - L) := by
        rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hQ), one_smul]
      rw [h5, h6] at h4
      exact h4
    refine ⟨lA / (lA * kB - kA * lB), (kA * lC - lA * kC) / (lA * kB - kA * lB),
      div_pos hlA hQ, div_pos (by linarith [hP]) hQ, hgoal⟩
  -- angle splits at `L`
  have hALB_split : ∠ A L B = ∠ A L K + ∠ K L B :=
    Submission.Obl.sine_rule_K.angle_eq_add_of_inside hAL hInALK
  have hKLC_split : ∠ K L C = ∠ K L B + ∠ B L C :=
    Submission.Obl.sine_rule_K.angle_eq_add_of_inside hKL hInKLC
  -- angle splits at `A`, `B`, `C`
  have hInCAB_L : InsideAngle C A B L :=
    Submission.Obl.iso_side_order.insideTriangle_insideAngle_fst hTriL
  have hInABC_L : InsideAngle A B C L :=
    Submission.Obl.iso_side_order.insideTriangle_insideAngle_snd hTriL
  have hTriL' : InsideTriangle B C A L :=
    ⟨lB, lC, lA, hlB, hlC, hlA, by linarith, by rw [hLr]; module⟩
  have hInBCA_L : InsideAngle B C A L :=
    Submission.Obl.iso_side_order.insideTriangle_insideAngle_snd hTriL'
  have hCAB_split : ∠ C A B = ∠ C A L + ∠ L A B :=
    Submission.Obl.sine_rule_K.angle_eq_add_of_inside hAC.symm hInCAB_L
  have hABC_split : ∠ A B C = ∠ A B L + ∠ L B C :=
    Submission.Obl.sine_rule_K.angle_eq_add_of_inside hAB hInABC_L
  have hBCA_split : ∠ B C A = ∠ B C L + ∠ L C A :=
    Submission.Obl.sine_rule_K.angle_eq_add_of_inside hBC hInBCA_L
  have hBAL : ∠ B A L = ∠ B A C - ∠ C A L := by
    have h1 : ∠ B A L = ∠ L A B := angle_comm B A L
    have h2 : ∠ B A C = ∠ C A B := angle_comm B A C
    linarith [hCAB_split, h1, h2]
  have hABL : ∠ A B L = ∠ K B L + ∠ K B A := by
    have hLBA_split : ∠ L B A = ∠ L B K + ∠ K B A :=
      Submission.Obl.sine_rule_K.angle_eq_add_of_inside hBL.symm
        ⟨sKa, tKa, hsKa, htKa, hKad⟩
    have h1 : ∠ A B L = ∠ L B A := angle_comm A B L
    have h2 : ∠ K B L = ∠ L B K := angle_comm K B L
    linarith [hLBA_split, h1, h2]
  have hLBC : ∠ L B C = ∠ A B C - ∠ A B L := by linarith [hABC_split]
  have hBCL : ∠ B C L = ∠ B C A - ∠ A C L := by
    have h2 : ∠ L C A = ∠ A C L := angle_comm L C A
    linarith [hBCA_split, h2]
  -- the two triangle sums of `A B L`, `B L C`, `A B C`, `K L C`
  have hsumALB : ∠ A L B + ∠ L B A + ∠ B A L = π :=
    angle_add_angle_add_angle_eq_pi (p₁ := A) (p₂ := L) (p₃ := B) hAL.symm
  have hsumBLC : ∠ B L C + ∠ L C B + ∠ C B L = π :=
    angle_add_angle_add_angle_eq_pi (p₁ := B) (p₂ := L) (p₃ := C) hBL.symm
  have hsumABC : ∠ A B C + ∠ B C A + ∠ C A B = π :=
    angle_add_angle_add_angle_eq_pi (p₁ := A) (p₂ := B) (p₃ := C) hAB.symm
  have hsumKLC : ∠ K L C + ∠ L C K + ∠ C K L = π :=
    angle_add_angle_add_angle_eq_pi (p₁ := K) (p₂ := L) (p₃ := C) hKL.symm
  -- the two sums lining up
  have hALB_BLC : ∠ A L B + ∠ B L C = π + ∠ C A L + ∠ A C L := by
    have e1 : ∠ L B A = ∠ A B L := angle_comm L B A
    have e2 : ∠ L C B = ∠ B C L := angle_comm L C B
    have e3 : ∠ C B L = ∠ L B C := angle_comm C B L
    have e0 : ∠ C A B = ∠ B A C := angle_comm C A B
    linarith [hsumALB, hsumBLC, hsumABC, hBAL, hABL, hLBC, hBCL, e1, e2, e3, e0]
  have hALK_sum : ∠ A L K + ∠ K L C = π + ∠ C A L + ∠ A C L := by
    linarith [hALB_split, hKLC_split, hALB_BLC]
  have ncolCAL : ¬ Collinear ℝ ({C, A, L} : Set Plane) := by
    rw [Set.insert_comm A C ({L} : Set Plane)] at ncolACL
    exact ncolACL
  have hCAL_pos : 0 < ∠ C A L := angle_pos_of_not_collinear ncolCAL
  have hACL_pos : 0 < ∠ A C L := angle_pos_of_not_collinear ncolACL
  have hlam_gt : ∠ L C K < ∠ A L K := by
    linarith [hALK_sum, hsumKLC, angle_nonneg C K L, hCAL_pos, hACL_pos]
  -- positivity of `sin` of `u = ∠LCK` and `λ = ∠ALK`
  have hsinAMK_pos : 0 < Real.sin (∠ A M K) := by
    have h := sin_angle_AMK A M K
    have h1 : 0 < |det2 (K - A) (M - A)| := abs_pos.mpr hdp_ne
    have h2 : 0 < ‖M - A‖ * ‖K - M‖ := by
      refine mul_pos (norm_pos_iff.mpr ?_) (norm_pos_iff.mpr ?_)
      · intro h0
        apply hdp_ne
        rw [h0]
        simp [det2]
      · intro h0
        apply hdp_ne
        have hKM : K = M := sub_eq_zero.mp h0
        rw [hKM]
        exact det2_self _
    have h3 : 0 < Real.sin (∠ A M K) * (‖M - A‖ * ‖K - M‖) := by rw [h]; exact h1
    have h3' : 0 < (‖M - A‖ * ‖K - M‖) * Real.sin (∠ A M K) := by
      rw [mul_comm]; exact h3
    exact pos_of_mul_pos_right h3' h2.le
  have hBMK : ∠ B M K = ∠ L C K :=
    (Submission.iso_angle_conv A B C K L M N hABC hM hN hKtri hLtri
      ⟨sKa, tKa, hsKa, htKa, hKad⟩ ⟨sLa, tLa, hsLa, htLa, hLad⟩ h1 hE2 hE3).2.symm
  have hAMK : ∠ A M K = π - ∠ B M K := by
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle]
    have hAM : (A -ᵥ M : Plane) = -(B -ᵥ M) := by
      rw [vsub_eq_sub, vsub_eq_sub]
      have h1 := Submission.Obl.iso_side_order.midpoint_sub_right hM
      have h2 := Submission.Obl.iso_side_order.midpoint_sub_left hM
      have e1 : A - M = (2:ℝ)⁻¹ • (A - B) := by
        calc A - M = -(M - A) := by abel
          _ = -((2:ℝ)⁻¹ • (B - A)) := by rw [h1]
          _ = (2:ℝ)⁻¹ • (A - B) := by rw [← smul_neg]; congr 1; abel
      have e2 : B - M = -((2:ℝ)⁻¹ • (A - B)) := by
        calc B - M = -(M - B) := by abel
          _ = -((2:ℝ)⁻¹ • (A - B)) := by rw [h2]
      rw [e1, e2, neg_neg]
    rw [hAM]
    exact InnerProductGeometry.angle_neg_left _ _
  have hsin_eq : Real.sin (∠ A M K) = Real.sin (∠ L C K) := by
    rw [hAMK, Real.sin_pi_sub, hBMK]
  have hcos_eq : Real.cos (∠ A M K) = -Real.cos (∠ L C K) := by
    rw [hAMK, Real.cos_pi_sub, hBMK]
  have hsinu : 0 < Real.sin (∠ L C K) := by rw [← hsin_eq]; exact hsinAMK_pos
  have hu_pos : 0 < ∠ L C K := by
    rcases lt_or_eq_of_le (angle_nonneg L C K) with h | h
    · exact h
    · exfalso; rw [← h] at hsinu; simp at hsinu
  have hu_lt : ∠ L C K < π := by
    rcases lt_or_eq_of_le (angle_le_pi L C K) with h | h
    · exact h
    · exfalso; rw [h] at hsinu; simp at hsinu
  have hsinlam : 0 < Real.sin (∠ A L K) := by
    have h := sin_angle_ALK A L K
    have h1 : 0 < |det2 (K - A) (L - A)| := abs_pos.mpr hdl_ne
    have h2 : 0 < ‖L - A‖ * ‖K - L‖ := by
      refine mul_pos (norm_pos_iff.mpr ?_) (norm_pos_iff.mpr (sub_ne_zero.mpr hKL))
      intro h0
      apply hdl_ne
      rw [h0]
      simp [det2]
    have h3 : 0 < Real.sin (∠ A L K) * (‖L - A‖ * ‖K - L‖) := by rw [h]; exact h1
    have h3' : 0 < (‖L - A‖ * ‖K - L‖) * Real.sin (∠ A L K) := by
      rw [mul_comm]; exact h3
    exact pos_of_mul_pos_right h3' h2.le
  have hlam_lt : ∠ A L K < π := by
    rcases lt_or_eq_of_le (angle_le_pi A L K) with h | h
    · exact h
    · exfalso; rw [h] at hsinlam; simp at hsinlam
  have hsinDiff : 0 < Real.sin (∠ A L K - ∠ L C K) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · linarith
    · linarith
  -- the power is negative
  have hside : det2 (K - A) (M - A) * det2 (K - A) (L - A) < 0 := by
    rw [hdp_eq, hdl_eq]
    have hbc2 : 0 < det2 (B - A) (C - A) ^ 2 := by
      rcases lt_or_gt_of_ne hbc with h | h
      · nlinarith
      · nlinarith
    have hkC2 : -(kC / 2) < 0 := by linarith
    have hprod : (-(kC / 2) * det2 (B - A) (C - A)) * ((kB * lC - kC * lB) * det2 (B - A) (C - A))
        = (-(kC / 2)) * (kB * lC - kC * lB) * det2 (B - A) (C - A) ^ 2 := by ring
    rw [hprod]
    have h1 : (-(kC / 2)) * (kB * lC - kC * lB) < 0 := mul_neg_of_neg_of_pos hkC2 hR
    exact mul_neg_of_neg_of_pos h1 hbc2
  have hpow := power_formula (A := A) (K := K) (L := L) (O := O) (M := M) hO.1 hO.2 hdl_ne hside
  have hsum_eq : Real.cos (∠ A M K) / Real.sin (∠ A M K)
      + Real.cos (∠ A L K) / Real.sin (∠ A L K)
      = -Real.sin (∠ A L K - ∠ L C K)
        / (Real.sin (∠ L C K) * Real.sin (∠ A L K)) := by
    have hu_ne : Real.sin (∠ L C K) ≠ 0 := ne_of_gt hsinu
    have hl_ne : Real.sin (∠ A L K) ≠ 0 := ne_of_gt hsinlam
    rw [hcos_eq, hsin_eq]
    field_simp
    rw [Real.sin_sub]
    ring
  have hfin : dist O M ^ 2 - dist O A ^ 2 < 0 := by
    rw [hpow, hsum_eq]
    have hdp_pos : 0 < |det2 (K - A) (M - A)| := abs_pos.mpr hdp_ne
    have hden : 0 < Real.sin (∠ L C K) * Real.sin (∠ A L K) := mul_pos hsinu hsinlam
    apply mul_neg_of_pos_of_neg hdp_pos
    exact div_neg_of_neg_of_pos (by linarith) hden
  have hsq : dist O M ^ 2 < dist O A ^ 2 := by linarith
  exact (pow_lt_pow_iff_left₀ (dist_nonneg) (dist_nonneg) (by norm_num : (2:ℕ) ≠ 0)).mp hsq
