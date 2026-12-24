import Mathlib
import ChallengeDeps
import Submission.Obl.sine_rule_L
import Submission.Obl.sine_rule_K
set_option linter.unusedVariables false

/-!
# `Submission.iso_angle_conv`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iso_angle_conv`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iso_angle_conv/`
belong to this obligation.
-/

open EuclideanGeometry
open Real
open scoped EuclideanGeometry

namespace Submission.Obl.iso_angle_conv

lemma collinear_iff_exists_smul_vadd {X Y Z : Plane} (hXY : X ≠ Y) :
    Collinear ℝ ({X, Y, Z} : Set Plane) ↔ ∃ r : ℝ, Z = r • (Y -ᵥ X) +ᵥ X := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : X ∈ ({X,Y,Z} : Set Plane))).mp h
    obtain ⟨rY, hY⟩ := hv Y (by simp)
    obtain ⟨rZ, hZ⟩ := hv Z (by simp)
    have hYv : Y -ᵥ X = rY • v := by rw [hY]; simp
    have hrY : rY ≠ 0 := by
      intro h0
      have hzero : Y -ᵥ X = 0 := by rw [hYv, h0, zero_smul]
      exact hXY (vsub_eq_zero_iff_eq.mp hzero).symm
    refine ⟨rZ / rY, ?_⟩
    have hZv : Z -ᵥ X = rZ • v := by rw [hZ]; simp
    have h1 : Z -ᵥ X = (rZ / rY) • (Y -ᵥ X) := by
      rw [hZv, hYv, smul_smul]
      congr 1
      field_simp
    rw [← h1]
    simp
  · rintro ⟨r, rfl⟩
    rw [collinear_iff_of_mem (by simp : X ∈ ({X, Y, r • (Y -ᵥ X) +ᵥ X} : Set Plane))]
    refine ⟨Y -ᵥ X, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨r, rfl⟩

lemma not_collinear_of_affine_comb {X Y Z P : Plane}
    (hXYZ : ¬ Collinear ℝ ({X, Y, Z} : Set Plane))
    {a b c : ℝ} (hsum : a + b + c = 1) (hc : c ≠ 0)
    (hP : P = a • X + b • Y + c • Z) :
    ¬ Collinear ℝ ({X, Y, P} : Set Plane) := by
  have hXY : X ≠ Y := by
    intro h
    apply hXYZ
    rw [h]
    simpa using collinear_pair ℝ Y Z
  intro hcol
  obtain ⟨r, hr⟩ := (collinear_iff_exists_smul_vadd hXY).mp hcol
  have hr' : P -ᵥ X = r • (Y -ᵥ X) := by rw [hr]; simp
  have hPexp : P -ᵥ X = b • (Y -ᵥ X) + c • (Z -ᵥ X) := by
    rw [hP]
    have ha : a = 1 - b - c := by linarith
    rw [ha]
    simp only [vsub_eq_sub]
    module
  have hseq : b • (Y -ᵥ X) + c • (Z -ᵥ X) = r • (Y -ᵥ X) := by rw [← hPexp, hr']
  have h1 : c • (Z -ᵥ X) = (r - b) • (Y -ᵥ X) := by
    calc c • (Z -ᵥ X) = (b • (Y -ᵥ X) + c • (Z -ᵥ X)) - b • (Y -ᵥ X) := by abel
      _ = r • (Y -ᵥ X) - b • (Y -ᵥ X) := by rw [hseq]
      _ = (r - b) • (Y -ᵥ X) := by rw [sub_smul]
  have h2 : Z -ᵥ X = (c⁻¹ * (r - b)) • (Y -ᵥ X) := by
    calc Z -ᵥ X = c⁻¹ • (c • (Z -ᵥ X)) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = c⁻¹ • ((r - b) • (Y -ᵥ X)) := by rw [h1]
      _ = (c⁻¹ * (r - b)) • (Y -ᵥ X) := by rw [smul_smul]
  have hZ : Z = (c⁻¹ * (r - b)) • (Y -ᵥ X) +ᵥ X := by
    rw [← h2]
    simp
  exact hXYZ ((collinear_iff_exists_smul_vadd hXY).mpr ⟨_, hZ⟩)

lemma ne_of_not_collinear_abc {A B C : Plane} (h : ¬ Collinear ℝ ({A,B,C} : Set Plane)) :
    A ≠ B ∧ A ≠ C ∧ B ≠ C := by
  refine ⟨?_, ?_, ?_⟩
  · intro hab; apply h; rw [hab]; simpa using collinear_pair ℝ B C
  · intro hac; apply h; rw [hac]; simpa using collinear_pair ℝ B C
  · intro hbc; apply h; rw [hbc]; simpa using collinear_pair ℝ A C

lemma not_collinear_swap {A B C : Plane} (h : ¬ Collinear ℝ ({A,B,C} : Set Plane)) :
    ¬ Collinear ℝ ({A,C,B} : Set Plane) := by
  have heq : ({A,C,B} : Set Plane) = {A,B,C} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rwa [heq]

lemma midpoint_vsub_right_half (A B : Plane) :
    midpoint ℝ A B -ᵥ B = (1/2:ℝ) • (A -ᵥ B) := by
  rw [midpoint_eq_smul_add, invOf_eq_inv]
  simp only [vsub_eq_sub]
  module

lemma insideTriangle_of_inside_midpoint {A B C M K : Plane}
    (hM : M = midpoint ℝ A B) (hK : InsideTriangle B M C K) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
      K = a • A + b • B + c • C := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hP⟩ := hK
  refine ⟨β/2, α + β/2, γ, by linarith, by linarith, hγ, by linarith, ?_⟩
  rw [hP, hM, midpoint_eq_smul_add, invOf_eq_inv]
  module

lemma insideTriangle_of_inside_midpoint_right {A B C N L : Plane}
    (hN : N = midpoint ℝ A C) (hL : InsideTriangle B N C L) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
      L = a • A + b • B + c • C := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hP⟩ := hL
  refine ⟨β/2, α, β/2 + γ, by linarith, hα, by linarith, by linarith, ?_⟩
  rw [hP, hN, midpoint_eq_smul_add, invOf_eq_inv]
  module

lemma not_collinear_BMC {A B C M : Plane} (hABC : ¬ Collinear ℝ ({A,B,C} : Set Plane))
    (hM : M = midpoint ℝ A B) : ¬ Collinear ℝ ({B,M,C} : Set Plane) := by
  obtain ⟨hAB, hAC, hBC⟩ := ne_of_not_collinear_abc hABC
  have hBM : B ≠ M := by
    intro h
    have h' : midpoint ℝ A B = B := by rw [← hM]; exact h.symm
    exact hAB ((midpoint_eq_right_iff ℝ).mp h')
  intro hcol
  obtain ⟨r, hr⟩ := (collinear_iff_exists_smul_vadd hBM).mp hcol
  apply hABC
  rw [collinear_iff_exists_smul_vadd hAB]
  refine ⟨1 - r/2, ?_⟩
  have hMB : M -ᵥ B = (1/2:ℝ) • (A -ᵥ B) := by rw [hM]; exact midpoint_vsub_right_half A B
  rw [hr, hMB]
  simp only [vsub_eq_sub, vadd_eq_add]
  module

lemma not_collinear_NCB {A B C N : Plane} (hABC : ¬ Collinear ℝ ({A,B,C} : Set Plane))
    (hN : N = midpoint ℝ A C) : ¬ Collinear ℝ ({N,C,B} : Set Plane) := by
  obtain ⟨hAB, hAC, hBC⟩ := ne_of_not_collinear_abc hABC
  have hNC : N ≠ C := by
    intro h
    have h' : midpoint ℝ A C = C := by rw [← hN]; exact h
    exact hAC ((midpoint_eq_right_iff ℝ).mp h')
  intro hcol
  obtain ⟨r, hr⟩ := (collinear_iff_exists_smul_vadd hNC).mp hcol
  have hCB : Collinear ℝ ({A,C,B} : Set Plane) := by
    rw [collinear_iff_exists_smul_vadd hAC]
    refine ⟨r/2 + 1/2, ?_⟩
    have hCN : C -ᵥ N = (1/2:ℝ) • (C -ᵥ A) := by
      rw [hN, midpoint_eq_smul_add, invOf_eq_inv]
      simp only [vsub_eq_sub]
      module
    rw [hr, hCN, hN, midpoint_eq_smul_add, invOf_eq_inv]
    simp only [vsub_eq_sub, vadd_eq_add]
    module
  exact (not_collinear_swap hABC) hCB

lemma sin_mul_sin_add_sub (x a b : ℝ) :
    Real.sin b * Real.sin (x + a) - Real.sin a * Real.sin (x + b) = Real.sin x * Real.sin (b - a) := by
  rw [Real.sin_add, Real.sin_add, Real.sin_sub]
  ring

lemma eq_of_sin_ratio_eq {x a b : ℝ} (hx0 : 0 < x) (hxπ : x < π)
    (ha0 : 0 < a) (haπ : a < π - x) (hb0 : 0 < b) (hbπ : b < π - x)
    (h : Real.sin a * Real.sin (x + b) = Real.sin b * Real.sin (x + a)) : a = b := by
  have hsinx : Real.sin x ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hx0 hxπ)
  have hzero : Real.sin (b - a) = 0 := by
    have h' := sin_mul_sin_add_sub x a b
    rw [h, sub_self] at h'
    exact (mul_eq_zero.mp h'.symm).resolve_left hsinx
  have hlt1 : -π < b - a := by linarith
  have hlt2 : b - a < π := by linarith
  have := (Real.sin_eq_zero_iff_of_lt_of_lt hlt1 hlt2).mp hzero
  linarith

end Submission.Obl.iso_angle_conv

open Submission.Obl.iso_angle_conv

theorem Submission.iso_angle_conv : ∀ (A B C K L M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → EuclideanGeometry.angle K B L = EuclideanGeometry.angle L N C ∧ EuclideanGeometry.angle L C K = EuclideanGeometry.angle B M K := (by
  intro A B C K L M N hABC hM hN hK hL hKa hLa h1 h2 h3
  have aux : ∀ (X Y Z : Plane) (x a t : ℝ),
      Y = midpoint ℝ A Z → ¬ Collinear ℝ ({X,Y,Z} : Set Plane) →
      x = ∠ X Z A → 0 < x → x < π → 0 ≤ a →
      t = x + a → t < π →
      2 * dist Z X * Real.sin t = dist A Z * Real.sin a →
      a = ∠ X Y Z := by
    intro X Y Z x a t hY hn hx hx0 hxπ ha ht htπ he
    obtain ⟨hXY, hXZ, _⟩ := ne_of_not_collinear_abc hn
    have hn' : ¬ Collinear ℝ ({Z,X,Y} : Set Plane) := by
      rw [Set.insert_comm Z X]
      exact not_collinear_swap hn
    have hz : ∠ Y Z X = x := by
      rw [EuclideanGeometry.angle_comm Y Z X, hx]
      apply EuclideanGeometry.angle_smul_right_of_pos (r := (1/2 : ℝ))
      · norm_num
      · rw [hY, midpoint_vsub_right_half]
    have hb := angle_pos_of_not_collinear hn
    have hc := angle_pos_of_not_collinear hn'
    have hs := EuclideanGeometry.angle_add_angle_add_angle_eq_pi
      (p₁ := X) (p₂ := Y) (p₃ := Z) hXY.symm
    have hcomp : ∠ Z X Y = π - (x + ∠ X Y Z) := by
      linarith only [hs, hz]
    have hblt : ∠ X Y Z < π - x := by
      linarith only [hc, hcomp]
    have halt : a < π - x := by linarith only [ht, htπ]
    have hd : 0 < 2 * dist Z X := mul_pos two_pos (dist_pos.mpr hXZ.symm)
    have ha0 : 0 < a := by
      refine lt_of_le_of_ne ha ?_
      intro h
      have hp := mul_pos hd (Real.sin_pos_of_pos_of_lt_pi
        (show 0 < t by rw [ht]; exact add_pos_of_pos_of_nonneg hx0 ha) htπ)
      rw [← h, Real.sin_zero, mul_zero] at he
      exact hp.ne' he
    have hdist : dist Y Z = dist A Z / 2 := by
      rw [hY, dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hr := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist X Y Z
    rw [hcomp, Real.sin_pi_sub, hdist] at hr
    have hbEq : 2 * dist Z X * Real.sin (x + ∠ X Y Z) =
        dist A Z * Real.sin (∠ X Y Z) := by
      linarith only [hr]
    rw [ht] at he
    refine eq_of_sin_ratio_eq hx0 hxπ ha0 halt hb hblt ?_
    apply mul_left_cancel₀ hd.ne'
    calc
      2 * dist Z X * (Real.sin a * Real.sin (x + ∠ X Y Z)) =
          (2 * dist Z X * Real.sin (x + ∠ X Y Z)) * Real.sin a := by
            rw [mul_comm (Real.sin a), ← mul_assoc]
      _ = (dist A Z * Real.sin (∠ X Y Z)) * Real.sin a := by rw [hbEq]
      _ = (dist A Z * Real.sin a) * Real.sin (∠ X Y Z) := mul_right_comm _ _ _
      _ = (2 * dist Z X * Real.sin (x + a)) * Real.sin (∠ X Y Z) := by rw [he]
      _ = 2 * dist Z X * (Real.sin (∠ X Y Z) * Real.sin (x + a)) := by
            rw [mul_assoc (2 * dist Z X), mul_comm (Real.sin (x + a))]
  obtain ⟨hAB, hAC, _⟩ := ne_of_not_collinear_abc hABC
  obtain ⟨a, b, c, _, hb, hc, hs, hp⟩ := insideTriangle_of_inside_midpoint hM hK
  have nABK := not_collinear_of_affine_comb hABC hs hc.ne' hp
  have nACK : ¬ Collinear ℝ ({A,C,K} : Set Plane) := by
    apply not_collinear_of_affine_comb (not_collinear_swap hABC)
      (a := a) (b := c) (c := b) (by rw [add_right_comm, hs]) hb.ne'
    rw [hp, add_right_comm]
  obtain ⟨d, e, f, _, _, hf, hsL, hpL⟩ := insideTriangle_of_inside_midpoint_right hN hL
  have nABL := not_collinear_of_affine_comb hABC hsL hf.ne' hpL
  have nBMK : ¬ Collinear ℝ ({B,M,K} : Set Plane) := by
    obtain ⟨u, v, w, _, _, hw, hsum, hrepr⟩ := hK
    exact not_collinear_of_affine_comb (not_collinear_BMC hABC hM) hsum hw.ne' hrepr
  have nNCL : ¬ Collinear ℝ ({N,C,L} : Set Plane) := by
    obtain ⟨u, v, w, hu, _, _, hsum, hrepr⟩ := hL
    apply not_collinear_of_affine_comb (not_collinear_NCB hABC hN)
      (a := v) (b := w) (c := u) (by rw [add_comm (v + w), ← add_assoc, hsum]) hu.ne'
    rw [hrepr, add_comm (v • N + w • C), ← add_assoc]
  have nLNC : ¬ Collinear ℝ ({L,N,C} : Set Plane) := by
    rw [Set.insert_comm L N]
    exact not_collinear_swap nNCL
  have nKMB : ¬ Collinear ℝ ({K,M,B} : Set Plane) := by
    rw [Set.insert_comm K M]
    apply not_collinear_swap
    rw [Set.insert_comm M B]
    exact nBMK
  have hx0 : 0 < ∠ K B A := by
    rw [EuclideanGeometry.angle_comm K B A]
    exact angle_pos_of_not_collinear nABK
  have hxπ : ∠ K B A < π := by
    rw [EuclideanGeometry.angle_comm K B A]
    exact angle_lt_pi_of_not_collinear nABK
  constructor
  · refine aux L N C (∠ K B A) (∠ K B L) (∠ A B L) hN nLNC
      (h1.trans (EuclideanGeometry.angle_comm A C L)) hx0 hxπ
      (angle_nonneg _ _ _) ?_ (angle_lt_pi_of_not_collinear nABL) h2
    have h := Submission.Obl.sine_rule_L.angle_eq_add_of_insideAngle
      (X := L) (Y := B) (Z := A) (P := K) hAB hKa
    rw [EuclideanGeometry.angle_comm A B L, h, EuclideanGeometry.angle_comm L B K, add_comm]
  · rw [EuclideanGeometry.angle_comm B M K]
    refine aux K M B (∠ K B A) (∠ L C K) (∠ A C K) hM nKMB rfl hx0 hxπ
      (angle_nonneg _ _ _) ?_ (angle_lt_pi_of_not_collinear nACK) h3
    rw [h1]
    exact Submission.Obl.sine_rule_K.angle_eq_add_of_inside hAC hLa
  )
