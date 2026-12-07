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

theorem Submission.iso_angle_conv : ∀ (A B C K L M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → EuclideanGeometry.angle K B L = EuclideanGeometry.angle L N C ∧ EuclideanGeometry.angle L C K = EuclideanGeometry.angle B M K := by
  intro A B C K L M N hABC hM hN hK hL hKa hLa h1 h2 h3

  obtain ⟨hAB, hAC, hBC⟩ := ne_of_not_collinear_abc hABC
  obtain ⟨aK, bK, cK, haK, hbK, hcK, hsumK, hKrepr⟩ := insideTriangle_of_inside_midpoint hM hK
  obtain ⟨aL, bL, cL, haL, hbL, hcL, hsumL, hLrepr⟩ := insideTriangle_of_inside_midpoint_right hN hL
  obtain ⟨kα, kβ, kγ, hkα, hkβ, hkγ, hksum, hkP⟩ := hK
  obtain ⟨lα, lβ, lγ, hlα, hlβ, hlγ, hlsum, hlP⟩ := hL
  have ncolABK : ¬ Collinear ℝ ({A,B,K} : Set Plane) :=
    not_collinear_of_affine_comb hABC hsumK (ne_of_gt hcK) hKrepr
  have ncolABL : ¬ Collinear ℝ ({A,B,L} : Set Plane) :=
    not_collinear_of_affine_comb hABC hsumL (ne_of_gt hcL) hLrepr
  have ncolBMC : ¬ Collinear ℝ ({B,M,C} : Set Plane) := not_collinear_BMC hABC hM
  have ncolNCB : ¬ Collinear ℝ ({N,C,B} : Set Plane) := not_collinear_NCB hABC hN
  have ncolACB : ¬ Collinear ℝ ({A,C,B} : Set Plane) := not_collinear_swap hABC
  have hKrepr' : K = aK • A + cK • C + bK • B := by rw [hKrepr]; module
  have hsumK' : aK + cK + bK = 1 := by linarith
  have ncolACK : ¬ Collinear ℝ ({A,C,K} : Set Plane) :=
    not_collinear_of_affine_comb ncolACB hsumK' (ne_of_gt hbK) hKrepr'
  have hLrepr' : L = aL • A + cL • C + bL • B := by rw [hLrepr]; module
  have hsumL' : aL + cL + bL = 1 := by linarith
  have ncolACL : ¬ Collinear ℝ ({A,C,L} : Set Plane) :=
    not_collinear_of_affine_comb ncolACB hsumL' (ne_of_gt hbL) hLrepr'
  have hLrepr'' : L = lβ • N + lγ • C + lα • B := by rw [hlP]; module
  have hsumL'' : lβ + lγ + lα = 1 := by linarith
  have ncolNCL : ¬ Collinear ℝ ({N,C,L} : Set Plane) :=
    not_collinear_of_affine_comb ncolNCB hsumL'' (ne_of_gt hlα) hLrepr''
  have ncolBMK : ¬ Collinear ℝ ({B,M,K} : Set Plane) :=
    not_collinear_of_affine_comb ncolBMC hksum (ne_of_gt hkγ) hkP
  -- basic angle facts
  have hx0 : 0 < ∠ K B A := by
    rw [EuclideanGeometry.angle_comm K B A]
    exact angle_pos_of_not_collinear ncolABK
  have hxπ : ∠ K B A < π := by
    rw [EuclideanGeometry.angle_comm K B A]
    exact angle_lt_pi_of_not_collinear ncolABK
  -- split at B
  have hABL : ∠ A B L = ∠ K B A + ∠ K B L := by
    have h := Submission.Obl.sine_rule_L.angle_eq_add_of_insideAngle (X := L) (Y := B) (Z := A) (P := K) hAB hKa
    rw [EuclideanGeometry.angle_comm A B L, h, EuclideanGeometry.angle_comm L B K, add_comm]
  have hABLlt : ∠ A B L < π := angle_lt_pi_of_not_collinear ncolABL
  -- z = KBL is positive
  have hCLne : C ≠ L := by
    intro h
    apply ncolNCL
    rw [← h]
    simpa using collinear_pair ℝ N C
  have hz0 : 0 < ∠ K B L := by
    by_contra hle
    have hzle : ∠ K B L ≤ 0 := le_of_not_gt hle
    have hz : ∠ K B L = 0 := le_antisymm hzle (angle_nonneg _ _ _)
    have h2' := h2
    rw [hz, Real.sin_zero, mul_zero] at h2'
    have hsinpos : 0 < Real.sin (∠ A B L) := sin_pos_of_not_collinear ncolABL
    have hCL : 0 < dist C L := dist_pos.mpr hCLne
    nlinarith [h2', hsinpos, hCL]
  have hzlt : ∠ K B L < π - ∠ K B A := by linarith
  -- the angle at N
  have hLCN : ∠ L C N = ∠ A C L := by
    have hr : (0 : ℝ) < ⅟2 := by norm_num
    have hrv : (⅟2 : ℝ) • (A -ᵥ C) = N -ᵥ C := by
      rw [hN]
      exact (midpoint_vsub_right (R := ℝ) A C).symm
    have h := EuclideanGeometry.angle_smul_right_of_pos (p₁ := L) (p₂ := C) (p₃ := N) (p₄ := A) (r := ⅟2) hr hrv
    exact h.trans (EuclideanGeometry.angle_comm L C A)
  have hNCL : ∠ N C L = ∠ K B A :=
    (EuclideanGeometry.angle_comm N C L).trans (hLCN.trans h1.symm)
  have ncolLNC : ¬ Collinear ℝ ({L,N,C} : Set Plane) := by
    have heq : ({L,N,C} : Set Plane) = {N,C,L} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [heq]
  have hNL : N ≠ L := by
    intro h
    apply ncolLNC
    rw [h]
    simpa using collinear_pair ℝ L C
  have hsumLNC := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := L) (p₂ := N) (p₃ := C) hNL
  have hμ0 : 0 < ∠ L N C := angle_pos_of_not_collinear ncolLNC
  have ncolCLN : ¬ Collinear ℝ ({C,L,N} : Set Plane) := by
    have heq : ({C,L,N} : Set Plane) = {N,C,L} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [heq]
  have hCLNpos : 0 < ∠ C L N := angle_pos_of_not_collinear ncolCLN
  have hμlt : ∠ L N C < π - ∠ K B A := by linarith
  -- sine rule in LNC
  have hCLNsin : Real.sin (∠ C L N) = Real.sin (∠ K B A + ∠ L N C) := by
    have hCLN : ∠ C L N = π - (∠ K B A + ∠ L N C) := by linarith
    rw [hCLN, Real.sin_pi_sub]
  have hNC : dist N C = dist A C / 2 := by
    rw [hN, dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hEq2 : 2 * dist C L * Real.sin (∠ K B A + ∠ L N C) = dist A C * Real.sin (∠ L N C) := by
    have hs := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist L N C
    rw [hCLNsin, hNC] at hs
    have h2 : Real.sin (∠ L N C) * dist A C = 2 * Real.sin (∠ K B A + ∠ L N C) * dist C L := by
      calc Real.sin (∠ L N C) * dist A C = 2 * (Real.sin (∠ L N C) * (dist A C / 2)) := by ring
        _ = 2 * (Real.sin (∠ K B A + ∠ L N C) * dist C L) := by rw [hs]
        _ = 2 * Real.sin (∠ K B A + ∠ L N C) * dist C L := by ring
    calc 2 * dist C L * Real.sin (∠ K B A + ∠ L N C)
        = 2 * Real.sin (∠ K B A + ∠ L N C) * dist C L := by ring
      _ = Real.sin (∠ L N C) * dist A C := h2.symm
      _ = dist A C * Real.sin (∠ L N C) := by ring
  have hEq1 : 2 * dist C L * Real.sin (∠ K B A + ∠ K B L) = dist A C * Real.sin (∠ K B L) := by
    rw [← hABL]
    exact h2
  have hcross : Real.sin (∠ K B L) * Real.sin (∠ K B A + ∠ L N C)
      = Real.sin (∠ L N C) * Real.sin (∠ K B A + ∠ K B L) := by
    have h2d : (2 * dist C L) ≠ 0 := by
      exact mul_ne_zero two_ne_zero (dist_ne_zero.mpr hCLne)
    refine mul_left_cancel₀ h2d ?_
    have hA : 2 * dist C L * (Real.sin (∠ L N C) * Real.sin (∠ K B A + ∠ K B L))
        = dist A C * (Real.sin (∠ K B L) * Real.sin (∠ L N C)) := by
      calc 2 * dist C L * (Real.sin (∠ L N C) * Real.sin (∠ K B A + ∠ K B L))
          = (2 * dist C L * Real.sin (∠ K B A + ∠ K B L)) * Real.sin (∠ L N C) := by ring
        _ = (dist A C * Real.sin (∠ K B L)) * Real.sin (∠ L N C) := by rw [hEq1]
        _ = dist A C * (Real.sin (∠ K B L) * Real.sin (∠ L N C)) := by ring
    have hB : 2 * dist C L * (Real.sin (∠ K B L) * Real.sin (∠ K B A + ∠ L N C))
        = dist A C * (Real.sin (∠ L N C) * Real.sin (∠ K B L)) := by
      calc 2 * dist C L * (Real.sin (∠ K B L) * Real.sin (∠ K B A + ∠ L N C))
          = (2 * dist C L * Real.sin (∠ K B A + ∠ L N C)) * Real.sin (∠ K B L) := by ring
        _ = (dist A C * Real.sin (∠ L N C)) * Real.sin (∠ K B L) := by rw [hEq2]
        _ = dist A C * (Real.sin (∠ L N C) * Real.sin (∠ K B L)) := by ring
    calc 2 * dist C L * (Real.sin (∠ K B L) * Real.sin (∠ K B A + ∠ L N C))
        = dist A C * (Real.sin (∠ L N C) * Real.sin (∠ K B L)) := hB
      _ = dist A C * (Real.sin (∠ K B L) * Real.sin (∠ L N C)) := by ring
      _ = 2 * dist C L * (Real.sin (∠ L N C) * Real.sin (∠ K B A + ∠ K B L)) := hA.symm
  have hzμ : ∠ K B L = ∠ L N C :=
    eq_of_sin_ratio_eq hx0 hxπ hz0 hzlt hμ0 hμlt hcross
  -- ============ part 2 ============
  have hACK : ∠ A C K = ∠ A C L + ∠ L C K :=
    Submission.Obl.sine_rule_K.angle_eq_add_of_inside hAC hLa
  have hKBM : ∠ K B M = ∠ K B A := by
    have hMB : M - B = (2 : ℝ)⁻¹ • (A - B) := by
      have h2 : (⅟2 : ℝ) = (2 : ℝ)⁻¹ := invOf_eq_inv 2
      rw [hM, midpoint_eq_smul_add, h2]
      module
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle]
    rw [show (K -ᵥ B : Plane) = K - B from rfl, show (M -ᵥ B : Plane) = M - B from rfl,
        show (A -ᵥ B : Plane) = A - B from rfl, hMB]
    exact InnerProductGeometry.angle_smul_right_of_pos _ _ (by norm_num : (0 : ℝ) < 2⁻¹)
  have hBKne : B ≠ K := by
    intro h
    apply ncolABK
    rw [← h]
    simpa using collinear_pair ℝ A B
  have ncolMKB : ¬ Collinear ℝ ({M,K,B} : Set Plane) := by
    have heq : ({M,K,B} : Set Plane) = {B,M,K} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [heq]
  have hν0 : 0 < ∠ B M K := angle_pos_of_not_collinear ncolBMK
  have hu0 : 0 < ∠ L C K := by
    by_contra hle
    have hule : ∠ L C K ≤ 0 := le_of_not_gt hle
    have hu : ∠ L C K = 0 := le_antisymm hule (angle_nonneg _ _ _)
    have h3' := h3
    rw [hu, Real.sin_zero, mul_zero] at h3'
    have hsinpos : 0 < Real.sin (∠ A C K) := sin_pos_of_not_collinear ncolACK
    have hBK : 0 < dist B K := dist_pos.mpr hBKne
    have hpos : 0 < 2 * dist B K * Real.sin (∠ A C K) :=
      mul_pos (mul_pos (by norm_num) hBK) hsinpos
    linarith [h3']
  have hACK' : ∠ A C K = ∠ K B A + ∠ L C K := by
    rw [hACK, ← h1]
  have hACKlt : ∠ A C K < π := angle_lt_pi_of_not_collinear ncolACK
  have hult : ∠ L C K < π - ∠ K B A := by linarith
  have hMBne : M ≠ B := by
    intro h
    have h' : midpoint ℝ A B = B := by rw [← hM]; exact h
    exact hAB ((midpoint_eq_right_iff ℝ).mp h')
  have hsumBMK := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := B) (p₂ := M) (p₃ := K) hMBne
  have hMKBpos : 0 < ∠ M K B := angle_pos_of_not_collinear ncolMKB
  have hνlt : ∠ B M K < π - ∠ K B A := by linarith
  have hsinMKB : Real.sin (∠ M K B) = Real.sin (∠ K B A + ∠ B M K) := by
    have h : ∠ M K B = π - (∠ K B A + ∠ B M K) := by linarith
    rw [h, Real.sin_pi_sub]
  have hBM : dist B M = dist A B / 2 := by
    rw [hM, dist_right_midpoint, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hEq4 : 2 * dist B K * Real.sin (∠ K B A + ∠ B M K) = dist A B * Real.sin (∠ B M K) := by
    have hs := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist M K B
    rw [hsinMKB, hBM, dist_comm K B] at hs
    have h2 : Real.sin (∠ B M K) * dist A B = 2 * Real.sin (∠ K B A + ∠ B M K) * dist B K := by
      calc Real.sin (∠ B M K) * dist A B = 2 * (Real.sin (∠ B M K) * (dist A B / 2)) := by ring
        _ = 2 * (Real.sin (∠ K B A + ∠ B M K) * dist B K) := by rw [← hs]
        _ = 2 * Real.sin (∠ K B A + ∠ B M K) * dist B K := by ring
    calc 2 * dist B K * Real.sin (∠ K B A + ∠ B M K)
        = 2 * Real.sin (∠ K B A + ∠ B M K) * dist B K := by ring
      _ = Real.sin (∠ B M K) * dist A B := h2.symm
      _ = dist A B * Real.sin (∠ B M K) := by ring
  have hEq3 : 2 * dist B K * Real.sin (∠ K B A + ∠ L C K) = dist A B * Real.sin (∠ L C K) := by
    have h3' := h3
    rw [hACK'] at h3'
    exact h3'
  have hcross2 : Real.sin (∠ L C K) * Real.sin (∠ K B A + ∠ B M K)
      = Real.sin (∠ B M K) * Real.sin (∠ K B A + ∠ L C K) := by
    have h2d : (2 * dist B K) ≠ 0 := mul_ne_zero two_ne_zero (dist_ne_zero.mpr hBKne)
    refine mul_left_cancel₀ h2d ?_
    have hA : 2 * dist B K * (Real.sin (∠ B M K) * Real.sin (∠ K B A + ∠ L C K))
        = dist A B * (Real.sin (∠ L C K) * Real.sin (∠ B M K)) := by
      calc 2 * dist B K * (Real.sin (∠ B M K) * Real.sin (∠ K B A + ∠ L C K))
          = (2 * dist B K * Real.sin (∠ K B A + ∠ L C K)) * Real.sin (∠ B M K) := by ring
        _ = (dist A B * Real.sin (∠ L C K)) * Real.sin (∠ B M K) := by rw [hEq3]
        _ = dist A B * (Real.sin (∠ L C K) * Real.sin (∠ B M K)) := by ring
    have hB : 2 * dist B K * (Real.sin (∠ L C K) * Real.sin (∠ K B A + ∠ B M K))
        = dist A B * (Real.sin (∠ B M K) * Real.sin (∠ L C K)) := by
      calc 2 * dist B K * (Real.sin (∠ L C K) * Real.sin (∠ K B A + ∠ B M K))
          = (2 * dist B K * Real.sin (∠ K B A + ∠ B M K)) * Real.sin (∠ L C K) := by ring
        _ = (dist A B * Real.sin (∠ B M K)) * Real.sin (∠ L C K) := by rw [hEq4]
        _ = dist A B * (Real.sin (∠ B M K) * Real.sin (∠ L C K)) := by ring
    calc 2 * dist B K * (Real.sin (∠ L C K) * Real.sin (∠ K B A + ∠ B M K))
        = dist A B * (Real.sin (∠ B M K) * Real.sin (∠ L C K)) := hB
      _ = dist A B * (Real.sin (∠ L C K) * Real.sin (∠ B M K)) := by ring
      _ = 2 * dist B K * (Real.sin (∠ B M K) * Real.sin (∠ K B A + ∠ L C K)) := hA.symm
  have huν : ∠ L C K = ∠ B M K :=
    eq_of_sin_ratio_eq hx0 hxπ hu0 hult hν0 hνlt hcross2
  exact ⟨hzμ, huν⟩
