import Mathlib
import Submission.Obl.sine_rule_K
import ChallengeDeps
set_option linter.unusedVariables false

/-! Helpers for `Submission.lensM_ne` (proved by session x0020 for o012 `lens_M`). -/

open EuclideanGeometry
open scoped EuclideanGeometry

set_option linter.unusedVariables false

/-!
# Basic affine and algebraic helpers for `Submission.lens_M`
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Submission.Obl.lensM_ne

/-- Coefficient comparison for affine combinations of three non-collinear points:
the `B`- and `C`-coefficients are determined. -/
lemma affine_coeff_eq {A B C : Plane} (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    {a1 b1 c1 a2 b2 c2 : ℝ} (h1 : a1 + b1 + c1 = 1) (h2 : a2 + b2 + c2 = 1)
    (h : a1 • A + b1 • B + c1 • C = a2 • A + b2 • B + c2 • C) :
    b1 = b2 ∧ c1 = c2 := by
  have key : (b1 - b2) • (B - A) = (c2 - c1) • (C - A) := by
    have e1 : a1 • A + b1 • B + c1 • C = A + (b1 • (B - A) + c1 • (C - A)) := by
      have hh : a1 = 1 - b1 - c1 := by linarith
      rw [hh]; module
    have e2 : a2 • A + b2 • B + c2 • C = A + (b2 • (B - A) + c2 • (C - A)) := by
      have hh : a2 = 1 - b2 - c2 := by linarith
      rw [hh]; module
    have h' := h
    rw [e1, e2] at h'
    have hsub : b1 • (B - A) + c1 • (C - A) = b2 • (B - A) + c2 • (C - A) := add_left_cancel h'
    have hzero : (b1 - b2) • (B - A) + (c1 - c2) • (C - A) = 0 := by
      have hz := sub_eq_zero.mpr hsub
      convert hz using 1 <;> module
    have hneg : (b1 - b2) • (B - A) = -((c1 - c2) • (C - A)) := eq_neg_of_add_eq_zero_left hzero
    have h3 : -((c1 - c2) • (C - A)) = (c2 - c1) • (C - A) := by
      rw [show c2 - c1 = -(c1 - c2) by ring, neg_smul]
    rw [h3] at hneg
    exact hneg
  have hcol1 : ∀ {B' : Plane}, B' ∈ line[ℝ, A, C] → Collinear ℝ ({A, B', C} : Set Plane) := by
    intro B' hB'
    have hc : Collinear ℝ ({B', A, C} : Set Plane) := collinear_insert_of_mem_affineSpan_pair hB'
    have hs : ({B', A, C} : Set Plane) = {A, B', C} := by ext x; simp [or_comm, or_left_comm]
    exact hs ▸ hc
  have hcol2 : ∀ {C' : Plane}, C' ∈ line[ℝ, A, B] → Collinear ℝ ({A, B, C'} : Set Plane) := by
    intro C' hC'
    have hc : Collinear ℝ ({C', A, B} : Set Plane) := collinear_insert_of_mem_affineSpan_pair hC'
    have hs : ({C', A, B} : Set Plane) = {A, B, C'} := by ext x; simp [or_comm, or_left_comm]
    exact hs ▸ hc
  constructor
  · by_contra hne
    have hb : B - A = ((b1 - b2)⁻¹ * (c2 - c1)) • (C - A) := by
      calc B - A = (b1 - b2)⁻¹ • ((b1 - b2) • (B - A)) := by
              rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]
        _ = (b1 - b2)⁻¹ • ((c2 - c1) • (C - A)) := by rw [key]
        _ = ((b1 - b2)⁻¹ * (c2 - c1)) • (C - A) := by rw [smul_smul]
    have hmem : B ∈ line[ℝ, A, C] := by
      have h2' : ((b1 - b2)⁻¹ * (c2 - c1)) • (C - A) +ᵥ A ∈ line[ℝ, A, C] :=
        smul_vsub_vadd_mem_affineSpan_pair _ _ _
      rw [← hb] at h2'
      simpa using h2'
    exact hABC (hcol1 hmem)
  · by_contra hne
    have hne' : c2 - c1 ≠ 0 := sub_ne_zero.mpr (fun h => hne h.symm)
    have hc : C - A = ((c2 - c1)⁻¹ * (b1 - b2)) • (B - A) := by
      calc C - A = (c2 - c1)⁻¹ • ((c2 - c1) • (C - A)) := by
              rw [smul_smul, inv_mul_cancel₀ hne', one_smul]
        _ = (c2 - c1)⁻¹ • ((b1 - b2) • (B - A)) := by rw [← key]
        _ = ((c2 - c1)⁻¹ * (b1 - b2)) • (B - A) := by rw [smul_smul]
    have hmem : C ∈ line[ℝ, A, B] := by
      have h2' : ((c2 - c1)⁻¹ * (b1 - b2)) • (B - A) +ᵥ A ∈ line[ℝ, A, B] :=
        smul_vsub_vadd_mem_affineSpan_pair _ _ _
      rw [← hc] at h2'
      simpa using h2'
    exact hABC (hcol2 hmem)

/-- Coefficient comparison for linear combinations of the two difference vectors
`A - B` and `C - B` of three non-collinear points. -/
lemma sub_coeff_eq {A B C : Plane} (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    {x y x' y' : ℝ} (h : x • (A - B) + y • (C - B) = x' • (A - B) + y' • (C - B)) :
    x = x' ∧ y = y' := by
  have e1 : x • A + (1 - x - y) • B + y • C = x • (A - B) + y • (C - B) + B := by module
  have e2 : x' • A + (1 - x' - y') • B + y' • C = x' • (A - B) + y' • (C - B) + B := by module
  have h1 : x + (1 - x - y) + y = 1 := by ring
  have h2 : x' + (1 - x' - y') + y' = 1 := by ring
  have h' : x • A + (1 - x - y) • B + y • C = x' • A + (1 - x' - y') • B + y' • C := by
    rw [e1, e2, h]
  obtain ⟨hb, hc⟩ := affine_coeff_eq hABC h1 h2 h'
  exact ⟨by linarith, hc⟩

end Submission.Obl.lensM_ne

set_option linter.unusedVariables false

/-!
# Non-degeneracy facts for points given by strictly positive affine combinations
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Submission.Obl.lensM_ne

/-- A point given by a strictly positive affine combination of three non-collinear points
differs from each of them. -/
lemma ne_vertices_of_pos_coeffs {A B C P : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = 1)
    (hP : P = a • A + b • B + c • C) : P ≠ A ∧ P ≠ B ∧ P ≠ C := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; rw [h] at hP
    have h1 : a • A + b • B + c • C = (1:ℝ) • A + (0:ℝ) • B + (0:ℝ) • C := by
      rw [← hP]; module
    have hs2 : (1:ℝ) + 0 + 0 = 1 := by norm_num
    obtain ⟨hb0, hc0⟩ := affine_coeff_eq hABC hsum hs2 h1
    linarith
  · intro h; rw [h] at hP
    have h1 : a • A + b • B + c • C = (0:ℝ) • A + (1:ℝ) • B + (0:ℝ) • C := by
      rw [← hP]; module
    have hs2 : (0:ℝ) + 1 + 0 = 1 := by norm_num
    obtain ⟨hb0, hc0⟩ := affine_coeff_eq hABC hsum hs2 h1
    linarith
  · intro h; rw [h] at hP
    have h1 : a • A + b • B + c • C = (0:ℝ) • A + (0:ℝ) • B + (1:ℝ) • C := by
      rw [← hP]; module
    have hs2 : (0:ℝ) + 0 + 1 = 1 := by norm_num
    obtain ⟨hb0, hc0⟩ := affine_coeff_eq hABC hsum hs2 h1
    linarith

/-- A point given by a strictly positive affine combination of three non-collinear points
lies on none of the three side lines. -/
lemma not_mem_lines_of_pos_coeffs {A B C P : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = 1)
    (hP : P = a • A + b • B + c • C) :
    P ∉ line[ℝ, A, B] ∧ P ∉ line[ℝ, A, C] ∧ P ∉ line[ℝ, B, C] := by
  have aux : ∀ {x y z : ℝ} {Q : Plane}, Q = x • A + y • B + z • C → x + y + z = 1 →
      x • A + y • B + z • C ∈ line[ℝ, A, B] → z = 0 := by
    intro x y z Q hQ hs hmem
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
    obtain ⟨t, ht⟩ := hmem
    rw [AffineMap.lineMap_apply_module] at ht
    have h1 : x • A + y • B + z • C = ((1 - t) • A + t • B + (0:ℝ) • C) := by
      rw [← ht]; module
    have hs2 : (1 - t) + t + 0 = 1 := by ring
    obtain ⟨hb0, hc0⟩ := affine_coeff_eq hABC hs hs2 h1
    exact hc0
  refine ⟨?_, ?_, ?_⟩
  · intro hmem; rw [hP] at hmem
    have := aux rfl hsum hmem; linarith
  · intro hmem
    -- line A C
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
    obtain ⟨t, ht⟩ := hmem
    rw [AffineMap.lineMap_apply_module] at ht
    have h1 : a • A + b • B + c • C = ((1 - t) • A + (0:ℝ) • B + t • C) := by
      have ht' : (1 - t) • A + (0:ℝ) • B + t • C = P := by rw [← ht]; module
      rw [ht', ← hP]
    have hs2 : (1 - t) + 0 + t = 1 := by ring
    obtain ⟨hb0, hc0⟩ := affine_coeff_eq hABC hsum hs2 h1
    linarith
  · intro hmem
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
    obtain ⟨t, ht⟩ := hmem
    rw [AffineMap.lineMap_apply_module] at ht
    have h1 : a • A + b • B + c • C = ((0:ℝ) • A + (1 - t) • B + t • C) := by
      have ht' : (0:ℝ) • A + (1 - t) • B + t • C = P := by rw [← ht]; module
      rw [ht', ← hP]
    have hs2 : (0:ℝ) + (1 - t) + t = 1 := by ring
    obtain ⟨hb0, hc0⟩ := affine_coeff_eq hABC hsum hs2 h1
    linarith

/-- `InsideTriangle` plus a midpoint hypothesis: the point is a strictly positive
affine combination of the three vertices. -/
lemma insideTri_midpoint_repr {A B C M K : Plane} (hM : M = midpoint ℝ A B)
    (hK : InsideTriangle B M C K) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧ K = a • A + b • B + c • C := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hKeq⟩ := hK
  refine ⟨β/2, α + β/2, γ, by linarith, by linarith, hγ, by linarith, ?_⟩
  rw [hKeq, hM, midpoint_eq_smul_add]
  have h2 : (⅟2 : ℝ) = (2:ℝ)⁻¹ := invOf_eq_inv 2
  rw [h2]; module

/-- `InsideTriangle` plus a midpoint hypothesis, with the `N` midpoint of `A C`. -/
lemma insideTri_midpoint_repr' {A B C N L : Plane} (hN : N = midpoint ℝ A C)
    (hL : InsideTriangle B N C L) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧ L = a • A + b • B + c • C := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hLeq⟩ := hL
  refine ⟨β/2, α, γ + β/2, by linarith, hα, by linarith, by linarith, ?_⟩
  rw [hLeq, hN, midpoint_eq_smul_add]
  have h2 : (⅟2 : ℝ) = (2:ℝ)⁻¹ := invOf_eq_inv 2
  rw [h2]; module

end Submission.Obl.lensM_ne

set_option linter.unusedVariables false

/-!
# The side lemma: `K` lies inside the angle `B A L`
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Submission.Obl.lensM_ne

/-- Scalar arithmetic core of the side lemma. -/
lemma scalar_key {α β γ α₀ β₀ γ₀ s1 t1 s2 t2 : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hβ₀ : 0 < β₀) (hγ₀ : 0 < γ₀)
    (hsum : α + β + γ = 1) (hsum₀ : α₀ + β₀ + γ₀ = 1)
    (hkA : β/2 = s1 * (β₀/2) + t1) (hkC : γ = s1 * (γ₀ + β₀/2)) (ht1 : 0 < t1)
    (hlA : β₀/2 = s2 + t2 * (β/2)) (hlC : γ₀ + β₀/2 - 1 = -s2 + t2 * (γ - 1))
    (hs2 : 0 < s2) :
    (β/2) * (γ₀ + β₀/2) > γ * (β₀/2) ∧ (β₀/2) * (α + β/2) > α₀ * (β/2) ∧
      (1 - s1 - t1) * (γ₀ + β₀/2) = (α + β/2) * (γ₀ + β₀/2) - γ * α₀ ∧
      0 < 1 - s1 - t1 := by
  have hβ2 : 0 < β/2 := by linarith
  have hβ₀2 : 0 < β₀/2 := by linarith
  have hlCpos : 0 < γ₀ + β₀/2 := by linarith
  have hkBpos : 0 < α + β/2 := by linarith
  have ht1' : t1 = β/2 - s1 * (β₀/2) := by linarith
  have ht2' : t2 * (α + β/2) = α₀ := by nlinarith [hlA, hlC, hsum, hsum₀]
  have hineq1 : (β/2) * (γ₀ + β₀/2) > γ * (β₀/2) := by nlinarith [hkA, hkC, ht1]
  have hineq2 : (β₀/2) * (α + β/2) > α₀ * (β/2) := by
    have h1 : t2 * (β/2) < β₀/2 := by linarith [hlA, hs2]
    nlinarith [h1, ht2', hβ2, hkBpos]
  have hmain : (α + β/2) * (γ₀ + β₀/2) > γ * α₀ := by
    nlinarith [hineq1, hineq2, hβ2, hβ₀2]
  have hEq : (1 - s1 - t1) * (γ₀ + β₀/2) = (α + β/2) * (γ₀ + β₀/2) - γ * α₀ := by
    have hαs : α = 1 - β - γ := by linarith
    have hαs₀ : α₀ = 1 - β₀ - γ₀ := by linarith
    rw [ht1', hαs, hαs₀]
    nlinarith [hkC]
  have hpos : (1 - s1 - t1) * (γ₀ + β₀/2) > 0 := by rw [hEq]; linarith
  have hfin : 0 < 1 - s1 - t1 := by nlinarith [hpos, hlCpos]
  exact ⟨hineq1, hineq2, hEq, hfin⟩

/-- If `K` lies inside the angle `L B A`, `L` inside the angle `A C K`, `K` strictly inside the
triangle `B M C` and `L` strictly inside the triangle `B N C`, with `M`, `N` the midpoints of
`A B`, `A C`, then `K` lies inside the angle `B A L`. -/
lemma insideAngle_BAL {A B C K L M N : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hM : M = midpoint ℝ A B) (hN : N = midpoint ℝ A C)
    (hK : InsideTriangle B M C K) (hL : InsideTriangle B N C L)
    (hKa : InsideAngle L B A K) (hLa : InsideAngle A C K L) :
    InsideAngle B A L K := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hKeq⟩ := hK
  obtain ⟨α₀, β₀, γ₀, hα₀, hβ₀, hγ₀, hsum₀, hLeq⟩ := hL
  obtain ⟨s1, t1, hs1, ht1, hKa_eq⟩ := hKa
  obtain ⟨s2, t2, hs2, ht2, hLa_eq⟩ := hLa
  have hK' : K = (β/2) • A + (1 - β/2 - γ) • B + γ • C := by
    rw [hKeq, hM, midpoint_eq_smul_add]
    have h2 : (⅟2 : ℝ) = (2:ℝ)⁻¹ := invOf_eq_inv 2
    rw [h2, smul_add]
    have hαs : α = 1 - β - γ := by linarith
    rw [hαs]; module
  have hL' : L = (β₀/2) • A + (1 - β₀ - γ₀) • B + (γ₀ + β₀/2) • C := by
    rw [hLeq, hN, midpoint_eq_smul_add]
    have h2 : (⅟2 : ℝ) = (2:ℝ)⁻¹ := invOf_eq_inv 2
    rw [h2, smul_add]
    have hαs : α₀ = 1 - β₀ - γ₀ := by linarith
    rw [hαs]; module
  have hcoef1 : (β/2) • (A - B) + γ • (C - B)
      = (s1 * (β₀/2) + t1) • (A - B) + (s1 * (γ₀ + β₀/2)) • (C - B) := by
    have hKB : K - B = (β/2) • (A - B) + γ • (C - B) := by rw [hK']; module
    have hLB : L - B = (β₀/2) • (A - B) + (γ₀ + β₀/2) • (C - B) := by rw [hL']; module
    rw [← hKB, hKa_eq, hLB, smul_add]; module
  obtain ⟨hkA, hkC⟩ := sub_coeff_eq hABC hcoef1
  have hcoef2 : (β₀/2) • (A - B) + (γ₀ + β₀/2 - 1) • (C - B)
      = (s2 + t2 * (β/2)) • (A - B) + (-s2 + t2 * (γ - 1)) • (C - B) := by
    have hLC : L - C = (β₀/2) • (A - B) + (γ₀ + β₀/2 - 1) • (C - B) := by rw [hL']; module
    have hKC : K - C = (β/2) • (A - B) + (γ - 1) • (C - B) := by rw [hK']; module
    have hAC : A - C = (1:ℝ) • (A - B) + (-1:ℝ) • (C - B) := by module
    rw [← hLC, hLa_eq, hAC, hKC, smul_add]; module
  obtain ⟨hlA, hlC⟩ := sub_coeff_eq hABC hcoef2
  obtain ⟨-, -, -, hspos⟩ := scalar_key hα hβ hγ hβ₀ hγ₀ hsum hsum₀ hkA hkC ht1 hlA hlC hs2
  refine ⟨1 - s1 - t1, s1, hspos, hs1, ?_⟩
  have hstep : K - A = (K - B) + (B - A) := by abel
  rw [hstep, hKa_eq]; module

end Submission.Obl.lensM_ne

namespace Submission.Obl.lensM_ne

/-- `∠KBA + ∠LCK = ∠ACK`. -/
lemma angle_KBA_add_LCK_eq {A B C K L : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (h1 : ∠ K B A = ∠ A C L) (hLa : InsideAngle A C K L) :
    ∠ K B A + ∠ L C K = ∠ A C K := by
  have hAC : A ≠ C := ne₁₃_of_not_collinear hABC
  have hsplit := Submission.Obl.sine_rule_K.angle_eq_add_of_inside (X := A) (Y := C) (Z := K) (P := L) hAC hLa
  rw [h1, ← hsplit]

end Submission.Obl.lensM_ne

open Submission.Obl.lensM_ne

theorem Submission.lensM_ne : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → Real.sin (EuclideanGeometry.angle K B A + EuclideanGeometry.angle L C K) * Real.sin (EuclideanGeometry.angle A L K) ≠ 0 := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3
  have hAB : A ≠ B := ne₁₂_of_not_collinear hABC
  have hBA : B ≠ A := hAB.symm
  have hAC : A ≠ C := ne₁₃_of_not_collinear hABC
  obtain ⟨aK, bK, cK, haK, hbK, hcK, hsumK, hKrepr⟩ := insideTri_midpoint_repr hM hK
  have hKne := ne_vertices_of_pos_coeffs hABC haK hbK hcK hsumK hKrepr
  have hKlines := not_mem_lines_of_pos_coeffs hABC haK hbK hcK hsumK hKrepr
  have hABCcol : ¬ Collinear ℝ ({A, C, K} : Set Plane) := by
    intro hc
    have hmem : K ∈ line[ℝ, A, C] :=
      Collinear.mem_affineSpan_of_mem_of_ne hc (by simp) (by simp) (by simp) hAC
    exact hKlines.2.1 hmem
  have hsinACK : Real.sin (∠ A C K) ≠ 0 := sin_ne_zero_of_not_collinear hABCcol
  have hsin1 : Real.sin (∠ K B A + ∠ L C K) ≠ 0 := by
    rw [angle_KBA_add_LCK_eq hABC h1 hLa]
    exact hsinACK
  have hsin2 : Real.sin (∠ A L K) ≠ 0 := by
    apply sin_ne_zero_of_not_collinear
    intro hcol
    have hAK : A ≠ K := hKne.1.symm
    obtain ⟨s, t, hs, ht, hKL_eq⟩ := insideAngle_BAL hABC hM hN hK hL hKa hLa
    have hmem : L ∈ line[ℝ, A, K] :=
      Collinear.mem_affineSpan_of_mem_of_ne hcol (by simp) (by simp) (by simp) hAK
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
    obtain ⟨u, hu⟩ := hmem
    rw [AffineMap.lineMap_apply_module] at hu
    have hLA : L - A = u • (K - A) := by
      rw [← hu]; module
    have hkey : (1 - t*u) • (K - A) = s • (B - A) := by
      have h2 : K - A - t • (u • (K - A)) = s • (B - A) := by
        have hh := hKL_eq
        rw [hLA] at hh
        nth_rw 1 [hh]
        simp
      rw [← h2]; module
    rcases eq_or_ne (1 - t*u) 0 with h0 | h0
    · rw [h0, zero_smul] at hkey
      have hs0 : s = 0 := by
        rcases smul_eq_zero.mp hkey.symm with h | h
        · exact h
        · exact absurd h (sub_ne_zero.mpr hBA)
      linarith
    · have hKA : K - A = ((1 - t*u)⁻¹ * s) • (B - A) := by
        have hh := congrArg (fun w : Plane => ((1-t*u)⁻¹) • w) hkey
        simpa [smul_smul, inv_mul_cancel₀ h0] using hh
      have hmem2 : K ∈ line[ℝ, A, B] := by
        have h2' : ((1 - t*u)⁻¹ * s) • (B - A) +ᵥ A ∈ line[ℝ, A, B] :=
          smul_vsub_vadd_mem_affineSpan_pair _ _ _
        rw [← hKA] at h2'
        simpa using h2'
      exact hKlines.1 hmem2
  exact mul_ne_zero hsin1 hsin2
