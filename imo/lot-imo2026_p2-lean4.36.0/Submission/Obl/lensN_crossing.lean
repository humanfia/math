import Mathlib
import ChallengeDeps
import Submission.Obl.iso_angle_conv
import Submission.Obl.lensM_ne
set_option linter.unusedVariables false

/-!
# `Submission.lensN_crossing`

If `A, B, C` are not collinear, `N` is the midpoint of `A C`, `L` lies strictly inside
the triangle `B N C`, the ray `A K` lies strictly inside the angle `B A L`, and `Y` lies
on the line `N L` beyond `N`, then the segment `K Y` meets the line `A L` in a point `D`
strictly between `K` and `Y`.

The proof writes everything in the affine basis with origin `A` and directions
`B - A`, `C - A`:

* `L - A = lB • (B - A) + lC • (C - A)` with `lB, lC > 0` (from `L` inside `B N C`);
* `K - A = (s + t lB) • (B - A) + (t lC) • (C - A)` with `s, t > 0` (from the angle
  hypothesis);
* writing `Y = lineMap L N r`, the order hypothesis forces `r ≥ 1`.

The crossing point is `D = (1 - τ) K + τ Y` with `τ = D0 / (D0 + lB r / 2)` and
`D0 = (s + t lB) lC - (t lC) lB = s lC > 0`; the identity
`(1 - τ) D0 = τ lB r / 2` is exactly what makes `D - A` a multiple of `L - A`.
-/

open scoped Affine

namespace Submission.Obl.lensN_crossing

/-- Comparing coefficients in the basis of edge directions `B - A`, `C - A` of three
non-collinear points `A, B, C`. -/
lemma coeff_eq_of_eq_smul_add_A {A B C : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    {x1 y1 x2 y2 : ℝ}
    (h : x1 • (B - A) + y1 • (C - A) = x2 • (B - A) + y2 • (C - A)) :
    x1 = x2 ∧ y1 = y2 := by
  have h1 : (1 - x1 - y1) + x1 + y1 = 1 := by ring
  have h2 : (1 - x2 - y2) + x2 + y2 = 1 := by ring
  have e1 : (1 - x1 - y1) • A + x1 • B + y1 • C
      = A + (x1 • (B - A) + y1 • (C - A)) := by module
  have e2 : (1 - x2 - y2) • A + x2 • B + y2 • C
      = A + (x2 • (B - A) + y2 • (C - A)) := by module
  have h' : (1 - x1 - y1) • A + x1 • B + y1 • C
      = (1 - x2 - y2) • A + x2 • B + y2 • C := by
    rw [e1, e2, h]
  exact Submission.Obl.lensM_ne.affine_coeff_eq hABC h1 h2 h'

end Submission.Obl.lensN_crossing

theorem Submission.lensN_crossing : ∀ (A B C N K L Y : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → N = midpoint ℝ A C → InsideTriangle B N C L → InsideAngle B A L K → Collinear ℝ ({N, L, Y} : Set Plane) → dist L Y = dist L N + dist N Y → Y ≠ L → ∃ D : Plane, Sbtw ℝ K D Y ∧ Collinear ℝ ({A, L, D} : Set Plane) := by
  intro A B C N K L Y hABC hN hL hIn hYcol hYord hYne
  -- ## 1. Barycentric data of `L` and coordinates of `K`
  obtain ⟨lA, lB, lC, hlA, hlB, hlC, hsumL, hLrepr⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint_right hN hL
  have hLsub : L - A = lB • (B - A) + lC • (C - A) := by
    have hbase : L - A = (lA • A + lB • B + lC • C) - A := by rw [hLrepr]
    rw [hbase]
    have hla : lA = 1 - lB - lC := by linarith
    rw [hla]
    module
  have hNsub : N - A = (1 / 2 : ℝ) • (C - A) := by
    rw [hN, midpoint_eq_smul_add]
    rw [show (⅟(2 : ℝ)) = 1 / 2 by rw [invOf_eq_inv]; norm_num]
    module
  have hNLsub : N - L = -(lB • (B - A)) + ((1 / 2 : ℝ) - lC) • (C - A) := by
    have h : N - L = (N - A) - (L - A) := by abel
    rw [h, hNsub, hLsub]
    module
  obtain ⟨s, t, hs, ht, hKsub⟩ := hIn
  have hKcoord : K - A = (s + t * lB) • (B - A) + (t * lC) • (C - A) := by
    rw [hKsub, hLsub]
    module
  -- ## 2. `L ≠ N`
  have hNL : N ≠ L := by
    intro hEq
    have hreprN : N = (1 / 2 : ℝ) • A + (0 : ℝ) • B + (1 / 2 : ℝ) • C := by
      rw [hN, midpoint_eq_smul_add]
      rw [show (⅟(2 : ℝ)) = 1 / 2 by rw [invOf_eq_inv]; norm_num]
      module
    have hsumN : (1 / 2 : ℝ) + 0 + (1 / 2 : ℝ) = 1 := by norm_num
    have hab : lA • A + lB • B + lC • C
        = (1 / 2 : ℝ) • A + (0 : ℝ) • B + (1 / 2 : ℝ) • C := by
      rw [← hLrepr, ← hEq, hreprN]
    have hbc := Submission.Obl.lensM_ne.affine_coeff_eq hABC hsumL hsumN hab
    linarith [hbc.1, hlB]
  -- ## 3. `Y` on the line `N L`
  have hYmem : Y ∈ line[ℝ, N, L] :=
    hYcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hNL
  obtain ⟨r, hr⟩ :=
    (mem_affineSpan_pair_iff_exists_lineMap_rev_eq (p := Y) (p₁ := N) (p₂ := L)).mp hYmem
  have hYL : Y - L = r • (N - L) := by
    rw [← hr, AffineMap.lineMap_apply_module']
    module
  have hYN : Y - N = (r - 1) • (N - L) := by
    have h : Y - N = (Y - L) - (N - L) := by abel
    rw [h, hYL]
    module
  -- the distance hypothesis forces `r ≥ 1`
  have hNLe : N - L ≠ 0 := sub_ne_zero.mpr hNL
  have hwpos : 0 < ‖N - L‖ := norm_pos_iff.mpr hNLe
  have hnorm : ‖Y - L‖ = ‖N - L‖ + ‖Y - N‖ := by
    have h := hYord
    simp only [dist_eq_norm] at h
    rwa [norm_sub_rev L Y, norm_sub_rev L N, norm_sub_rev N Y] at h
  rw [hYL, hYN, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
  have habs : |r| = 1 + |r - 1| := by
    have h0 : (|r| - 1 - |r - 1|) * ‖N - L‖ = 0 := by
      linear_combination hnorm
    have h1 : |r| - 1 - |r - 1| = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact h
      · exact absurd h (ne_of_gt hwpos)
    linarith
  have hr1 : 1 ≤ r := by
    by_cases h : r ≤ 0
    · rw [abs_of_nonpos h, abs_of_neg (by linarith : r - 1 < 0)] at habs
      linarith
    · push_neg at h
      by_cases h1 : r < 1
      · rw [abs_of_pos h, abs_of_neg (by linarith : r - 1 < 0)] at habs
        linarith
      · push_neg at h1
        exact h1
  -- coordinates of `Y`
  have hYcoord : Y - A = (lB * (1 - r)) • (B - A) + (lC + r * (1 / 2 - lC)) • (C - A) := by
    have h : Y - A = (Y - L) + (L - A) := by abel
    rw [h, hYL, hNLsub, hLsub]
    module
  -- ## 4. `K ≠ Y`
  have hKY : K ≠ Y := by
    intro hEq
    have hv : (s + t * lB) • (B - A) + (t * lC) • (C - A)
        = (lB * (1 - r)) • (B - A) + (lC + r * (1 / 2 - lC)) • (C - A) := by
      rw [← hKcoord, ← hYcoord, hEq]
    have hcoef := Submission.Obl.lensN_crossing.coeff_eq_of_eq_smul_add_A hABC hv
    have hle : lB * (1 - r) ≤ 0 := by
      have h1r : (1 - r) ≤ 0 := by linarith
      nlinarith [hlB]
    have hpos : 0 < s + t * lB := by nlinarith [mul_pos ht hlB, hs]
    linarith [hcoef.1]
  -- ## 5. The crossing point
  let D0 : ℝ := (s + t * lB) * lC - (t * lC) * lB
  have hD0def : D0 = (s + t * lB) * lC - (t * lC) * lB := rfl
  have hD0pos : 0 < D0 := by
    rw [hD0def]
    have h : (s + t * lB) * lC - (t * lC) * lB = s * lC := by ring
    rw [h]
    exact mul_pos hs hlC
  have hrpos : 0 < r := by linarith
  let τ : ℝ := D0 / (D0 + lB * r / 2)
  have hτdef : τ = D0 / (D0 + lB * r / 2) := rfl
  have hdenpos : 0 < D0 + lB * r / 2 := by
    have h2 : 0 < lB * r / 2 := by positivity
    linarith
  have hτpos : 0 < τ := by
    rw [hτdef]
    exact div_pos hD0pos hdenpos
  have hτlt : τ < 1 := by
    rw [hτdef, div_lt_one hdenpos]
    have h2 : 0 < lB * r / 2 := by positivity
    linarith
  have hτrel : (1 - τ) * D0 = τ * (lB * r / 2) := by
    have hdenne : D0 + lB * r / 2 ≠ 0 := ne_of_gt hdenpos
    rw [hτdef]
    field_simp
    ring
  let D : Plane := (1 - τ) • K + τ • Y
  refine ⟨D, ?_, ?_⟩
  · -- `D` is strictly between `K` and `Y`
    have hDline : D = AffineMap.lineMap K Y τ := by
      rw [AffineMap.lineMap_apply_module]
    rw [hDline, sbtw_lineMap_iff]
    exact ⟨hKY, hτpos, hτlt⟩
  · -- `D` lies on the line `A L`
    let σ : ℝ := ((1 - τ) * (s + t * lB) + τ * (lB * (1 - r))) / lB
    have hσdef : σ = ((1 - τ) * (s + t * lB) + τ * (lB * (1 - r))) / lB := rfl
    have hkey : lB * ((1 - τ) * (t * lC) + τ * (lC + r * (1 / 2 - lC)))
        = ((1 - τ) * (s + t * lB) + τ * (lB * (1 - r))) * lC := by
      have hτrel' : (1 - τ) * ((s + t * lB) * lC - (t * lC) * lB) = τ * (lB * r / 2) := by
        rw [← hD0def]
        exact hτrel
      linear_combination -hτrel'
    have hDA : D - A = ((1 - τ) * (s + t * lB) + τ * (lB * (1 - r))) • (B - A)
        + ((1 - τ) * (t * lC) + τ * (lC + r * (1 / 2 - lC))) • (C - A) := by
      have h : D - A = (1 - τ) • (K - A) + τ • (Y - A) := by
        dsimp only [D]
        module
      rw [h, hKcoord, hYcoord]
      module
    have hDsubL : D - A = σ • (L - A) := by
      rw [hDA, hLsub, hσdef]
      have hlBne : lB ≠ 0 := ne_of_gt hlB
      have hx : ((1 - τ) * (s + t * lB) + τ * (lB * (1 - r))) / lB * lB
          = (1 - τ) * (s + t * lB) + τ * (lB * (1 - r)) := by
        field_simp
      have hy : ((1 - τ) * (s + t * lB) + τ * (lB * (1 - r))) / lB * lC
          = (1 - τ) * (t * lC) + τ * (lC + r * (1 / 2 - lC)) := by
        rw [div_mul_eq_mul_div, div_eq_iff hlBne]
        linear_combination -hkey
      rw [smul_add, smul_smul, smul_smul, hx, hy]
    have hDmem : D ∈ line[ℝ, A, L] := by
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨σ, ?_⟩
      rw [AffineMap.lineMap_apply_module']
      rw [← hDsubL]
      abel
    have hcol' : Collinear ℝ ({D, A, L} : Set Plane) :=
      collinear_insert_of_mem_affineSpan_pair hDmem
    have hset : ({D, A, L} : Set Plane) = {A, L, D} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rwa [hset] at hcol'
