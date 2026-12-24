import Mathlib
import ChallengeDeps
import Submission.Obl.lensM_inside
import Submission.Obl.iso_angle_conv
set_option linter.unusedVariables false

/-!
# `Submission.lensM_XL_cross`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.lensM_XL_cross`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/lensM_XL_cross/`
belong to this obligation.

## Proof

Work in the affine basis `(B - A, C - A)` of the plane, using the signed area
`det2 u v = u 0 * v 1 - u 1 * v 0` of `Submission.Obl.lensM_inside`.

* `K` is strictly inside triangle `A B C`: `insideTriangle_of_inside_midpoint` turns
  `InsideTriangle B M C K` into `K = aK • A + bK • B + cK • C` with all coefficients
  positive (this is where `M = midpoint ℝ A B` and `¬ Collinear {A,B,C}` enter).
  Hence `K - A = bK • (B - A) + cK • (C - A)` with `bK, cK > 0`.
* `L = aL • A + bL • K + cL • C` is the hypothesis `InsideTriangle A K C L` verbatim, so
  `L - A = (bL * bK) • (B - A) + (bL * cK + cL) • (C - A)`.
* `det2 (K - A) (C - A) = bK * d ≠ 0` (where `d = det2 (B-A) (C-A) ≠ 0`), so `A, K, C`
  are not collinear; a fortiori `A ≠ K`, and `not_collinear_of_affine_comb` gives
  `¬ Collinear {A,K,L}` because `cL ≠ 0`.
* `M, K, X` collinear and `dist K X = dist K M + dist M X` force
  `X - M = r • (K - M)` with `r ≤ 0` (the distance identity reads
  `|r - 1| = 1 + |r|`).
* Computing `det2 (K - A)` against `L - A`, `X - A` and `(B - A)` gives
  `bK * cL * d`, `-(cK * (1-r)/2) * d` and `-r * cK * d`; the first two have strictly
  opposite signs (`d ≠ 0`, `r ≤ 0`), so in particular `X ≠ L`.
* The crossing point is explicit: `D = (1 - s) • L + s • X` with
  `s = bK * cL / (bK * cL + cK * (1-r)/2) ∈ (0,1)`. Then `D` is strictly between `L`
  and `X` (it is `lineMap L X s` with `s ∈ Ioo 0 1`), and
  `det2 (K - A) (D - A) = (1-s) * (bK*cL*d) - s * (cK*(1-r)/2*d) = 0`, which is
  `Collinear {A,K,D}`.
-/

open EuclideanGeometry
open scoped EuclideanGeometry
open AffineMap

open Submission.Obl.lensM_inside

namespace Submission.Obl.lensM_XL_cross

/-- The signed area of two combinations of a basis. -/
lemma det2_comb (e1 e2 : Plane) (p q r s : ℝ) :
    det2 (p • e1 + q • e2) (r • e1 + s • e2) = (p * s - q * r) * det2 e1 e2 := by
  simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The signed area against the first basis vector. -/
lemma det2_comb_e1 (e1 e2 : Plane) (p q : ℝ) :
    det2 (p • e1 + q • e2) e1 = -q * det2 e1 e2 := by
  have := det2_comb e1 e2 p q 1 0
  simpa using this

/-- The signed area against the second basis vector. -/
lemma det2_comb_e2 (e1 e2 : Plane) (p q : ℝ) :
    det2 (p • e1 + q • e2) e2 = p * det2 e1 e2 := by
  have := det2_comb e1 e2 p q 0 1
  simpa using this

/-- A point with barycentric representation `P = a•A + b•Q + c•R`, `a+b+c = 1`, satisfies
`P - A = b • (Q - A) + c • (R - A)`. -/
lemma vsub_eq_of_repr {A P Q R : Plane} {a b c : ℝ}
    (hsum : a + b + c = 1) (hP : P = a • A + b • Q + c • R) :
    P - A = b • (Q - A) + c • (R - A) := by
  have hA : a • A + b • A + c • A = A := by rw [← add_smul, ← add_smul, hsum, one_smul]
  rw [hP]
  calc a • A + b • Q + c • R - A
      = a • A + b • Q + c • R - (a • A + b • A + c • A) := by rw [hA]
    _ = b • (Q - A) + c • (R - A) := by module

end Submission.Obl.lensM_XL_cross

open Submission.Obl.lensM_XL_cross in
theorem Submission.lensM_XL_cross : ∀ (A B C K L M X : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → InsideTriangle B M C K → InsideTriangle A K C L → Collinear ℝ ({M, K, X} : Set Plane) → dist K X = dist K M + dist M X → X ≠ K → A ≠ K ∧ ¬ Collinear ℝ ({A, K, L} : Set Plane) ∧ ∃ D : Plane, Sbtw ℝ L D X ∧ Collinear ℝ ({A, K, D} : Set Plane) := by
  intro A B C K L M X hABC hM hK hL hcolM hdist hXK
  -- barycentric data
  obtain ⟨aK, bK, cK, haK, hbK, hcK, hsumK, hKrepr⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint hM hK
  obtain ⟨aL, bL, cL, haL, hbL, hcL, hsumL, hLrepr⟩ := hL
  have hMA : M - A = (1/2 : ℝ) • (B - A) := by
    rw [hM, midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hKA : K - A = bK • (B - A) + cK • (C - A) := vsub_eq_of_repr hsumK hKrepr
  have hLA : L - A = bL • (K - A) + cL • (C - A) := vsub_eq_of_repr hsumL hLrepr
  have hLA' : L - A = (bL * bK) • (B - A) + (bL * cK + cL) • (C - A) := by
    rw [hLA, hKA]; module
  set d : ℝ := det2 (B - A) (C - A) with hd
  have hdne : d ≠ 0 := by
    rw [hd]
    exact Submission.Obl.lensM_inside.det2_bc_ne_zero hABC
  -- A, K, C noncollinear
  have hAKC : ¬ Collinear ℝ ({A, K, C} : Set Plane) := by
    apply Submission.Obl.lensM_inside.not_collinear_of_det2_ne_zero (X := K) (Y := C)
    have h : det2 (K - A) (C - A) = bK * d := by
      rw [hKA, det2_comb_e2, ← hd]
    rw [h]
    exact mul_ne_zero (ne_of_gt hbK) hdne
  have hAK : A ≠ K := (Submission.Obl.iso_angle_conv.ne_of_not_collinear_abc hAKC).1
  have hAKL : ¬ Collinear ℝ ({A, K, L} : Set Plane) :=
    Submission.Obl.iso_angle_conv.not_collinear_of_affine_comb hAKC hsumL hcL.ne' hLrepr
  -- K ≠ M
  have hKM : K ≠ M := by
    intro h
    have h1 : K - A = M - A := by rw [h]
    rw [hKA, hMA] at h1
    have h2 : det2 (bK • (B - A) + cK • (C - A)) (B - A)
        = det2 ((1/2 : ℝ) • (B - A)) (B - A) := by rw [h1]
    rw [det2_comb_e1, det2_smul_left, det2_self, ← hd] at h2
    have h3 : cK * d = 0 := by linarith [h2]
    exact (mul_ne_zero (ne_of_gt hcK) hdne) h3
  -- X on the line KM, with parameter r ≤ 0
  obtain ⟨r, hr⟩ :=
    (Submission.Obl.iso_angle_conv.collinear_iff_exists_smul_vadd (X := M) (Y := K) (Z := X) hKM.symm).mp hcolM
  have hXM : X - M = r • (K - M) := by
    rw [hr, vsub_eq_sub, vadd_eq_add]
    module
  have hdKM : dist K M ≠ 0 := by
    simp only [ne_eq, dist_eq_zero]
    exact hKM
  have hdKX : dist K X = |r - 1| * dist K M := by
    have hKX' : K - X = -((r - 1) • (K - M)) := by
      have h2 : X - K = (r - 1) • (K - M) := by
        have h3 : X - K = (X - M) - (K - M) := by abel
        rw [h3, hXM]; module
      have h4 : K - X = -(X - K) := by abel
      rw [h4, h2]
    rw [dist_eq_norm, hKX', norm_neg, norm_smul, Real.norm_eq_abs, dist_eq_norm]
  have hdMX : dist M X = |r| * dist K M := by
    have hMX' : M - X = -(r • (K - M)) := by
      have h4 : M - X = -(X - M) := by abel
      rw [h4, hXM]
    rw [dist_eq_norm, hMX', norm_neg, norm_smul, Real.norm_eq_abs, dist_eq_norm]
  have hdistr : |r - 1| = 1 + |r| := by
    have h := hdist
    rw [hdKX, hdMX] at h
    have h' : |r - 1| * dist K M = (1 + |r|) * dist K M := by rw [add_mul, one_mul]; linarith
    exact mul_right_cancel₀ hdKM h'
  have hrle : r ≤ 0 := by
    rcases le_total 0 r with hr0 | hr0
    · rcases le_total r 1 with hr1 | hr1
      · rw [abs_of_nonpos (by linarith : r - 1 ≤ 0), abs_of_nonneg hr0] at hdistr
        linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ r - 1), abs_of_nonneg hr0] at hdistr
        linarith
    · linarith
  -- coordinate form of X - A
  have hXA' : X - A = ((1 - r) / 2 + r * bK) • (B - A) + (r * cK) • (C - A) := by
    have h1 : X - A = (X - M) + (M - A) := by abel
    have h2 : K - M = (K - A) - (M - A) := by abel
    rw [h1, hXM, h2, hKA, hMA]
    module
  have hgX : det2 (K - A) (X - A) = -(cK * (1 - r) / 2) * d := by
    rw [hKA, hXA', det2_comb, ← hd]
    ring
  have hgL : det2 (K - A) (L - A) = bK * cL * d := by
    rw [hKA, hLA', det2_comb, ← hd]
    ring
  -- X ≠ L
  have hXL : X ≠ L := by
    intro hxL
    have h1 : det2 (X - A) (B - A) = det2 (L - A) (B - A) := by rw [hxL]
    have hXe1 : det2 (X - A) (B - A) = -r * (cK * d) := by
      rw [hXA', det2_comb_e1, ← hd]
      ring
    have hLe1 : det2 (L - A) (B - A) = -(bL * cK + cL) * d := by
      rw [hLA', det2_comb_e1, ← hd]
    rw [hXe1, hLe1] at h1
    have h2 : -r * cK + bL * cK + cL = 0 := by
      have h3 : d * (-r * cK + bL * cK + cL) = 0 := by
        linear_combination h1
      exact (mul_eq_zero.mp h3).resolve_left hdne
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ -r) (le_of_lt hcK), mul_pos hbL hcK, hcL]
  -- the crossing point
  set s : ℝ := bK * cL / (bK * cL + cK * (1 - r) / 2) with hs
  have hnum : 0 < bK * cL := mul_pos hbK hcL
  have hnum2 : 0 < cK * (1 - r) / 2 := by
    have h1r : 0 < 1 - r := by linarith
    positivity
  have hdenpos : 0 < bK * cL + cK * (1 - r) / 2 := by linarith
  have hs0 : 0 < s := by
    rw [hs]; exact div_pos hnum hdenpos
  have hs1 : s < 1 := by
    rw [hs, div_lt_one hdenpos]
    linarith
  set D : Plane := (1 - s) • L + s • X with hD
  have hDlm : AffineMap.lineMap L X s = D := by
    rw [lineMap_apply, vsub_eq_sub, vadd_eq_add, hD]
    module
  have hW : Wbtw ℝ L D X := ⟨s, ⟨le_of_lt hs0, le_of_lt hs1⟩, hDlm⟩
  have hDL : D ≠ L := by
    intro h
    have h0 : D - L = 0 := sub_eq_zero.mpr h
    have h1 : (1 - s) • L + s • X - L = s • (X - L) := by module
    rw [hD, h1] at h0
    rcases smul_eq_zero.mp h0 with hs' | hXL'
    · linarith
    · exact hXL (sub_eq_zero.mp hXL')
  have hDX : D ≠ X := by
    intro h
    have h0 : D - X = 0 := sub_eq_zero.mpr h
    have h1 : (1 - s) • L + s • X - X = (1 - s) • (L - X) := by module
    rw [hD, h1] at h0
    rcases smul_eq_zero.mp h0 with hs' | hLX'
    · linarith
    · exact hXL (sub_eq_zero.mp hLX').symm
  have hS : Sbtw ℝ L D X := ⟨hW, hDL, hDX⟩
  -- D lies on line AK
  have hDA : D - A = (1 - s) • (L - A) + s • (X - A) := by
    rw [hD]; module
  have hkey : (1 - s) * (bK * cL) = s * (cK * (1 - r) / 2) := by
    have hsden : s * (bK * cL + cK * (1 - r) / 2) = bK * cL := by
      rw [hs]
      exact div_mul_cancel₀ _ (ne_of_gt hdenpos)
    nlinarith [hsden]
  have hdetD : det2 (K - A) (D - A) = 0 := by
    rw [hDA, det2_add_right, det2_smul_right, det2_smul_right, hgL, hgX]
    calc (1 - s) * (bK * cL * d) + s * (-(cK * (1 - r) / 2) * d)
        = ((1 - s) * (bK * cL) - s * (cK * (1 - r) / 2)) * d := by ring
      _ = 0 := by rw [hkey]; ring
  have hDcol : Collinear ℝ ({A, K, D} : Set Plane) := by
    rw [Submission.Obl.iso_angle_conv.collinear_iff_exists_smul_vadd hAK]
    rcases Submission.Obl.lensM_inside.det2_eq_zero_imp (K - A) (D - A) hdetD with h | ⟨t, ht⟩
    · exact absurd (sub_eq_zero.mp h).symm hAK
    · refine ⟨t, ?_⟩
      rw [vsub_eq_sub, vadd_eq_add, ← ht]
      abel
  exact ⟨hAK, hAKL, D, hS, hDcol⟩
