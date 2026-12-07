import Mathlib
import ChallengeDeps
import Submission.Obl.iso_angle_conv
import Submission.Obl.iso_side_order
import Submission.Obl.lensM_inside
import Submission.Obl.lensN_K_inside_angle
import Submission.Obl.powN_angle_order
set_option linter.unusedVariables false

/-!
# `o030` helper: the side condition `(affineSpan {A,L}).SOppSide N K`

Under the frozen hypotheses (up to the two `InsideAngle` ones), `N` and `K` lie
strictly on opposite sides of the line `A L`.

The argument is linear algebra in the barycentric frame `(A, B, C)`.
`InsideTriangle B N C L` with `N = midpoint A C` gives
`L = lA • A + lB • B + lC • C` with `lA, lB, lC > 0`, so
`L - A = lB • (B - A) + lC • (C - A)`.  The theorem
`Submission.lensN_K_inside_angle` (o068, in lib) gives `InsideAngle B A L K`:
`K - A = s • (B - A) + t • (L - A)` with `s, t > 0`.  Substituting `B - A`
from the line `A L` gives

  `K - A = (-(s * lC / lB)) • (C - A) + (s / lB + t) • (L - A)`,

so `K` has a strictly negative `(C - A)`-coefficient in the affine frame
`(A, L, C)` while `N - A = (1/2) • (C - A)` has a strictly positive one: the
side of the line `A L` is the sign of the `C`-coefficient.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Submission.Obl.powN_inside_setup

open Submission.Obl.lensM_inside

/-- Coefficient comparison in the basis `(B - A, C - A)`. -/
lemma coeff_eq_BA_CA {A B C : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    {x₁ y₁ x₂ y₂ : ℝ}
    (h : x₁ • (B - A) + y₁ • (C - A) = x₂ • (B - A) + y₂ • (C - A)) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have h' : ¬ Collinear ℝ ({B, A, C} : Set Plane) := by
    rwa [show ({B, A, C} : Set Plane) = {A, B, C} from by
      ext p
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto]
  exact Submission.Obl.powN_angle_order.coeff_eq_of_eq_smul_add h' h

/-- A point of the line `A L` has zero signed area against `L - A`. -/
lemma det2_eq_zero_of_mem_line_AL {A L P : Plane}
    (h : P ∈ affineSpan ℝ ({A, L} : Set Plane)) : det2 (L - A) (P - A) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at h
  obtain ⟨u, hu⟩ := h
  rw [AffineMap.lineMap_apply_module] at hu
  have hPA : P - A = u • (L - A) := by rw [← hu]; module
  rw [hPA]
  simp [det2_smul_right, det2_self]

/-- A nonzero signed area against `L - A` keeps a point off the line `A L`. -/
lemma not_mem_line_AL_of_det2_ne_zero {A L P : Plane}
    (h : det2 (L - A) (P - A) ≠ 0) : P ∉ affineSpan ℝ ({A, L} : Set Plane) :=
  fun hmem => h (det2_eq_zero_of_mem_line_AL hmem)

/-- **Second conjunct of o030.**  `N` and `K` lie strictly on opposite sides
of the line `A L`. -/
lemma sOppSide_AL (A B C K L M N : Plane)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hM : M = midpoint ℝ A B) (hN : N = midpoint ℝ A C)
    (hK : InsideTriangle B M C K) (hL : InsideTriangle B N C L)
    (hKa : InsideAngle L B A K) (hLa : InsideAngle A C K L) :
    (affineSpan ℝ ({A, L} : Set Plane)).SOppSide N K := by
  -- `L` as a strictly positive affine combination of `A`, `B`, `C`
  obtain ⟨lA, lB, lC, hlA, hlB, hlC, hlsum, hLexp⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint_right hN hL
  -- `K` inside the angle `B A L`
  obtain ⟨s, t, hs, ht, hKAL⟩ :=
    Submission.lensN_K_inside_angle A B C M N K L hABC hM hN hK hL hKa hLa
  have hLmA : L - A = lB • (B - A) + lC • (C - A) := by
    have h : lA = 1 - lB - lC := by linarith
    rw [hLexp, h]; module
  -- `K - A` in the frame `(C - A, L - A)`, cleared of the denominator `lB`
  have hlBne : lB ≠ 0 := hlB.ne'
  have hKscaled : lB • (K - A) = (-(s * lC)) • (C - A) + (s + t * lB) • (L - A) := by
    rw [hKAL, hLmA]
    module
  have hKdecomp : K - A = (-(s * lC / lB)) • (C - A) + (s / lB + t) • (L - A) := by
    have h := congrArg (fun w : Plane => (lB)⁻¹ • w) hKscaled
    simp only [smul_add, smul_smul] at h
    rw [inv_mul_cancel₀ hlBne, one_smul] at h
    have e1 : (lB)⁻¹ * (-(s * lC)) = -(s * lC / lB) := by
      rw [div_eq_inv_mul]; ring
    have e2 : (lB)⁻¹ * (s + t * lB) = s / lB + t := by
      rw [div_eq_inv_mul]; field_simp
    rw [e1, e2] at h
    exact h
  -- `N - A`
  have hNA : N - A = ((1 : ℝ) / 2) • (C - A) := by
    rw [hN, midpoint_eq_smul_add, invOf_eq_inv]
    module
  -- the signed areas determining the two sides
  have hdetBC : det2 (B - A) (C - A) ≠ 0 := det2_bc_ne_zero hABC
  have hdetLC : det2 (L - A) (C - A) ≠ 0 := by
    rw [hLmA, det2_add_left, det2_smul_left, det2_smul_left, det2_self]
    simpa using mul_ne_zero hlBne hdetBC
  have hNdet : det2 (L - A) (N - A) ≠ 0 := by
    rw [hNA, det2_smul_right]
    exact mul_ne_zero (by norm_num) hdetLC
  have hKcoef : -(s * lC / lB) ≠ 0 := by
    have h1 : 0 < s * lC / lB := div_pos (mul_pos hs hlC) hlB
    linarith
  have hKdet : det2 (L - A) (K - A) ≠ 0 := by
    rw [hKdecomp, det2_add_right, det2_smul_right, det2_smul_right, det2_self]
    simp only [mul_zero, add_zero]
    exact mul_ne_zero hKcoef hdetLC
  -- the common vector and the two coefficients
  have hxneg : -(s * lC / lB) < 0 := by
    have h1 : 0 < s * lC / lB := div_pos (mul_pos hs hlC) hlB
    linarith
  have hp₁ : A ∈ affineSpan ℝ ({A, L} : Set Plane) := by
    exact left_mem_affineSpan_pair ℝ A L
  have hp₂ : (s / lB + t) • (L - A) +ᵥ A ∈ affineSpan ℝ ({A, L} : Set Plane) := by
    have hp := smul_vsub_vadd_mem_affineSpan_pair (k := ℝ) (s / lB + t) A L
    simpa using hp
  have h2 : K -ᵥ ((s / lB + t) • (L - A) +ᵥ A) = (-(s * lC / lB)) • (C - A) := by
    have hstep : K -ᵥ ((s / lB + t) • (L - A) +ᵥ A)
        = (K - A) - (s / lB + t) • (L - A) := by
      rw [vsub_eq_sub, vadd_eq_add]; abel
    rw [hstep, hKdecomp]
    abel
  exact AffineSubspace.sOppSide_of_vsub_eq_smul hp₁ hp₂ hNA h2
    (by nlinarith [hxneg]) (not_mem_line_AL_of_det2_ne_zero hNdet)
    (not_mem_line_AL_of_det2_ne_zero hKdet)

end Submission.Obl.powN_inside_setup
