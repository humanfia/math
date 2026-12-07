import Mathlib
import ChallengeDeps
import Submission.Obl.iso_angle_conv
set_option linter.unusedVariables false

/-!
# `Submission.lensM_XL_L_same_C`

`L` and `C` lie strictly on the same side of the line `A K`, whenever `L` lies inside the
triangle `A K C`.

The proof is purely affine: writing `L = α • A + β • K + γ • C` with `α, β, γ > 0` and
`α + β + γ = 1`, the point `Q = lineMap A K (β / (α + β))` lies on `line(A, K)` and
`L = γ • (C -ᵥ Q) +ᵥ Q`, so `L` is a point of the ray from `Q` through `C` beyond `Q`, hence
strictly on the same side of `line(A, K)` as `C` (Mathlib
`AffineSubspace.sSameSide_smul_vsub_vadd_left`), provided `C ∉ line(A, K)`.

That last fact is where the hypotheses `hABC`, `hM`, `hK` are used: `M = midpoint A B` and
`K` inside the triangle `B M C` make the affine coordinates of `K` with respect to
`(A, B, C)` have a strictly positive `B`-coefficient, so `K ∉ line(A, C)`.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Submission.Obl.lensM_XL_L_same_C

/-- `K` is not on the line `A C`, from `K` inside the triangle `B M C` with `M` the midpoint
of `A B`. -/
lemma not_collinear_AKC {A B C K M : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hM : M = midpoint ℝ A B) (hK : InsideTriangle B M C K) :
    ¬ Collinear ℝ ({A, K, C} : Set Plane) := by
  obtain ⟨aK, bK, cK, haK, hbK, hcK, hsumK, hKrepr⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint hM hK
  have hKrepr' : K = aK • A + cK • C + bK • B := by rw [hKrepr]; module
  have hsumK' : aK + cK + bK = 1 := by linarith
  have ncolACB : ¬ Collinear ℝ ({A, C, B} : Set Plane) :=
    Submission.Obl.iso_angle_conv.not_collinear_swap hABC
  have ncolACK : ¬ Collinear ℝ ({A, C, K} : Set Plane) :=
    Submission.Obl.iso_angle_conv.not_collinear_of_affine_comb ncolACB hsumK'
      (ne_of_gt hbK) hKrepr'
  have hset : ({A, C, K} : Set Plane) = {A, K, C} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rwa [hset] at ncolACK

/-- A point inside the triangle `A K C` lies strictly on the same side of `line(A, K)` as the
vertex `C`. -/
lemma sSameSide_of_insideTriangle {A C K L : Plane}
    (hAKC : ¬ Collinear ℝ ({A, K, C} : Set Plane))
    (hL : InsideTriangle A K C L) :
    (affineSpan ℝ ({A, K} : Set Plane)).SSameSide L C := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hLrepr⟩ := hL
  have hC : C ∉ affineSpan ℝ ({A, K} : Set Plane) := by
    intro hmem
    apply hAKC
    have hcol : Collinear ℝ ({C, A, K} : Set Plane) :=
      collinear_insert_of_mem_affineSpan_pair hmem
    have hset : ({C, A, K} : Set Plane) = {A, K, C} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rwa [hset] at hcol
  -- the point of `line(A, K)` on the segment from `A K` towards `L`
  let Q : Plane := AffineMap.lineMap A K (β / (α + β))
  have hQmem : Q ∈ affineSpan ℝ ({A, K} : Set Plane) :=
    AffineMap.lineMap_mem_affineSpan_pair _ A K
  have hden : α + β ≠ 0 := by linarith
  have hQform : (α + β) • Q = α • A + β • K := by
    simp only [Q, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    rw [smul_add]
    have hcoef : (α + β) * (β / (α + β)) = β := by
      rw [mul_comm, div_mul_cancel₀ β hden]
    rw [smul_smul, hcoef]
    module
  -- `L` lies on the ray from `Q` through `C`
  have hLQ : L = γ • (C -ᵥ Q) +ᵥ Q := by
    have h1 : (1 : ℝ) - γ = α + β := by linarith
    have h2 : (1 - γ) • Q = α • A + β • K := by rw [h1, hQform]
    have h3 : γ • (C -ᵥ Q) +ᵥ Q = γ • C + (1 - γ) • Q := by
      rw [vsub_eq_sub, vadd_eq_add, smul_sub]
      module
    rw [h3, h2, hLrepr]
    module
  have hss : (affineSpan ℝ ({A, K} : Set Plane)).SSameSide (γ • (C -ᵥ Q) +ᵥ Q) C :=
    AffineSubspace.sSameSide_smul_vsub_vadd_left hC hQmem hQmem hγ
  rwa [← hLQ] at hss

end Submission.Obl.lensM_XL_L_same_C

theorem Submission.lensM_XL_L_same_C : ∀ (A B C K L M : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → InsideTriangle B M C K → InsideTriangle A K C L → (affineSpan ℝ ({A, K} : Set Plane)).SSameSide L C := by
  intro A B C K L M hABC hM hK hL
  exact Submission.Obl.lensM_XL_L_same_C.sSameSide_of_insideTriangle
    (Submission.Obl.lensM_XL_L_same_C.not_collinear_AKC hABC hM hK) hL
