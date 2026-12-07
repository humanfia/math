import Mathlib
import ChallengeDeps
import Submission.Obl.iso_angle_conv
import Submission.Obl.lensM_ne
import Submission.Obl.chi_nv
set_option linter.unusedVariables false

/-!
# `Submission.lensN_noncollinear`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.lensN_noncollinear`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/lensN_noncollinear/`
belong to this obligation.

The proof: the hypotheses place `K` and `L` strictly inside the triangles `B M C` and
`B N C`, hence, as strictly positive affine combinations of the non-collinear points
`A`, `B`, `C`, they differ from `A` (and from each other, using the inside-angle
hypothesis `InsideAngle L B A K`).  If `A`, `K`, `L` were collinear, then
`L = t • (K - A) + A` for some real `t`; the two equalities `dist O A = dist O K` and
`dist O A = dist O L` say that both `r = 1` and `r = t` are roots of the quadratic
`dist (r • (K - A) + A) O = dist A O`, whose two roots differ (unless `K = A`); hence
`t ∈ {0, 1}`, i.e. `L = A` or `L = K`, a contradiction.
-/

open EuclideanGeometry

namespace Submission.Obl.lensN_noncollinear

/-- Two distinct points of a circle with centre `O` determine the circle:
any third point `L` on the circle and on the line through `A` and `K` must be `A` or `K`.
In other words, a line meets a circle in at most two points. -/
lemma not_collinear_of_circumcentre {A K L O : Plane}
    (hAK : A ≠ K) (hAL : A ≠ L) (hKL : K ≠ L)
    (hO : IsCircumcentre A K L O) :
    ¬ Collinear ℝ ({A, K, L} : Set Plane) := by
  intro hcol
  -- write `L = t • (K - A) + A` on the line through `A` and `K`
  obtain ⟨t, ht⟩ :=
    (Submission.Obl.iso_angle_conv.collinear_iff_exists_smul_vadd hAK).mp hcol
  obtain ⟨hOK, hOL⟩ := hO
  have hw : K -ᵥ A ≠ 0 := by
    intro h
    exact hAK (vsub_eq_zero_iff_eq.mp h).symm
  -- both `r = 1` (the point `K`) and `r = t` (the point `L`) lie on the circle
  have hKpt : dist ((1 : ℝ) • (K -ᵥ A) +ᵥ A) O = dist A O := by
    rw [one_smul, vsub_vadd, dist_comm K O, dist_comm A O]
    exact hOK.symm
  have hLpt : dist (t • (K -ᵥ A) +ᵥ A) O = dist A O := by
    rw [← ht, dist_comm L O, dist_comm A O]
    exact hOL.symm
  -- the quadratic has at most two roots, and `r = 1` is one of them
  have h1 := (EuclideanGeometry.dist_smul_vadd_eq_dist (p₁ := A) (p₂ := O)
    (v := K -ᵥ A) hw 1).mp hKpt
  have h2 := (EuclideanGeometry.dist_smul_vadd_eq_dist (p₁ := A) (p₂ := O)
    (v := K -ᵥ A) hw t).mp hLpt
  have ht01 : t = 0 ∨ t = 1 := by
    rcases h2 with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans (h1.resolve_left one_ne_zero).symm)
  rcases ht01 with h | h
  · have hLA : L = A := by rw [ht, h]; simp
    exact hAL hLA.symm
  · have hLK : L = K := by rw [ht, h]; simp
    exact hKL hLK.symm

end Submission.Obl.lensN_noncollinear

open Submission.Obl.lensN_noncollinear

theorem Submission.lensN_noncollinear : ∀ (A B C M N K L O : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → IsCircumcentre A K L O → ¬ Collinear ℝ ({A, K, L} : Set Plane) := by
  intro A B C M N K L O hABC hM hN hK hL hKa hLa hO
  -- barycentric coordinates of `K` and `L` with respect to `A`, `B`, `C`
  obtain ⟨aK, bK, cK, haK, hbK, hcK, hsumK, hKrepr⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint hM hK
  obtain ⟨aL, bL, cL, haL, hbL, hcL, hsumL, hLrepr⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint_right hN hL
  -- distinctness
  have hAK : A ≠ K :=
    ((Submission.Obl.lensM_ne.ne_vertices_of_pos_coeffs hABC haK hbK hcK hsumK hKrepr).1).symm
  have hAL : A ≠ L :=
    ((Submission.Obl.lensM_ne.ne_vertices_of_pos_coeffs hABC haL hbL hcL hsumL hLrepr).1).symm
  have hKL : K ≠ L := Submission.Obl.chi_nv.K_ne_L hABC hM hK hKa
  -- a line meets a circle in at most two points
  exact not_collinear_of_circumcentre hAK hAL hKL hO
