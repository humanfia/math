import Mathlib
import ChallengeDeps
import Submission.Obl.iso_angle_conv
import Submission.Obl.iso_side_order
set_option linter.unusedVariables false

/-!
# `Submission.chi_nv`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.chi_nv`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/chi_nv/`
belong to this obligation.
-/

open EuclideanGeometry

namespace Submission.Obl.chi_nv

/-- If `K` lies inside the triangle `B M C` and `M` is the midpoint of `A B`, then `A`, `B`, `K`
are not collinear: `K` is a strictly positive affine combination of the non-collinear points
`A`, `B`, `C` with a nonzero coefficient on `C`. -/
lemma not_collinear_ABK {A B C M K : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hM : M = midpoint ℝ A B) (hK : InsideTriangle B M C K) :
    ¬ Collinear ℝ ({A, B, K} : Set Plane) := by
  obtain ⟨a, b, c, ha, hb, hc, hsum, hKrepr⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint hM hK
  exact Submission.Obl.iso_angle_conv.not_collinear_of_affine_comb hABC hsum (ne_of_gt hc) hKrepr

/-- The same non-collinearity in the order `K`, `B`, `A` used by the frozen statement. -/
lemma not_collinear_KBA {A B C M K : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hM : M = midpoint ℝ A B) (hK : InsideTriangle B M C K) :
    ¬ Collinear ℝ ({K, B, A} : Set Plane) := by
  have heq : ({K, B, A} : Set Plane) = {A, B, K} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [heq]
  exact not_collinear_ABK hABC hM hK

/-- `K` and `L` are different points: the inside-angle hypothesis at `B` puts `K` off the line
`A B`, so it cannot coincide with `L`. -/
lemma K_ne_L {A B C M K L : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hM : M = midpoint ℝ A B) (hK : InsideTriangle B M C K)
    (hKa : InsideAngle L B A K) :
    K ≠ L := by
  obtain ⟨a, b, c, ha, hb, hc, hsum, hKrepr⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint hM hK
  have hAB : A ≠ B := ne₁₂_of_not_collinear hABC
  have hsub : K - B = a • (A - B) + c • (C - B) := by
    rw [hKrepr]
    have hb' : b = 1 - a - c := by linarith
    rw [hb']
    module
  intro hKL
  obtain ⟨s, t, hs, ht, hrepr⟩ := hKa
  rw [← hKL] at hrepr
  have h1 : (1 - s) • (K - B) = t • (A - B) := by
    have h2 : (K - B) - s • (K - B) = t • (A - B) := by
      nth_rewrite 1 [hrepr]
      abel
    have h3 : (1 - s) • (K - B) = (K - B) - s • (K - B) := by
      rw [sub_smul, one_smul]
    exact h3.trans h2
  have h4 : (1 - s) • (K - B) = ((1 - s) * a) • (A - B) + ((1 - s) * c) • (C - B) := by
    rw [hsub, smul_add, smul_smul, smul_smul]
  rw [h4] at h1
  have hzero : ((1 - s) * a - t) • (A - B) + ((1 - s) * c) • (C - B) = 0 := by
    rw [sub_smul]
    rw [← h1]
    abel
  obtain ⟨-, hc0⟩ :=
    Submission.Obl.iso_side_order.coeffs_eq_zero_of_smul_add_smul_eq_zero hABC hzero
  have hs1 : 1 - s = 0 := by
    rcases mul_eq_zero.mp hc0 with h | h
    · exact h
    · exact absurd h (ne_of_gt hc)
  rw [hs1] at h1
  simp only [zero_mul, zero_smul, zero_add] at h1
  have hAt : A - B = 0 := by
    rcases smul_eq_zero.mp h1.symm with h | h
    · exact absurd h (ne_of_gt ht)
    · exact h
  exact hAB (sub_eq_zero.mp hAt)

/-- The squared sine-cosine quantity of the configuration is the square of the distance `K L`
(law of cosines; it also covers the degenerate cases `A = K` and `A = L`). -/
lemma sq_add_sq_eq_dist_sq (A K L : Plane) :
    (dist A L * Real.sin (EuclideanGeometry.angle K A L)) ^ 2 +
      (dist A K - dist A L * Real.cos (EuclideanGeometry.angle K A L)) ^ 2 =
    dist K L ^ 2 := by
  have hlaw := EuclideanGeometry.law_cos K A L
  have hlaw' : dist K L ^ 2 = dist A K ^ 2 + dist A L ^ 2 -
      2 * dist A K * dist A L * Real.cos (EuclideanGeometry.angle K A L) := by
    rw [pow_two, hlaw, dist_comm K A, dist_comm L A]
    ring
  rw [hlaw']
  have hsin := Real.sin_sq_add_cos_sq (EuclideanGeometry.angle K A L)
  nlinarith [hsin]

/-- The sine-cosine quantity is nonzero when `K` and `L` are different. -/
lemma sq_add_sq_ne_zero {A K L : Plane} (hKL : K ≠ L) :
    (dist A L * Real.sin (EuclideanGeometry.angle K A L)) ^ 2 +
      (dist A K - dist A L * Real.cos (EuclideanGeometry.angle K A L)) ^ 2 ≠ 0 := by
  rw [sq_add_sq_eq_dist_sq]
  exact pow_ne_zero 2 (ne_of_gt (dist_pos.mpr hKL))

end Submission.Obl.chi_nv

theorem Submission.chi_nv : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → (dist A K * Real.sin (EuclideanGeometry.angle K B A + EuclideanGeometry.angle B A K) = dist A B * Real.sin (EuclideanGeometry.angle K B A) ∧ dist A L * Real.sin (EuclideanGeometry.angle A C L + EuclideanGeometry.angle C A L) = dist A C * Real.sin (EuclideanGeometry.angle A C L) ∧ dist A C * Real.sin (EuclideanGeometry.angle A C B) = dist A B * Real.sin (EuclideanGeometry.angle A B C) ∧ EuclideanGeometry.angle K A L + EuclideanGeometry.angle B A K + EuclideanGeometry.angle C A L = EuclideanGeometry.angle B A C ∧ EuclideanGeometry.angle B A C + EuclideanGeometry.angle A B C + EuclideanGeometry.angle A C B = Real.pi ∧ dist A L * Real.sin (EuclideanGeometry.angle K A L) * Real.cos (EuclideanGeometry.angle A K L) = (dist A K - dist A L * Real.cos (EuclideanGeometry.angle K A L)) * Real.sin (EuclideanGeometry.angle A K L)) → (2 * Real.sin (EuclideanGeometry.angle B A C) * (Real.sin (EuclideanGeometry.angle A C B - EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle K B A - EuclideanGeometry.angle B A K) - Real.cos (EuclideanGeometry.angle A C B - EuclideanGeometry.angle K B A) * (2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A))) * (Real.sin (EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle K B A - EuclideanGeometry.angle B A K) + Real.cos (EuclideanGeometry.angle K B A) * (2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A))) = Real.sin (EuclideanGeometry.angle A C B) * (Real.sin (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle K B A - EuclideanGeometry.angle B A K) + Real.cos (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle K B A) * (2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A))) * (2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A))) → (2 * Real.sin (EuclideanGeometry.angle B A C) * (Real.sin (EuclideanGeometry.angle A B C - EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle A C L - EuclideanGeometry.angle C A L) - Real.cos (EuclideanGeometry.angle A B C - EuclideanGeometry.angle A C L) * (2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L))) * (Real.sin (EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle A C L - EuclideanGeometry.angle C A L) + Real.cos (EuclideanGeometry.angle A C L) * (2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L))) = Real.sin (EuclideanGeometry.angle A B C) * (Real.sin (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle A C L - EuclideanGeometry.angle C A L) + Real.cos (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle A C L) * (2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L))) * (2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L))) → Real.sin (EuclideanGeometry.angle B A C) ≠ 0 ∧ Real.sin (EuclideanGeometry.angle K B A) ≠ 0 ∧ Real.sin (EuclideanGeometry.angle A B C) ≠ 0 ∧ ((dist A L * Real.sin (EuclideanGeometry.angle K A L)) ^ 2 + (dist A K - dist A L * Real.cos (EuclideanGeometry.angle K A L)) ^ 2 ≠ 0) := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3 hD hRK hRL
  -- ## Non-degeneracy of the triangle `A B C` in the two cyclic orders needed
  have hBAC : ¬ Collinear ℝ ({B, A, C} : Set Plane) := by
    have heq : ({B, A, C} : Set Plane) = {A, B, C} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rwa [heq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact EuclideanGeometry.sin_ne_zero_of_not_collinear hBAC
  · exact EuclideanGeometry.sin_ne_zero_of_not_collinear
      (Submission.Obl.chi_nv.not_collinear_KBA hABC hM hK)
  · exact EuclideanGeometry.sin_ne_zero_of_not_collinear hABC
  · exact Submission.Obl.chi_nv.sq_add_sq_ne_zero
      (Submission.Obl.chi_nv.K_ne_L hABC hM hK hKa)
