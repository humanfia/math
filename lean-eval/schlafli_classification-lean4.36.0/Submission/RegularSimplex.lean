import Submission.Geometry

noncomputable section

namespace Submission.RegularSimplex

open Affine
open LeanEval.Geometry.SchlafliClassification
open Submission.Geometry

/-- In a full-dimensional Euclidean simplex, equal edge lengths make every
vertex permutation extend to a global isometry. -/
theorem regular_of_equilateral {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (hs : s.Equilateral) :
    s.Regular := by
  classical
  intro σ
  let b :=
    (simplexAffineBasis s).basisOf (0 : Fin (n + 1))
  let bσ :=
    (simplexAffineBasis s).basisOf (σ (0 : Fin (n + 1)))
  let e :
      {i : Fin (n + 1) // i ≠ 0} ≃
        {i : Fin (n + 1) // i ≠ σ 0} :=
    σ.subtypeEquiv (fun i => by simp)
  let L₀ : E n ≃ₗ[ℝ] E n :=
    b.equiv bσ e
  have hdist (i j : Fin (n + 1)) :
      dist (s.points (σ i)) (s.points (σ j)) =
        dist (s.points i) (s.points j) := by
    by_cases hij : i = j
    · subst j
      simp
    · exact
        hs.dist_eq (σ.injective.ne hij) hij
  have hinnerEdge
      (i j k : Fin (n + 1)) :
      inner ℝ
          (s.points (σ j) - s.points (σ i))
          (s.points (σ k) - s.points (σ i)) =
        inner ℝ
          (s.points j - s.points i)
          (s.points k - s.points i) := by
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
    have hσ :
        (s.points (σ j) - s.points (σ i)) -
            (s.points (σ k) - s.points (σ i)) =
          s.points (σ j) - s.points (σ k) := by
      abel
    have h :
        (s.points j - s.points i) -
            (s.points k - s.points i) =
          s.points j - s.points k := by
      abel
    rw [hσ, h]
    simp only [← dist_eq_norm]
    rw [hdist j i, hdist k i, hdist j k]
  have hL₀_basis
      (j : {i : Fin (n + 1) // i ≠ 0}) :
      L₀ (b j) = bσ (e j) := by
    simp [L₀]
  have hinner_basis
      (j k : {i : Fin (n + 1) // i ≠ 0}) :
      inner ℝ (L₀ (b j)) (L₀ (b k)) =
        inner ℝ (b j) (b k) := by
    rw [hL₀_basis, hL₀_basis]
    simpa [b, bσ, e] using
      hinnerEdge (0 : Fin (n + 1)) j k
  have hforms :
      LinearMap.BilinForm.comp
          (innerₗ (E n)) L₀.toLinearMap L₀.toLinearMap =
        innerₗ (E n) := by
    apply LinearMap.BilinForm.ext_basis b
    intro j k
    simpa using hinner_basis j k
  have hinner (x y : E n) :
      inner ℝ (L₀ x) (L₀ y) = inner ℝ x y := by
    have hxy := DFunLike.congr_fun
      (DFunLike.congr_fun hforms x) y
    simpa using hxy
  let L : E n ≃ₗᵢ[ℝ] E n :=
    L₀.isometryOfInner hinner
  let φ : E n ≃ᵃⁱ[ℝ] E n :=
    AffineIsometryEquiv.mk'
      (fun x => L (x - s.points 0) + s.points (σ 0))
      L (s.points 0) (by
        intro x
        simp [vsub_eq_sub, vadd_eq_add])
  have hφpoints (i : Fin (n + 1)) :
      φ (s.points i) = s.points (σ i) := by
    by_cases hi : i = 0
    · subst i
      simp [φ]
    · let j : {i : Fin (n + 1) // i ≠ 0} := ⟨i, hi⟩
      have hb :
          L (s.points i - s.points 0) =
            s.points (σ i) - s.points (σ 0) := by
        simpa [L, b, bσ, e, j] using hL₀_basis j
      change
        L (s.points i - s.points 0) + s.points (σ 0) =
          s.points (σ i)
      rw [hb]
      abel
  refine ⟨φ.toIsometryEquiv, ?_⟩
  funext i
  exact (hφpoints i).symm

end Submission.RegularSimplex
