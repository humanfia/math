import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.Basis

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
open Matrix

/-- Entry bounds give an explicit physical-coordinate bilinear bound. -/
theorem bilinear_abs_le (A : Matrix (Fin 5) (Fin 5) ℝ)
    (x y : Fin 5 → ℝ) {H X Y : ℝ} (hH : 0 ≤ H) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hA : ∀ i j, |A i j| ≤ H) (hx : ∀ i, |x i| ≤ X) (hy : ∀ j, |y j| ≤ Y) :
    |A.toBilin' x y| ≤ 25 * H * X * Y := by
  rw [Matrix.toBilin'_apply]
  calc
    _ ≤ ∑ i : Fin 5, |∑ j : Fin 5, x i * A i j * y j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 5, ∑ j : Fin 5, |x i * A i j * y j| :=
      Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin 5, ∑ _j : Fin 5, X * H * Y := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simp only [abs_mul]
      exact mul_le_mul (mul_le_mul (hx i) (hA i j) (abs_nonneg _) hX)
        (hy j) (abs_nonneg _) (mul_nonneg hX hH)
    _ = 25 * H * X * Y := by simp; ring

/-- The quadratic form is Lipschitz on its actual coordinate envelope. -/
theorem quadratic_lipschitz (A : Matrix (Fin 5) (Fin 5) ℝ)
    (x y : Fin 5 → ℝ) {H K δ : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hA : ∀ i j, |A i j| ≤ H) (hx : ∀ i, |x i| ≤ K) (hy : ∀ i, |y i| ≤ K)
    (hclose : ∀ i, |x i - y i| ≤ δ) :
    |A.toBilin' x x - A.toBilin' y y| ≤ 50 * H * K * δ := by
  have he : A.toBilin' x x - A.toBilin' y y =
      A.toBilin' (x-y) x + A.toBilin' y (x-y) := by
    simp only [map_sub, LinearMap.sub_apply]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  have h₁ := bilinear_abs_le A (x-y) x hH hδ hK hA hclose hx
  have h₂ := bilinear_abs_le A y (x-y) hH hK hδ hA hy hclose
  nlinarith

/-- Point and velocity bounds provide the complete pencil-basis bound. -/
theorem pencilBasis_bound (x : Fin 4 → ℝ) (v e : Fin 3 → ℝ) {K : ℝ}
    (hK : 1 ≤ K) (hx : ∀ i, |x i| ≤ K) (hv : ∀ i, |v i| ≤ K)
    (he : ∀ i, |e i| ≤ K) : ∀ i j, |pencilBasis x v e i j| ≤ K := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [pencilBasis]
  all_goals first | exact hx _ | exact hv _ | exact he _ | exact hK | linarith

/-- A pencil's conditioning and every matrix norm cost are explicit. -/
theorem determinant_of_bounded_pencil_fits (A : Matrix (Fin 5) (Fin 5) ℝ)
    (hA : A.IsSymm) (x : Fin 4 → ℝ) (v e : Fin 3 → ℝ)
    {E H K : ℝ} (hE : 0 ≤ E) (hH : 0 ≤ H) (hK : 1 ≤ K)
    (hentries : ∀ i j, |A i j| ≤ H)
    (hx : ∀ i, |x i| ≤ K) (hv : ∀ i, |v i| ≤ K) (he : ∀ i, |e i| ≤ K)
    (hfit : ∀ i j : Fin 3,
      |A.toBilin' (affinePoint x + signedGrid j •
          (affineDirection v + signedGrid i • pencilDirection e))
        (affinePoint x + signedGrid j •
          (affineDirection v + signedGrid i • pencilDirection e))| ≤ E) :
    |e 0| ^ 2 * |A.det| ≤ 480 * E * (25 * H * K^2) ^ 4 := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hT := pencilBasis_bound x v e hK hx hv he
  apply determinant_of_pencil_fits A hA x v e hE (by positivity) hfit
  intro i j
  rw [gram_entry]
  have h := bilinear_abs_le A (fun k => pencilBasis x v e k i)
    (fun k => pencilBasis x v e k j) hH hK0 hK0 hentries
    (fun k => hT k i) (fun k => hT k j)
  convert h using 1 <;> ring

/-- Row points may be actual nearby witnesses rather than a prescribed
pencil grid. Their measured geometric error is charged explicitly. -/
theorem pencil_fit_of_nearby_points (A : Matrix (Fin 5) (Fin 5) ℝ)
    (point target : Fin 3 → Fin 3 → Fin 5 → ℝ) {H K δ E : ℝ}
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hA : ∀ i j, |A i j| ≤ H)
    (hp : ∀ i j k, |point i j k| ≤ K)
    (ht : ∀ i j k, |target i j k| ≤ K)
    (hclose : ∀ i j k, |target i j k - point i j k| ≤ δ)
    (hfit : ∀ i j, |A.toBilin' (point i j) (point i j)| ≤ E) :
    ∀ i j, |A.toBilin' (target i j) (target i j)| ≤ E + 50*H*K*δ := by
  intro i j
  have h := quadratic_lipschitz A (target i j) (point i j) hH hK hδ hA
    (ht i j) (hp i j) (hclose i j)
  calc
    _ = |(A.toBilin' (target i j) (target i j) - A.toBilin' (point i j) (point i j)) +
        A.toBilin' (point i j) (point i j)| := by congr 1; ring
    _ ≤ |A.toBilin' (target i j) (target i j) - A.toBilin' (point i j) (point i j)| +
        |A.toBilin' (point i j) (point i j)| := abs_add_le _ _
    _ ≤ _ := by linarith [hfit i j]

end Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
