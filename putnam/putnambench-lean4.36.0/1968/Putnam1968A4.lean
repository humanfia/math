import Mathlib

open Finset

private theorem putnam_1968_a4_pair_sum_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∀ n : ℕ, ∀ S : Fin n → E,
      (∑ i : Fin n, ∑ j : Fin n, (if i < j then ‖S i - S j‖ ^ 2 else (0 : ℝ))) =
        (n : ℝ) * (∑ i : Fin n, ‖S i‖ ^ 2) - ‖∑ i : Fin n, S i‖ ^ 2 := by
  intro n
  induction n with
  | zero =>
      intro S
      simp
  | succ n ih =>
      intro S
      let T : Fin n → E := fun i => S i.castSucc
      let y : E := S (Fin.last n)
      have hlast_lt : ∀ i : Fin n, ¬ Fin.last n < i.castSucc := fun _ =>
        not_lt_of_ge (Fin.le_last _)
      have hsplit :
          (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              (if i < j then ‖S i - S j‖ ^ 2 else (0 : ℝ))) =
            (∑ i : Fin n, ∑ j : Fin n,
              (if i < j then ‖T i - T j‖ ^ 2 else (0 : ℝ))) +
            ∑ i : Fin n, ‖T i - y‖ ^ 2 := by
        simp [T, y, Fin.sum_univ_castSucc, hlast_lt, Finset.sum_add_distrib]
      have hcross :
          (∑ i : Fin n, ‖T i - y‖ ^ 2) =
            (∑ i : Fin n, ‖T i‖ ^ 2) -
              2 * inner ℝ (∑ i : Fin n, T i) y + (n : ℝ) * ‖y‖ ^ 2 := by
        simp_rw [norm_sub_sq_real]
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [← Finset.mul_sum]
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sum_inner]
      have hsumS : (∑ i : Fin (n + 1), S i) = (∑ i : Fin n, T i) + y := by
        simp [T, y, Fin.sum_univ_castSucc]
      have hnormS :
          (∑ i : Fin (n + 1), ‖S i‖ ^ 2) = (∑ i : Fin n, ‖T i‖ ^ 2) + ‖y‖ ^ 2 := by
        simp [T, y, Fin.sum_univ_castSucc]
      rw [hsplit, ih T, hcross, hsumS, hnormS, norm_add_sq_real]
      norm_num [Nat.cast_add, Nat.cast_one]
      ring

/--
Prove that the sum of the squares of the distances between any $n$ points on the unit sphere $\{(x, y, z) \mid x^2 + y^2 + z^2 = 1\}$ is at most $n^2$.
-/
theorem putnam_1968_a4
    (n : ℕ)
    (S : Fin n → (EuclideanSpace ℝ (Fin 3)))
    (hS : ∀ i : Fin n, dist 0 (S i) = 1) :
    ∑ i : Fin n, ∑ j : Fin n, (if i < j then (dist (S i) (S j)) ^ 2 else (0 : ℝ)) ≤ n ^ 2 :=
by
  have hpair :
      (∑ i : Fin n, ∑ j : Fin n,
          (if i < j then (dist (S i) (S j)) ^ 2 else (0 : ℝ))) =
        (n : ℝ) * (∑ i : Fin n, ‖S i‖ ^ 2) - ‖∑ i : Fin n, S i‖ ^ 2 := by
    simpa [dist_eq_norm] using
      (putnam_1968_a4_pair_sum_identity (E := EuclideanSpace ℝ (Fin 3)) n S)
  have hnorm : ∀ i : Fin n, ‖S i‖ = 1 := by
    intro i
    simpa [dist_eq_norm] using hS i
  have hnormsum : (∑ i : Fin n, ‖S i‖ ^ 2) = (n : ℝ) := by
    simp [hnorm]
  have hnonneg : 0 ≤ ‖∑ i : Fin n, S i‖ ^ 2 := sq_nonneg _
  rw [hpair, hnormsum]
  nlinarith
