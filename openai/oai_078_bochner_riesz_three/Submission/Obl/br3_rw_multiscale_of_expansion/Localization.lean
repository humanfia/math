import Submission.Obl.br3_rw_multiscale_of_expansion.Profiles

/-!
# Counting inside grid blocks

An arbitrary ball whose radius is no greater than the grid mesh meets at most
nine planar grid cells. For a regular set this gives a ball bound directly in
terms of the ratio of two populations, including inside a fixed parent cell.
-/

namespace Submission.Obl.br3_rw_multiscale_of_expansion

open Finset
open Submission.Obl.br3_rw_regularize (blockGrid)
open scoped BigOperators

theorem coordinate_dist_le (x y : Plane) (i : Fin 2) :
    |x i - y i| ≤ dist x y := by
  simpa only [Real.dist_eq] using PiLp.dist_apply_le x y i

/-- A ball at most one mesh wide meets at most nine occupied grid cells. -/
theorem grid_ball_cells_le (N k : ℕ) (P : Finset Plane) (z : Plane) {r : ℝ}
    (hr : r ≤ 1 / (2 : ℝ) ^ (N * k)) :
    (cells (P.filter (fun x => dist x z ≤ r)) (blockGrid N k)).card ≤ 9 := by
  classical
  let a := (2 : ℝ) ^ (N * k)
  have ha : 0 < a := by dsimp [a]; positivity
  let labels := Fintype.piFinset (fun i : Fin 2 =>
    Icc (blockGrid N k z i - 1) (blockGrid N k z i + 1))
  have hsub : cells (P.filter (fun x => dist x z ≤ r)) (blockGrid N k) ⊆ labels := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    apply Fintype.mem_piFinset.mpr
    intro i
    have hxi : |x i - z i| ≤ 1 / a :=
      (coordinate_dist_le x z i).trans ((mem_filter.mp hx).2.trans hr)
    have habs : |a * x i - a * z i| ≤ 1 := by
      rw [← mul_sub, abs_mul, abs_of_pos ha]
      exact (mul_le_mul_of_nonneg_left hxi ha.le).trans_eq (by field_simp)
    have hlo := Int.floor_le_floor (show a * z i - 1 ≤ a * x i by
      linarith [(abs_le.mp habs).1])
    have hhi := Int.floor_le_floor (show a * x i ≤ a * z i + 1 by
      linarith [(abs_le.mp habs).2])
    simp only [Int.floor_sub_one, Int.floor_add_one] at hlo hhi
    exact mem_Icc.mpr ⟨hlo, hhi⟩
  calc
    _ ≤ labels.card := card_le_card hsub
    _ = 9 := by
      have hcount (a : ℤ) : a + 1 + 1 - (a - 1) = 3 := by omega
      simp [labels, Fintype.card_piFinset, Int.card_Icc, hcount]

/-- Uniform grid populations control a ball even after restriction to a subset. -/
theorem grid_ball_card_le_population (N k : ℕ) (P Q : Finset Plane)
    (hQP : Q ⊆ P) (p : ℕ)
    (hpop : ∀ x ∈ P, (cell P (blockGrid N k) x).card = p)
    (z : Plane) {r : ℝ} (hr : r ≤ 1 / (2 : ℝ) ^ (N * k)) :
    (Q.filter (fun x => dist x z ≤ r)).card ≤ 9 * p := by
  classical
  let V := Q.filter (fun x => dist x z ≤ r)
  have hV : V ⊆ P := (filter_subset _ _).trans hQP
  calc
    V.card = ∑ c ∈ V.image (blockGrid N k),
        (V.filter (fun x => blockGrid N k x = c)).card :=
      card_eq_sum_card_image (blockGrid N k) V
    _ ≤ ∑ _c ∈ V.image (blockGrid N k), p := by
      apply sum_le_sum
      intro c hc
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
      rw [← hpop x (hV hx)]
      exact card_le_card (fun y hy =>
        mem_cell.mpr ⟨hV (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩)
    _ = (cells V (blockGrid N k)).card * p := by simp [cells]
    _ ≤ 9 * p := Nat.mul_le_mul_right _ (grid_ball_cells_le N k Q z hr)

theorem ExactProfile.grid_ball_card_le {N n R : ℕ} {P Q : Finset Plane}
    (h : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N)) (hQP : Q ⊆ P)
    {k : ℕ} (hk : k ≤ n) (z : Plane) {r : ℝ}
    (hr : r ≤ 1 / (2 : ℝ) ^ (N * k)) :
    (Q.filter (fun x => dist x z ≤ r)).card ≤ 9 * h.population k :=
  grid_ball_card_le_population N k P Q hQP (h.population k) (h.cell_card k hk) z hr

end Submission.Obl.br3_rw_multiscale_of_expansion
