import Mathlib

-- Adapted from the same LOT tree: obligation o185 (`br3_regular_small_sum_tree_inverse`),
-- session x0675, branch x0675, commit 6dbba09, file `Submission/Obl/br3_regular_small_sum_tree_inverse/FiniteVariance.lean`
-- (that session's own original code). Only the namespace and imports were renamed.

namespace Submission.Obl.br3_regular_iterated_sumset_saturation

open Finset

/-- The elementary centered second-moment identity for a finite probability. -/
theorem centered_second_moment {Ω : Type*} [Fintype Ω]
    (P X : Ω → ℝ) (hP1 : ∑ ω, P ω = 1) :
    (∑ ω, P ω * (X ω - ∑ v, P v * X v) ^ 2) =
      (∑ ω, P ω * X ω ^ 2) - (∑ ω, P ω * X ω) ^ 2 := by
  let m := ∑ ω, P ω * X ω
  change (∑ ω, P ω * (X ω - m) ^ 2) = (∑ ω, P ω * X ω ^ 2) - m ^ 2
  calc
    _ = ∑ ω, (P ω * X ω ^ 2 - (2 * m) * (P ω * X ω) + m ^ 2 * P ω) := by
      apply sum_congr rfl
      intro ω _
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hP1]
      change (∑ ω, P ω * X ω ^ 2) - 2 * m * m + m ^ 2 * 1 = _
      ring

/-- Pairwise variance is twice the usual variance. -/
theorem pairwise_second_moment {Ω : Type*} [Fintype Ω]
    (P X : Ω → ℝ) (hP1 : ∑ ω, P ω = 1) :
    (∑ u, ∑ v, P u * P v * (X u - X v) ^ 2) =
      2 * ∑ ω, P ω * (X ω - ∑ v, P v * X v) ^ 2 := by
  rw [centered_second_moment P X hP1]
  calc
    _ = ∑ u, ∑ v, ((P u * X u ^ 2) * P v + P u * (P v * X v ^ 2) -
        (2 * (P u * X u)) * (P v * X v)) := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      ring
    _ = _ := by
      simp_rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hP1, mul_one,
        ← sum_mul, hP1, one_mul]
      rw [← mul_sum]
      ring

/-- The variance contribution of any separated pair of positive-mass events. -/
theorem separated_events_second_moment {Ω : Type*} [Fintype Ω]
    (P X : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (U V : Finset Ω) {d : ℝ} (hd : 0 ≤ d)
    (hsep : ∀ u ∈ U, ∀ v ∈ V, d ≤ |X u - X v|) :
    (∑ u ∈ U, P u) * (∑ v ∈ V, P v) * d ^ 2 ≤
      2 * ∑ ω, P ω * (X ω - ∑ v, P v * X v) ^ 2 := by
  classical
  rw [← pairwise_second_moment P X hP1]
  calc
    _ = ∑ u ∈ U, ∑ v ∈ V, P u * P v * d ^ 2 := by
      rw [sum_mul_sum]
      simp_rw [sum_mul]
    _ ≤ ∑ u ∈ U, ∑ v ∈ V, P u * P v * (X u - X v) ^ 2 := by
      apply sum_le_sum
      intro u hu
      apply sum_le_sum
      intro v hv
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hP u) (hP v))
      nlinarith [hsep u hu v hv, sq_abs (X u - X v)]
    _ ≤ ∑ u ∈ U, ∑ v, P u * P v * (X u - X v) ^ 2 := by
      apply sum_le_sum
      intro u _
      apply sum_le_sum_of_subset_of_nonneg (subset_univ V)
      intro v _ _
      exact mul_nonneg (mul_nonneg (hP u) (hP v)) (sq_nonneg _)
    _ ≤ ∑ u, ∑ v, P u * P v * (X u - X v) ^ 2 := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ U)
      intro u _ _
      exact sum_nonneg (fun v _ => mul_nonneg (mul_nonneg (hP u) (hP v)) (sq_nonneg _))

/-- Three occupied grid cells, each of mass at least `1/q`, force a definite
pairwise variance. In applications the cell mesh is one block below its parent. -/
theorem selected_grid_cells_pairwise_variance_lower {Ω : Type*} [Fintype Ω]
    (P X : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (L : Ω → ℤ) (S : Finset Ω) {δ q : ℝ} (hδ : 0 < δ) (hq : 0 < q)
    (hgrid : ∀ ω ∈ S, (L ω : ℝ) * δ ≤ X ω ∧ X ω < ((L ω : ℝ) + 1) * δ)
    (hmass : ∀ z ∈ S.image L, 1 / q ≤ ∑ ω ∈ S.filter (fun ω => L ω = z), P ω)
    (hbranch : 3 ≤ (S.image L).card) :
    (δ / q) ^ 2 ≤ ∑ u, ∑ v, P u * P v * (X u - X v) ^ 2 := by
  classical
  let K := S.image L
  have hK : K.Nonempty := card_pos.mp (by dsimp only [K]; omega)
  let a := K.min' hK
  let b := K.max' hK
  have ha : a ∈ K := min'_mem K hK
  have hb : b ∈ K := max'_mem K hK
  have hgap : a + 2 ≤ b := by
    by_contra hgap
    have hsub : K ⊆ {a, a + 1} := by
      intro z hz
      have hz0 : a ≤ z := min'_le K z hz
      have hz1 : z ≤ b := le_max' K z hz
      simp only [mem_insert, mem_singleton]
      omega
    have hcard : K.card ≤ 2 :=
      (card_le_card hsub).trans (card_insert_le _ _ |>.trans (by simp))
    change 3 ≤ K.card at hbranch
    omega
  let U := S.filter (fun ω => L ω = a)
  let V := S.filter (fun ω => L ω = b)
  have hU : 1 / q ≤ ∑ ω ∈ U, P ω := hmass a ha
  have hV : 1 / q ≤ ∑ ω ∈ V, P ω := hmass b hb
  have hsep : ∀ u ∈ U, ∀ v ∈ V, δ ≤ |X u - X v| := by
    intro u hu v hv
    have huL := (mem_filter.mp hu).2
    have hvL := (mem_filter.mp hv).2
    have huX := (hgrid u (mem_filter.mp hu).1).2
    have hvX := (hgrid v (mem_filter.mp hv).1).1
    rw [huL] at huX
    rw [hvL] at hvX
    have hgapR : (a : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast hgap
    have hmul := mul_le_mul_of_nonneg_right hgapR hδ.le
    have hd : δ ≤ X v - X u := by nlinarith
    exact hd.trans (by simpa only [neg_sub] using neg_le_abs (X u - X v))
  have hvar := separated_events_second_moment P X hP hP1 U V hδ.le hsep
  rw [← pairwise_second_moment P X hP1] at hvar
  have hprod : (1 / q) * (1 / q) ≤ (∑ u ∈ U, P u) * (∑ v ∈ V, P v) :=
    mul_le_mul hU hV (by positivity) (sum_nonneg (fun u _ => hP u))
  calc
    (δ / q) ^ 2 = (1 / q) * (1 / q) * δ ^ 2 := by ring
    _ ≤ (∑ u ∈ U, P u) * (∑ v ∈ V, P v) * δ ^ 2 :=
      mul_le_mul_of_nonneg_right hprod (sq_nonneg δ)
    _ ≤ _ := hvar

/-- The unselected version of the grid-cell variance bound. -/
theorem grid_cells_pairwise_variance_lower {Ω : Type*} [Fintype Ω]
    (P X : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (L : Ω → ℤ) {δ q : ℝ} (hδ : 0 < δ) (hq : 0 < q)
    (hgrid : ∀ ω, (L ω : ℝ) * δ ≤ X ω ∧ X ω < ((L ω : ℝ) + 1) * δ)
    (hmass : ∀ z ∈ univ.image L, 1 / q ≤ ∑ ω ∈ univ.filter (fun ω => L ω = z), P ω)
    (hbranch : 3 ≤ (univ.image L).card) :
    (δ / q) ^ 2 ≤ ∑ u, ∑ v, P u * P v * (X u - X v) ^ 2 :=
  selected_grid_cells_pairwise_variance_lower P X hP hP1 L univ hδ hq
    (fun ω _ => hgrid ω) hmass hbranch

end Submission.Obl.br3_regular_iterated_sumset_saturation
