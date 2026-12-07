/- Adapted from: here:o161

Promoted from this tree's accepted o011, `Submission/Obl/br3_rw_regularize/Grid.lean`,
for the retained two-sided regularization used by o161 and o168.
-/

import Mathlib
import Submission.Lib.BR3TwoSided.Tree.Combinatorics

namespace Submission.Lib.BR3TwoSided.Tree

open Finset

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The block dyadic grid used in the statement. -/
noncomputable def blockGrid (N k : ℕ) (x : Plane) : Fin 2 → ℤ :=
  fun i => ⌊(2 : ℝ) ^ (N * k) * x i⌋

theorem blockGrid_div (N k l : ℕ) (hkl : k ≤ l) (x : Plane) (i : Fin 2) :
    blockGrid N l x i / ((2 ^ (N * (l - k)) : ℕ) : ℤ) = blockGrid N k x i := by
  have hexp : N * (l - k) + N * k = N * l := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hkl]
  have hmul : (2 : ℝ) ^ (N * l) * x i =
      ((2 ^ (N * (l - k)) : ℕ) : ℝ) * ((2 : ℝ) ^ (N * k) * x i) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← pow_add, hexp]
  unfold blockGrid
  rw [hmul]
  exact Int.natCast_mul_floor_div_cancel (by positivity) _

theorem blockGrid_nesting (N k l : ℕ) (hkl : k ≤ l) (x y : Plane)
    (h : blockGrid N l x = blockGrid N l y) : blockGrid N k x = blockGrid N k y := by
  funext i
  rw [← blockGrid_div N k l hkl x i, ← blockGrid_div N k l hkl y i, congrFun h i]

theorem blockGrid_roots (N : ℕ) (s : Finset Plane)
    (hbox : ∀ x ∈ s, |x 0| ≤ 1 ∧ |x 1| ≤ 1) :
    (s.image (blockGrid N 0)).card ≤ 9 := by
  classical
  let cells := Fintype.piFinset (fun _ : Fin 2 => Icc (-1 : ℤ) 1)
  have hsub : s.image (blockGrid N 0) ⊆ cells := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    apply Fintype.mem_piFinset.mpr
    intro i
    have hb : |x i| ≤ 1 := by
      fin_cases i
      · exact (hbox x hx).1
      · exact (hbox x hx).2
    simp only [blockGrid, Nat.mul_zero, pow_zero, one_mul, mem_Icc]
    constructor
    · exact Int.le_floor.mpr (by simpa using (abs_le.mp hb).1)
    · exact Int.floor_le_iff.mpr (by norm_num; linarith [(abs_le.mp hb).2])
  calc
    (s.image (blockGrid N 0)).card ≤ cells.card := card_le_card hsub
    _ = 9 := by norm_num [cells, Fintype.card_piFinset, Fin.prod_univ_two, Int.card_Icc]

theorem blockGrid_child_mem (N k : ℕ) (x : Plane) (i : Fin 2) :
    blockGrid N (k + 1) x i ∈
      Ico ((2 ^ N : ℤ) * blockGrid N k x i)
        ((2 ^ N : ℤ) * blockGrid N k x i + 2 ^ N) := by
  have hm : (0 : ℤ) < 2 ^ N := pow_pos (by norm_num) _
  have hd := blockGrid_div N k (k + 1) (by omega) x i
  have hd' : blockGrid N (k + 1) x i / (2 ^ N : ℤ) = blockGrid N k x i := by
    simpa using hd
  have hlo := Int.ediv_mul_le (blockGrid N (k + 1) x i) (ne_of_gt hm)
  have hhi := Int.emod_lt_of_pos (blockGrid N (k + 1) x i) hm
  have hsum := Int.emod_add_mul_ediv (blockGrid N (k + 1) x i) (2 ^ N)
  rw [hd'] at hlo hsum
  apply mem_Ico.mpr
  constructor <;> nlinarith

theorem blockGrid_branching (N k : ℕ) (s : Finset Plane) (x : Plane) :
    ((s.filter (fun z => blockGrid N k z = blockGrid N k x)).image
      (blockGrid N (k + 1))).card ≤ 2 ^ (2 * N) := by
  classical
  let cells := Fintype.piFinset (fun i : Fin 2 =>
    Ico ((2 ^ N : ℤ) * blockGrid N k x i)
      ((2 ^ N : ℤ) * blockGrid N k x i + 2 ^ N))
  have hsub : (s.filter (fun z => blockGrid N k z = blockGrid N k x)).image
      (blockGrid N (k + 1)) ⊆ cells := by
    intro c hc
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
    have hq := (mem_filter.mp hz).2
    apply Fintype.mem_piFinset.mpr
    intro i
    have hmem := blockGrid_child_mem N k z i
    rw [congrFun hq i] at hmem
    exact hmem
  calc
    _ ≤ cells.card := card_le_card hsub
    _ = 2 ^ (2 * N) := by
      have hpow : ((2 : ℤ) ^ N).toNat = 2 ^ N := by
        exact_mod_cast (Int.toNat_natCast (2 ^ N))
      simp only [cells, Fintype.card_piFinset, Int.card_Ico, add_sub_cancel_left,
        hpow, Fin.prod_univ_two]
      rw [← pow_add]
      congr 1
      omega

theorem blockGrid_coordinate_close (N k : ℕ) (x y : Plane)
    (h : blockGrid N k x = blockGrid N k y) (i : Fin 2) :
    |x i - y i| < 1 / (2 : ℝ) ^ (N * k) := by
  have hp : 0 < (2 : ℝ) ^ (N * k) := pow_pos (by norm_num) _
  have hi := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h i)
  apply (lt_div_iff₀ hp).mpr
  simpa only [← mul_sub, abs_mul, abs_of_pos hp, mul_comm] using hi

theorem blockGrid_injective (N n : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (hscale : 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4)
    (s : Finset Plane)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ρ ≤ dist x y) :
    Set.InjOn (blockGrid N n) (s : Set Plane) := by
  intro x hx y hy hq
  by_contra hne
  have hdist := hsep x hx y hy hne
  have h0 : |x 0 - y 0| < ρ / 4 := (blockGrid_coordinate_close N n x y hq 0).trans_le hscale
  have h1 : |x 1 - y 1| < ρ / 4 := (blockGrid_coordinate_close N n x y hq 1).trans_le hscale
  have hsq : dist x y ^ 2 = |x 0 - y 0| ^ 2 + |x 1 - y 1| ^ 2 := by
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]
  have h0sq : |x 0 - y 0| ^ 2 < (ρ / 4) ^ 2 := by
    nlinarith [abs_nonneg (x 0 - y 0)]
  have h1sq : |x 1 - y 1| ^ 2 < (ρ / 4) ^ 2 := by
    nlinarith [abs_nonneg (x 1 - y 1)]
  nlinarith [dist_nonneg (x := x) (y := y)]

theorem blockGrid_tree_conditions (N n : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (hscale : 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4)
    (s : Finset Plane)
    (hbox : ∀ x ∈ s, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ρ ≤ dist x y) :
    TreeConditions (2 * N) n 9 (blockGrid N) s := by
  classical
  exact ⟨fun k l hkl x _ y _ hq => blockGrid_nesting N k l hkl x y hq,
    fun k _ x _ => blockGrid_branching N k s x,
    blockGrid_injective N n ρ hρ hscale s hsep, blockGrid_roots N s hbox⟩

end Submission.Lib.BR3TwoSided.Tree
