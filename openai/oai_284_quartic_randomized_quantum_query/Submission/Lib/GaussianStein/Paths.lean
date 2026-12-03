/-
Adapted from: here:o012
Original proofs by session x0041.
-/

import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace Submission.Lib.GaussianStein

/-- A path selects one coordinate in each layer. -/
def pathSet {R M : Type*} [Fintype R] [DecidableEq R] [DecidableEq M]
    (p : R → M) : Finset (R × M) :=
  Finset.univ.image (fun h => (h, p h))

@[simp]
theorem mem_pathSet {R M : Type*} [Fintype R] [DecidableEq R] [DecidableEq M]
    (p : R → M) (h : R) (j : M) : (h, j) ∈ pathSet p ↔ j = p h := by
  simp [pathSet, eq_comm]

@[simp]
theorem card_pathSet {R M : Type*} [Fintype R] [DecidableEq R] [DecidableEq M]
    (p : R → M) : (pathSet p).card = Fintype.card R := by
  rw [pathSet, Finset.card_image_of_injective]
  · exact Finset.card_univ
  · intro h h' heq
    exact congrArg Prod.fst heq

/-- Different paths select different coordinate sets. -/
theorem pathSet_injective {R M : Type*} [Fintype R] [DecidableEq R] [DecidableEq M] :
    Function.Injective (pathSet (R := R) (M := M)) := by
  intro p q hpq
  funext h
  have hh : (h, p h) ∈ pathSet q := by rw [← hpq]; simp
  exact (mem_pathSet q h (p h)).mp hh

/-- The sum over paths is bounded by the full Fourier derivative level. -/
theorem sum_paths_le_level {R M : Type*} [Fintype R] [Fintype M]
    [DecidableEq R] [DecidableEq M] (F : Finset (R × M) → ℝ) :
    (∑ p : R → M, |F (pathSet p)|) ≤
      ∑ S ∈ (Finset.univ : Finset (R × M)).powersetCard (Fintype.card R), |F S| := by
  classical
  let P := Finset.univ.image (pathSet (R := R) (M := M))
  have hP : P ⊆ (Finset.univ : Finset (R × M)).powersetCard (Fintype.card R) := by
    intro S hS
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_pathSet p⟩
  calc
    _ = ∑ S ∈ P, |F S| := by
      rw [Finset.sum_image]
      exact fun p _ q _ heq => pathSet_injective heq
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hP (fun S _ _ => abs_nonneg (F S))

end Submission.Lib.GaussianStein

namespace Submission.Lib.GaussianStein

/-- Decompose a sum over paths by its final coordinate. -/
theorem sum_path_extensions {M : Type*} [Fintype M] (n : ℕ)
    (F : (Fin (n + 1) → M) → ℝ) :
    (∑ p : Fin n → M, ∑ b : M, F (Fin.snoc p b)) =
      ∑ p : Fin (n + 1) → M, F p := by
  classical
  calc
    _ = ∑ b : M, ∑ p : Fin n → M, F (Fin.snoc p b) := Finset.sum_comm
    _ = _ := by
      simpa only [Fin.snocEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type] using
        (Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n + 1) => M)) F)

/-- Iterating a one-step identity gives a sum over complete paths. -/
theorem sum_paths_from_recurrence {M : Type*} [Fintype M]
    (T : (j : ℕ) → (Fin (j + 1) → M) → ℝ) (n : ℕ)
    (hstep : ∀ j < n, ∀ p, T j p = ∑ b : M, T (j + 1) (Fin.snoc p b)) :
    (∑ p : Fin 1 → M, T 0 p) = ∑ p : Fin (n + 1) → M, T n p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      _ = ∑ p : Fin (n + 1) → M, T n p := ih (fun j hj => hstep j (by omega))
      _ = ∑ p : Fin (n + 1) → M, ∑ b : M, T (n + 1) (Fin.snoc p b) := by
        apply Finset.sum_congr rfl
        intro p _
        exact hstep n (by omega) p
      _ = _ := sum_path_extensions (n + 1) (T (n + 1))

/-- Reindexing input coordinates does not change the path derivative bound. -/
theorem sum_mapped_paths_le_level {R M J : Type*} [Fintype R] [Fintype M] [Fintype J]
    [DecidableEq R] [DecidableEq M] [DecidableEq J] (e : R × M ↪ J)
    (F : Finset J → ℝ) :
    (∑ p : R → M, |F ((pathSet p).map e)|) ≤
      ∑ S ∈ (Finset.univ : Finset J).powersetCard (Fintype.card R), |F S| := by
  classical
  let P := Finset.univ.image (fun p : R → M => (pathSet p).map e)
  have hinj : Function.Injective (fun p : R → M => (pathSet p).map e) :=
    (Finset.map_injective e).comp pathSet_injective
  have hP : P ⊆ (Finset.univ : Finset J).powersetCard (Fintype.card R) := by
    intro S hS
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩
  calc
    _ = ∑ S ∈ P, |F S| := by
      rw [Finset.sum_image]
      exact fun p _ q _ heq => hinj heq
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hP (fun S _ _ => abs_nonneg (F S))

end Submission.Lib.GaussianStein
