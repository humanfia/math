import Submission.Lib.NormalizedDilation

open Function
open Submission.Lib.RankedDilation
open Submission.Lib.NormalizedDilation (accumulates_project factor_comp projectLaw_comp)

namespace Submission.Obl.E197__exists_maximal_retained_system

/-- The coordinates for projecting stage `n + k` to stage `n`. -/
def towerCoordinates (i : ℕ → ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0 => id
  | k + 1 => i (n + k) ∘ towerCoordinates i n k

theorem towerCoordinates_add (i : ℕ → ℕ → ℕ) (n u v : ℕ) :
    towerCoordinates i n (u + v) = towerCoordinates i (n + u) v ∘ towerCoordinates i n u := by
  induction v with
  | zero => rfl
  | succ v ih =>
    change i (n + (u + v)) ∘ towerCoordinates i n (u + v) =
      (i ((n + u) + v) ∘ towerCoordinates i (n + u) v) ∘ towerCoordinates i n u
    rw [ih, Nat.add_assoc]
    rfl

/-- Adjacent descent witnesses give coherent factors at every depth. Positive depth
is needed because a model law need not belong to its own backward limit set. -/
theorem towerCoordinates_descend {a : ℕ → Model} (i : ℕ → ℕ → ℕ)
    (hfactor : ∀ n, IsFactor (a (n + 1)) (a n) (i n))
    (hacc : ∀ n, Accumulates (a n).law (projectLaw (i n) (a (n + 1)).law))
    (hclosed : ∀ n P Q, Accumulates (a n).law P → Accumulates P Q → Accumulates (a n).law Q)
    (n k : ℕ) (hk : 0 < k) :
    IsFactor (a (n + k)) (a n) (towerCoordinates i n k) ∧
      Accumulates (a n).law (projectLaw (towerCoordinates i n k) (a (n + k)).law) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  induction k with
  | zero => exact ⟨hfactor n, hacc n⟩
  | succ k ih =>
    obtain ⟨hf, ha⟩ := ih (Nat.zero_lt_succ _)
    refine ⟨factor_comp (hfactor _) hf, ?_⟩
    change Accumulates (a n).law (projectLaw (i (n + (k + 1)) ∘ towerCoordinates i n (k + 1)) _)
    rw [← projectLaw_comp]
    exact hclosed n _ _ ha (accumulates_project _ (hacc _))

end Submission.Obl.E197__exists_maximal_retained_system
