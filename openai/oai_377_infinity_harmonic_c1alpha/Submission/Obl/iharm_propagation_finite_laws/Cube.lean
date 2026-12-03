import Submission.Obl.iharm_propagation_finite_laws.WalkTools

namespace Submission.Obl.iharm_propagation_finite_laws

open WalkTools
open scoped BigOperators

noncomputable section

def accumulated (cost : List Bool → ℝ) : List Bool → ℝ
  | [] => 0
  | _ :: h => accumulated cost h + cost h

theorem accumulated_nonneg {cost : List Bool → ℝ} (hc : ∀ h, 0 ≤ cost h) (h : List Bool) :
    0 ≤ accumulated cost h := by
  induction h with
  | nil => exact le_rfl
  | cons b h ih => exact add_nonneg ih (hc h)

theorem mean_accumulated (cost : List Bool → ℝ) (n : ℕ) :
    FairWalk.mean (List.cons true) (List.cons false) n (accumulated cost) [] =
      FairWalk.reward (List.cons true) (List.cons false) n cost [] := by
  have h := FairWalk.potential_identity (List.cons true) (List.cons false) n
    (F := accumulated cost) (cost := cost)
    (by intro h; simp only [accumulated]; ring) []
  simpa only [accumulated, zero_add] using h

theorem cube_sum_succ (n : ℕ) (F : List Bool → ℝ) (h : List Bool) :
    (∑ ω : Fin (n + 1) → Bool, F (List.ofFn ω ++ h)) =
      ∑ ω : Fin n → Bool,
        (F (true :: (List.ofFn ω ++ h)) + F (false :: (List.ofFn ω ++ h))) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp
    (fun ω => F (List.ofFn ω ++ h)), Fintype.sum_prod_type, Fintype.sum_bool]
  simp [List.ofFn_succ, Finset.sum_add_distrib]

theorem mean_eq_cube (n : ℕ) (F : List Bool → ℝ) (h : List Bool) :
    FairWalk.mean (List.cons true) (List.cons false) n F h =
      (∑ ω : Fin n → Bool, F (List.ofFn ω ++ h)) / (2 : ℝ) ^ n := by
  induction n generalizing F h with
  | zero => simp [FairWalk.mean]
  | succ n ih =>
    rw [FairWalk.mean_succ_right, ih, cube_sum_succ, pow_succ, ← Finset.sum_div]
    ring

theorem mean_eq_cube_nil (n : ℕ) (F : List Bool → ℝ) :
    FairWalk.mean (List.cons true) (List.cons false) n F [] =
      (∑ ω : Fin n → Bool, F (List.ofFn ω)) / (2 : ℝ) ^ n := by
  simpa only [List.append_nil] using mean_eq_cube n F []

end
end Submission.Obl.iharm_propagation_finite_laws
