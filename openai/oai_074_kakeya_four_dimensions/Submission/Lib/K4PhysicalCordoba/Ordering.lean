/- Adapted from: here:o290
   Original proofs by session x1054, commit 756dc013,
   Submission/Obl/k4_profile_adapted_quadratic_completion/PhysicalCordoba/Ordering.lean.
   Physical strip geometry and weighted second moments; no outside formal code. -/
import Mathlib

namespace Submission.Lib.K4PhysicalCordoba

/-- Ordering genuinely separated slopes accumulates the consecutive gaps,
so the actual slope distance dominates their index distance. -/
theorem slope_separation_of_consecutive_gaps {n : ℕ} (v : Fin (n + 1) → ℝ) (δ : ℝ)
    (hgap : ∀ i : Fin n, δ ≤ v i.succ - v i.castSucc) :
    ∀ i j, δ * (Nat.dist i.val j.val : ℝ) ≤ |v i - v j| := by
  have hm : Monotone (fun i : Fin (n + 1) => v i - δ * (i.val : ℝ)) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have h := hgap i
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    nlinarith
  have hbound (i j : Fin (n + 1)) (hij : i ≤ j) :
      δ * (Nat.dist i.val j.val : ℝ) ≤ |v i - v j| := by
    have hmono := hm hij
    have hij' : i.val ≤ j.val := hij
    rw [Nat.dist_eq_sub_of_le hij', Nat.cast_sub hij']
    calc
      _ ≤ v j - v i := by dsimp only at hmono; nlinarith
      _ ≤ |v j - v i| := le_abs_self _
      _ = _ := abs_sub_comm _ _
  intro i j
  rcases le_total i j with hij | hji
  · exact hbound i j hij
  · simpa only [Nat.dist_comm, abs_sub_comm] using hbound j i hji

end Submission.Lib.K4PhysicalCordoba
