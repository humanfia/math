import Mathlib

namespace Submission.FiveImagePolynomial

open Polynomial

theorem no_five_distinct_images_of_quartic
    {K : Type*} [Field K] [Algebra ℚ K] {β : K}
    (hquartic : β ^ 4 - 6 * β ^ 2 + 4 = 0)
    (g a b c : K ≃ₐ[ℚ] K)
    (hg : g β ≠ β) (ha : a β ≠ β) (hag : a β ≠ g β)
    (hb : b β ≠ β) (hbg : b β ≠ g β) (hba : b β ≠ a β)
    (hc : c β ≠ β) (hcg : c β ≠ g β)
    (hca : c β ≠ a β) (hcb : c β ≠ b β) : False := by
  classical
  let P : K[X] := X ^ 4 - C 6 * X ^ 2 + C 4
  let T : Finset K := {β, g β, a β, b β, c β}
  have hTcard : T.card = 5 := by
    dsimp [T]
    simp [Ne.symm hg, Ne.symm ha, Ne.symm hag, Ne.symm hb, Ne.symm hbg,
      Ne.symm hba, Ne.symm hc, Ne.symm hcg, Ne.symm hca, Ne.symm hcb]
  have hPne : P ≠ 0 := by
    intro hzero
    have hcoeff := congrArg (fun Q : K[X] => Q.coeff 4) hzero
    simp [P] at hcoeff
  have hroot (u : K ≃ₐ[ℚ] K) : P.IsRoot (u β) := by
    have hu := congrArg u hquartic
    rw [IsRoot]
    simpa only [P, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C,
      eval_ofNat, map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero]
      using hu
  have hsubset : T.val ⊆ P.roots := by
    intro x hx
    change x ∈ T at hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    apply (mem_roots hPne).2
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · simpa using hroot (1 : K ≃ₐ[ℚ] K)
    · exact hroot g
    · exact hroot a
    · exact hroot b
    · exact hroot c
  have hcard := card_le_degree_of_subset_roots hsubset
  have hdegree : P.natDegree = 4 := by
    dsimp only [P]
    compute_degree <;> norm_num
  rw [hTcard, hdegree] at hcard
  omega

end Submission.FiveImagePolynomial
