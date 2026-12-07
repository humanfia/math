import Submission.Obl.br3_affine_block_law_closure_rules.GroupProducts

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

/-- A bound on fine fibers survives any coarsening of their observation. -/
theorem fiber_comparison_coarsen {Ω C E : Type*} [Fintype Ω] [DecidableEq C] [DecidableEq E]
    (p q : Ω → ℝ) (G : Ω → C) (N : Ω → E)
    (hN : ∀ a b, G a = G b → N a = N b) {K : ℝ}
    (h : ∀ c, fiberIn q univ G c ≤ K * fiberIn p univ G c) (n : E) :
    fiberIn q univ N n ≤ K * fiberIn p univ N n := by
  classical
  let U := (univ.filter (fun a => N a = n)).image G
  have hset : univ.filter (fun a => G a ∈ U) = univ.filter (fun a => N a = n) := by
    ext a
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro ha
      obtain ⟨b, hb, hba⟩ := mem_image.mp ha
      exact (hN a b hba.symm).trans (mem_filter.mp hb).2
    · intro ha
      exact mem_image_of_mem G (mem_filter.mpr ⟨mem_univ a, ha⟩)
  have heq (w : Ω → ℝ) : (∑ c ∈ U, fiberIn w univ G c) = fiberIn w univ N n := by
    rw [sum_fiberIn_values, hset]
    rfl
  rw [← heq q, ← heq p, mul_sum]
  exact sum_le_sum (fun c _ => h c)

end Submission.Obl.br3_affine_block_law_closure_rules
