import Submission.Obl.br3_affine_block_law_closure_rules.TripleBounds

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

noncomputable def refinedMiddleReference {Ω C E : Type*} [Fintype Ω]
    [DecidableEq C] [DecidableEq E] (μ : Ω → ℝ) (F : Ω → C) (G : Ω → E) (B : ℝ) (e : E) : ℝ := by
  classical
  exact (∑ c ∈ univ.image F,
    if ∃ a, F a = c ∧ G a = e then fiberIn μ univ F c else 0) / B

theorem refinedMiddleReference_nonneg {Ω C E : Type*} [Fintype Ω]
    [DecidableEq C] [DecidableEq E] (μ : Ω → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (F : Ω → C) (G : Ω → E) {B : ℝ} (hB : 0 ≤ B) (e : E) :
    0 ≤ refinedMiddleReference μ F G B e := by
  classical
  apply div_nonneg _ hB
  apply sum_nonneg
  intro c hc
  split_ifs
  · exact fiberIn_nonneg hμ _ _ _
  · exact le_rfl

theorem refined_middle_product {Ω C E : Type*} [Fintype Ω]
    [DecidableEq C] [DecidableEq E] (μ p : Ω → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (b : Ω → Fin 3 → C) (G : Ω → E) {K L B : ℝ} (hK : 0 ≤ K) (hB : B ≠ 0)
    (hdom : ∀ a, p a ≤ K * μ a)
    (hprod : ∀ t, fiberIn μ univ b t ≤ L * ∏ i, fiberIn μ univ (fun a => b a i) (t i)) :
    TripleBound p (fun a => b a 0) G (fun a => b a 2)
      (fiberIn μ univ (fun a => b a 0)) (refinedMiddleReference μ (fun a => b a 1) G B)
      (fiberIn μ univ (fun a => b a 2)) (K * L * B) := by
  classical
  intro c e z
  let S := univ.filter (fun a => (b a 0, G a, b a 2) = (c, e, z))
  let T := (univ.image (fun a => b a 1)).filter (fun t => ∃ a, b a 1 = t ∧ G a = e)
  have hmass := mass_le_named_triple μ hμ (fun a => b a 0) (fun a => b a 1) (fun a => b a 2)
    _ _ _ (triple_bound_of_tuple μ b hprod) {c} T {z} S (by
      intro a ha _
      have hh := (mem_filter.mp ha).2
      have h₀ := congrArg (fun t : C × E × C => t.1) hh
      have h₁ := congrArg (fun t : C × E × C => t.2.1) hh
      have h₂ := congrArg (fun t : C × E × C => t.2.2) hh
      exact ⟨by simpa using h₀, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ a), ⟨a, rfl, h₁⟩⟩,
        by simpa using h₂⟩)
  have href : (∑ t ∈ T, fiberIn μ univ (fun a => b a 1) t) =
      B * refinedMiddleReference μ (fun a => b a 1) G B e := by
    simp only [refinedMiddleReference, mul_div_cancel₀ _ hB, T, sum_filter]
  simp only [sum_singleton, href] at hmass
  calc
    _ ≤ K * ∑ a ∈ S, μ a := by
      rw [mul_sum]
      exact sum_le_sum (fun a _ => hdom a)
    _ ≤ K * (L * fiberIn μ univ (fun a => b a 0) c *
        (B * refinedMiddleReference μ (fun a => b a 1) G B e) *
        fiberIn μ univ (fun a => b a 2) z) := mul_le_mul_of_nonneg_left hmass hK
    _ = _ := by ring

end Submission.Obl.br3_affine_block_law_closure_rules
