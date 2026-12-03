import Submission.Obl.br3_affine_block_law_closure_rules.NamedProducts

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

/-- A three-coordinate bound with explicit, possibly distinct reference
populations. -/
def TripleBound {Ω C E Z : Type*} [Fintype Ω] [DecidableEq C] [DecidableEq E] [DecidableEq Z]
    (p : Ω → ℝ) (F : Ω → C) (G : Ω → E) (H : Ω → Z)
    (w : C → ℝ) (v : E → ℝ) (u : Z → ℝ) (K : ℝ) : Prop :=
  ∀ c e z, fiberIn p univ (fun a => (F a, G a, H a)) (c, e, z) ≤ K * w c * v e * u z

theorem mass_le_named_triple {Ω C E Z : Type*} [Fintype Ω]
    [DecidableEq C] [DecidableEq E] [DecidableEq Z]
    (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (F : Ω → C) (G : Ω → E) (H : Ω → Z)
    (w : C → ℝ) (v : E → ℝ) (u : Z → ℝ) {K : ℝ}
    (hprod : TripleBound p F G H w v u K) (T₀ : Finset C) (T₁ : Finset E) (T₂ : Finset Z)
    (S : Finset Ω) (hS : ∀ a ∈ S, 0 < p a → F a ∈ T₀ ∧ G a ∈ T₁ ∧ H a ∈ T₂) :
    ∑ a ∈ S, p a ≤ K * (∑ c ∈ T₀, w c) * (∑ e ∈ T₁, v e) * (∑ z ∈ T₂, u z) := by
  classical
  let T := T₀ ×ˢ (T₁ ×ˢ T₂)
  calc
    _ = ∑ a ∈ S.filter (fun a => 0 < p a), p a := by
      rw [sum_filter]
      apply sum_congr rfl
      intro a _
      split_ifs with ha
      · rfl
      · exact le_antisymm (not_lt.mp ha) (hp a)
    _ ≤ ∑ a ∈ univ.filter (fun a => (F a, G a, H a) ∈ T), p a :=
      sum_le_sum_of_subset_of_nonneg (by
        intro a ha
        obtain ⟨haS, ha⟩ := mem_filter.mp ha
        obtain ⟨h₀, h₁, h₂⟩ := hS a haS ha
        exact mem_filter.mpr ⟨mem_univ a, mem_product.mpr ⟨h₀, mem_product.mpr ⟨h₁, h₂⟩⟩⟩)
        (fun a _ _ => hp a)
    _ = ∑ t ∈ T, fiberIn p univ (fun a => (F a, G a, H a)) t :=
      (sum_fiberIn_values p _ T).symm
    _ ≤ ∑ t ∈ T, K * w t.1 * v t.2.1 * u t.2.2 := sum_le_sum (fun t _ => hprod _ _ _)
    _ = _ := by
      simp only [T, sum_product, ← mul_sum, ← sum_mul]

/-- The frozen tuple convention and the ordinary triple convention agree. -/
theorem triple_bound_of_tuple {Ω C : Type*} [Fintype Ω] [DecidableEq C]
    (p : Ω → ℝ) (b : Ω → Fin 3 → C) {K : ℝ}
    (h : ∀ t, fiberIn p univ b t ≤ K * ∏ i, fiberIn p univ (fun a => b a i) (t i)) :
    TripleBound p (fun a => b a 0) (fun a => b a 1) (fun a => b a 2)
      (fiberIn p univ (fun a => b a 0)) (fiberIn p univ (fun a => b a 1))
      (fiberIn p univ (fun a => b a 2)) K := by
  intro c e z
  have hh := h ![c, e, z]
  rw [Fin.prod_univ_three] at hh
  have he : univ.filter (fun a => b a = ![c, e, z]) =
      univ.filter (fun a => (b a 0, b a 1, b a 2) = (c, e, z)) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
    · intro ⟨h₀, h₁, h₂⟩
      funext i
      fin_cases i <;> assumption
  have he' : fiberIn p univ b ![c, e, z] =
      fiberIn p univ (fun a => (b a 0, b a 1, b a 2)) (c, e, z) := by
    unfold fiberIn
    rw [he]
  rw [he'] at hh
  change fiberIn p univ (fun a => (b a 0, b a 1, b a 2)) (c, e, z) ≤
    K * (fiberIn p univ (fun a => b a 0) c *
      fiberIn p univ (fun a => b a 1) e * fiberIn p univ (fun a => b a 2) z) at hh
  nlinarith only [hh]

end Submission.Obl.br3_affine_block_law_closure_rules
