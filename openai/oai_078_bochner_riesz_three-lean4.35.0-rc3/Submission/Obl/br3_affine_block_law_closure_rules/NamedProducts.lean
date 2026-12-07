import Submission.Obl.br3_affine_block_law_closure_rules.GroupProducts
import Submission.Obl.br3_affine_block_law_closure_rules.ReferenceSlices

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

/-- Sum a coordinate product using its named reference factors. -/
theorem mass_le_named_product {Ω ι C : Type*} [Fintype Ω] [Fintype ι] [DecidableEq C]
    (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (b : Ω → ι → C)
    (w : ι → C → ℝ) {K : ℝ}
    (hprod : ∀ t, fiberIn p univ b t ≤ K * ∏ i, w i (t i))
    (T : ι → Finset C) (E : Finset Ω)
    (hE : ∀ a ∈ E, 0 < p a → ∀ i, b a i ∈ T i) :
    ∑ a ∈ E, p a ≤ K * ∏ i, ∑ c ∈ T i, w i c := by
  classical
  have hsub : ∑ a ∈ E, p a ≤ ∑ a ∈ univ.filter (fun a => b a ∈ Fintype.piFinset T), p a := by
    calc
      _ = ∑ a ∈ E.filter (fun a => 0 < p a), p a := by
        rw [sum_filter]
        apply sum_congr rfl
        intro a ha
        split_ifs with h
        · rfl
        · exact le_antisymm (not_lt.mp h) (hp a)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
          intro a ha
          obtain ⟨haE, ha⟩ := mem_filter.mp ha
          exact mem_filter.mpr ⟨mem_univ a, Fintype.mem_piFinset.mpr (hE a haE ha)⟩)
        (fun a _ _ => hp a)
  calc
    _ ≤ _ := hsub
    _ = ∑ t ∈ Fintype.piFinset T, fiberIn p univ b t :=
      (sum_fiberIn_values p b (Fintype.piFinset T)).symm
    _ ≤ ∑ t ∈ Fintype.piFinset T, K * ∏ i, w i (t i) := sum_le_sum (fun t _ => hprod t)
    _ = K * ∏ i, ∑ c ∈ T i, w i c := by
      rw [← mul_sum, prod_univ_sum]

/-- Reference weights obtained by smoothing a bounded-ambiguity change
of the middle symbol form a subprobability after a fixed normalization. -/
theorem smoothed_reference_subprob {Ω C E : Type*} [Fintype Ω] [DecidableEq C] [DecidableEq E]
    (μ : Ω → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a, μ a = 1)
    (F : Ω → C) (G : Ω → E) {B : ℝ} (hB : 0 < B)
    (hcard : ∀ c, (((univ.filter (fun a => F a = c)).image G).card : ℝ) ≤ B)
    (S : Finset E) :
    ∑ e ∈ S, (∑ c ∈ univ.image F,
      if ∃ a, F a = c ∧ G a = e then fiberIn μ univ F c else 0) / B ≤ 1 := by
  classical
  rw [← sum_div]
  apply (div_le_one hB).mpr
  rw [sum_comm]
  calc
    _ = ∑ c ∈ univ.image F,
        (((S.filter (fun e => ∃ a, F a = c ∧ G a = e)).card : ℝ) * fiberIn μ univ F c) := by
      apply sum_congr rfl
      intro c hc
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ univ.image F, B * fiberIn μ univ F c := by
      apply sum_le_sum
      intro c hc
      apply mul_le_mul_of_nonneg_right ?_ (fiberIn_nonneg hμ _ _ _)
      apply le_trans ?_ (hcard c)
      exact_mod_cast card_le_card (show S.filter (fun e => ∃ a, F a = c ∧ G a = e) ⊆
          (univ.filter (fun a => F a = c)).image G from by
        intro e he
        obtain ⟨a, haF, haG⟩ := (mem_filter.mp he).2
        exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ a, haF⟩, haG⟩)
    _ ≤ B * 1 := by rw [← mul_sum]; gcongr; exact fiber_reference_subprob μ hμ hμ1 F _
    _ = B := mul_one _

end Submission.Obl.br3_affine_block_law_closure_rules
