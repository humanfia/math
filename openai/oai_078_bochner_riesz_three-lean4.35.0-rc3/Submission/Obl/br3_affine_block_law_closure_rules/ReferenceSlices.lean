import Submission.Obl.br3_affine_block_law_closure_rules.GroupProducts

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

/-- A normalized current population has a positive observation fiber at
least as heavy as a prescribed subprobability reference on its values. -/
theorem exists_subprob_heavy_fiber {Ω C : Type*} [Fintype Ω] [DecidableEq C]
    (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (F : Ω → C)
    (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) (hw1 : ∀ B : Finset C, ∑ c ∈ B, w c ≤ 1) :
    ∃ a, 0 < p a ∧ w (F a) ≤ fiberIn p univ F (F a) := by
  classical
  let B := univ.image F
  have hsum : (∑ c ∈ B, fiberIn p univ F c) = 1 := by
    rw [sum_fiberIn_values]
    have heq : univ.filter (fun a => F a ∈ B) = univ :=
      filter_true_of_mem (fun a _ => mem_image_of_mem F (mem_univ a))
    rw [heq, hp1]
  have hex : ∃ c ∈ B, 0 < fiberIn p univ F c ∧ w c ≤ fiberIn p univ F c := by
    by_contra! hn
    have hle (c : C) (hc : c ∈ B) : fiberIn p univ F c ≤ w c := by
      by_cases hpos : 0 < fiberIn p univ F c
      · exact (hn c hc hpos).le
      · exact (not_lt.mp hpos).trans (hw c)
    have hpos : 0 < ∑ c ∈ B, fiberIn p univ F c := by rw [hsum]; norm_num
    obtain ⟨c, hc, hpc⟩ := (sum_pos_iff_of_nonneg (fun c _ => fiberIn_nonneg hp _ _ _)).mp hpos
    have hlt := sum_lt_sum hle ⟨c, hc, hn c hc hpc⟩
    have hbound := hw1 B
    rw [hsum] at hlt
    linarith
  obtain ⟨c, hc, hpos, hheavy⟩ := hex
  obtain ⟨a, ha, hpa⟩ := (sum_pos_iff_of_nonneg (fun a _ => hp a)).mp hpos
  have hFa := (mem_filter.mp ha).2
  exact ⟨a, hpa, by simpa only [hFa] using hheavy⟩

theorem fiber_reference_subprob {Ω C : Type*} [Fintype Ω] [DecidableEq C]
    (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (F : Ω → C) (B : Finset C) :
    ∑ c ∈ B, fiberIn p univ F c ≤ 1 := by
  rw [sum_fiberIn_values, ← hp1]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => hp a)

theorem product_reference_subprob {C E : Type*} [DecidableEq C] [DecidableEq E]
    (w : C → ℝ) (v : E → ℝ) (hw : ∀ c, 0 ≤ w c) (hv : ∀ e, 0 ≤ v e)
    (hw1 : ∀ B : Finset C, ∑ c ∈ B, w c ≤ 1)
    (hv1 : ∀ B : Finset E, ∑ e ∈ B, v e ≤ 1) (T : Finset (C × E)) :
    ∑ z ∈ T, w z.1 * v z.2 ≤ 1 := by
  classical
  have hsub : T ⊆ T.image Prod.fst ×ˢ T.image Prod.snd := by
    intro z hz
    exact mem_product.mpr ⟨mem_image_of_mem Prod.fst hz, mem_image_of_mem Prod.snd hz⟩
  calc
    _ ≤ ∑ z ∈ T.image Prod.fst ×ˢ T.image Prod.snd, w z.1 * v z.2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => mul_nonneg (hw z.1) (hv z.2))
    _ = (∑ c ∈ T.image Prod.fst, w c) * (∑ e ∈ T.image Prod.snd, v e) := by
      rw [sum_product]
      simp only [← mul_sum, ← sum_mul]
    _ ≤ 1 * 1 := mul_le_mul (hw1 _) (hv1 _) (sum_nonneg (fun e _ => hv e)) zero_le_one
    _ = 1 := one_mul _

/-- Select a slice against the PRODUCT of two original reference
marginals. There is no charge for the number of occupied slice values. -/
theorem exists_product_heavy_slice {Ω C E : Type*} [Fintype Ω] [DecidableEq C] [DecidableEq E]
    (p μ ν : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a)
    (hp1 : ∑ a, p a = 1) (hμ1 : ∑ a, μ a = 1) (hν1 : ∑ a, ν a = 1)
    (F : Ω → C) (G : Ω → E) :
    ∃ a, 0 < p a ∧ fiberIn μ univ F (F a) * fiberIn ν univ G (G a) ≤
      fiberIn p univ (fun a => (F a, G a)) (F a, G a) := by
  exact exists_subprob_heavy_fiber p hp hp1 (fun a => (F a, G a))
    (fun z => fiberIn μ univ F z.1 * fiberIn ν univ G z.2)
    (fun z => mul_nonneg (fiberIn_nonneg hμ _ _ _) (fiberIn_nonneg hν _ _ _))
    (product_reference_subprob _ _ (fun _ => fiberIn_nonneg hμ _ _ _)
      (fun _ => fiberIn_nonneg hν _ _ _) (fiber_reference_subprob μ hμ hμ1 F)
      (fiber_reference_subprob ν hν hν1 G))

end Submission.Obl.br3_affine_block_law_closure_rules
