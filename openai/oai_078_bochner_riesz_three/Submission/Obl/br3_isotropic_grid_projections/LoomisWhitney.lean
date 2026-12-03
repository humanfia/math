import Mathlib

/-!
# Discrete Loomis–Whitney inequality

For a finite set `S` in a triple product `α × β × γ`,
`|S|^2 ≤ |π₁₂ S| * |π₁₃ S| * |π₂₃ S|`.

Proof: for each first coordinate `a`, the fibre `S_a` injects both into
`(π₁₂ S)_a × (π₁₃ S)_a` and into `π₂₃ S`, so `|S_a|^2 ≤ |(π₁₂ S)_a| * (|(π₁₃ S)_a| * |π₂₃ S|)`;
summing with Cauchy–Schwarz (`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`) gives the claim.
-/

namespace Submission.Obl.br3_isotropic_grid_projections

open Finset

/-- Discrete Loomis–Whitney inequality in `ℕ`. -/
theorem loomis_whitney_nat {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (S : Finset (α × β × γ)) :
    S.card ^ 2 ≤ (S.image fun p => (p.1, p.2.1)).card * (S.image fun p => (p.1, p.2.2)).card *
      (S.image fun p => p.2).card := by
  set A := S.image fun p => (p.1, p.2.1) with hAdef
  set B := S.image fun p => (p.1, p.2.2) with hBdef
  set Z := S.image fun p => p.2 with hZdef
  set T := S.image Prod.fst with hTdef
  have hS : S.card = ∑ a ∈ T, (S.filter fun p => p.1 = a).card := card_eq_sum_card_image _ _
  have hA : A.card = ∑ a ∈ T, (A.filter fun q => q.1 = a).card := by
    apply card_eq_sum_card_fiberwise
    intro q hq
    rw [mem_coe, hAdef, mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact mem_coe.2 (mem_image_of_mem _ hp)
  have hB : B.card = ∑ a ∈ T, (B.filter fun q => q.1 = a).card := by
    apply card_eq_sum_card_fiberwise
    intro q hq
    rw [mem_coe, hBdef, mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact mem_coe.2 (mem_image_of_mem _ hp)
  rw [hS, hA, hB, mul_assoc, Finset.sum_mul T (fun a => (B.filter fun q => q.1 = a).card) Z.card]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intros; positivity
  · intros; positivity
  · intro a _
    have h1 : (S.filter fun p => p.1 = a).card ≤
        (A.filter fun q => q.1 = a).card * (B.filter fun q => q.1 = a).card := by
      rw [← card_product]
      apply card_le_card_of_injOn (fun p => ((p.1, p.2.1), (p.1, p.2.2)))
      · intro p hp
        rw [coe_filter, Set.mem_ofPred_eq] at hp
        rw [mem_coe, mem_product, mem_filter, mem_filter]
        exact ⟨⟨mem_image_of_mem _ hp.1, hp.2⟩, ⟨mem_image_of_mem _ hp.1, hp.2⟩⟩
      · rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨h1, h2⟩, -, h3⟩ := h
        subst h1 h2 h3
        rfl
    have h2 : (S.filter fun p => p.1 = a).card ≤ Z.card := by
      apply card_le_card_of_injOn (fun p => p.2)
      · intro p hp
        rw [coe_filter, Set.mem_ofPred_eq] at hp
        exact mem_coe.2 (mem_image_of_mem _ hp.1)
      · rintro ⟨a1, b1, c1⟩ hp1 ⟨a2, b2, c2⟩ hp2 h
        rw [coe_filter, Set.mem_ofPred_eq] at hp1 hp2
        simp only at hp1 hp2 h
        rw [hp1.2, hp2.2, h]
    calc (S.filter fun p => p.1 = a).card ^ 2
        = (S.filter fun p => p.1 = a).card * (S.filter fun p => p.1 = a).card := sq _
      _ ≤ ((A.filter fun q => q.1 = a).card * (B.filter fun q => q.1 = a).card) * Z.card :=
          Nat.mul_le_mul h1 h2
      _ = (A.filter fun q => q.1 = a).card * ((B.filter fun q => q.1 = a).card * Z.card) := by
          ring

/-- Discrete Loomis–Whitney inequality, cast to `ℝ`. -/
theorem loomis_whitney {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (S : Finset (α × β × γ)) :
    (S.card : ℝ) ^ 2 ≤ ((S.image fun p => (p.1, p.2.1)).card : ℝ) *
      ((S.image fun p => (p.1, p.2.2)).card : ℝ) * ((S.image fun p => p.2).card : ℝ) := by
  exact_mod_cast loomis_whitney_nat S

end Submission.Obl.br3_isotropic_grid_projections
