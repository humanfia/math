import Submission.Obl.RankRibbonVertexPotential.PairRemoval
import Submission.Lib.RibbonPermutation.Bypass

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Submission.Obl.RankRibbonVertexPotential

open Submission.Lib.RibbonPermutation

noncomputable section

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- To contain graph components it suffices to contain the two generator steps. -/
theorem components_le_setoid (α ρ : Equiv.Perm D) (r : Setoid D)
    (ha : ∀ i, r i (α i)) (hr : ∀ i, r i (ρ i)) :
    componentSetoid α ρ ≤ r := by
  intro a b hab
  induction hab with
  | rel a b hab => rcases hab with rfl | rfl; exact ha a; exact hr a
  | refl a => exact r.refl a
  | symm a b h ih => exact r.symm ih
  | trans a b c hab hbc ih₁ ih₂ => exact r.trans ih₁ ih₂

/-- If every edge is a loop at a rotation cycle, graph components are those cycles. -/
theorem components_eq_cycles_of_loop_pairs (α ρ : Equiv.Perm D)
    (hloop : ∀ i, ρ.SameCycle i (α i)) :
    componentSetoid α ρ = Equiv.Perm.SameCycle.setoid ρ := by
  apply le_antisymm
  · exact components_le_setoid α ρ _ hloop
      (fun i => Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl ρ i))
  · intro a b hab
    exact sameCycle_right_component α ρ hab

/-- Contracting a nonloop edge merges its two vertex cycles without changing components. -/
theorem components_contract_pair (α ρ : Equiv.Perm D)
    (hα : ∀ i, α (α i) = i) (x : D) (hxy : ¬ ρ.SameCycle x (α x)) :
    componentSetoid (removePair α x) (Equiv.swap x (α x) * ρ) =
      componentSetoid α ρ := by
  let β := removePair α x
  let σ := Equiv.swap x (α x) * ρ
  let R := componentSetoid α ρ
  let S := componentSetoid β σ
  have hr_swap (i : D) : R i (Equiv.swap x (α x) i) := by
    by_cases hix : i = x
    · subst i
      simpa [R] using component_left α ρ x
    by_cases hiy : i = α x
    · subst i
      simpa [R, hα] using component_left α ρ (α x)
    rw [Equiv.swap_apply_of_ne_of_ne hix hiy]
  have hnew : S ≤ R := by
    apply components_le_setoid β σ R
    · intro i
      exact R.trans (component_left α ρ i) (hr_swap (α i))
    · intro i
      exact R.trans (component_right α ρ i) (hr_swap (ρ i))
  have hjoin : σ.SameCycle x (α x) :=
    Submission.Lib.PermutationPotentials.CycleSwaps.sameCycle_swap_mul_of_not_sameCycle
      ρ x (α x) hxy
  have hsxy : S x (α x) := sameCycle_right_component β σ hjoin
  have hs_swap (i : D) : S i (Equiv.swap x (α x) i) := by
    by_cases hix : i = x
    · subst i
      simpa using hsxy
    by_cases hiy : i = α x
    · subst i
      simpa using S.symm hsxy
    rw [Equiv.swap_apply_of_ne_of_ne hix hiy]
  have hαrecover : Equiv.swap x (α x) * β = α := by
    dsimp only [β, removePair]
    simp
  have hρrecover : Equiv.swap x (α x) * σ = ρ := by
    dsimp only [σ]
    simp
  have hold : R ≤ S := by
    apply components_le_setoid α ρ S
    · intro i
      have h := S.trans (component_left β σ i) (hs_swap (β i))
      simpa only [← Equiv.Perm.mul_apply, hαrecover] using h
    · intro i
      have h := S.trans (component_right β σ i) (hs_swap (σ i))
      simpa only [← Equiv.Perm.mul_apply, hρrecover] using h
  exact le_antisymm hnew hold

end
end Submission.Obl.RankRibbonVertexPotential
