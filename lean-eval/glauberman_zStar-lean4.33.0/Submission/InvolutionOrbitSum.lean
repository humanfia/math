import Mathlib

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

local instance involutionOrbitSumDecidableEq {α : Type*} : DecidableEq α :=
  Classical.decEq α
local instance involutionOrbitSumDecidable (P : Prop) : Decidable P :=
  Classical.propDecidable P

theorem sum_eq_fixed_add_one_add_of_involution
    {α V R : Type*} [Fintype α] [AddCommMonoid V] [Semiring R] [Module R V]
    (σ : α → α) (hσ : Function.Involutive σ)
    (T : V →ₗ[R] V) (f : α → V)
    (hf : ∀ a, f (σ a) = T (f a)) :
    ∃ w : V,
      ∑ a, f a =
        ∑ a ∈ Finset.univ.filter (fun a ↦ σ a = a), f a + w + T w := by
  letI : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α)
    (Fintype.equivFin α).injective
  let nonfixed : Finset α := Finset.univ.filter fun a ↦ σ a ≠ a
  let lower : Finset α := nonfixed.filter fun a ↦ a < σ a
  let upper : Finset α := nonfixed.filter fun a ↦ ¬a < σ a
  have hsplitFixed :
      (∑ a ∈ Finset.univ.filter (fun a ↦ σ a = a), f a) +
          ∑ a ∈ nonfixed, f a = ∑ a, f a := by
    simpa [nonfixed] using Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset α) (fun a ↦ σ a = a) f
  have hsplitNonfixed :
      (∑ a ∈ lower, f a) + ∑ a ∈ upper, f a = ∑ a ∈ nonfixed, f a := by
    simpa [lower, upper] using Finset.sum_filter_add_sum_filter_not
      nonfixed (fun a ↦ a < σ a) f
  have hupper : ∑ a ∈ upper, f a = ∑ a ∈ lower, f (σ a) := by
    apply Finset.sum_bij (fun a _ ↦ σ a)
    · intro a ha
      simp only [lower, Finset.mem_filter]
      have ha' := Finset.mem_filter.mp ha
      have hanonfixed := (Finset.mem_filter.mp ha'.1).2
      have hanotlt := ha'.2
      refine ⟨?_, ?_⟩
      · simp only [nonfixed, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hσ]
        exact Ne.symm hanonfixed
      · rw [hσ]
        exact lt_of_le_of_ne (not_lt.mp hanotlt) hanonfixed
    · intro a₁ ha₁ a₂ ha₂ heq
      exact hσ.injective heq
    · intro b hb
      refine ⟨σ b, ?_, hσ b⟩
      simp only [upper, Finset.mem_filter]
      have hb' := Finset.mem_filter.mp hb
      have hbnonfixed := (Finset.mem_filter.mp hb'.1).2
      refine ⟨?_, ?_⟩
      · simp only [nonfixed, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hσ]
        exact Ne.symm hbnonfixed
      · rw [hσ]
        exact not_lt_of_ge (le_of_lt hb'.2)
    · intro a ha
      rw [hσ a]
  refine ⟨∑ a ∈ lower, f a, ?_⟩
  calc
    ∑ a, f a =
        (∑ a ∈ Finset.univ.filter (fun a ↦ σ a = a), f a) +
          ∑ a ∈ nonfixed, f a := hsplitFixed.symm
    _ = (∑ a ∈ Finset.univ.filter (fun a ↦ σ a = a), f a) +
          ((∑ a ∈ lower, f a) + ∑ a ∈ upper, f a) := by
      rw [hsplitNonfixed]
    _ = (∑ a ∈ Finset.univ.filter (fun a ↦ σ a = a), f a) +
          (∑ a ∈ lower, f a) + T (∑ a ∈ lower, f a) := by
      rw [hupper, map_sum]
      simp_rw [hf]
      ac_rfl

end

end Submission
