import Mathlib.GroupTheory.Perm.ViaEmbedding
import Submission.Obl.RankRibbonSubmapEuler.Suppression

set_option autoImplicit false

namespace Submission.Obl.RankRibbonSubmapEuler

open Equiv Submission.Lib.RibbonPermutation

/-- Restrict an involutive spherical ribbon map to any invariant set of darts,
using the certified first positive return as the vertex rotation. -/
theorem spherical_firstReturn {D T : Type*} [Fintype D] [Fintype T]
    (α ρ : Perm D) (α' ρ' : Perm T) (e : T ↪ D)
    (hα : Function.Involutive α) (hs : Spherical α ρ)
    (ha : ∀ i, e (α' i) = α (e i))
    (hr : ∀ i, ∃ n : ℕ, e (ρ' i) = (ρ ^ (n + 1)) (e i) ∧
      ∀ j < n, (ρ ^ (j + 1)) (e i) ∉ Set.range e) : Spherical α' ρ' := by
  classical
  have ha' : Function.Involutive α' := by
    intro i
    apply e.injective
    rw [ha, ha, hα]
  let β : Perm D := α'.viaEmbedding e
  have hβ : Function.Involutive β := by
    intro x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hx
      change α'.viaEmbedding e (α'.viaEmbedding e (e i)) = e i
      rw [Perm.viaEmbedding_apply, Perm.viaEmbedding_apply, ha']
    · change α'.viaEmbedding e (α'.viaEmbedding e x) = x
      rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hx,
        Perm.viaEmbedding_apply_of_notMem _ _ _ hx]
  have hsub (x : D) : β x = x ∨ β x = α x := by
    by_cases hx : x ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hx
      exact Or.inr ((Perm.viaEmbedding_apply α' e i).trans (ha i))
    · exact Or.inl (Perm.viaEmbedding_apply_of_notMem α' e x hx)
  have hsβ : Spherical β ρ := spherical_subpairing α β ρ hα hβ hsub hs
  exact spherical_firstReturn_of_fixed_compl β ρ α' ρ' e hsβ
    (fun x hx => Perm.viaEmbedding_apply_of_notMem α' e x hx)
    (fun i => (Perm.viaEmbedding_apply α' e i).symm) hr

end Submission.Obl.RankRibbonSubmapEuler
