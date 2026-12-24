import Submission.Obl.RankRibbonVertexPotential.ContractionComponents
import Submission.Obl.RankRibbonVertexPotential.RecoverEdge

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Submission.Obl.RankRibbonVertexPotential

open Submission.Lib.PermutationPotentials
open Submission.Lib.RibbonPermutation

noncomputable section

variable {D H : Type*} [Fintype D] [DecidableEq D] [Group H]

abbrev componentCount (α ρ : Equiv.Perm D) : ℕ := Nat.card (Components α ρ)

/-- In genus zero, inverse edge labels and null vertex words admit a face potential.
Fixed darts are permitted and have unit labels. -/
theorem exists_spherical_potential (α ρ : Equiv.Perm D) (z : D → H)
    (hα : ∀ i, α (α i) = i) (hz : ∀ i, z (α i) = (z i)⁻¹)
    (hfix : ∀ i, α i = i → z i = 1)
    (hvertex : ∀ i, orbitProduct ρ z i (Function.minimalPeriod ρ i) = 1)
    (hplan : 2 * cycleCount ρ + 2 * cycleCount (α * ρ) =
      α.support.card + 4 * componentCount α ρ) :
    ∃ u : D → H, (∀ i, u ((α * ρ) i) = u i) ∧
      ∀ i, u (α i) * z i = u i := by
  classical
  generalize he : α.support.card = e
  induction e using Nat.strong_induction_on generalizing α ρ z with
  | ind e ih =>
    by_cases hloop : ∀ x, ρ.SameCycle x (α x)
    · have hc : componentCount α ρ = cycleCount ρ := by
        unfold componentCount Components
        rw [components_eq_cycles_of_loop_pairs α ρ hloop]
      have hmax : 2 * cycleCount (α * ρ) = 2 * cycleCount ρ + α.support.card := by
        omega
      exact exists_potential_of_maximal α ρ z hα hz hfix hmax
    push Not at hloop
    obtain ⟨x, hxy⟩ := hloop
    have hx : α x ≠ x := by
      intro hx
      apply hxy
      rw [hx]
    let β := removePair α x
    let σ := Equiv.swap x (α x) * ρ
    let w := clearPair α z x
    have hβ : ∀ i, β (β i) = i := removePair_involutive α hα x
    have hf : β * σ = α * ρ := removePair_mul_swapped_rotation α ρ hα x
    have hs := removePair_support_card α hα x hx
    change β.support.card + 2 = α.support.card at hs
    have hc := Submission.Lib.PermutationPotentials.CycleSwaps.card_cycles_swap_mul_of_not_sameCycle
      ρ x (α x) hxy
    change cycleCount σ + 1 = cycleCount ρ at hc
    have hcomp : componentCount β σ = componentCount α ρ := by
      unfold componentCount Components
      exact congrArg (fun r : Setoid D => Nat.card (Quotient r))
        (components_contract_pair α ρ hα x hxy)
    have hplan' : 2 * cycleCount σ + 2 * cycleCount (β * σ) =
        β.support.card + 4 * componentCount β σ := by
      rw [hf]
      omega
    have hlt : β.support.card < e := by omega
    obtain ⟨u, huf, hue⟩ := ih β.support.card hlt β σ w hβ
      (clearPair_inverse α z hα hz x) (clearPair_fixed α z hα hfix x)
      (vertex_products_contract_pair α ρ z hz x hxy hvertex) hplan' rfl
    rw [hf] at huf
    have heq : ∀ i, i ≠ x → i ≠ α x → u (α i) * z i = u i := by
      intro i hix hiy
      have hi := hue i
      change u (removePair α x i) * clearPair α z x i = u i at hi
      rwa [removePair_apply_of_ne α hα x i hix hiy, clearPair_of_ne α z x i hix hiy] at hi
    have hex : u (α x) * z x = u x :=
      recover_contracted_edge α ρ z u x hxy huf heq (hvertex x)
    refine ⟨u, huf, fun i => ?_⟩
    by_cases hix : i = x
    · exact hix ▸ hex
    by_cases hiy : i = α x
    · subst i
      rw [hα, hz, ← hex]
      group
    exact heq i hix hiy

/-- Corner transport in the orientation used by the coefficient-gap extraction. -/
theorem exists_corner_transport_of_euler (α ρ : Equiv.Perm D) (z : D → H)
    (hα : ∀ i, α (α i) = i) (hz : ∀ i, z (α i) = (z i)⁻¹)
    (hfix : ∀ i, α i = i → z i = 1)
    (hvertex : ∀ i, orbitProduct ρ z i (Function.minimalPeriod ρ i) = 1)
    (hplan : 2 * cycleCount ρ + 2 * cycleCount (α * ρ) =
      α.support.card + 4 * componentCount α ρ) :
    ∃ t : D → H, ∀ i, t (ρ i) = t i * z i ∧ t (ρ i) = t (α i) := by
  obtain ⟨u, huf, hue⟩ := exists_spherical_potential α ρ z hα hz hfix hvertex hplan
  refine ⟨fun i => u (α i), fun i => ⟨?_, ?_⟩⟩
  · exact (huf i).trans (hue i).symm
  · simpa only [hα, Equiv.Perm.mul_apply] using huf i

end
end Submission.Obl.RankRibbonVertexPotential
