import Mathlib
import Submission.Helpers

namespace Submission

theorem glauberman_zStar (G : Type) [Group G] [Fintype G]
    (t : G) (ht1 : t ≠ 1) (ht2 : t * t = 1)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t) :
    ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧
      ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N := by
  have htinv : t⁻¹ = t := (eq_inv_of_mul_eq_one_left ht2).symm
  let N : Subgroup G :=
    Subgroup.normalClosure (Helpers.involutionCommutators t)
  have hnormal : N.Normal := by
    dsimp only [N]
    infer_instance
  have hodd : Odd (Nat.card N) := by
    exact Helpers.odd_card_normalClosure_involutionCommutators G t ht1 htinv hisolated
  have hcommutators : ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N := by
    intro g
    exact Subgroup.subset_normalClosure ⟨g, rfl⟩
  exact ⟨N, hnormal, hodd, hcommutators⟩

end Submission
