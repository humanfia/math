import Mathlib
import Submission.Brauer
import Submission.Fusion
import Submission.MinimalCounterexample
import Submission.OddCore
import Submission.WeakZStarConclusion

namespace Submission.Helpers

def involutionCommutators {G : Type*} [Group G] (t : G) : Set G :=
  {x | ∃ g : G, x = g * t * g⁻¹ * t⁻¹}

theorem weaklyClosedIn_involution_commutator_mem_oddCore
    (G : Type) [Group G] [Fintype G]
    (t : G) (ht1 : t ≠ 1) (htinv : t⁻¹ = t)
    (P : Sylow 2 G) (hweak : WeaklyClosedIn t P) :
    ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ oddCore G := by
  have ht2 : t * t = 1 := by
    simpa only [htinv] using mul_inv_cancel t
  exact weaklyClosedIn_involution_commutator_mem_oddCore_public
    G t ht1 ht2 P hweak

theorem isolated_involution_commutator_mem_oddCore
    (G : Type) [Group G] [Fintype G]
    (t : G) (ht1 : t ≠ 1) (htinv : t⁻¹ = t)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t) :
    ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ oddCore G := by
  have ht2 : t * t = 1 := by simpa only [htinv] using mul_inv_cancel t
  obtain ⟨P, htP⟩ := exists_sylow_two_mem t ht1 ht2
  exact weaklyClosedIn_involution_commutator_mem_oddCore G t ht1 htinv P
    (isolated_involution_weaklyClosedIn_sylow t hisolated P htP)

theorem odd_card_normalClosure_involutionCommutators
    (G : Type) [Group G] [Fintype G]
    (t : G) (ht1 : t ≠ 1) (htinv : t⁻¹ = t)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t) :
    Odd (Nat.card (Subgroup.normalClosure (involutionCommutators t))) := by
  have hfusion := isolated_involution_commutator_mem_oddCore G t ht1 htinv hisolated
  have hle : Subgroup.normalClosure (involutionCommutators t) ≤ oddCore G := by
    apply Subgroup.normalClosure_le_normal
    rintro x ⟨g, rfl⟩
    exact hfusion g
  exact Odd.of_dvd_nat (odd_card_oddCore G) (Subgroup.card_dvd_of_le hle)

end Submission.Helpers
