import Submission.Obl.FixedPriceConstruction.Alternating
import Submission.Obl.FixedPriceConstruction.Height

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.FixedPriceConstruction

theorem stableLetter_centralizes {A : Type*} [Group A] (J : Subgroup A)
    (h : Amalgam J) (hh : h ∈ edgeGroup J) : Commute (stableLetter J) h := by
  obtain ⟨j, hj, rfl⟩ := hh
  exact stableLetter_commute J ⟨j, hj⟩

/-- The algebraic part of Lemmas 2.1 and 2.2, with the height data used in Proposition 2.4. -/
theorem exists_amalgam_with_height (u : Fin 100 → Ambient)
    (hu : u = fun i => if i = 0 then 1 else FreeGroup.of i) (J : Subgroup Ambient)
    (hJ : J = Subgroup.closure (Set.range (Fin.lastCases (u 99 * FreeGroup.of 0)
      (fun i : Fin 99 => (FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ)))) :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (ι : Ambient →* Γ)
      (t : Γ) (L H B : Subgroup Γ) (χ : Γ →* Multiplicative ℤ),
      L = ι.range ∧ H = J.map ι ∧ B = Subgroup.closure (Set.insert t (H : Set Γ)) ∧
      Group.FG Γ ∧ Function.Injective ι ∧ Infinite H ∧ L ⊓ B = H ∧
      Subgroup.closure ((L : Set Γ) ∪ (B : Set Γ)) = ⊤ ∧
      (∀ l : List Γ, 2 ≤ l.length →
        (∀ z ∈ l, z ∉ H ∧ (z ∈ L ∨ z ∈ B)) →
        l.IsChain (fun x y => (x ∈ L ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ L)) →
        l.prod ∉ L ∧ l.prod ∉ B) ∧
      Function.Injective (fun n : ℤ => t ^ n) ∧
      (∀ h ∈ H, Commute t h) ∧
      Subgroup.closure (Set.insert (ι (FreeGroup.of 0)) (B : Set Γ)) = ⊤ ∧
      χ (ι (FreeGroup.of 0)) = Multiplicative.ofAdd 1 ∧
      (∀ i : Fin 100, χ (ι (u i)) = Multiplicative.ofAdd (i : ℤ)) ∧ χ t = 1 := by
  refine ⟨Amalgam J, inferInstance, inferInstance, iota J, stableLetter J,
    leftFactor J, edgeGroup J, rightFactor J, extendHeight J ambientHeight,
    rfl, rfl, rightFactor_eq_closure J, amalgam_fg J, iota_injective J,
    edgeGroup_infinite u hu J hJ, factor_intersection J, factors_generate J,
    alternating_prod_not_mem J, stableLetter_zpow_injective J,
    stableLetter_centralizes J, a_rightFactor_generate u hu J hJ, ?_, ?_,
    extendHeight_stableLetter J ambientHeight⟩
  · rw [extendHeight_iota, ambientHeight_a]
  · intro i
    rw [extendHeight_iota, ambientHeight_u u hu]

end Submission.Obl.FixedPriceConstruction
