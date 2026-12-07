import Submission.Obl.RankRibbonVertexPotential.MaximalPotential
import Submission.Lib.PermutationPotentials

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Submission.Obl.RankRibbonVertexPotential

open Submission.Lib.PermutationPotentials

noncomputable section

variable {D H : Type*} [Fintype D] [DecidableEq D] [Group H]

/-- Null vertex products survive a contraction of a nonloop edge. -/
theorem exists_vertexPotential_contract_pair (α ρ : Equiv.Perm D) (z : D → H)
    (hz : ∀ i, z (α i) = (z i)⁻¹) (x : D) (hxy : ¬ ρ.SameCycle x (α x))
    (hvertex : ∀ i, orbitProduct ρ z i (Function.minimalPeriod ρ i) = 1) :
    ∃ t : D → H, ∀ i,
      t ((Equiv.swap x (α x) * ρ) i) = t i * clearPair α z x i := by
  classical
  obtain ⟨t, ht⟩ := exists_facePotential ρ z hvertex
  let u : D → H := fun i => t (ρ i)
  have hu (i : D) : u (ρ i) = u i * z (ρ i) := ht (ρ i)
  let σ := Equiv.swap x (α x) * ρ
  let c : H := u x * (z x)⁻¹ * (u (α x))⁻¹
  let v : D → H := fun i => if ρ.SameCycle i (α x) then c * u i else u i
  have hvx : v x = u x := by simp [v, hxy]
  have hvy : v (α x) = c * u (α x) := by
    dsimp only [v]
    rw [if_pos (Equiv.Perm.SameCycle.refl ρ (α x))]
  have hcyc (i : D) : ρ.SameCycle i (ρ i) :=
    Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl ρ i)
  have hv (i : D) : v (σ i) = v i * clearPair α z x (σ i) := by
    by_cases hix : ρ i = x
    · have hi : ¬ ρ.SameCycle i (α x) := by
        intro hi
        apply hxy
        simpa only [hix] using (hcyc i).symm.trans hi
      have hsig : σ i = α x := by simp [σ, Equiv.Perm.mul_apply, hix]
      rw [hsig, hvy, clearPair_pair]
      simp only [v, if_neg hi, mul_one]
      have hui : u x = u i * z x := by simpa only [hix] using hu i
      dsimp only [c]
      rw [hui]
      group
    by_cases hiy : ρ i = α x
    · have hi : ρ.SameCycle i (α x) := hiy ▸ hcyc i
      have hsig : σ i = x := by simp [σ, Equiv.Perm.mul_apply, hiy]
      rw [hsig, hvx, clearPair_self]
      simp only [v, if_pos hi, mul_one]
      have hui : u (α x) = u i * (z x)⁻¹ := by
        simpa only [hiy, hz] using hu i
      dsimp only [c]
      rw [hui]
      group
    have hsig : σ i = ρ i := by
      exact Equiv.swap_apply_of_ne_of_ne hix hiy
    have hp : ρ.SameCycle (ρ i) (α x) ↔ ρ.SameCycle i (α x) := by
      exact ⟨fun hi => (hcyc i).trans hi, fun hi => (hcyc i).symm.trans hi⟩
    rw [hsig, clearPair_of_ne α z x (ρ i) hix hiy]
    dsimp only [v]
    simp only [hp, hu]
    split_ifs <;> simp only [mul_assoc]
  refine ⟨fun i => v (σ.symm i), fun i => ?_⟩
  change v (σ.symm (σ i)) = v (σ.symm i) * clearPair α z x i
  have hi := hv (σ.symm i)
  simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using hi

/-- A multiplicative potential makes every full orbit product trivial. -/
theorem cycle_product_eq_one_of_potential (ρ : Equiv.Perm D) (z t : D → H)
    (ht : ∀ i, t (ρ i) = t i * z i) (i : D) :
    orbitProduct ρ z i (Function.minimalPeriod ρ i) = 1 := by
  have hz : (fun j => (t j)⁻¹ * (1 : H) * ((t (ρ j))⁻¹)⁻¹) = z := by
    funext j
    simp [ht]
  have h := cycleProduct_gauge ρ (fun _ => (1 : H)) (fun j => (t j)⁻¹) i
  rw [hz] at h
  simpa [orbitProduct] using h

 theorem vertex_products_contract_pair (α ρ : Equiv.Perm D) (z : D → H)
    (hz : ∀ i, z (α i) = (z i)⁻¹) (x : D) (hxy : ¬ ρ.SameCycle x (α x))
    (hvertex : ∀ i, orbitProduct ρ z i (Function.minimalPeriod ρ i) = 1) :
    ∀ i, orbitProduct (Equiv.swap x (α x) * ρ) (clearPair α z x) i
      (Function.minimalPeriod (Equiv.swap x (α x) * ρ) i) = 1 := by
  obtain ⟨t, ht⟩ := exists_vertexPotential_contract_pair α ρ z hz x hxy hvertex
  exact cycle_product_eq_one_of_potential _ _ t ht

end
end Submission.Obl.RankRibbonVertexPotential
