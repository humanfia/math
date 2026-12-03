import Submission.Obl.RankRibbonVertexPotential.VertexContraction

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Submission.Obl.RankRibbonVertexPotential

open Submission.Lib.PermutationPotentials

noncomputable section

variable {D H : Type*} [Fintype D] [DecidableEq D] [Group H]

/-- When one dart is the only possible nonunit label on a cycle, its label is the product. -/
theorem orbitProduct_single (ρ : Equiv.Perm D) (a : D → H) (x : D)
    (hone : ∀ i, ρ.SameCycle x i → i ≠ x → a i = 1) :
    orbitProduct ρ a x (Function.minimalPeriod ρ x) = a x := by
  have hp : 0 < Function.minimalPeriod ρ x :=
    Function.minimalPeriod_pos_of_mem_periodicPts (ρ.injective.mem_periodicPts x)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [hm]
  have htail : ((List.range m).map (fun j => a ((ρ ^ (j + 1)) x))).prod = 1 := by
    apply List.prod_eq_one
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    apply hone _
    · exact ⟨(j + 1 : ℕ), by simp only [zpow_natCast]⟩
    · intro he
      have hperiod : Function.IsPeriodicPt ρ (j + 1) x := by
        simpa only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow] using he
      have hlt : j + 1 < Function.minimalPeriod ρ x := by
        have := List.mem_range.mp hj
        omega
      have := hperiod.eq_zero_of_lt_minimalPeriod hlt
      omega
  simp only [orbitProduct, List.range_succ_eq_map, List.map_cons, List.map_map,
    Function.comp_def, List.prod_cons, pow_zero, Equiv.Perm.one_apply, Nat.succ_eq_add_one,
    htail, mul_one]

/-- The null old vertex equation recovers the edge that was contracted. -/
theorem recover_contracted_edge (α ρ : Equiv.Perm D) (z u : D → H) (x : D)
    (hxy : ¬ ρ.SameCycle x (α x))
    (huf : ∀ i, u ((α * ρ) i) = u i)
    (he : ∀ i, i ≠ x → i ≠ α x → u (α i) * z i = u i)
    (hvertex : orbitProduct ρ z x (Function.minimalPeriod ρ x) = 1) :
    u (α x) * z x = u x := by
  let a : D → H := fun i => u (α i) * z i * (u i)⁻¹
  have hstep (i : D) : u (α (ρ i)) = u i := huf i
  have ha : orbitProduct ρ a x (Function.minimalPeriod ρ x) = 1 := by
    have h := cycleProduct_gauge ρ z (fun i => u (α i)) x
    simpa only [a, hstep, hvertex, mul_one, mul_inv_cancel] using h
  have hsingle : orbitProduct ρ a x (Function.minimalPeriod ρ x) = a x := by
    apply orbitProduct_single
    intro i hci hix
    have hiy : i ≠ α x := by
      intro hi
      apply hxy
      simpa only [hi] using hci
    dsimp only [a]
    rw [he i hix hiy, mul_inv_cancel]
  rw [hsingle] at ha
  exact mul_inv_eq_one.mp ha

end
end Submission.Obl.RankRibbonVertexPotential
