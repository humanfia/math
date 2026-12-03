module

public import Mathlib
import all Submission.Seed.HSPort.hs_newman.RelativeChains
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1

namespace Submission.Obl.hs304_as_sphere_homology_detection

open CategoryTheory Mathoverflow1973
open SingularMayerVietoris

noncomputable section

abbrev chainComplex (X : Type) [TopologicalSpace X] := FirstHurewicz.singularComplex X

abbrev Chains (X : Type) [TopologicalSpace X] (n : ℕ) := FirstHurewicz.Chains X n

abbrev chainSimplex (X : Type) [TopologicalSpace X] (n : ℕ) := FirstHurewicz.simplexChain X n

abbrev mapChain {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) := FirstHurewicz.inducedChain f n

abbrev boundary (X : Type) [TopologicalSpace X] (n : ℕ) :
    Chains X (n + 1) →ₗ[ℤ] Chains X n := ((chainComplex X).d (n + 1) n).hom

abbrev supported {X : Type} [TopologicalSpace X] (U : Set X) (n : ℕ) :=
  supportedChainSubmodule U n

theorem supported_mono {X : Type} [TopologicalSpace X] {U V : Set X} (hUV : U ⊆ V) (n : ℕ) :
    supported U n ≤ supported V n := by
  simpa only [Submission.Seed.HSPort.hs_newman.Relative.chainSupport_eq] using
    Submission.Seed.HSPort.hs_newman.Relative.chainSupport_mono hUV n

/-- A rational functional on homology extends to a singular cocycle. -/
theorem exists_cocycle_extension (K : ChainComplex (ModuleCat ℤ) ℕ) (d : ℕ)
    (φ : K.homology d →ₗ[ℤ] ℚ) :
    ∃ F : K.X d →ₗ[ℤ] ℚ,
      (∀ z : ModuleHomology.Cycle K d,
        F z.val = φ (ModuleHomology.cycleClass K d z)) ∧
      ∀ b : K.X (d + 1), F ((K.d (d + 1) d).hom b) = 0 := by
  obtain ⟨F, hF⟩ := (Module.Baer.of_divisible ℚ).extension_property
    (ModuleHomology.Cycle K d).subtype Subtype.val_injective
    (φ.comp (ModuleHomology.cycleClass K d))
  refine ⟨F, ?_, ?_⟩
  · intro z
    exact LinearMap.congr_fun hF z
  · intro b
    have hb := LinearMap.congr_fun hF (ModuleHomology.boundaryCycle K d b)
    change F ((K.d (d + 1) d).hom b) =
      φ (ModuleHomology.cycleClass K d (ModuleHomology.boundaryCycle K d b)) at hb
    have hz : ModuleHomology.cycleClass K d (ModuleHomology.boundaryCycle K d b) = 0 :=
      (ModuleHomology.cycleClass_eq_zero_iff K d _).mpr ⟨b, rfl⟩
    simpa only [hz, map_zero] using hb

/-- Positive-dimensional cycles supported in a contractible subspace bound there. -/
theorem supported_cycle_bounds {X : Type} [TopologicalSpace X] (U : Set X)
    [ContractibleSpace U] (n : ℕ) (hn : n ≠ 0) (c : Chains X n)
    (hc : c ∈ supported U n) (hcycle : ((chainComplex X).d n (n - 1)).hom c = 0) :
    ∃ b : Chains X (n + 1), boundary X n b = c ∧ b ∈ supported U (n + 1) := by
  change c ∈ supportedChainSubmodule U n at hc
  rw [← subtypeInclusion_chain_range U n] at hc
  obtain ⟨a, rfl⟩ := hc
  have ha : ((chainComplex U).d n (n - 1)).hom a = 0 := by
    apply subtypeInclusion_chain_injective U (n - 1)
    rw [map_zero]
    exact (FirstHurewicz.inducedChain_boundary (subtypeInclusion U) n (n - 1) a).trans
      hcycle
  let z := ModuleHomology.mkCycle (chainComplex U) n a ha
  have hz : ModuleHomology.cycleClass (chainComplex U) n z = 0 :=
    (PeriodTorusHigherHomology.contractible_homology_subsingleton U n hn).elim _ _
  obtain ⟨b, hb⟩ := (ModuleHomology.cycleClass_eq_zero_iff (chainComplex U) n z).mp hz
  refine ⟨mapChain (subtypeInclusion U) (n + 1) b, ?_, subtypeInclusion_chain_mem U (n + 1) b⟩
  rw [boundary, ← FirstHurewicz.inducedChain_boundary, hb]
  rfl

end

end Submission.Obl.hs304_as_sphere_homology_detection
