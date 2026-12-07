/-
Adapted from: here:o062
Original proof: o062/x0212, 71f65b82, Submission/Obl/k4_scalar_mesh_projection/OriginalFieldPalettes.lean.
Original law, observed physical palettes and witness rows remain unnormalized.
-/

import Submission.Lib.K4ScalarCoreAssembly.PositiveCodeCore
import Submission.Lib.K4ContinuousPlanks.Discretization
import Submission.Lib.K4ScalarCoreAssembly.Support

namespace Submission.Lib.K4ScalarCoreAssembly

open Submission.Lib.K4ScalarCoreTools.Finalization
open Submission.Lib.K4ScalarCoreTools.Simulation.Switching
open Submission.Lib.K4ScalarCoreTools.HeavyGroups.Switching
open Submission.Lib.K4ScalarActualSwitching
open Submission.Lib.K4ScalarSwitching.Switching

open Set MeasureTheory

/-- Bounded original field values turn positive-class cardinal bounds
into actual finite palettes on a pointwise core of the same law. -/
theorem exists_original_bounded_field_palettes {Ω I : Type*} {d : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    (μ : Measure Ω) (A : Set Ω) (hA : MeasurableSet A)
    (state : Ω → I) (hstate : Measurable state)
    (G : Ω → Fin d → ℝ) (hG : Measurable G) (H ε K : ℝ) (hε : 0 < ε)
    (hbound : ∀ ω ∈ A, ∀ j, |G ω j| ≤ H)
    (hcount : ∀ q, ({b : Fin d → ℤ | μ (A ∩ {ω | state ω=q ∧
      (fun j => ⌊G ω j/ε⌋)=b}) ≠ 0}.ncard : ℝ) ≤ K) :
    ∃ (L : I → Finset (Fin d → ℤ)) (U : Set Ω),
      (∀ q, ((L q).card : ℝ) ≤ K) ∧ MeasurableSet U ∧ U ⊆ A ∧
      μ.restrict U=μ.restrict A ∧
      ∀ ω ∈ U, (fun j => ⌊G ω j/ε⌋) ∈ L (state ω) := by
  classical
  let label : Ω → Fin d → ℤ := fun ω j => ⌊G ω j/ε⌋
  have hlabel : Measurable label := Measurable.of_eval fun j =>
    Int.measurable_floor.comp (((measurable_pi_apply j).comp hG).div_const ε)
  let B (q : I) : Set (Fin d → ℤ) :=
    {b | μ (A ∩ {ω | state ω=q ∧ label ω=b}) ≠ 0}
  have hRange : (Set.range (fun ω : A => label ω.val)).Finite :=
    Submission.Lib.K4ContinuousPlanks.finite_range_floor_code
      (fun ω : A => G ω.val) H (fun ω => hbound ω.val ω.property) hε
  have hB (q : I) : (B q).Finite := by
    apply hRange.subset
    intro b hb
    obtain ⟨ω,hω,hstateω,hlabelω⟩ := nonempty_of_measure_ne_zero hb
    exact ⟨⟨ω,hω⟩,hlabelω⟩
  let L (q : I) := (hB q).toFinset
  obtain ⟨U,hUm,hUA,hμ,hpositive⟩ := exists_original_positive_code_core μ A hA
    (fun ω => (state ω,label ω)) (hstate.prodMk hlabel)
  refine ⟨L,U,?_,hUm,hUA,hμ,?_⟩
  · intro q
    have hc := hcount q
    change ((B q).ncard : ℝ) ≤ K at hc
    rwa [Set.ncard_eq_toFinset_card (B q) (hB q)] at hc
  · intro ω hω
    apply (hB (state ω)).mem_toFinset.mpr
    have hp := hpositive ω hω
    have heq : {ω' | (state ω',label ω')=(state ω,label ω)}=
        {ω' | state ω'=state ω ∧ label ω'=label ω} := by
      ext ω'
      simp only [mem_ofPred_eq,Prod.mk.injEq]
    rw [heq] at hp
    exact hp

end Submission.Lib.K4ScalarCoreAssembly
