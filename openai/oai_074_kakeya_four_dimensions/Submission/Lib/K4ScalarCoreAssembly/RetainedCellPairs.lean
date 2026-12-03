/-
Adapted from: here:o062
Original source: o062/x0511, 180d74737479526f95920fa8acb58f9b38db03b0, Submission/Obl/k4_scalar_mesh_projection/RetainedCellPairs.lean.
Uses the unchanged general CoreTools primitives; no pending proof is treated as accepted.
-/

import Submission.Lib.K4ScalarCoreTools.HeavyGroups.StateMixtureCaps
import Submission.Lib.K4ScalarCoreAssembly.Support

namespace Submission.Lib.K4ScalarCoreAssembly.Switching


open Submission.Lib.K4ScalarCoreTools.Finalization
open Submission.Lib.K4ScalarCoreTools.Simulation.Switching
open Submission.Lib.K4ScalarCoreTools.HeavyGroups.Switching
open Submission.Lib.K4ScalarActualSwitching
open Submission.Lib.K4ScalarSwitching.Switching

open Set MeasureTheory
open scoped ENNReal

/-- Statewise fractional floors, followed by an exact original cell-law
decomposition, give the physical pair event without normalizing any law. -/
theorem original_cell_pair_mass_of_state_fractions {Ω Q : Type*} [MeasurableSpace Ω]
    (inc : Measure Ω) [IsFiniteMeasure inc] (S : Set Ω) (hS : MeasurableSet S)
    (G : Finset Q) (μ ν : Q → Measure Ω)
    [∀ q, IsFiniteMeasure (μ q)] [∀ q, IsFiniteMeasure (ν q)]
    (v : Ω → ℝ) (hv : Measurable v) (r p δ : ℝ)
    (hp : 0 ≤ p) (hδ : 0 < δ) (hsmall : 2 * p ≤ δ)
    (hsum : (∑ q ∈ G, ν q) = inc.restrict S)
    (hdom : ∀ q ∈ G, ν q ≤ μ q)
    (hfloor : ∀ q ∈ G, ν q = 0 ∨ ENNReal.ofReal δ * μ q univ ≤ ν q univ)
    (hcap : ∀ q ∈ G, ∀ x : Ω,
      μ q {y | |v x - v y| < r} ≤ ENNReal.ofReal p * μ q univ) :
    ENNReal.ofReal ((inc S).toReal ^ 2 / 2) ≤
      Measure.pi (fun _ : Fin 2 => inc)
        {ω | (∀ i, ω i ∈ S) ∧ r ≤ |v (ω 0) - v (ω 1)|} := by
  let T : Set (Ω × Ω) := {xy | |v xy.1 - v xy.2| < r}
  have hT : MeasurableSet T :=
    measurableSet_lt ((hv.comp measurable_fst).sub (hv.comp measurable_snd)).abs measurable_const
  have hpair := pair_mass_of_retained_state_mixture G μ ν T hT p δ hp hδ hsmall
    hdom hfloor hcap
  rw [hsum, Measure.restrict_apply_univ, Measure.prod_restrict,
    Measure.restrict_apply hT.compl] at hpair
  calc
    _ ≤ (inc.prod inc) (Tᶜ ∩ (S ×ˢ S)) := hpair
    _ = _ := by
      rw [← (measurePreserving_finTwoArrow inc).map_eq,
        Measure.map_apply MeasurableEquiv.finTwoArrow.measurable
          (hT.compl.inter (hS.prod hS))]
      congr 1
      ext ω
      simp [T, MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo,
        Fin.forall_fin_two, and_comm, and_left_comm]

/-- Actual restrictions to finitely many original states supply the mixture
decomposition internally. Only the fractional floors from cleanup remain. -/
theorem original_cell_pair_mass_of_retained_states {Ω Q : Type*} [MeasurableSpace Ω]
    (original inc : Measure Ω) [IsFiniteMeasure original] [IsFiniteMeasure inc]
    (hinc : inc ≤ original) (S : Set Ω) (hS : MeasurableSet S)
    (state : Ω → Q) (hstate : ∀ q, MeasurableSet {ω | state ω = q})
    (G : Finset Q) (hcover : ∀ ω ∈ S, state ω ∈ G)
    (v : Ω → ℝ) (hv : Measurable v) (r p δ : ℝ)
    (hp : 0 ≤ p) (hδ : 0 < δ) (hsmall : 2 * p ≤ δ)
    (hfloor : ∀ q ∈ G, inc (S ∩ {ω | state ω = q}) = 0 ∨
      ENNReal.ofReal δ * original {ω | state ω = q} ≤ inc (S ∩ {ω | state ω = q}))
    (hcap : ∀ q ∈ G, ∀ x : Ω,
      original {y | state y = q ∧ |v x - v y| < r} ≤
        ENNReal.ofReal p * original {y | state y = q}) :
    ENNReal.ofReal ((inc S).toReal ^ 2 / 2) ≤
      Measure.pi (fun _ : Fin 2 => inc)
        {ω | (∀ i, ω i ∈ S) ∧ r ≤ |v (ω 0) - v (ω 1)|} := by
  classical
  let A : Q → Set Ω := fun q => S ∩ {ω | state ω = q}
  have hAm (q : Q) : MeasurableSet (A q) := hS.inter (hstate q)
  have hdisj : Set.PairwiseDisjoint (↑G : Set Q) A := by
    intro q _ q' _ hne
    apply Set.disjoint_left.mpr
    rintro ω ⟨_, hq⟩ ⟨_, hq'⟩
    exact hne (hq.symm.trans hq')
  have hcover' : (⋃ q ∈ G, A q) = S := by
    apply Set.Subset.antisymm
    · intro ω hω
      obtain ⟨q, _, hq⟩ := Set.mem_iUnion₂.mp hω
      exact hq.1
    · intro ω hω
      exact Set.mem_iUnion₂.mpr ⟨state ω, hcover ω hω, hω, rfl⟩
  have hsum : (∑ q ∈ G, inc.restrict (A q)) = inc.restrict S := by
    rw [← Measure.sum_coe_finset, ← Measure.restrict_biUnion_finset hdisj hAm, hcover']
  apply original_cell_pair_mass_of_state_fractions inc S hS G
    (fun q => original.restrict {ω | state ω = q}) (fun q => inc.restrict (A q))
    v hv r p δ hp hδ hsmall hsum
  · intro q _
    exact Measure.restrict_mono Set.inter_subset_right hinc
  · intro q hq
    rcases hfloor q hq with hz | hf
    · exact Or.inl (Measure.restrict_eq_zero.mpr hz)
    · exact Or.inr (by simpa only [Measure.restrict_apply_univ] using hf)
  · intro q hq x
    have hbad : MeasurableSet {y : Ω | |v x - v y| < r} :=
      measurableSet_lt (measurable_const.sub hv).abs measurable_const
    rw [Measure.restrict_apply hbad, Measure.restrict_apply_univ]
    have heq : {y : Ω | |v x - v y| < r} ∩ {ω | state ω = q} =
        {y | state y = q ∧ |v x - v y| < r} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_comm]
    rw [heq]
    exact hcap q hq x

end Submission.Lib.K4ScalarCoreAssembly.Switching
