/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/ObservedAngularStates.lean.
   Original-law source/state export; earlier provenance retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4AngularCharge.AngularCharge

namespace Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialPlaneMenus

open MeasureTheory Set
open Submission.Lib.K4AngularCharge
open scoped ENNReal

noncomputable section

/-- An observation-measurable refinement does not change the conditional
share on its own fibers. This allows arbitrarily fine base states without
paying for their number in share pruning. -/
theorem labelShare_inter_observation_ae
    {X O : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace O] [MeasurableEq O]
    (μ : Measure X) [IsFiniteMeasure μ] (obs : X → O) (hobs : Measurable obs)
    (F : Set X) (C : Set O) :
    ∀ᵐ p ∂μ, obs p ∈ C →
      labelShare μ obs (F ∩ obs ⁻¹' C) p = labelShare μ obs F p := by
  have hfiber := ae_of_ae_map hobs.aemeasurable (disint_fiber μ obs hobs)
  filter_upwards [hfiber] with p hp hC
  unfold labelShare
  apply measure_congr
  have hpoint : ∀ᵐ q ∂(μ.map (fun q => (obs q, q))).condKernel (obs p), obs q = obs p := by
    rw [ae_iff]
    exact hp
  filter_upwards [hpoint] with q hq
  simp only [mem_inter_iff, mem_preimage, hq, hC, and_true]

/-- A single share cutoff on an earlier entry gives the angular cap in
EVERY observation-measurable cell, against that same original cell mass.
There is no cell-cardinality loss and no new conditional reference law. -/
theorem observation_cell_angular_cap
    {X O Γ : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace O] [MeasurableEq O]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Countable Γ]
    (μ : Measure X) [IsFiniteMeasure μ] (obs : X → O) (hobs : Measurable obs)
    (cell : X → Γ) (hcell : Measurable cell) (lam : Measure O) [SigmaFinite lam]
    (g : O → ENNReal) (hg : Measurable g) (hmap : μ.map obs = lam.withDensity g)
    (G : O × Γ → ENNReal) (hG : Measurable G)
    (hmapG : μ.map (fun p => (obs p, cell p)) = (lam.prod Measure.count).withDensity G)
    (F : Set X) (hF : MeasurableSet F) (C : Set O) (hC : MeasurableSet C)
    (θ α β : ENNReal) (hθ : θ ≠ 0) (hβ : β ≠ 0) (c : Γ) :
    μ ((F ∩ obs ⁻¹' C) ∩ {p | θ ≤ labelShare μ obs F p} ∩
        {p | G (obs p, cell p) ≤ α ∧ β ≤ g (obs p)} ∩ {p | cell p = c}) ≤
      (α / β) / θ * μ (F ∩ obs ⁻¹' C) := by
  have hshare := labelShare_inter_observation_ae μ obs hobs F C
  have heq :
      μ ((F ∩ obs ⁻¹' C) ∩ {p | θ ≤ labelShare μ obs F p} ∩
        {p | G (obs p, cell p) ≤ α ∧ β ≤ g (obs p)} ∩ {p | cell p = c}) =
      μ ((F ∩ obs ⁻¹' C) ∩ {p | θ ≤ labelShare μ obs (F ∩ obs ⁻¹' C) p} ∩
        {p | G (obs p, cell p) ≤ α ∧ β ≤ g (obs p)} ∩ {p | cell p = c}) := by
    apply measure_congr
    filter_upwards [hshare] with p hp
    by_cases hpC : obs p ∈ C
    · simp only [mem_inter_iff, mem_ofPred_eq, hp hpC]
    · simp only [mem_inter_iff, mem_preimage, hpC, and_false, false_and]
  rw [heq]
  exact label_conditional_cap μ obs hobs cell hcell lam g hg hmap G hG hmapG
    (hF.inter (hC.preimage hobs)) θ α β hθ hβ c

end

end Submission.Lib.K4PotentialStripAtlas
