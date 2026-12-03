/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/TaggedEntryCells.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/TaggedEntryCells.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.EntryCellBreadth
import Submission.Lib.K4CommonFieldCore.StateMasks

/-! Original-law cells retaining any countable measurable intercept or source tag. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Norming.Renewal

noncomputable section

variable {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [Countable I]
    [MeasurableSingletonClass I]

def entryStateLaw (μ : Measure Ω) (state : Ω → I) (i : I) : Measure Ω :=
  μ.restrict (state ⁻¹' {i})

def entryStateBroadCodes (μ : Measure Ω) (state : Ω → I) (V : Ω → Plane)
    (δ : ℝ) (fraction : ENNReal) : Set I :=
  {i | entryStateLaw μ state i univ ≠ 0 ∧
    ∀ n : Plane, ‖n‖ = 1 → ∀ c : ℝ,
      entryStateLaw μ state i (V ⁻¹' Submission.Lib.K4VelocityStrips.affineStrip n c δ) ≤
        fraction*entryStateLaw μ state i univ}

def entryStateBroadSet (μ : Measure Ω) (state : Ω → I) (V : Ω → Plane)
    (δ : ℝ) (fraction : ENNReal) : Set Ω :=
  state ⁻¹' entryStateBroadCodes μ state V δ fraction

/-- A base cell is available for norming if SOME genuine tagged state
in that cell is broad. Tags are not discarded or summed into a new law. -/
def entryStateBroadBase (μ : Measure Ω) (state : Ω → I) (V : Ω → Plane)
    (δ : ℝ) (fraction : ENNReal) (cell : I → (Fin 3 → ℤ)) (K : ℝ) (J q : ℕ) : Set Base :=
  Metric.closedBall 0 (1/4) ∩
    ⋃ i ∈ entryStateBroadCodes μ state V δ fraction, (renewalCellCode K J q) ⁻¹' {cell i}

theorem measurableSet_entryStateBroadSet (μ : Measure Ω) {state : Ω → I}
    (hs : Measurable state) (V : Ω → Plane) (δ : ℝ) (fraction : ENNReal) :
    MeasurableSet (entryStateBroadSet μ state V δ fraction) :=
  hs (Set.to_countable _).measurableSet

theorem measurableSet_entryStateBroadBase (μ : Measure Ω) (state : Ω → I)
    (V : Ω → Plane) (δ : ℝ) (fraction : ENNReal) (cell : I → (Fin 3 → ℤ))
    (K : ℝ) (J q : ℕ) :
    MeasurableSet (entryStateBroadBase μ state V δ fraction cell K J q) := by
  apply measurableSet_closedBall.inter
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro _
  exact (measurable_renewalCellCode K J q) (measurableSet_singleton _)

/-- Selecting the whole broad-state mask preserves its original
per-state strip ceiling. This is state selection, before duration pruning. -/
theorem entryStateBroad_restrict_strip_cap (μ : Measure Ω) {state : Ω → I}
    (hs : Measurable state) (V : Ω → Plane) (hV : Measurable V)
    (δ : ℝ) (fraction : ENNReal) (i : I) (n : Plane) (hn : ‖n‖ = 1) (c : ℝ) :
    entryStateLaw (μ.restrict (entryStateBroadSet μ state V δ fraction)) state i
      (V ⁻¹' Submission.Lib.K4VelocityStrips.affineStrip n c δ) ≤
      fraction*entryStateLaw (μ.restrict (entryStateBroadSet μ state V δ fraction)) state i univ := by
  classical
  have hmask (E : Set Ω) (hE : MeasurableSet E) :
      entryStateLaw (μ.restrict (entryStateBroadSet μ state V δ fraction)) state i E =
        if i ∈ entryStateBroadCodes μ state V δ fraction then entryStateLaw μ state i E else 0 := by
    have h := Submission.Lib.K4CommonFieldCore.restrict_whole_state_measure μ state hs
      (fun i => i ∈ entryStateBroadCodes μ state V δ fraction) i E hE
    have hset : {z | state z=i ∧ z ∈ E} = E ∩ state ⁻¹' {i} := by
      ext z
      simp only [mem_inter_iff,mem_preimage,mem_singleton_iff,mem_ofPred_eq,and_comm]
    rw [hset] at h
    simpa only [entryStateLaw,entryStateBroadSet,Set.preimage,Measure.restrict_apply hE] using h
  rw [hmask _ ((Submission.Lib.K4VelocityStrips.measurableSet_affineStrip n c δ).preimage hV),
    hmask _ MeasurableSet.univ]
  by_cases hi : i ∈ entryStateBroadCodes μ state V δ fraction
  · simpa only [if_pos hi] using hi.2 n hn c
  · simp only [if_neg hi,mul_zero,le_refl]

theorem entryState_tests_mass (μ : Measure Ω) {state : Ω → I}
    (hs : Measurable state) (G : Set Ω) (hG : ∀ᵐ z ∂μ, z ∈ G) (i : I) :
    entryStateLaw μ state i (G ∩ state ⁻¹' {i}) = entryStateLaw μ state i univ := by
  apply measure_congr
  filter_upwards [(ae_mono (Measure.restrict_le_self : entryStateLaw μ state i ≤ μ)) hG,
    ae_restrict_mem (hs (measurableSet_singleton i))] with z hzG hzcell
  exact propext (iff_true_intro ⟨hzG,hzcell⟩)

theorem entryStateBroad_test_mass (μ : Measure Ω) [IsFiniteMeasure μ]
    {state : Ω → I} (hs : Measurable state) (V : Ω → Plane) (δ : ℝ)
    {fraction : ENNReal} (hf : fraction < 1) (G : Set Ω) (hG : ∀ᵐ z ∂μ, z ∈ G)
    (i : I) (hi : i ∈ entryStateBroadCodes μ state V δ fraction) :
    fraction*entryStateLaw μ state i univ < entryStateLaw μ state i (G ∩ state ⁻¹' {i}) := by
  rw [entryState_tests_mass μ hs G hG]
  have : IsFiniteMeasure (entryStateLaw μ state i) := by unfold entryStateLaw; infer_instance
  simpa only [one_mul] using ENNReal.mul_lt_mul_left hi.1 (measure_ne_top _ _) hf

/-- Failure of broadness yields a strip measured with the unchanged
original state law, including its intercept tag. -/
theorem entryState_narrow_strip (μ : Measure Ω) (state : Ω → I) (V : Ω → Plane)
    (δ : ℝ) (fraction : ENNReal) (i : I)
    (hi : i ∉ entryStateBroadCodes μ state V δ fraction)
    (hmass : entryStateLaw μ state i univ ≠ 0) :
    ∃ n : Plane, ‖n‖ = 1 ∧ ∃ c : ℝ, fraction*entryStateLaw μ state i univ <
      entryStateLaw μ state i (V ⁻¹' Submission.Lib.K4VelocityStrips.affineStrip n c δ) := by
  classical
  have hnot : ¬∀ n : Plane, ‖n‖ = 1 → ∀ c : ℝ,
      entryStateLaw μ state i (V ⁻¹' Submission.Lib.K4VelocityStrips.affineStrip n c δ) ≤
        fraction*entryStateLaw μ state i univ := fun h => hi ⟨hmass,h⟩
  push Not at hnot
  exact hnot

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
