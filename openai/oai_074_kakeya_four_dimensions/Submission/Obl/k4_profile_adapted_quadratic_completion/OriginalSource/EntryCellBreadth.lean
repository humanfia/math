/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/EntryCellBreadth.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/EntryCellBreadth.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Norming.Renewal.RenewalCells
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Broad and narrow cells of the SAME retained original entry law. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Norming.Renewal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def entryCellLaw (μ : Measure Ω) (Z : Ω → Base) (K : ℝ) (J q : ℕ)
    (i : Fin 3 → ℤ) : Measure Ω :=
  μ.restrict ((renewalCellCode K J q ∘ Z) ⁻¹' {i})

def entryBroadCodes (μ : Measure Ω) (Z : Ω → Base) (V : Ω → Plane)
    (K : ℝ) (J q : ℕ) (δ : ℝ) (fraction : ENNReal) : Set (Fin 3 → ℤ) :=
  {i | entryCellLaw μ Z K J q i univ ≠ 0 ∧
    ∀ n : Plane, ‖n‖ = 1 → ∀ c : ℝ,
      entryCellLaw μ Z K J q i
        (V ⁻¹' Submission.Lib.K4VelocityStrips.affineStrip n c δ) ≤
        fraction*entryCellLaw μ Z K J q i univ}

def entryBroadSet (μ : Measure Ω) (Z : Ω → Base) (V : Ω → Plane)
    (K : ℝ) (J q : ℕ) (δ : ℝ) (fraction : ENNReal) : Set Ω :=
  (renewalCellCode K J q ∘ Z) ⁻¹' entryBroadCodes μ Z V K J q δ fraction

def entryBroadBase (μ : Measure Ω) (Z : Ω → Base) (V : Ω → Plane)
    (K : ℝ) (J q : ℕ) (δ : ℝ) (fraction : ENNReal) : Set Base :=
  Metric.closedBall 0 (1/4) ∩
    (renewalCellCode K J q) ⁻¹' entryBroadCodes μ Z V K J q δ fraction

theorem measurableSet_entryBroadSet (μ : Measure Ω) {Z : Ω → Base}
    (hZ : Measurable Z) (V : Ω → Plane) (K : ℝ) (J q : ℕ) (δ : ℝ) (fraction : ENNReal) :
    MeasurableSet (entryBroadSet μ Z V K J q δ fraction) :=
  (Set.to_countable _).measurableSet.preimage ((measurable_renewalCellCode K J q).comp hZ)

theorem measurableSet_entryBroadBase (μ : Measure Ω) (Z : Ω → Base) (V : Ω → Plane)
    (K : ℝ) (J q : ℕ) (δ : ℝ) (fraction : ENNReal) :
    MeasurableSet (entryBroadBase μ Z V K J q δ fraction) :=
  measurableSet_closedBall.inter
    ((Set.to_countable _).measurableSet.preimage (measurable_renewalCellCode K J q))

/-- A narrow nonzero cell supplies an actual strip for its OWN law.
No breadth is inherited by a conditional law or a later selection. -/
theorem entry_narrow_strip (μ : Measure Ω) (Z : Ω → Base) (V : Ω → Plane)
    (K : ℝ) (J q : ℕ) (δ : ℝ) (fraction : ENNReal) (i : Fin 3 → ℤ)
    (hi : i ∉ entryBroadCodes μ Z V K J q δ fraction)
    (hmass : entryCellLaw μ Z K J q i univ ≠ 0) :
    ∃ n : Plane, ‖n‖ = 1 ∧ ∃ c : ℝ,
      fraction*entryCellLaw μ Z K J q i univ <
        entryCellLaw μ Z K J q i
          (V ⁻¹' Submission.Lib.K4VelocityStrips.affineStrip n c δ) := by
  classical
  have hnot : ¬∀ n : Plane, ‖n‖ = 1 → ∀ c : ℝ,
      entryCellLaw μ Z K J q i
        (V ⁻¹' Submission.Lib.K4VelocityStrips.affineStrip n c δ) ≤
        fraction*entryCellLaw μ Z K J q i univ := fun h => hi ⟨hmass,h⟩
  push Not at hnot
  exact hnot

def entryGoodTests (Z : Ω → Base) (V : Ω → Plane) (g : Base → ℝ) (B ε : ℝ) : Set Ω :=
  {z | ‖Z z‖ ≤ 1/4 ∧ ‖V z‖ ≤ B ∧
    |fderiv ℝ g (Z z) (spacetimeDirection (V z))| ≤ ε}

theorem measurableSet_entryGoodTests {Z : Ω → Base} (hZ : Measurable Z)
    {V : Ω → Plane} (hV : Measurable V) (g : Base → ℝ) (B ε : ℝ) :
    MeasurableSet (entryGoodTests Z V g B ε) := by
  have hd : Measurable (fun z => fderiv ℝ g (Z z)) := (measurable_fderiv ℝ g).comp hZ
  have hv : Measurable (fun z => spacetimeDirection (V z)) := by
    unfold spacetimeDirection
    fun_prop
  have ht : Measurable (fun z => fderiv ℝ g (Z z) (spacetimeDirection (V z))) := by
    have heval : Continuous (fun p : (Base →L[ℝ] ℝ) × Base => p.1 p.2) := by fun_prop
    exact heval.measurable.comp (hd.prodMk hv)
  exact (measurableSet_le hZ.norm measurable_const).inter
    ((measurableSet_le hV.norm measurable_const).inter
      (measurableSet_le ht.abs measurable_const))

/-- A full-measure genuine test set retains the complete original cell
mass. All broad tests below are therefore made with this same cell law. -/
theorem entryCellLaw_tests_mass (μ : Measure Ω) {Z : Ω → Base} (hZ : Measurable Z)
    (K : ℝ) (J q : ℕ) (G : Set Ω) (hG : ∀ᵐ z ∂μ, z ∈ G) (i : Fin 3 → ℤ) :
    entryCellLaw μ Z K J q i
      (G ∩ ((renewalCellCode K J q ∘ Z) ⁻¹' {i})) = entryCellLaw μ Z K J q i univ := by
  have hcell : MeasurableSet ((renewalCellCode K J q ∘ Z) ⁻¹' {i}) :=
    ((measurable_renewalCellCode K J q).comp hZ) (measurableSet_singleton i)
  apply measure_congr
  filter_upwards [(ae_mono (Measure.restrict_le_self : entryCellLaw μ Z K J q i ≤ μ)) hG,
    ae_restrict_mem hcell] with z hzG hzcell
  exact propext (iff_true_intro ⟨hzG,hzcell⟩)

theorem entryBroad_test_mass (μ : Measure Ω) [IsFiniteMeasure μ]
    {Z : Ω → Base} (hZ : Measurable Z) (V : Ω → Plane) (K : ℝ) (J q : ℕ)
    (δ : ℝ) {fraction : ENNReal} (hf : fraction < 1)
    (G : Set Ω) (hG : ∀ᵐ z ∂μ, z ∈ G)
    (i : Fin 3 → ℤ) (hi : i ∈ entryBroadCodes μ Z V K J q δ fraction) :
    fraction*entryCellLaw μ Z K J q i univ <
      entryCellLaw μ Z K J q i (G ∩ ((renewalCellCode K J q ∘ Z) ⁻¹' {i})) := by
  rw [entryCellLaw_tests_mass μ hZ K J q G hG]
  haveI : IsFiniteMeasure (entryCellLaw μ Z K J q i) := by
    unfold entryCellLaw
    infer_instance
  have htop : entryCellLaw μ Z K J q i univ ≠ ⊤ := measure_ne_top _ _
  simpa only [one_mul] using ENNReal.mul_lt_mul_left hi.1 htop hf

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
