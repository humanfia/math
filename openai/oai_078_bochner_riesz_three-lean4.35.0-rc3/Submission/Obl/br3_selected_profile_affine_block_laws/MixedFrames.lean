/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MixedFrames.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MixedFrames.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/MixedFrames.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MixedDataProfiles
import Submission.Obl.br3_selected_profile_affine_block_laws.FrameGridRecovery

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

/-- The exact side lengths used by the nested data grids. -/
noncomputable def dataGridWidths (ρ : ℝ) (L : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun k => ((2 : ℝ) ^ parameterDepthLevel ρ (L k))⁻¹

lemma dataGridWidths_pos (ρ : ℝ) (L : Fin 4 → ℝ) (k : Fin 4) :
    0 < dataGridWidths ρ L k := by
  exact inv_pos.mpr (pow_pos (by norm_num) _)

lemma boxGridIndex_dataGridWidths (ρ : ℝ) (L : Fin 4 → ℝ) (p : Fin 4 → ℝ) :
    boxGridIndex (dataGridWidths ρ L) p = fun k => scalarDepthBin ρ (L k) (p k) := by
  funext k
  simp only [boxGridIndex, dataGridWidths, scalarDepthBin, div_inv_eq_mul, mul_comm]

/-- The four side comparisons, with the exact factor needed for dyadic
rounding of admissible real depths. -/
def DataGridShearBound (ρ : ℝ) (L : Fin 4 → ℝ) (c r : ℝ) : Prop :=
  (|c| * dataGridWidths ρ L 0 ≤ 2 * dataGridWidths ρ L 1) ∧
  (|r| * dataGridWidths ρ L 0 ≤ 2 * dataGridWidths ρ L 2) ∧
  (|c| * dataGridWidths ρ L 2 ≤ 2 * dataGridWidths ρ L 3) ∧
  (|r| * dataGridWidths ρ L 1 ≤ 2 * dataGridWidths ρ L 3)

lemma DataGridShearBound.neg {ρ : ℝ} {L : Fin 4 → ℝ} {c r : ℝ}
    (h : DataGridShearBound ρ L c r) : DataGridShearBound ρ L (-c) (-r) := by
  simpa only [DataGridShearBound, abs_neg] using h

/-- Equality of the raw grid functions also identifies their actual-image
conditional entropies. The finite image types themselves may change. -/
lemma conditional_finiteGridTag_eq_of_functions
    {Ω E : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSpace E]
    {d k : ℕ} (μ : Measure Ω) (label : Ω → E)
    (f f' : Ω → Fin d → ℤ) (g g' : Ω → Fin k → ℤ)
    (hf : f = f') (hg : g = g') :
    conditional μ (finiteGridTag f) (fun ω => (finiteGridTag g ω, label ω)) =
      conditional μ (finiteGridTag f') (fun ω => (finiteGridTag g' ω, label ω)) := by
  cases hf
  cases hg
  rfl

section

variable {Ω I E0 E1 : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype E0] [MeasurableSpace E0] [MeasurableSingletonClass E0]
  [Fintype E1] [MeasurableSpace E1] [MeasurableSingletonClass E1]

/-- Both finite frame observations recover one another at constant entropy
cost when the refined label specifies the shear. -/
lemma dataDepthGrid_frame_recovery_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    (label : Ω → E1) (c r : E1 → ℝ) (ρ : ℝ) (L : Fin 4 → ℝ)
    (data0 data1 : Ω → Fin 4 → ℝ)
    (hchange : ∀ ω, data1 ω = blockShear (c (label ω)) (r (label ω)) (data0 ω))
    (hbox : ∀ ω, DataGridShearBound ρ L (c (label ω)) (r (label ω))) :
    conditional μ (finiteGridTag (dataDepthGrid ρ L data1))
        (fun ω => (finiteGridTag (dataDepthGrid ρ L data0) ω, label ω)) ≤
        Real.log ((19 ^ 4 : ℕ) : ℝ) ∧
      conditional μ (finiteGridTag (dataDepthGrid ρ L data0))
        (fun ω => (finiteGridTag (dataDepthGrid ρ L data1) ω, label ω)) ≤
        Real.log ((19 ^ 4 : ℕ) : ℝ) := by
  have hplain (data : Ω → Fin 4 → ℝ) :
      (fun ω => boxGridIndex (dataGridWidths ρ L) (data ω)) = dataDepthGrid ρ L data := by
    funext ω
    exact boxGridIndex_dataGridWidths ρ L (data ω)
  constructor
  · have h := boxShear_grid_recovery_entropy μ label c r (dataGridWidths ρ L)
      (dataGridWidths_pos ρ L) data0 hbox
    have hnew : (fun ω => boxGridIndex (dataGridWidths ρ L)
        (blockShear (c (label ω)) (r (label ω)) (data0 ω))) =
        dataDepthGrid ρ L data1 := by
      funext ω
      rw [← hchange ω]
      exact boxGridIndex_dataGridWidths ρ L (data1 ω)
    rw [conditional_finiteGridTag_eq_of_functions μ label _ _ _ _ hnew (hplain data0)] at h
    exact h
  · have h := boxShear_grid_recovery_entropy μ label (fun e => -c e) (fun e => -r e)
      (dataGridWidths ρ L) (dataGridWidths_pos ρ L) data1 (fun ω => (hbox ω).neg)
    have hnew : (fun ω => boxGridIndex (dataGridWidths ρ L)
        (blockShear (-c (label ω)) (-r (label ω)) (data1 ω))) =
        dataDepthGrid ρ L data0 := by
      funext ω
      rw [hchange ω, blockShear_inverse]
      exact boxGridIndex_dataGridWidths ρ L (data0 ω)
    rw [conditional_finiteGridTag_eq_of_functions μ label _ _ _ _ hnew (hplain data1)] at h
    exact h

/-- The actual data/label mixed sign, before normalization. Both corners
of the data refinement obey the admissible box comparisons. The only loss
is two fixed frame-recovery logarithms. -/
lemma dataDepthGrid_label_mixed_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (label0 : Ω → E0) (label1 : Ω → E1) (c r : E1 → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L L' : Fin 4 → ℝ)
    (hL : ∀ k, L k ≤ L' k) (data0 data1 : Ω → Fin 4 → ℝ)
    (hlabel : Function.FactorsThrough label0 label1)
    (hdet : Function.FactorsThrough data0 (fun ω => (particle ω, label0 ω)))
    (hchange : ∀ ω, data1 ω = blockShear (c (label1 ω)) (r (label1 ω)) (data0 ω))
    (hbox : ∀ ω, DataGridShearBound ρ L (c (label1 ω)) (r (label1 ω)))
    (hbox' : ∀ ω, DataGridShearBound ρ L' (c (label1 ω)) (r (label1 ω))) :
    gridInformation μ particle label1 (dataDepthGrid ρ L' data1) -
        gridInformation μ particle label1 (dataDepthGrid ρ L data1) -
        gridInformation μ particle label0 (dataDepthGrid ρ L' data0) +
        gridInformation μ particle label0 (dataDepthGrid ρ L data0) ≤
      2 * Real.log ((19 ^ 4 : ℕ) : ℝ) := by
  have hdet' : Function.FactorsThrough (finiteGridTag (dataDepthGrid ρ L' data0))
      (fun ω => (particle ω, label0 ω)) := by
    intro ω ω' h
    apply Subtype.ext
    exact congrArg (fun q => fun k => scalarDepthBin ρ (L' k) (q k)) (hdet h)
  have h := data_label_mixed_information_le_frame_errors μ particle
    (finiteGridTag (dataDepthGrid ρ L' data0)) (finiteGridTag (dataDepthGrid ρ L data0))
    (finiteGridTag (dataDepthGrid ρ L' data1)) (finiteGridTag (dataDepthGrid ρ L data1))
    label0 label1 (dataDepthGrid_monotone_factors hρ hρ1 L L' hL data0) hlabel hdet'
  have hf := (dataDepthGrid_frame_recovery_entropy μ label1 c r ρ L' data0 data1
    hchange hbox').1
  have hc := (dataDepthGrid_frame_recovery_entropy μ label1 c r ρ L data0 data1
    hchange hbox).2
  exact h.trans (by linarith)

/-- The normalized frame errors vanish with the precision; the geometric
bound is independent of the finite alphabets and of the four depths. -/
lemma finiteDataDepthProfile_label_mixed_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (label0 : Ω → E0) (label1 : Ω → E1) (c r : E1 → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L L' : Fin 4 → ℝ)
    (hL : ∀ k, L k ≤ L' k) (data0 data1 : Ω → Fin 4 → ℝ)
    (hlabel : Function.FactorsThrough label0 label1)
    (hdet : Function.FactorsThrough data0 (fun ω => (particle ω, label0 ω)))
    (hchange : ∀ ω, data1 ω = blockShear (c (label1 ω)) (r (label1 ω)) (data0 ω))
    (hbox : ∀ ω, DataGridShearBound ρ L (c (label1 ω)) (r (label1 ω)))
    (hbox' : ∀ ω, DataGridShearBound ρ L' (c (label1 ω)) (r (label1 ω))) :
    finiteDataDepthProfile μ particle label1 ρ data1 L' -
        finiteDataDepthProfile μ particle label1 ρ data1 L -
        finiteDataDepthProfile μ particle label0 ρ data0 L' +
        finiteDataDepthProfile μ particle label0 ρ data0 L ≤
      2 * Real.log ((19 ^ 4 : ℕ) : ℝ) / Real.log (1 / ρ) := by
  have hℓ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have h := dataDepthGrid_label_mixed_le μ particle label0 label1 c r hρ hρ1.le
    L L' hL data0 data1 hlabel hdet hchange hbox hbox'
  simpa only [finiteDataDepthProfile, ← sub_div, ← add_div] using
    div_le_div_of_nonneg_right h hℓ.le

end

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
