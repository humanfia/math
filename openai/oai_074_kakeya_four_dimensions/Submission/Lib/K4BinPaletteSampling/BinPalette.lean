/- Adapted from: here:o267
   Original proofs by session x1028, commit b8bb94c4, Submission/Obl/k4_original_potential_reference_completion/BinPalette.lean. -/
import Submission.Lib.K4OriginalCellSampling.GeneralPosition

/-! A finite palette at one velocity mesh. Its bin bounds are exact; the
palette is constructed independently of the later source-cell selection. -/

namespace Submission.Lib.K4BinPaletteSampling.Palette

noncomputable section

open MeasureTheory Set ProbabilityTheory
open Submission.Lib.K4OriginalCellSampling.Sampling
open scoped ENNReal

abbrev Velocity := EuclideanSpace ℝ (Fin 2)
abbrev Code := Fin 2 → ℤ

/-- The center of a bin has exactly that bin's floor code. -/
lemma binIndex_center {w : ℝ} (hw : 0 < w) (b : Code) :
    binIndex w (binCenter w b) = b := by
  funext i
  simp only [binIndex, binCenter, PiLp.toLp_apply]
  rw [mul_div_cancel_left₀ _ hw.ne']
  apply Int.floor_eq_iff.mpr
  constructor <;> linarith

/-- Uniform mass on the centers of a finite set of actual velocity bins. -/
def palette (w : ℝ) (S : Finset Code) : Measure Velocity :=
  (uniformOn (S : Set Code)).map (binCenter w)

lemma measurable_binCenter (w : ℝ) : Measurable (binCenter w) :=
  measurable_of_countable _

lemma palette_probability (w : ℝ) {S : Finset Code} (hS : S.Nonempty) :
    IsProbabilityMeasure (palette w S) := by
  have : IsProbabilityMeasure (uniformOn (S : Set Code)) :=
    isProbabilityMeasure_uniformOn S.finite_toSet hS
  exact (Measure.isProbabilityMeasure_map_iff (measurable_binCenter w).aemeasurable).mpr this

/-- Each selected bin has mass `1 / card S`; all other bins have mass zero. -/
lemma palette_bin {w : ℝ} (hw : 0 < w) (S : Finset Code) (b : Code) :
    palette w S (bin w b) = if b ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [palette, Measure.map_apply (measurable_binCenter w) (measurableSet_bin w b)]
  have hpre : binCenter w ⁻¹' bin w b = {b} := by
    ext a
    simp only [mem_preimage, bin, mem_ofPred_eq, binIndex_center hw, mem_singleton_iff]
  rw [hpre]
  rw [← Finset.coe_singleton, uniformOn_apply_finset]
  by_cases hb : b ∈ S <;> simp [hb]

/-- A law supported on the finite bin catalogue and with bin ceiling `H`
is dominated on those bins by this one fixed probability palette. The
actual price is `H * card S`, with no dependence on the number of states. -/
theorem domination_of_bin_ceiling (μ : Measure Velocity) {w : ℝ} (hw : 0 < w)
    (S : Finset Code) (hsupport : ∀ᵐ v ∂μ, binIndex w v ∈ S)
    (H : ℝ≥0∞) (hcap : ∀ b, μ (bin w b) ≤ H) (b : Code) :
    μ (bin w b) ≤ (H * S.card) * palette w S (bin w b) := by
  classical
  rw [palette_bin hw]
  by_cases hb : b ∈ S
  · rw [ite_eq_left hb, mul_assoc, ENNReal.mul_inv_cancel, mul_one]
    · exact hcap b
    · exact_mod_cast (Finset.card_pos.mpr ⟨b, hb⟩).ne'
    · exact ENNReal.natCast_ne_top _
  · rw [ite_eq_right hb, mul_zero]
    calc μ (bin w b) ≤ μ ∅ := by
           apply measure_mono_ae
           filter_upwards [hsupport] with v hv
           intro hbin
           exact (hb (hbin ▸ hv)).elim
         _ = 0 := measure_empty

end

end Submission.Lib.K4BinPaletteSampling.Palette
