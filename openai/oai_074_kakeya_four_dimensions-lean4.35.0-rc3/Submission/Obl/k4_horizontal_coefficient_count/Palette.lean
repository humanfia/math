import Submission.Obl.k4_horizontal_coefficient_count.Common

namespace Submission.Obl.k4_horizontal_coefficient_count

open MeasureTheory Set
open scoped BigOperators ENNReal

theorem sum_fiber_weight_le {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (code : ι → κ)
    (w : κ → ENNReal) (C : ENNReal)
    (hcount : ∀ q ∈ S.image code, ((S.filter (fun i => code i = q)).card : ENNReal) ≤ C) :
    ∑ i ∈ S, w (code i) ≤ C * ∑ q ∈ S.image code, w q := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := S) (t := S.image code) (g := code)
    (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩) (fun i => w (code i)),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  calc
    _ = ∑ _i ∈ S.filter (fun i => code i = q), w q := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = ((S.filter (fun i => code i = q)).card : ENNReal) * w q := by simp
    _ ≤ C * w q := mul_le_mul' (hcount q hq) le_rfl

/-- Summing a palette over distinct integer floor cells never costs the
number of velocity bins. -/
theorem sum_floor_palette_le (π : Measure ℝ) (χ : ℝ) (V : Finset ℤ) :
    ∑ v ∈ V, π {w : ℝ | ⌊w / χ⌋ = v} ≤ π univ := by
  have hdisj : (V : Set ℤ).PairwiseDisjoint (fun v => {w : ℝ | ⌊w / χ⌋ = v}) := by
    intro v hv v' hv' hne
    apply Set.disjoint_left.mpr
    intro w hw hw'
    exact hne (hw.symm.trans hw')
  have hm (v : ℤ) : MeasurableSet {w : ℝ | ⌊w / χ⌋ = v} :=
    (Int.measurable_floor.comp (measurable_id.div_const χ)) (measurableSet_singleton v)
  rw [← measure_biUnion_finset hdisj (fun v _ => hm v)]
  exact measure_mono (subset_univ _)

theorem floor_cell_eq_Ico {χ : ℝ} (hχ : 0 < χ) (v : ℤ) :
    {w : ℝ | ⌊w / χ⌋ = v} = Ico ((v : ℝ) * χ) (((v : ℝ) + 1) * χ) := by
  ext w
  simp only [mem_ofPred_eq, Int.floor_eq_iff, mem_Ico]
  exact and_congr (le_div_iff₀ hχ) (div_lt_iff₀ hχ)

theorem sum_Ico_palette_le (π : Measure ℝ) {χ : ℝ} (hχ : 0 < χ) (V : Finset ℤ) :
    (∑ v ∈ V, π (Ico ((v : ℝ) * χ) (((v : ℝ) + 1) * χ))) ≤ π univ := by
  simpa only [floor_cell_eq_Ico hχ] using sum_floor_palette_le π χ V

/-- A uniform count of labels over each original velocity bin gives a
palette-weighted budget, without a loss for the velocity grid itself. -/
theorem sum_label_palette_le {ι : Type*} (S : Finset ι) (code : ι → ℤ)
    (π : Measure ℝ) {χ : ℝ} (hχ : 0 < χ) (C : ENNReal)
    (hcount : ∀ v ∈ S.image code, ((S.filter (fun i => code i = v)).card : ENNReal) ≤ C) :
    (∑ i ∈ S, π (Ico ((code i : ℝ) * χ) (((code i : ℝ) + 1) * χ))) ≤ C * π univ := by
  exact (sum_fiber_weight_le S code
    (fun v => π (Ico ((v : ℝ) * χ) (((v : ℝ) + 1) * χ))) C hcount).trans
      (mul_le_mul' le_rfl (sum_Ico_palette_le π hχ (S.image code)))

end Submission.Obl.k4_horizontal_coefficient_count
