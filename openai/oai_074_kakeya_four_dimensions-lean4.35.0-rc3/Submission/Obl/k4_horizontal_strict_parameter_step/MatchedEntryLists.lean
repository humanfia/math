/- Adapted from this LOT tree, obligation o245, session x0852,
branch x0852 at 284f3abd62fca77df9833a51ed09d79dce656f03, file `Submission/Obl/k4_horizontal_interior_parameter_bootstrap/MatchedEntryLists.lean`.
Namespace and internal imports changed to o272; earlier provenance is retained. -/
import Submission.Obl.k4_horizontal_strict_parameter_step.NativePredictor
import Submission.Obl.k4_scalar_grid_parameter_preparation.PaletteScaledCellCount

namespace Submission.Obl.k4_horizontal_strict_parameter_step

open MeasureTheory Set

noncomputable section

/-- Successful polynomial comparisons turn the earlier original domain floors
into a short list. The earlier witnesses may extend beyond the current pair fibre;
the comparison therefore holds on their whole parameter/time product. -/
theorem matched_original_entry_list_card {α ι : Type*} [MeasurableSpace α]
    [DecidableEq ι] (μ : Measure (α × ℝ)) [IsFiniteMeasure μ]
    (b : α → Fin 6 → ℝ) (hb : Measurable b) (h : Fin 6 → ℝ)
    (S : Finset ι) (E : ι → Set (α × ℝ)) (f : ι → Fin 6 → ℝ)
    (I P Q : Set ℝ) (R : Set (α × ℝ)) (hR : MeasurableSet R)
    (hdisj : (↑S : Set ι).PairwiseDisjoint E)
    (hmeas : ∀ i ∈ S, MeasurableSet (E i))
    (hlocated : ∀ i ∈ S, ∀ p ∈ E i,
      p ∈ R ∧ p.2 ∈ I ∧ b p.1 0 ∈ P ∧ b p.1 1 ∈ Q)
    (error comparisonError : ℝ)
    (hfit : ∀ i ∈ S, ∀ᵐ p ∂μ, p ∈ E i →
      |b p.1 2 + p.2 * b p.1 5 - predictor (f i) p.2 (b p.1 0) (b p.1 1)| ≤ error)
    (hcomparison : ∀ i ∈ S, ∀ t ∈ I, ∀ p ∈ P, ∀ q ∈ Q,
      |predictor (f i) t p q - predictor h t p q| ≤ comparisonError)
    {δ T C : ℝ} (hδ : 0 < δ) (hT : 0 < T) (hC : 0 ≤ C)
    (palette : ENNReal) (hpalette : palette ≠ 0) (hpalette_top : palette ≠ ⊤)
    (hfloor : ∀ i ∈ S, ENNReal.ofReal (δ * T) * palette ≤ μ (E i))
    (hcap : μ {p | p ∈ R ∧
      |b p.1 2 + p.2 * b p.1 5 - predictor h p.2 (b p.1 0) (b p.1 1)| ≤
        error + comparisonError} ≤ ENNReal.ofReal (C * T) * palette) :
    (S.card : ℝ) ≤ C / δ := by
  let Band : Set (α × ℝ) := {p | p ∈ R ∧
    |b p.1 2 + p.2 * b p.1 5 - predictor h p.2 (b p.1 0) (b p.1 1)| ≤
      error + comparisonError}
  have hf : Measurable (fun p : α × ℝ =>
      |b p.1 2 + p.2 * b p.1 5 - predictor h p.2 (b p.1 0) (b p.1 1)|) := by
    unfold predictor
    fun_prop
  have hBand : MeasurableSet Band := hR.inter (measurableSet_le hf measurable_const)
  have hsub (i : ι) (hi : i ∈ S) : E i ≤ᵐ[μ] Band := by
    filter_upwards [hfit i hi] with p hp hpE
    obtain ⟨hpR, hpI, hpP, hpQ⟩ := hlocated i hi p hpE
    refine ⟨hpR, ?_⟩
    exact (abs_sub_le _ (predictor (f i) p.2 (b p.1 0) (b p.1 1)) _).trans
      (add_le_add (hp hpE) (hcomparison i hi p.2 hpI _ hpP _ hpQ))
  have hmass (i : ι) (hi : i ∈ S) : μ (E i ∩ Band) = μ (E i) := by
    apply measure_congr
    filter_upwards [hsub i hi] with p hp
    exact propext ⟨fun he => he.1, fun he => ⟨he, hp he⟩⟩
  have hcount := Submission.Obl.k4_scalar_grid_parameter_preparation.palette_scaled_old_cell_count
    μ S (fun i => E i ∩ Band)
    (fun i hi i' hi' hne => (hdisj hi hi' hne).mono inter_subset_left inter_subset_left)
    (fun i hi => (hmeas i hi).inter hBand) Band
    (fun i hi => inter_subset_right) (δ * T) (C * T) (mul_pos hδ hT)
    (mul_nonneg hC hT.le) palette hpalette hpalette_top
    (fun i hi => (hfloor i hi).trans_eq (hmass i hi).symm) hcap
  exact hcount.trans_eq (by field_simp)

end

end Submission.Obl.k4_horizontal_strict_parameter_step
