/- Adapted from: here:o267
   Original proofs by session x1028, commit b8bb94c4, Submission/Obl/k4_original_potential_reference_completion/BinCells.lean. -/
import Submission.Lib.K4OriginalCellSampling.GeneralPosition

/-!
# Sampled tubes from domination at one velocity mesh

The original observation laws bound velocity bins at a specified resolution.
Full domination of the conditional velocity measure is unnecessary. The
accepted bin sampler supplies common states; their original cell masses and
base density cap give the common base set without a cell-count loss.

The sampled cell masses remain those of the original event law.
-/

namespace Submission.Lib.K4BinPaletteSampling.Sampling

noncomputable section

open Metric MeasureTheory Set MvPolynomial
open Submission.Lib.K4OriginalCellSampling.Sampling
open scoped ENNReal

/-- A common base set and positive witnesses in seven bins, using only
palette domination on bins at the requested width. -/
theorem common_base_of_bin_domination
    {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (ν : Measure X) (cell : ι → Set X) (hcell : ∀ s, MeasurableSet (cell s))
    (hdisj : Pairwise (Function.onFun Disjoint cell))
    (m : ι → ℝ≥0∞) (βc : ℝ≥0∞) (hcap : ∀ s, m s ≤ βc * ν (cell s))
    (μ : ι → Measure (EuclideanSpace ℝ (Fin 2))) [∀ s, IsProbabilityMeasure (μ s)]
    (π : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure π] (hπ0 : π univ ≠ 0)
    {K : ℝ≥0∞} {width δ R : ℝ} (hK : K ≠ ∞)
    (hdom : ∀ s b, μ s (bin width b) ≤ K * π (bin width b))
    (hδ : 0 < δ) (hw : 0 < width) {κ τ : ℝ≥0∞}
    (hb : ∀ s, StripBreadth (μ s) δ κ) (htail : ∀ s, μ s {v | R < ‖v‖} ≤ τ)
    (hgood : 686 * κ + 7 * τ < 1) (hM0 : ∑ s, m s ≠ 0) (hMtop : ∑ s, m s ≠ ∞) :
    ∃ (b : Fin 7 → Fin 2 → ℤ) (E : Set X),
      MeasurableSet E ∧ E ⊆ ⋃ s, cell s ∧
      (∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
        δ ^ 2 - 4 * width * (2 * R + width / 2) ≤
          |tripleDet (binCenter width (b i)) (binCenter width (b j))
            (binCenter width (b k))|) ∧
      (∀ i c, |binCenter width (b i) c| ≤ R + width / 2) ∧
      (1 - (686 * κ + 7 * τ)) * (∑ s, m s) / π univ ^ 7 ≤
        2 * K ^ 7 * (βc * ν E) ∧
      ∀ x ∈ E, ∃ s, x ∈ cell s ∧ ∀ i, μ s (bin width (b i)) ≠ 0 := by
  classical
  obtain ⟨b, hdet, hcen, hπpos, hmass, hcharge⟩ :=
    Submission.Lib.K4OriginalCellSampling.Sampling.exists_seven_bins_states_of_bin_domination
      m μ π hπ0 hK hdom hδ hw hb htail hgood hM0 hMtop
  set M := ∑ s, m s
  set Xmass := (1 - (686 * κ + 7 * τ)) * M / π univ ^ 7
  set keep := Finset.univ.filter (fun s => Xmass * ∏ i, π (bin width (b i)) ≤
    2 * M * ∏ i, μ s (bin width (b i)))
  let E : Set X := ⋃ s ∈ keep, cell s
  have hEm : MeasurableSet E := Finset.measurableSet_biUnion keep (fun s _ => hcell s)
  have hvol : ν E = ∑ s ∈ keep, ν (cell s) :=
    measure_biUnion_finset (fun s _ t _ hst => hdisj hst) (fun s _ => hcell s)
  have hkeep : ∑ s ∈ keep, m s ≤ βc * ν E := by
    rw [hvol, Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ => hcap s
  have hX : Xmass ≠ 0 := by
    have h1 : (1 - (686 * κ + 7 * τ)) ≠ 0 := (tsub_pos_of_lt hgood).ne'
    have h2 : π univ ^ 7 ≠ ∞ := ENNReal.pow_ne_top (measure_ne_top π univ)
    simp only [Xmass, ne_eq, ENNReal.div_eq_zero_iff, mul_eq_zero, not_or]
    exact ⟨⟨h1, hM0⟩, h2⟩
  refine ⟨b, E, hEm, ?_, hdet, hcen, ?_, ?_⟩
  · intro x hx
    obtain ⟨s, _, hs⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨s, hs⟩
  · calc Xmass ≤ 2 * K ^ 7 * ∑ s ∈ keep, m s := hmass
         _ ≤ 2 * K ^ 7 * (βc * ν E) := mul_le_mul' le_rfl hkeep
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    refine ⟨s, hxs, fun i hzero => ?_⟩
    have hc := hcharge s (Finset.mem_filter.mp hs).2 i
    change Xmass * π (bin width (b i)) ≤
      2 * M * K ^ 6 * μ s (bin width (b i)) at hc
    rw [hzero, mul_zero] at hc
    exact (mul_ne_zero hX (hπpos i)) (le_antisymm hc zero_le)

end

end Submission.Lib.K4BinPaletteSampling.Sampling
