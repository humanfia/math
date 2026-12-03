/- Adapted from: here:o204
   Session x0749, branch x0749, checked original-law sampling and geometry.
   Original source file and earlier provenance are retained below. -/
-- Original file: Submission/Obl/k4_uniform_sampled_isotropic_branches/Native/OriginalCellSevenBins.lean
import Submission.Lib.K4OriginalCellSampling.GeneralPosition

/-! Sample one common transverse seven-bin tuple under actual original
cell laws. Whole-cell retention preserves the bin witnesses and charges
only the original palette domination constant, rather than the cell count. -/

namespace Submission.Lib.K4OriginalCellSampling

open MeasureTheory Set
open scoped ENNReal BigOperators RealInnerProductSpace

theorem exists_original_common_seven_bin_cells
    {Ω I Code : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsFiniteMeasure μ] (cells : I → Set Ω)
    (hcells : ∀ i, MeasurableSet (cells i))
    (hdisjoint : Pairwise (fun i j => Disjoint (cells i) (cells j)))
    (hcell0 : ∀ i, μ (cells i) ≠ 0) (hM0 : ∑ i, μ (cells i) ≠ 0)
    (cellCode : Ω → Code) (code : I → Code)
    (hcode : ∀ i q, q ∈ cells i → cellCode q = code i)
    (velocity : Ω → EuclideanSpace ℝ (Fin 2)) (hvelocity : Measurable velocity)
    (π : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure π]
    {C κ : ENNReal} (hC : C ≠ ∞) {width separation speed : ℝ}
    (hwidth : 0 < width) (hseparation : 0 < separation)
    (hpalette : ∀ i β,
      μ (cells i ∩ velocity ⁻¹' Sampling.bin width β) ≤
        C * μ (cells i) * π (Sampling.bin width β))
    (hstrip : ∀ i (n : EuclideanSpace ℝ (Fin 2)) offset, ‖n‖ = 1 →
      μ (cells i ∩ velocity ⁻¹' {v | |inner ℝ n v - offset| ≤ separation}) ≤ κ * μ (cells i))
    (hspeed : ∀ i q, q ∈ cells i → ‖velocity q‖ ≤ speed)
    (hgood : 686 * κ < 1) :
    ∃ (β : Fin 7 → Fin 2 → ℤ) (G : Set Ω),
      MeasurableSet G ∧ G ⊆ ⋃ i, cells i ∧
      (∀ l j t : Fin 7, l ≠ j → l ≠ t → j ≠ t →
        separation ^ 2 - 4 * width * (2 * speed + width / 2) ≤
          |Sampling.tripleDet (Sampling.binCenter width (β l)) (Sampling.binCenter width (β j))
            (Sampling.binCenter width (β t))|) ∧
      (∀ l c, |Sampling.binCenter width (β l) c| ≤ speed + width / 2) ∧
      (∀ l, π (Sampling.bin width (β l)) ≠ 0) ∧
      (1 - 686 * κ) * (∑ i, μ (cells i)) ≤ 2 * C ^ 7 * μ G ∧
      ∀ q ∈ G, ∀ l : Fin 7,
        0 < μ {q' | q' ∈ G ∧ cellCode q' = cellCode q ∧
          velocity q' ∈ Sampling.bin width (β l)} := by
  classical
  let mass : I → ENNReal := fun i => μ (cells i)
  let law : I → Measure (EuclideanSpace ℝ (Fin 2)) := fun i =>
    (mass i)⁻¹ • (μ.restrict (cells i)).map velocity
  have heval (i : I) (U : Set (EuclideanSpace ℝ (Fin 2))) (hU : MeasurableSet U) :
      law i U = (mass i)⁻¹ * μ (cells i ∩ velocity ⁻¹' U) := by
    dsimp only [law]
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hvelocity hU,
      Measure.restrict_apply (hU.preimage hvelocity), inter_comm]
  have hnormalize (i : I) (U : Set (EuclideanSpace ℝ (Fin 2))) (hU : MeasurableSet U)
      (bound : ENNReal) (hbound : μ (cells i ∩ velocity ⁻¹' U) ≤ bound * mass i) :
      law i U ≤ bound := by
    rw [heval i U hU]
    calc
      _ ≤ (mass i)⁻¹ * (bound * mass i) := mul_le_mul' le_rfl hbound
      _ = bound := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel (hcell0 i) (measure_ne_top μ _), mul_one]
  letI : ∀ i, IsProbabilityMeasure (law i) := fun i => ⟨by
    rw [heval i univ MeasurableSet.univ, preimage_univ, inter_univ]
    exact ENNReal.inv_mul_cancel (hcell0 i) (measure_ne_top μ _)⟩
  have hdom (i : I) (b : Fin 2 → ℤ) : law i (Sampling.bin width b) ≤ C * π (Sampling.bin width b) := by
    apply hnormalize i _ (Sampling.measurableSet_bin width b)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hpalette i b
  have hbreadth (i : I) : Sampling.StripBreadth (law i) separation κ := by
    intro n offset hn
    apply hnormalize i _ (measurableSet_le
      (by fun_prop : Measurable (fun v : EuclideanSpace ℝ (Fin 2) => |inner ℝ n v - offset|))
      measurable_const)
    exact hstrip i n offset hn
  have htail (i : I) : law i {v | speed < ‖v‖} ≤ 0 := by
    apply hnormalize i _ (measurableSet_lt measurable_const (by fun_prop))
    have hempty : cells i ∩ velocity ⁻¹' {v | speed < ‖v‖} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro q ⟨hq, htail⟩
      exact not_lt_of_ge (hspeed i q hq) htail
    rw [hempty, measure_empty]
    exact zero_le
  have hMtop : ∑ i, mass i ≠ ∞ := ENNReal.sum_ne_top.mpr (fun i _ => measure_ne_top μ _)
  obtain ⟨β, hdet, hcenter, hπbin, hselected, hbinfloor⟩ :=
    Sampling.exists_seven_bins_states_of_bin_domination mass law π (by simp)
      hC hdom hseparation hwidth hbreadth htail
      (by simpa only [mul_zero, add_zero] using hgood) hM0 hMtop
  simp only [measure_univ, one_pow, div_one, mul_zero, add_zero] at hselected hbinfloor
  let keep : Finset I := Finset.univ.filter (fun i =>
    (1 - 686 * κ) * (∑ j, mass j) * ∏ l, π (Sampling.bin width (β l)) ≤
      2 * (∑ j, mass j) * ∏ l, law i (Sampling.bin width (β l)))
  let G : Set Ω := ⋃ i ∈ keep, cells i
  have hG : MeasurableSet G := Finset.measurableSet_biUnion keep (fun i _ => hcells i)
  have hGmass : μ G = ∑ i ∈ keep, mass i := by
    apply measure_biUnion_finset
    · intro i _ j _ hij
      exact hdisjoint hij
    · exact fun i _ => hcells i
  have hbinpos (i : I) (hi : i ∈ keep) (l : Fin 7) :
      0 < law i (Sampling.bin width (β l)) := by
    have hbound := hbinfloor i (Finset.mem_filter.mp hi).2 l
    by_contra hnot
    have hz : law i (Sampling.bin width (β l)) = 0 := le_antisymm (le_of_not_gt hnot) zero_le
    rw [hz, mul_zero] at hbound
    have hpos : 0 < (1 - 686 * κ) * (∑ i, mass i) * π (Sampling.bin width (β l)) :=
      ENNReal.mul_pos (mul_ne_zero (tsub_pos_of_lt hgood).ne' hM0) (hπbin l)
    exact not_le_of_gt hpos hbound
  refine ⟨β, G, hG, ?_, hdet, hcenter, hπbin, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, _, hqi⟩ := mem_iUnion₂.mp hq
    exact mem_iUnion.mpr ⟨i, hqi⟩
  · rw [hGmass]
    exact hselected
  · intro q hq l
    obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.mp hq
    have hpositive : 0 < μ (cells i ∩ velocity ⁻¹' Sampling.bin width (β l)) := by
      by_contra hnot
      have hz : μ (cells i ∩ velocity ⁻¹' Sampling.bin width (β l)) = 0 :=
        le_antisymm (le_of_not_gt hnot) zero_le
      have hp := hbinpos i hi l
      rw [heval i _ (Sampling.measurableSet_bin _ _), hz, mul_zero] at hp
      exact lt_irrefl _ hp
    apply hpositive.trans_le
    apply measure_mono
    rintro q' ⟨hqi', hvelocity'⟩
    exact ⟨mem_iUnion₂.mpr ⟨i, hi, hqi'⟩, (hcode i q' hqi').trans (hcode i q hqi).symm,
      hvelocity'⟩

end Submission.Lib.K4OriginalCellSampling
