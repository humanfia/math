/- Adapted from: here:o204
   Session x0749, branch x0749, checked original-law sampling and geometry.
   Original source file and earlier provenance are retained below. -/
-- Original file: Submission/Obl/k4_uniform_sampled_isotropic_branches/OriginalCellCommonDiameterSet.lean
import Submission.Lib.K4OriginalCellSampling.CellLaws
import Submission.Lib.K4OriginalCellSampling.Geometry

/-! Common samples from whole original cells of small diameter. The
geometric mesh fills the real sample set without restricting the cell
laws again, so their actual strip breadth is preserved. -/

namespace Submission.Lib.K4OriginalCellSampling

open MeasureTheory Set Metric
open scoped ENNReal BigOperators RealInnerProductSpace

theorem exists_original_cell_common_diameter_set
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Z : Ω → Base) (hZ : Measurable Z)
    (cells : I → Set Ω) (hcells : ∀ i, MeasurableSet (cells i))
    (hdisjoint : Pairwise (fun i j => Disjoint (cells i) (cells j)))
    (hcell0 : ∀ i, μ (cells i) ≠ 0) (hM0 : ∑ i, μ (cells i) ≠ 0)
    {delta beta A : ℝ} (hdelta : 0 < delta) (hdelta8 : delta ≤ 1 / 8) (hbeta : 0 < beta)
    (hcap : μ.map Z ≤ ENNReal.ofReal beta • volume)
    (hcore : ∀ i q, q ∈ cells i → Z q ∈ closedBall (0 : Base) (1 / 4))
    (hdiameter : ∀ i q, q ∈ cells i → ∀ q', q' ∈ cells i → ‖Z q - Z q'‖ ≤ delta)
    (velocity : Ω → EuclideanSpace ℝ (Fin 2)) (hvelocity : Measurable velocity)
    (π : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure π]
    {C κ : ENNReal} (hC0 : C ≠ 0) (hC : C ≠ ∞) {width separation speed : ℝ}
    (hwidth : 0 < width) (hseparation : 0 < separation)
    (hpalette : ∀ i b,
      μ (cells i ∩ velocity ⁻¹' Sampling.bin width b) ≤
        C * μ (cells i) * π (Sampling.bin width b))
    (hstrip : ∀ i (n : EuclideanSpace ℝ (Fin 2)) offset, ‖n‖ = 1 →
      μ (cells i ∩ velocity ⁻¹' {v | |inner ℝ n v - offset| ≤ separation}) ≤ κ * μ (cells i))
    (hspeed : ∀ i q, q ∈ cells i → ‖velocity q‖ ≤ speed) (hgood : 686 * κ < 1)
    (hbudget : (2 * C ^ 7) * ENNReal.ofReal (beta / A) ≤ (1 - 686 * κ) * ∑ i, μ (cells i)) :
    ∃ (b : Fin 7 → Fin 2 → ℤ) (G : Set Ω) (E : Set Base),
      MeasurableSet G ∧ G ⊆ ⋃ i, cells i ∧ ENNReal.ofReal (beta / A) ≤ μ G ∧
      (∀ l j t : Fin 7, l ≠ j → l ≠ t → j ≠ t →
        separation ^ 2 - 4 * width * (2 * speed + width / 2) ≤
          |Sampling.tripleDet (Sampling.binCenter width (b l))
            (Sampling.binCenter width (b j)) (Sampling.binCenter width (b t))|) ∧
      (∀ l c, |Sampling.binCenter width (b l) c| ≤ speed + width / 2) ∧
      (∀ l, π (Sampling.bin width (b l)) ≠ 0) ∧
      MeasurableSet E ∧ E ⊆ closedBall (0 : Base) (1 / 2) ∧
      ENNReal.ofReal A⁻¹ ≤ volume E ∧
      (∀ x ∈ E, ∀ l : Fin 7, ∃ q ∈ G, ‖x - Z q‖ ≤ 3 * delta ∧
        velocity q ∈ Sampling.bin width (b l)) ∧
      ∀ q ∈ G, Z q ∈ E := by
  let cellCode : Ω → Set I := fun q => {i | q ∈ cells i}
  have hcode (i : I) (q : Ω) (hq : q ∈ cells i) : cellCode q = {i} := by
    ext j
    change q ∈ cells j ↔ j = i
    constructor
    · intro hqj
      by_contra hji
      exact Set.disjoint_left.mp (hdisjoint hji) hqj hq
    · rintro rfl
      exact hq
  obtain ⟨b, G, hGm, hGsub, hdet, hcenter, hbin, hmass, hpositive⟩ :=
    exists_original_common_seven_bin_cells μ cells hcells hdisjoint hcell0 hM0
      cellCode (fun i => {i}) hcode velocity hvelocity π hC hwidth hseparation
      hpalette hstrip hspeed hgood
  have hfactor0 : 2 * C ^ 7 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hC0)
  have hfactortop : 2 * C ^ 7 ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hC)
  have hGmass : ENNReal.ofReal (beta / A) ≤ μ G :=
    (ENNReal.mul_le_mul_iff_right hfactor0 hfactortop).mp (hbudget.trans hmass)
  have hGcore (q : Ω) (hq : q ∈ G) : Z q ∈ closedBall (0 : Base) (1 / 4) := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hGsub hq)
    exact hcore i q hi
  obtain ⟨E, hEm, hEhalf, hEvol, hEnear, hEsource⟩ := exists_original_common_mesh_set
    μ Z hZ G hdelta hdelta8 hbeta hcap hGmass hGcore (fun _ _ => True) (by
      intro q hq l
      exact ⟨q, hq, rfl, trivial⟩)
  refine ⟨b, G, E, hGm, hGsub, hGmass, hdet, hcenter, hbin, hEm, hEhalf, hEvol, ?_, hEsource⟩
  intro x hx l
  obtain ⟨q, hq, hnear, _⟩ := hEnear x hx l
  obtain ⟨q', hq'G, hcodes, hq'bin⟩ := nonempty_of_measure_ne_zero (hpositive q hq l).ne'
  obtain ⟨i, hqi⟩ := mem_iUnion.mp (hGsub hq)
  have hq'i : q' ∈ cells i := by
    change i ∈ cellCode q'
    rw [hcodes]
    exact hqi
  refine ⟨q', hq'G, ?_, hq'bin⟩
  have heq : x - Z q' = (x - Z q) + (Z q - Z q') := by abel
  rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add hnear (hdiameter i q hqi q' hq'i)).trans_eq (by ring))

end Submission.Lib.K4OriginalCellSampling
