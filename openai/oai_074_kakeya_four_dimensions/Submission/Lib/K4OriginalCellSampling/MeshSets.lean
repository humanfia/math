/- Adapted from: here:o204
   Session x0749, branch x0749, checked original-law sampling and geometry.
   Original source file and earlier provenance are retained below. -/
-- Original file: Submission/Obl/k4_uniform_sampled_isotropic_branches/OriginalCellCommonMeshSet.lean
import Submission.Lib.K4OriginalCellSampling.CellLaws
import Submission.Lib.K4OriginalCellSampling.Geometry

/-! Actual original broad cell laws give both the common seven bins and
a measurable common real sampling set. Its volume is paid by the
original source mass and cap, with the explicit sampling loss. -/

namespace Submission.Lib.K4OriginalCellSampling

open MeasureTheory Set Metric
open Submission.Lib.K4AffineMeshCaps
open scoped ENNReal BigOperators RealInnerProductSpace

theorem exists_original_cell_common_mesh_set
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Z : Ω → Base) (hZ : Measurable Z)
    (cells : I → Set Ω) (hcells : ∀ i, MeasurableSet (cells i))
    (hdisjoint : Pairwise (fun i j => Disjoint (cells i) (cells j)))
    (hcell0 : ∀ i, μ (cells i) ≠ 0) (hM0 : ∑ i, μ (cells i) ≠ 0)
    (code : I → Fin 3 → ℤ) {delta beta A : ℝ}
    (hdelta : 0 < delta) (hdelta8 : delta ≤ 1 / 8) (hbeta : 0 < beta)
    (hcap : μ.map Z ≤ ENNReal.ofReal beta • volume)
    (hcode : ∀ i q, q ∈ cells i → baseMesh delta (WithLp.ofLp (Z q)) = code i)
    (hcore : ∀ i q, q ∈ cells i → Z q ∈ closedBall (0 : Base) (1 / 4))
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
      (∀ x ∈ E, ∀ l : Fin 7, ∃ q ∈ G, ‖x - Z q‖ ≤ 2 * delta ∧
        velocity q ∈ Sampling.bin width (b l)) ∧
      ∀ q ∈ G, Z q ∈ E := by
  obtain ⟨b, G, hGm, hGsub, hdet, hcenter, hbin, hmass, hpositive⟩ :=
    exists_original_common_seven_bin_cells μ cells hcells hdisjoint hcell0 hM0
      (fun q => baseMesh delta (WithLp.ofLp (Z q))) code hcode
      velocity hvelocity π hC hwidth hseparation hpalette hstrip hspeed hgood
  have hfactor0 : 2 * C ^ 7 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hC0)
  have hfactortop : 2 * C ^ 7 ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hC)
  have hGmass : ENNReal.ofReal (beta / A) ≤ μ G :=
    (ENNReal.mul_le_mul_iff_right hfactor0 hfactortop).mp (hbudget.trans hmass)
  have hGcore (q : Ω) (hq : q ∈ G) : Z q ∈ closedBall (0 : Base) (1 / 4) := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hGsub hq)
    exact hcore i q hi
  have hwitness : ∀ q ∈ G, ∀ l : Fin 7, ∃ q' ∈ G,
      baseMesh delta (WithLp.ofLp (Z q')) = baseMesh delta (WithLp.ofLp (Z q)) ∧
        velocity q' ∈ Sampling.bin width (b l) := by
    intro q hq l
    exact nonempty_of_measure_ne_zero (hpositive q hq l).ne'
  obtain ⟨E, hEm, hEhalf, hEvol, hEwitness, hEsource⟩ :=
    exists_original_common_mesh_set μ Z hZ G hdelta hdelta8 hbeta hcap hGmass hGcore
      (fun l q => velocity q ∈ Sampling.bin width (b l)) hwitness
  exact ⟨b, G, E, hGm, hGsub, hGmass, hdet, hcenter, hbin, hEm, hEhalf, hEvol, hEwitness, hEsource⟩

end Submission.Lib.K4OriginalCellSampling
