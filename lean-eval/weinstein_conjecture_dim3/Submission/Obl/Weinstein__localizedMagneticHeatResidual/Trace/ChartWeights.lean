-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Trace/ChartWeights.lean.
-- Adapted from this LOT tree, o022/x0046 at b2372b6, Submission/Obl/Weinstein__abelianDiracGradingAsymptotic/ChartWeights.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Trace.NormalCharts

/-! # Squared partitions of unity for centered heat columns -/

noncomputable section

namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Trace

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Obl.Weinstein__smallCurvaturePrimitive
open Set Metric Real
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- Smooth weights supported strictly inside their chart boxes whose squares
sum to one. They permit the column from each chart to be squared separately. -/
theorem squared_chart_weights (c : BoxCover I M) {b : ℝ} (hb : b ≤ 1)
    (hcover : ∀ x : M, ∃ i, x ∈ c.chart i '' ball 0 b) :
    ∃ χ : Fin c.size → M → ℝ,
      (∀ i, ContMDiff I 𝓘(ℝ) ∞ (χ i) ∧ tsupport (χ i) ⊆ c.chart i '' ball 0 b) ∧
      (∀ i x, χ i x ∈ Icc 0 1) ∧ ∀ x, ∑ i, (χ i x)^2 = 1 := by
  classical
  let U i := c.chart i '' ball (0 : BoxSpace) b
  have hopen i : IsOpen (U i) := (c.chart i).isOpen_image_of_subset_source isOpen_ball
    (fun x hx => (c.smooth i x (box_in_double (box_ball ▸ ball_subset_ball hb hx))).1)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hopen
    (fun x _ => mem_iUnion.mpr (hcover x))
  let d x := ∑ i, (ρ i x)^2
  have hpos x : 0 < d x := by
    obtain ⟨j,hj⟩ := ρ.toPartitionOfUnity.exists_pos (mem_univ x)
    exact (sq_pos_of_pos hj).trans_le
      (Finset.single_le_sum (fun i _ => sq_nonneg (ρ i x)) (Finset.mem_univ j))
  have hd : ContMDiff I 𝓘(ℝ) ∞ d := ContMDiff.sum fun i _ => (ρ i).contMDiff.pow 2
  have hs : ContMDiff I 𝓘(ℝ) ∞ (fun x => √(d x)) := fun x =>
    (Real.contDiffAt_sqrt (hpos x).ne').contMDiffAt.comp x (hd x)
  let χ i x := ρ i x * (√(d x))⁻¹
  have hsum x : ∑ i, (χ i x)^2 = 1 := by
    simp only [χ,mul_pow,← Finset.sum_mul,inv_pow, sq_sqrt (hpos x).le]
    exact mul_inv_cancel₀ (hpos x).ne'
  refine ⟨χ,fun i => ⟨(ρ i).contMDiff.mul (hs.inv₀ fun x => (sqrt_pos.mpr (hpos x)).ne'),
    tsupport_mul_subset_left.trans (hρ i)⟩,fun i x => ⟨?_,?_⟩,hsum⟩
  · exact mul_nonneg (ρ.nonneg i x) (inv_nonneg.mpr (sqrt_nonneg _))
  · have hm := (Finset.single_le_sum (fun j _ => sq_nonneg (χ j x)) (Finset.mem_univ i)).trans_eq (hsum x)
    nlinarith

end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Trace
