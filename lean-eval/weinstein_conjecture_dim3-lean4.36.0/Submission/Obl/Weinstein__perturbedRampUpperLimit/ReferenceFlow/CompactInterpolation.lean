-- Adapted from this LOT tree, o058/x0145 at 045cb13, CompactInterpolation.lean.
-- Adapted from this LOT tree, o008/x0024 at 4f740b0, CompactInterpolation.lean.
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Compactness by interpolation between quadratic and sixth moments -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CompactInterpolation

open Set Filter Metric MeasureTheory
open scoped Topology

theorem fourth_moment {X : Type*} {m : MeasurableSpace X} {μ : Measure X} {f : X → ℝ}
    (hf : 0 ≤ᵐ[μ] f) (h₂ : MemLp f 2 μ) (h₆ : MemLp (fun x => f x ^ 3) 2 μ) :
    (∫ x, f x ^ 4 ∂μ) ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, f x ^ 6 ∂μ) := by
  have hp : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hp hf (hf.mono fun x hx => pow_nonneg hx 3)
    (by simpa using h₂) (by simpa using h₆)
  simpa only [Real.sqrt_eq_rpow,one_div,Real.rpow_two,← pow_mul,show 3*2 = 6 by decide,
    show ∀ z : ℝ, z * z^3 = z^4 by intro z; ring] using h

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- A fourth-power interpolation estimate transfers compactness from the weaker norm. -/
theorem compact_of_fourth_power (L : X →L[ℝ] Y) (T : X →L[ℝ] Z) (hc : IsCompactOperator L)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖T x‖^4 ≤ C*‖L x‖*‖x‖^3) : IsCompactOperator T := by
  classical
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one).mpr
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  rw [Metric.totallyBounded_iff]
  let B : Set X := closedBall 0 1
  have hB : TotallyBounded (L '' B) := (IsCompactOperator.isCompact_closure_image_closedBall (f := L.toLinearMap) hc 1).totallyBounded.subset
    subset_closure
  intro ε hε
  let δ := ε^4/(1+8*C)
  have hden : 0 < 1+8*C := by positivity
  have hδ : 0 < δ := div_pos (pow_pos hε _) hden
  obtain ⟨F,hF,fin,cover⟩ := Metric.finite_approx_of_totallyBounded hB δ hδ
  choose center hmem hval using fun y : F => hF y.property
  let := fin.fintype
  refine ⟨Set.range (fun y : F => T (center y)),Set.finite_range _,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hnear⟩ := Set.mem_iUnion₂.mp (cover ⟨x,hx,rfl⟩)
  let i : F := ⟨y,hy⟩
  refine Set.mem_iUnion₂.mpr ⟨_,⟨i,rfl⟩,?_⟩
  have hd : ‖x-center i‖ ≤ 2 := by
    have h₁ : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have h₂ : ‖center i‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmem i)
    linarith [norm_sub_le x (center i)]
  have hsmall : ‖L (x-center i)‖ < δ := by
    rw [map_sub,hval i]
    simpa only [mem_ball,dist_eq_norm,i] using hnear
  rw [mem_ball,dist_eq_norm]
  change ‖T x-T (center i)‖ < ε
  rw [← T.map_sub]
  apply lt_of_pow_lt_pow_left₀ 4 hε.le
  calc
    _ ≤ C*‖L (x-center i)‖*‖x-center i‖^3 := h _
    _ ≤ (1+8*C)*‖L (x-center i)‖ := by
      have hcube : ‖x-center i‖^3 ≤ 2^3 := pow_le_pow_left₀ (norm_nonneg _) hd _
      nlinarith only [mul_nonneg (norm_nonneg (L (x-center i))) hC,
        mul_le_mul_of_nonneg_left hcube (mul_nonneg hC (norm_nonneg (L (x-center i)))),
        norm_nonneg (L (x-center i))]
    _ < (1+8*C)*δ := mul_lt_mul_of_pos_left hsmall hden
    _ = ε^4 := by dsimp only [δ]; field_simp

omit [CompleteSpace Z] in
theorem continuous_diagonal (B : Y →L[ℝ] Y →L[ℝ] Z) : Continuous (fun v => B v v) :=
  (B.continuous.comp continuous_id).clm_apply continuous_id

omit [NormedSpace ℝ Z] [CompleteSpace Z] in
/-- A continuous diagonal evaluated on a compact linear image is compact on bounded sets. -/
theorem compact_diagonal (T : X →L[ℝ] Y) (hc : IsCompactOperator T) (D : Y → Z) (hD : Continuous D)
    {S : Set X} (hS : Bornology.IsBounded S) : IsCompact (closure ((D ∘ T) '' S)) := by
  obtain ⟨K,hK,hsub⟩ := IsCompactOperator.image_subset_compact_of_bounded (f := T.toLinearMap) hc hS
  rw [Set.image_comp]
  exact (hK.image hD).of_isClosed_subset isClosed_closure
    (closure_minimal (Set.image_mono hsub) (hK.image hD).isClosed)

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CompactInterpolation
