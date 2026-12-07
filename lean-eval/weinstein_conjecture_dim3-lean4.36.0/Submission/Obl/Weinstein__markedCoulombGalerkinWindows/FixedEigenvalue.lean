-- Adapted from this LOT tree, o070/x0171 at deb4397, FixedEigenvalue.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, FixedEigenvalue.lean.
-- Adapted from this LOT tree, o060/x0158 at 6ed1315, FixedEigenvalue.lean.
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Prod

/-! # A common scalar shift for a family of normal Hessians -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FixedEigenvalue

open MeasureTheory MeasureTheory.Measure Set Filter Function

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private def difference (T : V →L[ℝ] V) (s : ℝ) := T - s • ContinuousLinearMap.id ℝ V

private theorem finite_singular (T : V →L[ℝ] V) :
    Set.Finite {s : ℝ | (difference T s).det = 0} := by
  apply (Module.End.finite_hasEigenvalue T.toLinearMap).subset
  intro s hs
  change Module.End.HasEigenvalue T.toLinearMap s
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def]
  exact LinearMap.det_eq_zero_iff_ker_ne_bot.mp hs

/-- For almost every scalar, a measurable family of linear maps into a copy
of its domain is injective after adding the scalar times the identification. -/
theorem ae_shift {P : Type*} [MeasurableSpace P] (μ : Measure P) [SFinite μ]
    (B : V ≃L[ℝ] W) (A : P → V →L[ℝ] W) (hA : @Measurable _ _ _ (borel _) A) :
    ∀ᵐ s : ℝ, ∀ᵐ p ∂μ, Injective (A p + s • B.toContinuousLinearMap) := by
  borelize (V →L[ℝ] W) (V →L[ℝ] V)
  let T (p : P) := -(B.symm.toContinuousLinearMap.comp (A p))
  have hT : Measurable T :=
    ((ContinuousLinearMap.compL ℝ V W V B.symm.toContinuousLinearMap).continuous.measurable.comp hA).neg
  have hdet : Measurable (fun q : P × ℝ => (difference (T q.1) q.2).det) :=
    ContinuousLinearMap.continuous_det.measurable.comp <|
      (hT.comp measurable_fst).sub (measurable_snd.smul measurable_const)
  have hgood : ∀ᵐ s : ℝ, ∀ᵐ p ∂μ, (difference (T p) s).det ≠ 0 := by
    apply (ae_ae_comm (hdet (measurableSet_singleton 0).compl)).mp
    apply Eventually.of_forall
    intro p
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using
      (finite_singular (T p)).measure_zero (μ := (volume : Measure ℝ))
  filter_upwards [hgood] with s hs
  filter_upwards [hs] with p hp
  intro u v huv
  apply ((difference (T p) s).toContinuousLinearEquivOfDetNeZero hp).injective
  have he := congrArg (fun w : W => -(B.symm w)) huv
  simpa [difference,T, map_add, map_smul, neg_add, sub_eq_add_neg, add_comm] using he

/-- One arbitrarily small positive coefficient works for countably many
normal Hessians and almost every parameter simultaneously. -/
theorem exists_small_shift {P J : Type*} [MeasurableSpace P] [Countable J]
    (μ : Measure P) [SFinite μ] (B : V ≃L[ℝ] W) (A : J → P → V →L[ℝ] W)
    (hA : ∀ j, @Measurable _ _ _ (borel _) (A j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Ioo 0 ε, ∀ᵐ p ∂μ, ∀ j, Injective (A j p + s • B.toContinuousLinearMap) := by
  have h : ∀ᵐ s : ℝ, ∀ j, ∀ᵐ p ∂μ, Injective (A j p + s • B.toContinuousLinearMap) :=
    ae_all_iff.mpr (fun j => ae_shift μ B (A j) (hA j))
  have hpos : (volume : Measure ℝ) (Ioo 0 ε) ≠ 0 := ((measure_Ioo_pos volume).mpr hε).ne'
  obtain ⟨s,hs,hgood⟩ := exists_mem_of_measure_ne_zero_of_ae hpos (ae_mono Measure.restrict_le_self h)
  exact ⟨s,hs,ae_all_iff.mpr hgood⟩

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FixedEigenvalue
