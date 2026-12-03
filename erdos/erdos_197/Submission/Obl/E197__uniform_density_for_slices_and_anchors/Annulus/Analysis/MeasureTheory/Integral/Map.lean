-- Source in the supplied problem: Submission/Erdos197/Analysis/MeasureTheory/Integral/Map.lean

import Mathlib
namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus

open Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
open scoped ENNReal

namespace MeasureTheory.Measure

open _root_.MeasureTheory _root_.MeasureTheory.Measure

theorem integral_eq_average_comp_of_map_add {Domain Target : Type*}
    [MeasurableSpace Domain] [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {μ : Measure Domain} {first second : Domain → Domain} (hfirst : Measurable first)
    (hsecond : Measurable second)
    (hbalance : ENNReal.ofReal (1 / 2) • (Measure.map first μ + Measure.map second μ) = μ)
    {test : Domain → Target} (htest : Integrable test μ) :
    Integrable (test ∘ first) μ ∧ Integrable (test ∘ second) μ ∧
      (∫ point, test point ∂μ) = (1 / 2 : ℝ) •
        ((∫ point, test (first point) ∂μ) + ∫ point, test (second point) ∂μ) := by
  have htwo : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := calc
    _ = ENNReal.ofReal ((2 : ℝ) * (1 / 2)) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    _ = 1 := by norm_num
  have hsum : Measure.map first μ + Measure.map second μ = (2 : ℝ≥0∞) • μ := by
    simpa only [smul_smul, htwo, one_smul] using congrArg ((2 : ℝ≥0∞) • ·) hbalance
  have hboth : Integrable test (Measure.map first μ + Measure.map second μ) :=
    hsum ▸ htest.smul_measure (by norm_num)
  have hleft := hboth.left_of_add_measure
  have hright := hboth.right_of_add_measure
  refine ⟨hleft.comp_aemeasurable hfirst.aemeasurable,
    hright.comp_aemeasurable hsecond.aemeasurable, ?_⟩
  conv_lhs => rw [← hbalance]
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), integral_add_measure hleft hright,
    integral_map hfirst.aemeasurable hleft.aestronglyMeasurable,
    integral_map hsecond.aemeasurable hright.aestronglyMeasurable]

theorem ae_eq_comp_of_ae_le_of_map_add {Domain : Type*} [MeasurableSpace Domain]
    {μ : Measure Domain} {first second : Domain → Domain} (hfirst : Measurable first)
    (hsecond : Measurable second)
    (hbalance : ENNReal.ofReal (1 / 2) • (Measure.map first μ + Measure.map second μ) = μ)
    {rank : Domain → ℝ} (hrank : Integrable rank μ)
    (hleFirst : ∀ᵐ point ∂μ, rank (first point) ≤ rank point)
    (hleSecond : ∀ᵐ point ∂μ, rank (second point) ≤ rank point) :
    (rank ∘ first) =ᵐ[μ] rank ∧ (rank ∘ second) =ᵐ[μ] rank := by
  obtain ⟨hleft, hright, havg⟩ := integral_eq_average_comp_of_map_add hfirst hsecond hbalance hrank
  have hleLeft := integral_mono_ae hleft hrank hleFirst
  have hleRight := integral_mono_ae hright hrank hleSecond
  simp only [Function.comp_apply] at hleLeft hleRight ⊢
  rw [smul_eq_mul] at havg
  have heqLeft : (∫ point, rank (first point) ∂μ) = ∫ point, rank point ∂μ := by linarith
  have heqRight : (∫ point, rank (second point) ∂μ) = ∫ point, rank point ∂μ := by linarith
  exact ⟨(integral_eq_iff_of_ae_le hleft hrank hleFirst).mp heqLeft,
    (integral_eq_iff_of_ae_le hright hrank hleSecond).mp heqRight⟩

end MeasureTheory.Measure

end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
