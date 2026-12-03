import Submission.Obl.br3_projective_slice_estimate.Operator

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal

namespace Submission.Obl.br3_projective_slice_estimate

/-- Separate the last, height coordinate of Euclidean three-space. -/
def joinMeasurableEquiv : Output ≃ᵐ E3 :=
  (((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm).trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

lemma joinMeasurableEquiv_apply (q : Output) :
    joinMeasurableEquiv q = join q.1 q.2 := by
  ext i
  fin_cases i <;> rfl

lemma measurePreserving_joinMeasurableEquiv : MeasurePreserving joinMeasurableEquiv := by
  apply (PiLp.volume_preserving_toLp (Fin 3)).comp
  apply (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm.comp
  exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin 2))

/-- Transfer the chart estimate to the original Euclidean output norm. -/
lemma slice_norm_le_chart {h : E2 → ℝ}
    (hh : ∀ q : E2, ‖q‖ ≤ (200 : ℝ) → h q = Real.sqrt (1 + ‖q‖ ^ 2))
    {a : E3 → ℂ} (ha : Continuous a)
    (hasupp : tsupport a ⊆ {z : E3 | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ (1 / 8 : ℝ) ≤ z 2})
    {g : E2 → ℂ} (hg : AEStronglyMeasurable g volume)
    (hgsupp : ∀ v : E2, (3 : ℝ) < ‖v‖ → g v = 0) (lam : ℝ) :
    eLpNorm (sliceOperator lam a g) 3 volume ≤
      ENNReal.ofReal 131073 * eLpNorm (chartOperator h lam a g) 3 volume := by
  let F : Output → ℂ := fun q => sliceOperator lam a g (join q.1 q.2)
  have hT := stronglyMeasurable_sliceOperator lam ha hg
  have hF : StronglyMeasurable F :=
    hT.comp_measurable contDiff_join.continuous.measurable
  have hnorm : eLpNorm F 3 volume = eLpNorm (sliceOperator lam a g) 3 volume := by
    have hp := eLpNorm_comp_measurePreserving (p := (3 : ℝ≥0∞))
      hT.aestronglyMeasurable measurePreserving_joinMeasurableEquiv
    simpa only [Function.comp_def, joinMeasurableEquiv_apply] using hp
  have hcomp : F ∘ projCoords = chartOperator h lam a g := by
    funext q
    exact (chartOperator_eq_slice_projCoords hh hasupp hgsupp lam q).symm
  have hp := eLpNorm_three_projective_le F hF (fun q hq => by
    apply sliceOperator_zero_of_height hasupp
    change q.1 ∉ Icc (1 / 8 : ℝ) 2
    exact hq)
  rw [hnorm, hcomp] at hp
  exact hp

end Submission.Obl.br3_projective_slice_estimate
