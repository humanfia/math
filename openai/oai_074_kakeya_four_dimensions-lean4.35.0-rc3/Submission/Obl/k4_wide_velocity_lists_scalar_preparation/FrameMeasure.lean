import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.Model

namespace Submission.Obl.k4_wide_velocity_lists_scalar_preparation

open MeasureTheory Set

namespace Data.ListFrame

variable {α : Type} [MeasurableSpace α] {cfg : Data α} {k : ℕ} {r v m ε : ℝ}
    (f : ListFrame cfg k r v m ε)

/-- Incoming normalized laws are finite before any terminal list is pooled. -/
theorem total_mass_le : f.law univ ≤ ENNReal.ofReal (cfg.N k ^ ε) := by
  letI : IsProbabilityMeasure f.prior := f.prior_probability
  have hsum := measure_add_measure_compl (μ := f.law)
    (MeasurableSet.univ.prod (measurableSet_Icc (a := (0 : ℝ)) (b := 1)))
  rw [f.time_support, add_zero] at hsum
  calc
    _ = f.law (univ ×ˢ Icc (0 : ℝ) 1) := hsum.symm
    _ ≤ (ENNReal.ofReal (cfg.N k ^ ε) • f.prior.prod volume) (univ ×ˢ Icc (0 : ℝ) 1) :=
      f.law_domination _
    _ = _ := by simp [Measure.smul_apply, Measure.prod_prod]

theorem finite_law : IsFiniteMeasure f.law :=
  ⟨f.total_mass_le.trans_lt ENNReal.ofReal_lt_top⟩

end Data.ListFrame

end Submission.Obl.k4_wide_velocity_lists_scalar_preparation
