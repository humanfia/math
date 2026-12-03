import Submission.Obl.k4_scalar_coefficient_clustering.Evaluation

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open Submission.Obl.k4_scalar_coefficient_clustering

noncomputable section

def scalarCoefficients (b : Fin 6 → ℝ) : Coeff := WithLp.toLp 2 ![b 2, b 5, 0]

theorem quadratic_scalarCoefficients (b : Fin 6 → ℝ) (t : ℝ) :
    quadratic (scalarCoefficients b) t = b 2 + t * b 5 := by
  simp [scalarCoefficients, quadratic]

theorem scalarCoefficients_norm_le (b : Fin 6 → ℝ) (K : ℝ)
    (hb2 : |b 2| ≤ K) (hb5 : |b 5| ≤ 2 * K) : ‖scalarCoefficients b‖ ≤ 3 * K := by
  have hh : ‖scalarCoefficients b‖ ≤ |b 2| + |b 5| := by
    simpa [scalarCoefficients] using coeff_norm_le_abs_add (scalarCoefficients b)
  linarith

def boundedScalarCoefficients (B : ℝ) (b : Fin 6 → ℝ) : Coeff :=
  if ‖scalarCoefficients b‖ ≤ B then scalarCoefficients b else 0

theorem boundedScalarCoefficients_norm_le (B : ℝ) (hB : 0 ≤ B) (b : Fin 6 → ℝ) :
    ‖boundedScalarCoefficients B b‖ ≤ B := by
  dsimp only [boundedScalarCoefficients]
  split_ifs with h
  · exact h
  · simpa only [norm_zero] using hB

theorem boundedScalarCoefficients_eq {B : ℝ} {b : Fin 6 → ℝ}
    (h : ‖scalarCoefficients b‖ ≤ B) : boundedScalarCoefficients B b = scalarCoefficients b :=
  if_pos h

theorem boundedScalarCoefficients_affine (B : ℝ) (b : Fin 6 → ℝ) :
    boundedScalarCoefficients B b 2 = 0 := by
  dsimp only [boundedScalarCoefficients]
  split_ifs
  · simp [scalarCoefficients]
  · rfl

theorem measurable_scalarCoefficients {α : Type*} [MeasurableSpace α]
    {b : α → Fin 6 → ℝ} (hb : Measurable b) : Measurable (fun l => scalarCoefficients (b l)) := by
  unfold scalarCoefficients
  fun_prop

theorem measurable_boundedScalarCoefficients {α : Type*} [MeasurableSpace α]
    (B : ℝ) {b : α → Fin 6 → ℝ} (hb : Measurable b) :
    Measurable (fun l => boundedScalarCoefficients B (b l)) := by
  have ha := measurable_scalarCoefficients hb
  exact Measurable.ite (measurableSet_le ha.norm measurable_const) ha measurable_const

end
end Submission.Obl.k4_critical_derivative_evaluation_lists
