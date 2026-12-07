import Submission.Obl.k4_stable_native_signal_oscillation.PolynomialControl
import Submission.Obl.k4_stable_native_signal_oscillation.SublevelCore
import Submission.Obl.k4_stable_native_signal_oscillation.Dilation

namespace Submission.Obl.k4_stable_native_signal_oscillation
open MvPolynomial Set Metric MeasureTheory

lemma exists_polynomial_sublevel_exponent (D m : ℕ) : ∃ q : ℕ,
    ∀ K : ℝ, 2 ≤ K → ∀ (P : MvPolynomial (Fin 3) ℝ), P.totalDegree ≤ D →
    ∀ L : ℝ, 0 < L → ∀ x₀ : EuclideanSpace ℝ (Fin 3), ‖x₀‖ ≤ 3 * K →
      |eval (fun i => x₀ i) P| = L →
    volume {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ K ∧
      |eval (fun i => x i) P| ≤ L / K ^ q} < ENNReal.ofReal ((K ^ m)⁻¹) := by
  obtain ⟨N, hN, hcontrol⟩ := exists_polynomial_control D m
  refine ⟨N + 1, ?_⟩
  exact polynomial_sublevel_of_control D m N
    (fun K hK P hP E V hV hE hmass hbound => (hcontrol K hK P hP E V hV hE hmass hbound).1)

lemma measurableSet_polynomial_base_sublevel (P : MvPolynomial (Fin 3) ℝ) (K L : ℝ) (q : ℕ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ K ∧
      |eval (fun i => x i) P| ≤ L / K ^ q} :=
  (isClosed_le continuous_norm continuous_const).measurableSet.inter
    (isClosed_le (continuous_real_polynomial P).abs continuous_const).measurableSet

lemma exists_polynomial_maximum (P : MvPolynomial (Fin 3) ℝ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)), 0 ≤ L ∧ ‖x₀‖ ≤ 3 * K ∧
      |eval (fun i => x₀ i) P| = L ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ 3 * K → |eval (fun i => x i) P| ≤ L := by
  have hB : (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 * K)).Nonempty :=
    ⟨0, mem_closedBall_zero_iff.mpr (by simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hK)⟩
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 * K)).exists_isMaxOn
    hB (continuous_real_polynomial P).abs.continuousOn
  exact ⟨|eval (fun i => x₀ i) P|, x₀, abs_nonneg _, mem_closedBall_zero_iff.mp hx₀, rfl,
    fun x hx => hmax (mem_closedBall_zero_iff.mpr hx)⟩

end Submission.Obl.k4_stable_native_signal_oscillation
