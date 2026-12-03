import Mathlib

namespace Submission.Obl.k4_stable_native_signal_oscillation
open MvPolynomial Set Metric MeasureTheory

lemma polynomial_sublevel_of_control (D m N : ℕ)
    (hcontrol : ∀ K : ℝ, 2 ≤ K →
      ∀ (P : MvPolynomial (Fin 3) ℝ), P.totalDegree ≤ D →
      ∀ (E : Set (EuclideanSpace ℝ (Fin 3))) (V : ℝ), 0 ≤ V →
      E ⊆ closedBall 0 K → ENNReal.ofReal ((K ^ m)⁻¹) ≤ volume E →
      (∀ x ∈ E, |eval (fun i => x i) P| ≤ V) →
      ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ 3 * K → |eval (fun i => x i) P| ≤ K ^ N * V)
    (K : ℝ) (hK : 2 ≤ K) (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ D)
    (L : ℝ) (hL : 0 < L) (x₀ : EuclideanSpace ℝ (Fin 3))
    (hx₀ : ‖x₀‖ ≤ 3 * K) (hmax : |eval (fun i => x₀ i) P| = L) :
    volume {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ K ∧
      |eval (fun i => x i) P| ≤ L / K ^ (N + 1)} < ENNReal.ofReal ((K ^ m)⁻¹) := by
  have hKpos : 0 < K := by linarith
  by_contra! hmass
  have h := hcontrol K hK P hP
    {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ K ∧ |eval (fun i => x i) P| ≤ L / K ^ (N + 1)}
    (L / K ^ (N + 1)) (by positivity) (fun x hx => mem_closedBall_zero_iff.mpr hx.1)
    hmass (fun _ hx => hx.2) x₀ hx₀
  rw [hmax] at h
  have heq : K ^ N * (L / K ^ (N + 1)) = L / K := by
    rw [pow_succ]
    field_simp
  rw [heq] at h
  exact (not_le_of_gt (div_lt_self hL (by linarith))) h

lemma bad_base_mass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (base : X → EuclideanSpace ℝ (Fin 3)) (hb : Measurable base)
    (K : ℝ) (hK : 0 < K) (A : ℕ)
    (hmap : μ.map base ≤ ENNReal.ofReal K • volume)
    (W : Set (EuclideanSpace ℝ (Fin 3))) (hW : MeasurableSet W)
    (hsmall : volume W ≤ ENNReal.ofReal ((K ^ (A + 1))⁻¹)) :
    μ (base ⁻¹' W) ≤ ENNReal.ofReal ((K ^ A)⁻¹) := by
  calc
    μ (base ⁻¹' W) = μ.map base W := (Measure.map_apply hb hW).symm
    _ ≤ (ENNReal.ofReal K • volume) W := hmap W
    _ = ENNReal.ofReal K * volume W := by rw [Measure.smul_apply, smul_eq_mul]
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal ((K ^ (A + 1))⁻¹) := by gcongr
    _ = ENNReal.ofReal ((K ^ A)⁻¹) := by
      rw [← ENNReal.ofReal_mul hK.le]
      congr 1
      rw [pow_succ]
      field_simp

end Submission.Obl.k4_stable_native_signal_oscillation
