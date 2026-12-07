import Submission.Obl.k4_quadratic_discriminant_safe_paths.Anchor

namespace Submission.Obl.k4_stable_native_signal_oscillation
open Set Metric MeasureTheory MvPolynomial
open scoped ENNReal

/-- Three-dimensional quadratic Remez on the fixed ball, obtained from the accepted
anchor sublevel estimate. The witness set may be arbitrary. -/
lemma quadratic_remez_ball (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ 2)
    (E : Set (EuclideanSpace ℝ (Fin 3))) {θ V : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hV : 0 ≤ V)
    (hE : E ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 8))
    (hmass : ENNReal.ofReal θ * volume (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 8)) ≤ volume E)
    (hbound : ∀ x ∈ E, |eval (fun i => x i) P| ≤ V) :
    ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ 1 / 8 →
      |eval (fun i => x i) P| ≤ 37748736 * (θ ^ 2)⁻¹ * V := by
  intro x hx
  by_contra! hlarge
  have hs : 576 * V < |eval (fun i => x i) P| * (θ / 256) ^ 2 := by
    have hm := mul_lt_mul_of_pos_right hlarge (by positivity : 0 < θ ^ 2)
    have heq : 37748736 * (θ ^ 2)⁻¹ * V * θ ^ 2 = 37748736 * V := by field_simp
    rw [heq] at hm
    nlinarith
  have hsub := Submission.Obl.k4_quadratic_discriminant_safe_paths.volume_anchor_sublevel_le
    P hP x hx (by positivity : 0 < θ / 256) (by linarith : θ / 256 ≤ 1)
    hV (le_refl |eval (fun i => x i) P|) hs
  have hEV : E ⊆ {y : EuclideanSpace ℝ (Fin 3) |
      y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 8) ∧ |eval (fun i => y i) P| ≤ V} :=
    fun y hy => ⟨hE hy, hbound y hy⟩
  have hvolume := hmass.trans ((measure_mono hEV).trans hsub)
  have hlt : ENNReal.ofReal (128 * (θ / 256)) *
      volume (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 8)) <
      ENNReal.ofReal θ * volume (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 8)) := by
    rw [mul_comm _ (volume _), mul_comm _ (volume _)]
    apply ENNReal.mul_lt_mul_right
    · exact ne_of_gt (measure_closedBall_pos _ _ (by norm_num))
    · exact (isCompact_closedBall _ _).measure_ne_top
    · exact (ENNReal.ofReal_lt_ofReal_iff hθ).mpr (by linarith)
  exact (not_le_of_gt hlt) hvolume

end Submission.Obl.k4_stable_native_signal_oscillation
