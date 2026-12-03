import Submission.Obl.k4_scalar_candidate_original_return.OldGraphControl
import Submission.Obl.k4_scalar_terminal_chart_packet_extraction.QuadBounds

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_candidate_original_return

open MeasureTheory Set MvPolynomial

/-- Remez on an enlarged original moving rectangle controls the coefficients
of the graph normalized on the entire original rectangle. -/
theorem expanded_sublevel_coefficient_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Poly), G.totalDegree ≤ 2 →
      ∀ K Δ h t₀ u v η : ℝ, 1 ≤ K → 0 < Δ → 0 ≤ h → 0 < η →
        ENNReal.ofReal (η * ((Δ + 2 * h) * (2 * (K * Δ + (K + 1) * h)))) ≤
          volume {z : ℝ × ℝ | z.1 ∈ Icc (t₀ - h) (t₀ + Δ + h) ∧
            |z.2 - (u + v * z.1)| ≤ K * Δ + (K + 1) * h ∧
            |eval ![z.1, z.2] G| ≤ 3 * K} →
        ∀ d, |(rectanglePolynomial G t₀ Δ u v (K * Δ)).coeff d| ≤ C * K * (η ^ 4)⁻¹ := by
  obtain ⟨C, hC, hcoeff⟩ :=
    Submission.Lib.K4PolynomialRemezThree.exists_coefficient_bound_on_unit_cube 2 2
  refine ⟨C * 8957952, by positivity, ?_⟩
  intro G hG K Δ h t₀ u v η hK hΔ hh hη hmass d
  have hK0 : 0 < K := by linarith only [hK]
  let w := K * Δ + (K + 1) * h
  have hw : 0 < w := by dsimp [w]; positivity
  have hq : 0 < Δ + 2 * h := by positivity
  have hvol : ENNReal.ofReal (η * ((Δ + 2 * h) * (2 * w))) ≤
      volume {z : ℝ × ℝ | z.1 ∈ Icc (t₀ - h) ((t₀ - h) + (Δ + 2 * h)) ∧
        |z.2 - (u + v * z.1)| ≤ w ∧ |eval ![z.1, z.2] G| ≤ 3 * K} := by
    simpa only [show (t₀ - h) + (Δ + 2 * h) = t₀ + Δ + h by ring] using hmass
  let Q := rectanglePolynomial G t₀ Δ u v (K * Δ)
  have hQ : Q.totalDegree ≤ 2 := (rectanglePolynomial_degree G _ _ _ _ _).trans hG
  have hbound : ∀ z ∈ Icc (0 : Fin 2 → ℝ) 1,
      |eval z Q| ≤ 8957952 * K * (η ^ 4)⁻¹ := by
    intro z hz
    have hz0l : 0 ≤ z 0 := hz.1 0
    have hz0u : z 0 ≤ 1 := hz.2 0
    have hz1l : 0 ≤ z 1 := hz.1 1
    have hz1u : z 1 ≤ 1 := hz.2 1
    let t := t₀ + Δ * z 0
    let y := u + v * t + (K * Δ) * z 1
    have ht : t ∈ Icc (t₀ - h) ((t₀ - h) + (Δ + 2 * h)) := by
      dsimp [t]
      constructor <;> nlinarith only [mul_nonneg hΔ.le hz0l,
        mul_nonneg hΔ.le (sub_nonneg.mpr hz0u), hh]
    have hdist : |y - (u + v * t)| ≤ w := by
      have habs : |z 1| ≤ 1 := abs_le.mpr ⟨by linarith only [hz1l], hz1u⟩
      calc
        _ = (K * Δ) * |z 1| := by
          dsimp [y]
          rw [add_sub_cancel_left, abs_mul, abs_of_pos (mul_pos hK0 hΔ)]
        _ ≤ K * Δ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left habs (mul_pos hK0 hΔ).le
        _ ≤ w := by
          dsimp [w]
          exact le_add_of_nonneg_right (mul_nonneg (by linarith only [hK]) hh)
    have hratio : |y - (u + v * t)| / w ≤ 1 := (div_le_one hw).mpr hdist
    have hratio0 : 0 ≤ |y - (u + v * t)| / w := div_nonneg (abs_nonneg _) hw.le
    have hsquare : (3 + |y - (u + v * t)| / w) ^ 2 ≤ 16 := by
      nlinarith only [hratio, hratio0]
    have hr := k4_scalar_terminal_chart_packet_extraction.quad_remez_parallelogram
      (k4_scalar_terminal_chart_packet_extraction.isQuad2_eval G hG) hq hw hη hvol t ht y
    change |eval z (rectanglePolynomial G t₀ Δ u v (K * Δ))| ≤ _
    rw [rectanglePolynomial_eval]
    change |eval ![t, y] G| ≤ _
    apply hr.trans
    calc
      _ ≤ 186624 * (3 * K) * 16 / η ^ 4 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsquare (by positivity)) (by positivity)
      _ = _ := by rw [div_eq_mul_inv]; ring
  apply (hcoeff Q hQ _ (by positivity) hbound d).trans_eq
  ring

end Submission.Obl.k4_scalar_candidate_original_return
