import Submission.Port.RealIrreducible
import Submission.Obl.polynomial_semiconjugacy_exterior_chart.Polynomial

open Set Filter Topology Function Metric

namespace Submission.Obl.polynomial_semiconjugacy_exterior_chart

lemma polynomial_exterior_coordinate (H : Polynomial ℂ) (hd : 2 ≤ H.natDegree) :
    ∃ R : ℝ, ∃ b j : ℂ → ℂ, 1 ≤ R ∧
      DifferentiableOn ℂ j {w : ℂ | R < ‖w‖} ∧
      Tendsto (fun t : ℂ => ‖b t‖) (cocompact ℂ) atTop ∧
      (∀ᶠ t in cocompact ℂ, j (b t) = t) ∧
      ∀ w : ℂ, R < ‖w‖ → j (w ^ H.natDegree) = H.eval (j w) := by
  obtain ⟨φ, ψ, hφ, hψ, hφ0, hψ0, hφd, hl, hr, he⟩ :=
    reciprocalPolynomial_local_boettcher H hd
  let b : ℂ → ℂ := fun t => (φ t⁻¹)⁻¹
  let j : ℂ → ℂ := fun w => (ψ w⁻¹)⁻¹
  have hi : Tendsto (fun t : ℂ => t⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded'
  have hφt : Tendsto φ (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa only [hφ0] using hφ.differentiableAt.hasDerivAt.tendsto_nhdsNE hφd
  have hbt : Tendsto (fun t : ℂ => ‖b t‖) (cocompact ℂ) atTop :=
    tendsto_norm_cobounded_atTop.comp (tendsto_inv₀_nhdsNE_zero.comp (hφt.comp hi))
  have hjb : ∀ᶠ t in cocompact ℂ, j (b t) = t := by
    filter_upwards [(hi.mono_right nhdsWithin_le_nhds).eventually hl] with t ht
    simp only [j, b, inv_inv, ht]
  have hall : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ ψ z ∧ φ (ψ z) = z ∧
      ψ (z ^ H.natDegree) = reciprocalPolynomial H (ψ z) := by
    filter_upwards [hψ.eventually_analyticAt, hr, he] with z hza hzr hze
    exact ⟨hza.differentiableAt, hzr, hze⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  let R : ℝ := max 1 δ⁻¹
  have hR : 1 ≤ R := le_max_left _ _
  have hwdata : ∀ w : ℂ, R < ‖w‖ → w ≠ 0 ∧ w⁻¹ ∈ ball (0 : ℂ) δ ∧ ψ w⁻¹ ≠ 0 := by
    intro w hw
    have hwp : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one (hR.trans hw.le)
    have hwn : w ≠ 0 := norm_pos_iff.mp hwp
    have hwi : w⁻¹ ∈ ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, norm_inv]
      calc
        ‖w‖⁻¹ < (δ⁻¹)⁻¹ := (inv_lt_inv₀ hwp (inv_pos.mpr hδ)).2
          ((le_max_right 1 δ⁻¹).trans_lt hw)
        _ = δ := inv_inv δ
    refine ⟨hwn, hwi, ?_⟩
    intro hn
    have hh := (hball w⁻¹ hwi).2.1
    rw [hn, hφ0] at hh
    exact inv_ne_zero hwn hh.symm
  refine ⟨R, b, j, hR, ?_, hbt, hjb, ?_⟩
  · intro w hw
    obtain ⟨hwn, hwi, hψn⟩ := hwdata w hw
    exact (((hball w⁻¹ hwi).1.comp w (differentiableAt_inv hwn)).inv hψn).differentiableWithinAt
  · intro w hw
    obtain ⟨hwn, hwi, hψn⟩ := hwdata w hw
    change (ψ ((w ^ H.natDegree)⁻¹))⁻¹ = H.eval ((ψ w⁻¹)⁻¹)
    rw [← inv_pow, (hball w⁻¹ hwi).2.2, reciprocalPolynomial_eq H hψn, inv_inv]

end Submission.Obl.polynomial_semiconjugacy_exterior_chart
