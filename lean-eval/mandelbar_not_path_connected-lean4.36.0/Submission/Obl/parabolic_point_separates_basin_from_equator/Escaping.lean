import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_point_separates_basin_from_equator.Basic
import Submission.Obl.parabolic_point_separates_basin_from_equator.Repelling
import Submission.Obl.normalized_fatou_coordinates_five.Basic
import Submission.LeanPool.RiemannMappingTheorem.DerivInj

open Set Filter Topology Metric Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.parabolic_point_separates_basin_from_equator

lemma repelling_return_iterate {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    {ξ : ℂ} (hξ : ξ.re < -R - 2) (n : ℕ) :
    ((Tantibar c)^[10])^[n] (Ψ (ξ - n)) = Ψ ξ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hdeep : (ξ - (n + 1 : ℕ)).re < -R - 2 := by
      simp only [Complex.sub_re, Complex.natCast_re]
      push_cast
      linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    rw [repelling_return_step he hdeep]
    have harg : ξ - (n + 1 : ℕ) + 1 = ξ - n := by push_cast; ring
    rwa [harg]

/-- A whole half-plane in repelling coordinates cannot be filled: its entire
continuation would be bounded. Cauchy's estimate proves this without choosing
the continuation as a separate global function. -/
lemma exists_repelling_escaping {c : ℂ} {Ψ : ℂ → ℂ} {R x : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hx : x < -R - 2) :
    ∃ ξ : ℂ, ξ.re < x ∧ Ψ ξ ∉ filled c := by
  by_contra h
  push Not at h
  let ξ₀ : ℂ := (x - 1 : ℝ)
  have hξ₀ : ξ₀.re < -R - 2 := by dsimp [ξ₀]; linarith
  have hξ₀x : ξ₀.re < x := by dsimp [ξ₀]; linarith
  have hH : IsOpen {ξ : ℂ | ξ.re < -R} :=
    isOpen_lt Complex.continuous_re continuous_const
  have hderiv : 0 < ‖deriv Ψ ξ₀‖ := norm_pos_iff.mpr
    (deriv_ne_zero_of_inj hH hd hi (by change ξ₀.re < -R; linarith))
  let F := (Tantibar c)^[10]
  have hF : Differentiable ℂ F :=
    parabolic_characteristic_component_properties.differentiable_returnMap c
  have hbound (n : ℕ) (hn : 0 < n) : ‖deriv Ψ ξ₀‖ ≤ (‖c‖ + 2) / n := by
    let H : ℂ → ℂ := fun w => F^[n] (Ψ (w - n))
    have heq : H =ᶠ[𝓝 ξ₀] Ψ := by
      have hnh : {ξ : ℂ | ξ.re < -R - 2} ∈ 𝓝 ξ₀ :=
        (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hξ₀
      filter_upwards [hnh] with ξ hξ
      exact repelling_return_iterate he hξ n
    rw [← heq.deriv_eq]
    have hball (w : ℂ) (hw : w ∈ closedBall ξ₀ (n : ℝ)) :
        (w - n).re < x := by
      have hnorm : ‖w - ξ₀‖ ≤ n := by simpa only [mem_closedBall, dist_eq_norm] using hw
      have hre := (Complex.re_le_norm (w - ξ₀)).trans hnorm
      simp only [Complex.sub_re] at hre
      simp only [Complex.sub_re, Complex.natCast_re]
      linarith
    apply normalized_fatou_coordinates_five.norm_deriv_le_of_closedBall
      (by exact_mod_cast hn)
    · intro w hw
      have hwH : w - n ∈ {ξ : ℂ | ξ.re < -R} := by
        change (w - n).re < -R
        linarith [hball w hw]
      exact (hF.iterate n _).comp w
        ((hd.differentiableAt (hH.mem_nhds hwH)).comp w (differentiableAt_id.sub_const _))
    · intro w hw
      have hK := (iterate_mem_filled_iff (10 * n)).mpr (h _ (hball w hw))
      rw [Function.iterate_mul] at hK
      exact (norm_lt_of_mem_filled hK).le
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 ((‖c‖ + 2) / ‖deriv Ψ ξ₀‖))
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := (le_max_left _ _).trans_lt hn
    exact_mod_cast this
  have hlt : (‖c‖ + 2) / ‖deriv Ψ ξ₀‖ < n := (le_max_right _ _).trans_lt hn
  have hmul := (div_lt_iff₀ hderiv).mp hlt
  have hle := (le_div_iff₀ (show (0 : ℝ) < n by exact_mod_cast hn0)).mp (hbound n hn0)
  nlinarith

lemma exists_repelling_escaping_upper {c : ℂ} {Ψ : ℂ → ℂ} {R x : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hE : ∀ t : ℝ, t < -R → Ψ (t : ℂ) ∈ filled c)
    (hx : x < -R - 2) :
    ∃ ξ : ℂ, ξ.re < x ∧ 0 < ξ.im ∧ Ψ ξ ∉ filled c := by
  obtain ⟨ξ, hξ, hesc⟩ := exists_repelling_escaping hd hi he
    (x := x - 1) (by linarith)
  by_cases him : 0 < ξ.im
  · exact ⟨ξ, by linarith, him, hesc⟩
  have hne : ξ.im ≠ 0 := by
    intro h0
    have hreal : (ξ.re : ℂ) = ξ := by apply Complex.ext <;> simp [h0]
    apply hesc
    rw [← hreal]
    exact hE ξ.re (by linarith)
  refine ⟨conj ξ + 1 / 2, ?_, ?_, ?_⟩
  · simp only [Complex.add_re, Complex.conj_re, Complex.div_ofNat_re, Complex.one_re]
    linarith
  · simp only [Complex.add_im, Complex.conj_im, Complex.div_ofNat_im, Complex.one_im,
      zero_div, add_zero]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt him) hne)
  · rw [← he ξ (by linarith)]
    exact fun hK => hesc ((iterate_mem_filled_iff 5).mp hK)

end Submission.Obl.parabolic_point_separates_basin_from_equator
