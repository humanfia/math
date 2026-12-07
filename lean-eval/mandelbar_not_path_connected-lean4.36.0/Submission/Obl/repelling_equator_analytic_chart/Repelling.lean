import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_analytic_chart.Chart

/-!
# Elementary consequences of the repelling coordinate hypotheses
-/

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.repelling_equator_analytic_chart

lemma repelling_omits_limit {Ψ : ℂ → ℂ} {R : ℝ} {z ξ : ℂ}
    (hΨ : DifferentiableOn ℂ Ψ {u : ℂ | u.re < -R})
    (hΨi : InjOn Ψ {u : ℂ | u.re < -R})
    (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {u : ℂ | u.re < -R}) (𝓝 z))
    (hξ : ξ.re < -R) : Ψ ξ ≠ z := by
  intro hξz
  have ho : IsOpen {u : ℂ | u.re < -R} :=
    isOpen_lt Complex.continuous_re continuous_const
  have hξU : ξ ∈ {u : ℂ | u.re < -R} := hξ
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hξU)
  have hA := hΨ.analyticAt (ho.mem_nhds hξU)
  have hd := deriv_ne_zero_of_inj ho hΨ hΨi hξU
  have hmap : map Ψ (𝓝 ξ) = 𝓝 z := by
    simpa only [hξz] using hA.hasStrictDerivAt.map_nhds_eq hd
  have himage : Ψ '' ball ξ ε ∈ 𝓝 z := by
    rw [← hmap]
    exact image_mem_map (ball_mem_nhds ξ hε)
  have hevent : ∀ᶠ (x : ℝ) in atBot, Ψ (x : ℂ) ∈ Ψ '' ball ξ ε :=
    (repelling_real_tendsto hΨt).eventually himage
  obtain ⟨x, hximage, hxU, hxleft⟩ :=
    (hevent.and ((eventually_lt_atBot (-R)).and
      (eventually_lt_atBot (ξ.re - ε)))).exists
  obtain ⟨w, hw, heq⟩ := hximage
  have hwx : w = (x : ℂ) := hΨi (hball hw) hxU heq
  rw [hwx, mem_ball, dist_eq_norm] at hw
  have hre := Complex.abs_re_le_norm ((x : ℂ) - ξ)
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  have := (neg_le_abs (x - ξ.re)).trans hre
  linarith

lemma repelling_return_eq {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hshift : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    {ξ : ℂ} (hξ : ξ.re < -R - 2) :
    (Tantibar c)^[10] (Ψ ξ) = Ψ (ξ + 1) := by
  have hξ' : ξ.re < -R - 1 := by linarith
  have hη : (conj ξ + 1 / 2).re < -R - 1 := by
    simp only [Complex.add_re, Complex.conj_re]
    norm_num
    linarith
  rw [show 10 = 5 + 5 from rfl, Function.iterate_add_apply,
    hshift ξ hξ', hshift _ hη]
  congr 1
  simp only [map_add, map_div₀, Complex.conj_conj, map_one, map_ofNat]
  ring

lemma repelling_return_iterate_eq {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hshift : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (n : ℕ) {ξ : ℂ} (hξ : ξ.re + n < -R - 2) :
    (Tantibar c)^[10 * n] (Ψ ξ) = Ψ (ξ + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hξn : ξ.re + n < -R - 2 := by
        push_cast at hξ
        linarith
      have hs : (ξ + n).re < -R - 2 := by simpa using hξn
      rw [show 10 * (n + 1) = 10 + 10 * n by omega,
        Function.iterate_add_apply, ih hξn, repelling_return_eq hshift hs]
      congr 1
      push_cast
      ring

end Submission.Obl.repelling_equator_analytic_chart
