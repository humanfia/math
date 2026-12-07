import Submission.Port.RealIrreducible
import Submission.Obl.gate_transit_phase_real

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Metric Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.parabolic_point_separates_basin_from_equator

def equator (Ψ : ℂ → ℂ) (R : ℝ) : Set ℂ :=
  (fun x : ℝ => Ψ (x : ℂ)) '' Iio (-R)

lemma tendsto_real_atBot_halfplane (R : ℝ) :
    Tendsto (fun x : ℝ => (x : ℂ)) atBot
      (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) := by
  apply tendsto_inf.mpr
  constructor
  · simpa only [RCLike.ofReal_eq_complex_ofReal, Metric.cobounded_eq_cocompact] using
      RCLike.tendsto_ofReal_atBot_cobounded ℂ
  · exact tendsto_principal.mpr (eventually_lt_atBot (-R))

lemma repelling_real_tendsto {Ψ : ℂ → ℂ} {R : ℝ} {z : ℂ}
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z)) :
    Tendsto (fun x : ℝ => Ψ (x : ℂ)) atBot (𝓝 z) :=
  ht.comp (tendsto_real_atBot_halfplane R)

lemma repelling_ne_limit {Ψ : ℂ → ℂ} {R : ℝ} {z ξ : ℂ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hξ : ξ.re < -R) : Ψ ξ ≠ z := by
  intro heq
  let D := ball ξ 1 ∩ {w : ℂ | w.re < -R}
  have hD : IsOpen D := isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)
  have hopen := gate_transit_phase_real.halfplane_open hd hi D inter_subset_right hD
  have hmem : z ∈ Ψ '' D := ⟨ξ, ⟨mem_ball_self one_pos, hξ⟩, heq⟩
  have hev := (repelling_real_tendsto ht).eventually (hopen.mem_nhds hmem)
  obtain ⟨x, hx, hxH, hxsmall⟩ :=
    (hev.and ((eventually_lt_atBot (-R)).and (eventually_lt_atBot (ξ.re - 1)))).exists
  obtain ⟨η, ⟨hηb, hηH⟩, hη⟩ := hx
  have hηx : η = (x : ℂ) := hi hηH hxH hη
  rw [hηx, mem_ball, dist_eq_norm] at hηb
  have hbound := (Complex.abs_re_le_norm ((x : ℂ) - ξ)).trans_lt hηb
  simp only [Complex.sub_re, Complex.ofReal_re, abs_lt] at hbound
  linarith [hbound.1]

lemma equator_preconnected {Ψ : ℂ → ℂ} {R : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}) : IsPreconnected (equator Ψ R) :=
  isPreconnected_Iio.image _
    (hd.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun _ hx => hx))

lemma equator_nonempty (Ψ : ℂ → ℂ) (R : ℝ) : (equator Ψ R).Nonempty :=
  ⟨Ψ ((-R - 1 : ℝ) : ℂ), -R - 1, by simp only [mem_Iio]; linarith, rfl⟩

lemma equator_avoids_limit {Ψ : ℂ → ℂ} {R : ℝ} {z : ℂ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z)) :
    z ∉ equator Ψ R := by
  rintro ⟨x, hx, heq⟩
  exact repelling_ne_limit hd hi ht (ξ := (x : ℂ)) hx heq

lemma repelling_return_step {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    {ξ : ℂ} (hξ : ξ.re < -R - 2) :
    (Tantibar c)^[10] (Ψ ξ) = Ψ (ξ + 1) := by
  have h1 : ξ.re < -R - 1 := by linarith
  have h2 : (conj ξ + 1 / 2).re < -R - 1 := by
    simp only [Complex.add_re, Complex.conj_re, Complex.div_ofNat_re, Complex.one_re]
    linarith
  rw [show 10 = 5 + 5 from rfl, Function.iterate_add_apply, he ξ h1,
    he _ h2, map_add, map_div₀, map_one, map_ofNat, Complex.conj_conj]
  congr 1
  ring

end Submission.Obl.parabolic_point_separates_basin_from_equator
