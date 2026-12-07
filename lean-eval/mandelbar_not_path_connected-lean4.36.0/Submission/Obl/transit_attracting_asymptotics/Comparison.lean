import Submission.Port.RealIrreducible
import Submission.Obl.continued_equator_contains_critical_tail.Absorption

open Complex Filter Topology Set Function
open scoped ComplexConjugate

namespace Submission.Obl.transit_attracting_asymptotics

open continued_equator_contains_critical_tail

/-- Inverse charts that agree on an overlap agree on their common right half-plane. -/
lemma inverse_charts_agree {Φ φ : ℂ → ℂ} {U P : Set ℂ} {b : ℂ}
    (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) (hiU : InjOn Φ U)
    (hP : IsOpen P) (hφ : DifferentiableOn ℂ φ P) (hiP : InjOn φ P)
    (hcmp : ∀ w ∈ U ∩ P, φ w = Φ w + b)
    {A B : ℝ}
    (hcovU : ∀ ξ : ℂ, A < ξ.re → ∃ w ∈ U, Φ w = ξ)
    (hcovP : ∀ ξ : ℂ, B < ξ.re → ∃ w ∈ P, φ w = ξ)
    (hover : ∃ w ∈ U ∩ P, max A (B - b.re) < (Φ w).re) :
    ∀ w ∈ U, max A (B - b.re) < (Φ w).re → w ∈ P ∧ φ w = Φ w + b := by
  let χ := invFunOn Φ U
  let η := fun ξ => invFunOn φ P (ξ + b)
  let D : Set ℂ := {ξ | max A (B - b.re) < ξ.re}
  have hχ (ξ : ℂ) (hξ : ξ ∈ D) : χ ξ ∈ U ∧ Φ (χ ξ) = ξ :=
    invFunOn_pos (hcovU ξ ((le_max_left _ _).trans_lt hξ))
  have hη (ξ : ℂ) (hξ : ξ ∈ D) : η ξ ∈ P ∧ φ (η ξ) = ξ + b := by
    apply invFunOn_pos (hcovP (ξ + b) ?_)
    have ht := (le_max_right A (B - b.re)).trans_lt hξ
    simp only [add_re]
    linarith
  have hχa : AnalyticOnNhd ℂ χ D := by
    intro ξ hξ
    rw [← (hχ ξ hξ).2]
    exact analyticAt_invFunOn hU hΦ hiU (hχ ξ hξ).1
  have hηa : AnalyticOnNhd ℂ η D := by
    intro ξ hξ
    have ha : AnalyticAt ℂ (invFunOn φ P) (ξ + b) := by
      rw [← (hη ξ hξ).2]
      exact analyticAt_invFunOn hP hφ hiP (hη ξ hξ).1
    exact ha.comp (f := fun ζ : ℂ => ζ + b) (show AnalyticAt ℂ (fun ζ => ζ + b) ξ from
      analyticAt_id.add analyticAt_const)
  obtain ⟨w, hw, hwd⟩ := hover
  have hχw : χ (Φ w) = w := hiU.leftInvOn_invFunOn hw.1
  have heq : χ =ᶠ[𝓝 (Φ w)] η := by
    have hcont := (hχa (Φ w) hwd).continuousAt
    have hmem := hcont.eventually ((hU.inter hP).mem_nhds (by rwa [hχw]))
    filter_upwards [hmem, (isOpen_lt continuous_const continuous_re).mem_nhds hwd] with ξ hξ hξD
    apply hiP hξ.2 (hη ξ hξD).1
    rw [hcmp _ hξ, (hχ ξ hξD).2, (hη ξ hξD).2]
  have hid := hχa.eqOn_of_preconnected_of_eventuallyEq hηa
    (convex_halfSpace_re_gt (max A (B - b.re))).isPreconnected hwd heq
  intro v hv hvD
  have hleft : χ (Φ v) = v := hiU.leftInvOn_invFunOn hv
  have hidv := hid hvD
  rw [hleft] at hidv
  exact ⟨hidv ▸ (hη (Φ v) hvD).1, hcmp v ⟨hv, hidv ▸ (hη (Φ v) hvD).1⟩⟩

/-- Absorbing normalized Fatou charts have a common tail over a whole right half-plane. -/
lemma compare_deep {g Φ φ : ℂ → ℂ} {U P : Set ℂ}
    (hF : Differentiable ℂ (g^[2]))
    (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) (hiU : InjOn Φ U)
    (hmU : MapsTo g U U) (heU : ∀ w ∈ U, Φ (g w) = conj (Φ w) + 1 / 2)
    (hcoverU : ∃ A : ℝ, ∀ ξ : ℂ, A < ξ.re → ∃ w ∈ U, Φ w = ξ)
    (hP : IsOpen P) (hφ : DifferentiableOn ℂ φ P) (hiP : InjOn φ P)
    (hmP : MapsTo g P P) (heP : ∀ w ∈ P, φ (g w) = conj (φ w) + 1 / 2)
    (hcoverP : ∃ B : ℝ, ∀ ξ : ℂ, B < ξ.re → ∃ w ∈ P, φ w = ξ)
    (ha : ∀ w ∈ U, ∃ n : ℕ, (g^[2])^[n] w ∈ P) :
    ∃ b : ℂ, ∃ X : ℝ, ∀ w ∈ U, X ≤ (Φ w).re →
      w ∈ P ∧ φ w = Φ w + b := by
  obtain ⟨b, _, hcmp⟩ := compare_coordinates hF hU hΦ hiU hmU heU hcoverU
    hP hφ hiP hmP heP ha
  obtain ⟨A, hA⟩ := hcoverU
  obtain ⟨B, hB⟩ := hcoverP
  let L := max A (B - b.re)
  have hstep : ∀ w ∈ U, Φ ((g^[2]) w) = Φ w + 1 := by
    intro w hw
    change Φ (g (g w)) = Φ w + 1
    rw [heU _ (hmU hw), heU _ hw]
    simp only [map_add, map_div₀, map_one, map_ofNat, conj_conj]
    ring
  obtain ⟨w, hw, _⟩ := hA ((A + 1 : ℝ) : ℂ) (by simp)
  obtain ⟨n, hn⟩ := ha w hw
  obtain ⟨m, hm⟩ := exists_nat_gt (L - (Φ ((g^[2])^[n] w)).re)
  have hUn : (g^[2])^[n] w ∈ U := (hmU.iterate 2).iterate n hw
  have hover : ∃ v ∈ U ∩ P, L < (Φ v).re := by
    refine ⟨(g^[2])^[m] ((g^[2])^[n] w),
      ⟨(hmU.iterate 2).iterate m hUn, (hmP.iterate 2).iterate m hn⟩, ?_⟩
    rw [coordinate_iterate (hmU.iterate 2) hstep hUn, add_re, natCast_re]
    linarith
  refine ⟨b, L + 1, fun w hw hX => ?_⟩
  exact inverse_charts_agree hU hΦ hiU hP hφ hiP hcmp hA hB hover w hw (by linarith)

end Submission.Obl.transit_attracting_asymptotics
