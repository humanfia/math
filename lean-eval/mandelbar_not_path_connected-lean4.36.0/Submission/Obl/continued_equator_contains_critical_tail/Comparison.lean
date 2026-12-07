import Submission.Port.RealIrreducible
import Submission.Obl.continued_equator_contains_critical_tail.Extension

open Complex Filter Topology Set Metric Function
open scoped ComplexConjugate

namespace Submission.Obl.continued_equator_contains_critical_tail

/-- The set-theoretic inverse of a univalent holomorphic map is holomorphic on its image. -/
lemma analyticAt_invFunOn {Φ : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) (hi : InjOn Φ U)
    {w : ℂ} (hw : w ∈ U) : AnalyticAt ℂ (invFunOn Φ U) (Φ w) := by
  have hA := hΦ.analyticAt (hU.mem_nhds hw)
  have hd := deriv_ne_zero_of_inj hU hΦ hi hw
  apply (analyticAt_comp_iff_of_deriv_ne_zero hA hd).mp
  apply (analyticAt_id (𝕜 := ℂ) (z := w)).congr
  filter_upwards [hU.mem_nhds hw] with v hv
  exact (hi.leftInvOn_invFunOn hv).symm

/-- Two univalent normalized Fatou coordinates differ by a real translation whenever
one of their domains absorbs the other. No absorption assumption is required of `U`. -/
theorem compare_coordinates {g Φ φ : ℂ → ℂ} {U P : Set ℂ}
    (hF : Differentiable ℂ (g^[2]))
    (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) (hiU : InjOn Φ U)
    (hmU : MapsTo g U U) (heU : ∀ w ∈ U, Φ (g w) = conj (Φ w) + 1 / 2)
    (hcover : ∃ R : ℝ, ∀ ξ : ℂ, R < ξ.re → ∃ w ∈ U, Φ w = ξ)
    (hP : IsOpen P) (hφ : DifferentiableOn ℂ φ P) (hiP : InjOn φ P)
    (hmP : MapsTo g P P) (heP : ∀ w ∈ P, φ (g w) = conj (φ w) + 1 / 2)
    (ha : ∀ w ∈ U, ∃ n : ℕ, (g^[2])^[n] w ∈ P) :
    ∃ b : ℂ, b.im = 0 ∧ ∀ w ∈ U ∩ P, φ w = Φ w + b := by
  let F := g^[2]
  have he2 {ψ : ℂ → ℂ} {S : Set ℂ} (hm : MapsTo g S S)
      (he : ∀ w ∈ S, ψ (g w) = conj (ψ w) + 1 / 2) :
      ∀ w ∈ S, ψ (F w) = ψ w + 1 := by
    intro w hw
    change ψ (g (g w)) = ψ w + 1
    rw [he _ (hm hw), he _ hw]
    simp only [map_add, map_div₀, map_one, map_ofNat, conj_conj]
    ring
  have h2U := he2 hmU heU
  have h2P := he2 hmP heP
  let ψ := orbitCoordinate F φ P
  have hψa : ∀ w ∈ U, AnalyticAt ℂ ψ w :=
    fun w hw => orbitCoordinate_analytic hF hP hφ (hmP.iterate 2) h2P (ha w hw)
  have hψi : InjOn ψ U := orbitCoordinate_injOn (hmP.iterate 2) h2P hiP
    (hmU.iterate 2) h2U hiU ha
  have hψhalf : ∀ w ∈ U, ψ (g w) = conj (ψ w) + 1 / 2 :=
    fun w hw => orbitCoordinate_half hmP heP (ha w hw)
  obtain ⟨R, hR⟩ := hcover
  let χ := invFunOn Φ U
  have hχ (ξ : ℂ) (hξ : R < ξ.re) : χ ξ ∈ U ∧ Φ (χ ξ) = ξ := invFunOn_pos (hR ξ hξ)
  have hχa (ξ : ℂ) (hξ : R < ξ.re) : AnalyticAt ℂ χ ξ := by
    rw [← (hχ ξ hξ).2]
    exact analyticAt_invFunOn hU hΦ hiU (hχ ξ hξ).1
  let t : ℂ → ℂ := fun ξ => ψ (χ ξ)
  have ht : DifferentiableOn ℂ t {ξ : ℂ | R < ξ.re} := by
    intro ξ hξ
    exact ((hψa _ (hχ ξ hξ).1).comp (hχa ξ hξ)).differentiableWithinAt
  have hti : InjOn t {ξ : ℂ | R < ξ.re} := by
    intro ξ hξ η hη he
    have hh := hψi (hχ ξ hξ).1 (hχ η hη).1 he
    simpa only [(hχ ξ hξ).2, (hχ η hη).2] using congrArg Φ hh
  have hχstep (ξ : ℂ) (hξ : R < ξ.re) : F (χ ξ) = χ (ξ + 1) := by
    have hp : R < (ξ + 1).re := by simp only [add_re, one_re]; linarith
    apply hiU ((hmU.iterate 2) (hχ ξ hξ).1) (hχ (ξ + 1) hp).1
    rw [h2U _ (hχ ξ hξ).1, (hχ ξ hξ).2, (hχ (ξ + 1) hp).2]
  have htstep : ∀ ξ : ℂ, R < ξ.re → t (ξ + 1) = t ξ + 1 := by
    intro ξ hξ
    change ψ (χ (ξ + 1)) = ψ (χ ξ) + 1
    rw [← hχstep ξ hξ]
    exact orbitCoordinate_step (hmP.iterate 2) h2P (ha _ (hχ ξ hξ).1)
  obtain ⟨b, hb⟩ := halfplane_translation ht hti htstep
  have hcompare : ∀ w ∈ U, ψ w = Φ w + b := by
    intro w hw
    obtain ⟨n, hn⟩ := exists_nat_gt (R - (Φ w).re)
    have hfn : F^[n] w ∈ U := (hmU.iterate 2).iterate n hw
    have hξ : R < (Φ (F^[n] w)).re := by
      rw [coordinate_iterate (hmU.iterate 2) h2U hw, add_re, natCast_re]
      linarith
    have he := hb (Φ (F^[n] w)) hξ
    change ψ (invFunOn Φ U (Φ (F^[n] w))) = Φ (F^[n] w) + b at he
    rw [hiU.leftInvOn_invFunOn hfn, coordinate_iterate (hmU.iterate 2) h2U hw] at he
    have hsψ : ∀ v ∈ U, ψ (F v) = ψ v + 1 :=
      fun v hv => orbitCoordinate_step (hmP.iterate 2) h2P (ha v hv)
    rw [coordinate_iterate (hmU.iterate 2) hsψ hw] at he
    linear_combination he
  have hbim : b.im = 0 := by
    let ξ : ℂ := ((R + 1 : ℝ) : ℂ)
    have hξ : R < ξ.re := by simp [ξ]
    have hw := (hχ ξ hξ).1
    have h1 := hcompare (g (χ ξ)) (hmU hw)
    rw [hψhalf _ hw, heU _ hw, hcompare _ hw] at h1
    have him := congrArg Complex.im h1
    simp only [add_im, conj_im, div_ofNat_im, one_im, zero_div] at him
    linarith
  refine ⟨b, hbim, fun w hw => ?_⟩
  exact (orbitCoordinate_of_mem (hmP.iterate 2) h2P hw.2).symm.trans (hcompare w hw.1)

end Submission.Obl.continued_equator_contains_critical_tail
