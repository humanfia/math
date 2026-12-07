import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_properties.FatouCover
import Submission.LeanPool.RiemannMappingTheorem.DerivInj

open Set Filter Topology Function Metric

namespace Submission.Obl.parabolic_characteristic_component_properties

/-- Invert an injective Fatou coordinate on a covered right half-plane. -/
lemma exists_fatou_inverse {Φ F : ℂ → ℂ} {P : Set ℂ}
    (hPo : IsOpen P) (hΦd : DifferentiableOn ℂ Φ P) (hΦi : InjOn Φ P)
    (hm : MapsTo F P P) (hFE : ∀ w ∈ P, Φ (F w) = Φ w + 1)
    (hSur : ∃ R : ℝ, ∀ ξ : ℂ, R < ξ.re → ∃ w ∈ P, Φ w = ξ) :
    ∃ (R : ℝ) (ψ : ℂ → ℂ),
      DifferentiableOn ℂ ψ (rightHalfPlane R) ∧ MapsTo ψ (rightHalfPlane R) P ∧
      (∀ ξ ∈ rightHalfPlane R, deriv ψ ξ ≠ 0) ∧
      (∀ ξ ∈ rightHalfPlane R, F (ψ ξ) = ψ (ξ + 1)) := by
  classical
  obtain ⟨R, hR⟩ := hSur
  let H := rightHalfPlane R
  have hHo : IsOpen H := isOpen_rightHalfPlane R
  let ψ : ℂ → ℂ := fun ξ => if hξ : ξ ∈ H then (hR ξ hξ).choose else 0
  have hψ (ξ : ℂ) (hξ : ξ ∈ H) : ψ ξ ∈ P ∧ Φ (ψ ξ) = ξ := by
    simpa only [ψ, dif_pos hξ] using (hR ξ hξ).choose_spec
  have hψd : DifferentiableOn ℂ ψ H := by
    intro ξ hξ
    have hA : AnalyticAt ℂ Φ (ψ ξ) := hΦd.analyticAt (hPo.mem_nhds (hψ ξ hξ).1)
    have hd : deriv Φ (ψ ξ) ≠ 0 := deriv_ne_zero_of_inj hPo hΦd hΦi (hψ ξ hξ).1
    let I := hA.hasStrictDerivAt.localInverse _ _ _ hd
    have hIa : AnalyticAt ℂ I ξ := by
      rw [← (hψ ξ hξ).2]
      exact hA.analyticAt_localInverse hd
    have hIξ : I ξ = ψ ξ := by
      calc
        I ξ = I (Φ (ψ ξ)) := congrArg I (hψ ξ hξ).2.symm
        _ = ψ ξ := (hA.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
    have hIP : ∀ᶠ η in 𝓝 ξ, I η ∈ P := by
      exact hIa.continuousAt.preimage_mem_nhds (by rw [hIξ]; exact hPo.mem_nhds (hψ ξ hξ).1)
    have hright : ∀ᶠ η in 𝓝 ξ, Φ (I η) = η := by
      rw [← (hψ ξ hξ).2]
      exact hA.hasStrictDerivAt.eventually_right_inverse hd
    have he : ψ =ᶠ[𝓝 ξ] I := by
      filter_upwards [hHo.mem_nhds hξ, hIP, hright] with η hη hηP hηEq
      exact hΦi (hψ η hη).1 hηP ((hψ η hη).2.trans hηEq.symm)
    exact (hIa.differentiableAt.congr_of_eventuallyEq he).differentiableWithinAt
  refine ⟨R, ψ, hψd, fun ξ hξ => (hψ ξ hξ).1, ?_, ?_⟩
  · intro ξ hξ hzero
    have hcomp : (fun η => Φ (ψ η)) =ᶠ[𝓝 ξ] id := by
      filter_upwards [hHo.mem_nhds hξ] with η hη
      exact (hψ η hη).2
    have hd := (hΦd.differentiableAt (hPo.mem_nhds (hψ ξ hξ).1)).hasDerivAt.comp ξ
      (hψd.differentiableAt (hHo.mem_nhds hξ)).hasDerivAt
    have hh := hd.deriv
    change (Φ ∘ ψ) =ᶠ[𝓝 ξ] id at hcomp
    rw [hcomp.deriv_eq, hzero, mul_zero] at hh
    simpa using hh
  · intro ξ hξ
    have hp : ξ + 1 ∈ H := by
      change R < (ξ + 1).re
      simp only [Complex.add_re, Complex.one_re]
      change R < ξ.re at hξ
      linarith
    apply hΦi (hm (hψ ξ hξ).1) (hψ (ξ + 1) hp).1
    rw [hFE _ (hψ ξ hξ).1, (hψ ξ hξ).2, (hψ (ξ + 1) hp).2]

end Submission.Obl.parabolic_characteristic_component_properties
