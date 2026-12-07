import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.ParabolicClassification

open Set Filter Topology Function

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- A locally unramified semiconjugacy transfers a simple parabolic jet to
the source dynamics. -/
theorem semiconjugacy_parabolic_jet {p H F : ℂ → ℂ} {a : ℂ}
    (hp : AnalyticAt ℂ p a) (hH : AnalyticAt ℂ H a) (hF : AnalyticAt ℂ F (p a))
    (hfix : H a = a) (hpn : deriv p a ≠ 0)
    (he : (p ∘ H) =ᶠ[𝓝 a] (F ∘ p)) (hFd : deriv F (p a) = 1) :
    deriv H a = 1 ∧ deriv (deriv H) a = deriv (deriv F) (p a) * deriv p a := by
  have hp' : AnalyticAt ℂ p (H a) := hfix.symm ▸ hp
  have hfirst := he.deriv_eq
  rw [deriv_comp a hp'.differentiableAt hH.differentiableAt,
    deriv_comp a hF.differentiableAt hp.differentiableAt, hfix, hFd, one_mul] at hfirst
  have hHd : deriv H a = 1 := (mul_eq_left₀ hpn).mp hfirst
  have hsecond := he.deriv.deriv_eq
  have htwo (g : ℂ → ℂ) : iteratedDeriv 2 g = deriv (deriv g) := by
    rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [← htwo, ← htwo, iteratedDeriv_comp_two hp'.contDiffAt hH.contDiffAt,
    iteratedDeriv_comp_two hF.contDiffAt hp.contDiffAt,
    hfix, hHd, hFd] at hsecond
  simp only [htwo, one_pow, mul_one, one_mul] at hsecond
  refine ⟨hHd, ?_⟩
  apply (mul_left_cancel₀ hpn)
  linear_combination hsecond

/-- An unramified projection to a simple parabolic germ excludes a disk
model, without any finite-valence hypothesis on the disk map. -/
theorem no_disk_semiconjugacy_to_simple_parabolic {p H F : ℂ → ℂ}
    (hp : AnalyticAt ℂ p 0) (hH : DifferentiableOn ℂ H (Metric.ball 0 1))
    (hm : MapsTo H (Metric.ball 0 1) (Metric.ball 0 1))
    (hF : AnalyticAt ℂ F (p 0)) (hfix : H 0 = 0) (hpn : deriv p 0 ≠ 0)
    (he : (p ∘ H) =ᶠ[𝓝 0] (F ∘ p))
    (hFd : deriv F (p 0) = 1) (hFdd : deriv (deriv F) (p 0) ≠ 0) : False := by
  have hHa : AnalyticAt ℂ H 0 :=
    hH.analyticAt (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1))
  obtain ⟨hHd, hHdd⟩ := semiconjugacy_parabolic_jet hp hHa hF hfix hpn he hFd
  have hid := disk_self_map_eq_id_of_parabolic hH hm hfix hHd
  have hEq : H =ᶠ[𝓝 (0 : ℂ)] id :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1)) hid
  have hj0 : deriv (deriv H) 0 = 0 := by rw [hEq.deriv.deriv_eq]; simp
  exact mul_ne_zero hFdd hpn (hHdd.symm.trans hj0)

/-- The punctured-plane model is likewise excluded once finite valence
and an unramified projection at the parabolic fixed point are given. -/
theorem no_punctured_semiconjugacy_to_simple_parabolic {p H F : ℂ → ℂ} {a : ℂ}
    (ha : a ≠ 0) (hp : AnalyticAt ℂ p a)
    (hH : DifferentiableOn ℂ H ({0}ᶜ : Set ℂ))
    (hH0 : ∀ w : ℂ, w ≠ 0 → H w ≠ 0)
    (hF : AnalyticAt ℂ F (p a)) (hfix : H a = a) (hpn : deriv p a ≠ 0)
    (he : (p ∘ H) =ᶠ[𝓝 a] (F ∘ p))
    (hFd : deriv F (p a) = 1) (hFdd : deriv (deriv F) (p a) ≠ 0)
    {N : ℕ} (hN : ∀ (s : Finset ℂ) (y : ℂ),
      (∀ x ∈ s, x ≠ 0 ∧ H x = y) → s.card ≤ N) : False := by
  have hHa : AnalyticAt ℂ H a :=
    hH.analyticAt (isClosed_singleton.isOpen_compl.mem_nhds ha)
  obtain ⟨hHd, hHdd⟩ := semiconjugacy_parabolic_jet hp hHa hF hfix hpn he hFd
  have hne : ∃ s t : ℂ, s ≠ 0 ∧ t ≠ 0 ∧ H s ≠ H t := by
    by_contra h
    push Not at h
    have heq : H =ᶠ[𝓝 a] (fun _ => H a) := by
      filter_upwards [eventually_ne_nhds ha] with w hw
      exact h w a hw ha
    have hz : deriv H a = 0 := by rw [heq.deriv_eq, deriv_const]
    exact zero_ne_one (hz.symm.trans hHd)
  apply no_punctured_finite_valence_parabolic_map hH hH0 hne hN ha hfix hHd
  rw [hHdd]
  exact mul_ne_zero hFdd hpn

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
