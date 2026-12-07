import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.QuadraticLift
import Submission.LeanPool.RiemannMappingTheorem.DerivInj

open Set Filter Function Topology Metric

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- Lift into either of the primitive power models occurring in the
normalization of a forward graph image. -/
theorem analytic_lift_through_power_pair {p q v : ℂ → ℂ} {R : ℝ} {d : ℕ}
    (hd : d = 1 ∨ d = 2)
    (hp : AnalyticAt ℂ p 0) (hp0 : p 0 = 0) (hq : AnalyticAt ℂ q 0)
    (hv : AnalyticOnNhd ℂ v (ball 0 R))
    (hi : InjOn (fun t : ℂ => (t ^ d, v t)) (ball 0 R))
    (himage : ∀ᶠ w in 𝓝 (0 : ℂ), ∃ t : ℂ, ‖t‖ < R ∧ t ^ d = p w ∧ v t = q w) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), ψ w ^ d = p w ∧ v (ψ w) = q w := by
  rcases hd with rfl | rfl
  · refine ⟨p, hp, hp0, ?_⟩
    filter_upwards [himage] with w hw
    obtain ⟨t, ht, htp, htv⟩ := hw
    simp only [pow_one] at htp ⊢
    exact ⟨True.intro, htp ▸ htv⟩
  · exact analytic_lift_through_quadratic_pair hp hp0 hq hv hi himage

/-- Equal image neighbourhood filters of primitive power parametrizations
give a biholomorphic change of parameter. This includes ramified ambient
projections and supplies the analytic transitions for a curve-germ atlas. -/
theorem power_pair_germ_change_of_parameter {q v : ℂ → ℂ} {k d : ℕ}
    {R S : ℝ} (hk : k ≠ 0) (hd : d = 1 ∨ d = 2)
    (hq : AnalyticAt ℂ q 0) (hv : AnalyticOnNhd ℂ v (ball 0 S))
    (hR : 0 < R) (hS : 0 < S)
    (hqI : InjOn (fun t : ℂ => (t ^ k, q t)) (ball 0 R))
    (hvI : InjOn (fun t : ℂ => (t ^ d, v t)) (ball 0 S))
    (hfilter : Filter.map (fun t : ℂ => (t ^ k, q t)) (𝓝 0) =
      Filter.map (fun t : ℂ => (t ^ d, v t)) (𝓝 0)) :
    ∃ φ : OpenPartialHomeomorph ℂ ℂ, (0 : ℂ) ∈ φ.source ∧ φ 0 = 0 ∧
      AnalyticOnNhd ℂ φ φ.source ∧ AnalyticOnNhd ℂ φ.symm φ.target ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), φ t ^ d = t ^ k ∧ v (φ t) = q t := by
  have himem : (fun t : ℂ => (t ^ d, v t)) '' ball 0 S ∈
      Filter.map (fun t : ℂ => (t ^ d, v t)) (𝓝 0) := by
    change (fun t : ℂ => (t ^ d, v t)) ⁻¹'
      ((fun t : ℂ => (t ^ d, v t)) '' ball 0 S) ∈ 𝓝 0
    exact mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) hS)
      (fun t ht => mem_image_of_mem _ ht)
  rw [← hfilter] at himem
  have himage : ∀ᶠ w in 𝓝 (0 : ℂ), ∃ t : ℂ, ‖t‖ < S ∧ t ^ d = w ^ k ∧ v t = q w := by
    filter_upwards [himem] with w hw
    obtain ⟨t, ht, he⟩ := hw
    exact ⟨t, by simpa only [mem_ball_zero_iff] using ht,
      congrArg Prod.fst he, congrArg Prod.snd he⟩
  obtain ⟨ψ, hψa, hψ0, hψeq⟩ := analytic_lift_through_power_pair hd
    (analyticAt_id.pow k) (zero_pow hk) hq hv hvI himage
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ ψ w ∧ w ∈ ball 0 R ∧
      ψ w ^ d = w ^ k ∧ v (ψ w) = q w :=
    hψa.eventually_analyticAt.and (inter_mem (Metric.ball_mem_nhds (0 : ℂ) hR) hψeq)
  obtain ⟨W, hW, hWo, h0W⟩ := _root_.mem_nhds_iff.mp hev
  have hψI : InjOn ψ W := by
    intro s hs t ht hst
    obtain ⟨hsa, hsR, hs1, hs2⟩ := hW hs
    obtain ⟨hta, htR, ht1, ht2⟩ := hW ht
    apply hqI hsR htR
    exact Prod.ext (hs1.symm.trans ((congrArg (fun u : ℂ => u ^ d) hst).trans ht1))
      (hs2.symm.trans ((congrArg v hst).trans ht2))
  have hψd : deriv ψ 0 ≠ 0 := deriv_ne_zero_of_inj hWo
    (fun w hw => (hW hw).1.differentiableWithinAt) hψI h0W
  obtain ⟨φ, h0φ, hφψ, hφa, hφsa⟩ := RS.AnalyticAt.exists_openPartialHomeomorph hψa hψd
  refine ⟨φ, h0φ, (hφψ 0 h0φ).trans hψ0, hφa, hφsa, ?_⟩
  filter_upwards [φ.open_source.mem_nhds h0φ, hψeq] with t ht he
  simpa only [hφψ t ht, Pi.pow_apply, id_eq] using he

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
