import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.GermReparametrization

open Set Filter Function Topology Metric

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- The quadratic lifting lemma with an arbitrary source center. -/
theorem analytic_lift_quadratic_at {p q v : ℂ → ℂ} {a : ℂ} {R : ℝ}
    (hp : AnalyticAt ℂ p a) (hpa : p a = 0) (hq : AnalyticAt ℂ q a)
    (hv : AnalyticOnNhd ℂ v (ball 0 R))
    (hi : InjOn (fun t : ℂ => (t ^ 2, v t)) (ball 0 R))
    (himage : ∀ᶠ w in 𝓝 a, ∃ t : ℂ, ‖t‖ < R ∧ t ^ 2 = p w ∧ v t = q w) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ a ∧ ψ a = 0 ∧
      ∀ᶠ w in 𝓝 a, ψ w ^ 2 = p w ∧ v (ψ w) = q w := by
  have htrans : Tendsto (fun t : ℂ => a + t) (𝓝 0) (𝓝 a) := by
    have hc : Continuous (fun t : ℂ => a + t) := by fun_prop
    simpa only [add_zero] using hc.continuousAt.tendsto (x := (0 : ℂ))
  have htrans' : Tendsto (fun t : ℂ => t - a) (𝓝 a) (𝓝 0) := by
    have hc : Continuous (fun t : ℂ => t - a) := by fun_prop
    simpa only [sub_self] using hc.continuousAt.tendsto (x := a)
  have hp' : AnalyticAt ℂ (fun t => p (a + t)) 0 := by
    apply AnalyticAt.comp (f := fun t : ℂ => a + t)
    · simpa using hp
    · exact analyticAt_const.add analyticAt_id
  have hq' : AnalyticAt ℂ (fun t => q (a + t)) 0 := by
    apply AnalyticAt.comp (f := fun t : ℂ => a + t)
    · simpa using hq
    · exact analyticAt_const.add analyticAt_id
  obtain ⟨ψ, hψ, hψ0, he⟩ := analytic_lift_through_quadratic_pair hp'
    (by simpa using hpa) hq' hv hi (htrans.eventually himage)
  refine ⟨fun t => ψ (t - a), ?_, by simpa using hψ0, ?_⟩
  · apply AnalyticAt.comp (f := fun t : ℂ => t - a)
    · simpa using hψ
    · exact analyticAt_id.sub analyticAt_const
  · simpa only [add_sub_cancel] using htrans'.eventually he

/-- Equal image germs lift analytically into a primitive linear or quadratic
power chart. The target center need not be its ramification point. -/
theorem analytic_lift_into_power_chart_of_le
    {p q v : ℂ → ℂ} {a b B : ℂ} {d : ℕ} {S : Set ℂ}
    (hd : d = 1 ∨ d = 2) (hS : IsOpen S) (hb : b ∈ S)
    (hp : AnalyticAt ℂ p a) (hq : AnalyticAt ℂ q a)
    (hv : AnalyticOnNhd ℂ v S)
    (hi : InjOn (fun t : ℂ => (B + t ^ d, v t)) S)
    (hpa : p a = B + b ^ d)
    (hfilter : Filter.map (fun w => (p w, q w)) (𝓝 a) ≤
      Filter.map (fun t => (B + t ^ d, v t)) (𝓝 b)) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ a ∧ ψ a = b ∧
      ∀ᶠ w in 𝓝 a, p w = B + ψ w ^ d ∧ q w = v (ψ w) := by
  have himage (N : Set ℂ) (hN : N ∈ 𝓝 b) :
      ∀ᶠ w in 𝓝 a, ∃ t ∈ N, B + t ^ d = p w ∧ v t = q w := by
    have he := hfilter (Filter.image_mem_map (m := fun t : ℂ => (B + t ^ d, v t)) hN)
    filter_upwards [he] with w hw
    obtain ⟨t, ht, heq⟩ := hw
    exact ⟨t, ht, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  by_cases hreg : deriv (fun t : ℂ => B + t ^ d) b ≠ 0
  · obtain ⟨φ, hbφ, hφ, hφa, hφsa⟩ := RS.AnalyticAt.exists_openPartialHomeomorph
      (analyticAt_const.add (analyticAt_id.pow d)) hreg
    have hpb : p a = φ b := hpa.trans (hφ b hbφ).symm
    have hpt : p a ∈ φ.target := hpb ▸ φ.map_source hbφ
    let ψ : ℂ → ℂ := fun w => φ.symm (p w)
    have hψa : AnalyticAt ℂ ψ a := (hφsa _ hpt).comp hp
    have hψb : ψ a = b := by simp only [ψ, hpb, φ.left_inv hbφ]
    refine ⟨ψ, hψa, hψb, ?_⟩
    filter_upwards [himage φ.source (φ.open_source.mem_nhds hbφ)] with w hw
    obtain ⟨t, ht, htp, htv⟩ := hw
    have hψt : ψ w = t := by
      have he : φ t = B + t ^ d := hφ t ht
      simp only [ψ, ← htp, ← he, φ.left_inv ht]
    exact ⟨by rw [hψt]; exact htp.symm, by rw [hψt]; exact htv.symm⟩
  · have hd2 : d = 2 := by
      rcases hd with hd | hd
      · subst d
        simp at hreg
      · exact hd
    subst d
    have hb0 : b = 0 := by
      have hz : deriv (fun t : ℂ => B + t ^ 2) b = 0 := not_ne_iff.mp hreg
      simpa using hz
    subst b
    obtain ⟨R, hR, hRS⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hb)
    have hi' : InjOn (fun t : ℂ => (t ^ 2, v t)) (ball 0 R) := by
      intro s hs t ht he
      have h₁ : s ^ 2 = t ^ 2 := congrArg Prod.fst he
      have h₂ : v s = v t := congrArg Prod.snd he
      exact hi (hRS hs) (hRS ht)
        (Prod.ext (congrArg (fun u : ℂ => B + u) h₁) h₂)
    have hp0 : p a - B = 0 := by rw [hpa]; simp
    have he : ∀ᶠ w in 𝓝 a, ∃ t : ℂ, ‖t‖ < R ∧ t ^ 2 = p w - B ∧ v t = q w := by
      filter_upwards [himage (ball 0 R) (Metric.ball_mem_nhds _ hR)] with w hw
      obtain ⟨t, ht, hp, hq⟩ := hw
      exact ⟨t, by simpa only [mem_ball_zero_iff] using ht, by linear_combination hp, hq⟩
    obtain ⟨ψ, hψ, hψ0, hψeq⟩ := analytic_lift_quadratic_at
      (hp.sub analyticAt_const) hp0 hq (hv.mono hRS) hi' he
    refine ⟨ψ, hψ, hψ0, ?_⟩
    filter_upwards [hψeq] with w hw
    have h₁ : ψ w ^ 2 = p w - B := hw.1
    exact ⟨by linear_combination -h₁, hw.2.symm⟩

/-- Equal image filters are a special case of the lifting criterion. -/
theorem analytic_lift_into_power_chart
    {p q v : ℂ → ℂ} {a b B : ℂ} {d : ℕ} {S : Set ℂ}
    (hd : d = 1 ∨ d = 2) (hS : IsOpen S) (hb : b ∈ S)
    (hp : AnalyticAt ℂ p a) (hq : AnalyticAt ℂ q a)
    (hv : AnalyticOnNhd ℂ v S)
    (hi : InjOn (fun t : ℂ => (B + t ^ d, v t)) S)
    (hpa : p a = B + b ^ d)
    (hfilter : Filter.map (fun w => (p w, q w)) (𝓝 a) =
      Filter.map (fun t => (B + t ^ d, v t)) (𝓝 b)) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ a ∧ ψ a = b ∧
      ∀ᶠ w in 𝓝 a, p w = B + ψ w ^ d ∧ q w = v (ψ w) :=
  analytic_lift_into_power_chart_of_le hd hS hb hp hq hv hi hpa hfilter.le

/-- A primitive source and target chart for the same image germ differ
by a biholomorphic coordinate change. -/
theorem primitive_power_chart_reparametrization
    {p q v : ℂ → ℂ} {a b B : ℂ} {d : ℕ} {N S : Set ℂ}
    (hd : d = 1 ∨ d = 2) (hS : IsOpen S) (hb : b ∈ S)
    (hp : AnalyticAt ℂ p a) (hq : AnalyticAt ℂ q a)
    (hv : AnalyticOnNhd ℂ v S)
    (hi : InjOn (fun t : ℂ => (B + t ^ d, v t)) S)
    (hN : N ∈ 𝓝 a) (hsource : InjOn (fun w => (p w, q w)) N)
    (hpa : p a = B + b ^ d)
    (hfilter : Filter.map (fun w => (p w, q w)) (𝓝 a) =
      Filter.map (fun t => (B + t ^ d, v t)) (𝓝 b)) :
    ∃ φ : OpenPartialHomeomorph ℂ ℂ, a ∈ φ.source ∧ φ a = b ∧
      AnalyticOnNhd ℂ φ φ.source ∧ AnalyticOnNhd ℂ φ.symm φ.target ∧
      ∀ᶠ w in 𝓝 a, p w = B + φ w ^ d ∧ q w = v (φ w) := by
  obtain ⟨ψ, hψa, hψb, hψeq⟩ := analytic_lift_into_power_chart hd hS hb hp hq hv hi hpa hfilter
  have hev : ∀ᶠ w in 𝓝 a, AnalyticAt ℂ ψ w ∧ w ∈ N ∧
      p w = B + ψ w ^ d ∧ q w = v (ψ w) :=
    hψa.eventually_analyticAt.and (inter_mem hN hψeq)
  obtain ⟨W, hW, hWo, haW⟩ := _root_.mem_nhds_iff.mp hev
  have hψI : InjOn ψ W := by
    intro s hs t ht he
    obtain ⟨hsa, hsN, hs1, hs2⟩ := hW hs
    obtain ⟨hta, htN, ht1, ht2⟩ := hW ht
    apply hsource hsN htN
    exact Prod.ext (hs1.trans ((congrArg (fun u : ℂ => B + u ^ d) he).trans ht1.symm))
      (hs2.trans ((congrArg v he).trans ht2.symm))
  have hψd : deriv ψ a ≠ 0 := deriv_ne_zero_of_inj hWo
    (fun w hw => (hW hw).1.differentiableWithinAt) hψI haW
  obtain ⟨φ, haφ, hφψ, hφa, hφsa⟩ := RS.AnalyticAt.exists_openPartialHomeomorph hψa hψd
  refine ⟨φ, haφ, (hφψ a haφ).trans hψb, hφa, hφsa, ?_⟩
  filter_upwards [φ.open_source.mem_nhds haφ, hψeq] with w hw he
  simpa only [hφψ w hw] using he

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
