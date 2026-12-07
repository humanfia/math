import Submission.P2M.Context_acbface5ace34e039d34b3965a00a4e6
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_common_image_factorization
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_fiber_product_normalization_lift_everywhere
                                                                              
                                                                                               

open Geometry.Equichordal Set Filter Topology Metric

theorem _root_.P2M_Sol_cb5dbd96fb7543afb83dab423d00b17b.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f g : ℂ → E) (x y : ℂ) (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g y)
    (hfn : ¬ ∀ᶠ z in 𝓝 x, f z = f x) (hgn : ¬ ∀ᶠ z in 𝓝 y, g z = g y)
    (hxy : f x = g y) (himage : Filter.map f (𝓝 x) = Filter.map g (𝓝 y))
    (U₀ V₀ : Set ℂ) (hU₀ : U₀ ∈ 𝓝 x) (hV₀ : V₀ ∈ 𝓝 y) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      let d := m.gcd n
      let R : Set ℂ := {ζ | ζ ^ d = 1}
      R.Finite ∧ R.ncard = d ∧
        ∃ (U V : Set ℂ) (Ω : Set (R × ℂ)) (param : R × ℂ → ℂ × ℂ),
          IsOpen U ∧ x ∈ U ∧ U ⊆ U₀ ∧ IsOpen V ∧ y ∈ V ∧ V ⊆ V₀ ∧
          IsOpen Ω ∧
          (∀ ζ : R, (ζ, 0) ∈ Ω ∧ param (ζ, 0) = (x, y)) ∧
          (∀ ζ : R, AnalyticOnNhd ℂ (fun t : ℂ => param (ζ, t)) {t | (ζ, t) ∈ Ω}) ∧
          (∀ ζ : R, InjOn (fun t : ℂ => param (ζ, t)) {t | (ζ, t) ∈ Ω}) ∧
          (∀ ζ : R,
            analyticOrderAt (fun t : ℂ => (param (ζ, t)).1 - x) 0 = (n / d : ℕ) ∧
            analyticOrderAt (fun t : ℂ => (param (ζ, t)).2 - y) 0 = (m / d : ℕ)) ∧
          (∀ (q : ℂ → ℂ × ℂ) (a : ℂ), AnalyticAt ℂ q a → (q a).1 ∈ U → (q a).2 ∈ V →
            (∀ᶠ z in 𝓝 a, f (q z).1 = g (q z).2) →
            ∃ (ζ : R) (t : ℂ → ℂ), AnalyticAt ℂ t a ∧ (ζ, t a) ∈ Ω ∧
              (∀ᶠ z in 𝓝 a, (ζ, t z) ∈ Ω ∧ q z = param (ζ, t z)) ∧
              ((¬ ∀ᶠ z in 𝓝 a, q z = (x, y)) →
                ∀ k : ℂ → R × ℂ, ContinuousAt k a → k a ∈ Ω →
                  (∀ᶠ z in 𝓝 a, q z = param (k z)) →
                    ∀ᶠ z in 𝓝 a, k z = (ζ, t z))) ∧
          let S : Set (ℂ × ℂ) := {p | p.1 ∈ U ∧ p.2 ∈ V ∧ f p.1 = g p.2}
          ∃ hmap : MapsTo param Ω S,
            let N : Ω → S := hmap.restrict param Ω S
            IsProperMap N ∧ Function.Surjective N ∧
              (∀ p : S, (N ⁻¹' {p}).Finite ∧
                (N ⁻¹' {p}).ncard = if p.val = (x, y) then d else 1) := by
  obtain ⟨r, ψ, u, v, W, Z, _, _, _, _, _, hWo, hxW, hWU₀,
    hZo, hyZ, hZV₀, hu0, hv0, hua, hva, _, _, _, _, huv, hun, hvn, _, _⟩ :=
    analyticAt_common_image_factorization f g x y hf hg hfn hgn hxy himage U₀ V₀ hU₀ hV₀
  let m := (analyticOrderAt (fun z => u z - u x) x).toNat
  let n := (analyticOrderAt (fun z => v z - v y) y).toNat
  let d := m.gcd n
  let R : Set ℂ := {ζ | ζ ^ d = 1}
  obtain ⟨hm, hn, hR, hRcard, U, V, Ω, param, hUo, hxU, hUW, hVo, hyV, hVZ,
    hΩ, hzero, hpa, hpi, hpord, hlift, hmap, hNproper, hNsurj, hNfiber⟩ :=
    analyticAt_fiber_product_normalization_lift_everywhere u v x y (hua x hxW) (hva y hyZ)
      (hu0.trans hv0.symm) hun hvn W Z (hWo.mem_nhds hxW) (hZo.mem_nhds hyZ)
  refine ⟨m, n, hm, hn, hR, hRcard, U, V, Ω, param, hUo, hxU, hUW.trans hWU₀,
    hVo, hyV, hVZ.trans hZV₀, hΩ, hzero, hpa, hpi, hpord, ?_, ?_⟩
  · intro q a hq hqU hqV hqrel
    have hqT : Tendsto q (𝓝 a) (𝓝 (q a)) := hq.continuousAt.tendsto
    have hqWZ : ∀ᶠ z in 𝓝 a, (q z).1 ∈ W ∧ (q z).2 ∈ Z :=
      hqT ((hWo.prod hZo).mem_nhds ⟨hUW hqU, hVZ hqV⟩)
    have hqrel' : ∀ᶠ z in 𝓝 a, u (q z).1 = v (q z).2 := by
      filter_upwards [hqrel, hqWZ] with z hz hzw
      exact (huv (q z).1 hzw.1 (q z).2 hzw.2).mp hz
    exact hlift q a hq hqU hqV hqrel'
  · let S₀ : Set (ℂ × ℂ) := {p | p.1 ∈ U ∧ p.2 ∈ V ∧ u p.1 = v p.2}
    let S : Set (ℂ × ℂ) := {p | p.1 ∈ U ∧ p.2 ∈ V ∧ f p.1 = g p.2}
    have hS : S₀ = S := by
      ext p
      constructor
      · rintro ⟨hp, hq, he⟩
        exact ⟨hp, hq, (huv p.1 (hUW hp) p.2 (hVZ hq)).mpr he⟩
      · rintro ⟨hp, hq, he⟩
        exact ⟨hp, hq, (huv p.1 (hUW hp) p.2 (hVZ hq)).mp he⟩
    have hmap' : MapsTo param Ω S := hS ▸ hmap
    let N : Ω → S₀ := hmap.restrict param Ω S₀
    let N' : Ω → S := hmap'.restrict param Ω S
    let e : S₀ ≃ₜ S := Homeomorph.setCongr hS
    have hN' : N' = e ∘ N := rfl
    refine ⟨hmap', ?_, ?_, ?_⟩
    · change IsProperMap N'
      rw [hN']
      exact e.isProperMap.comp hNproper
    · change Function.Surjective N'
      rw [hN']
      exact e.surjective.comp hNsurj
    · intro p
      have hpre : N' ⁻¹' {p} = N ⁻¹' {e.symm p} := by
        ext z
        change e (N z) = p ↔ N z = e.symm p
        constructor
        · intro hz
          simpa only [e.symm_apply_apply] using congrArg e.symm hz
        · intro hz
          rw [hz, e.apply_symm_apply]
      change (N' ⁻¹' {p}).Finite ∧ (N' ⁻¹' {p}).ncard = _
      rw [hpre]
      exact hNfiber (e.symm p)

