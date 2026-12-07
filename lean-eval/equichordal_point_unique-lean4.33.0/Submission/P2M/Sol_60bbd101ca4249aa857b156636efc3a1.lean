import Submission.P2M.Context_782685389de8459ea0ee58aea2a83758
import Submission.Theorems.Thm_Geometry_Equichordal_binomial_curve_normalization_universal_lift
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_fiber_product_power_coordinates
import Submission.Theorems.Thm_Geometry_Equichordal_binomial_curve_finite_normalization
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_fiber_product_primitive_projection_orders
import Mathlib.Topology.LocalAtTarget
import Submission.Theorems.Thm_Geometry_Equichordal_coprime_monomial_curve_analytic_lift
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Separation.Basic
                                                                                    
                                                                                   
                                                                            
                                                                                             
                                     
                                                                             
                                                
                                        

open Geometry.Equichordal Set Filter Topology

theorem _root_.P2M_Sol_60bbd101ca4249aa857b156636efc3a1.solution (f g : ℂ → ℂ) (x y : ℂ)
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g y) (hxy : f x = g y)
    (hfn : ¬ ∀ᶠ z in 𝓝 x, f z = f x) (hgn : ¬ ∀ᶠ z in 𝓝 y, g z = g y)
    (U₀ V₀ : Set ℂ) (hU₀ : U₀ ∈ 𝓝 x) (hV₀ : V₀ ∈ 𝓝 y) :
    let m := (analyticOrderAt (fun z => f z - f x) x).toNat
    let n := (analyticOrderAt (fun z => g z - g y) y).toNat
    let d := m.gcd n
    let R : Set ℂ := {ζ | ζ ^ d = 1}
    0 < m ∧ 0 < n ∧ R.Finite ∧ R.ncard = d ∧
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
  classical
  obtain ⟨m, n, c₁, c₂, hm, hn, hom, hon, hx, hc₁U, hc₁0, hy, hc₂V, hc₂0,
    ha₁, hai₁, ha₂, hai₂, hmodel₁, hmodel₂, heq, e, he, hei⟩ :=
    analyticAt_fiber_product_power_coordinates f g x y hf hg hxy hfn hgn
      U₀ V₀ hU₀ hV₀
  dsimp only
  rw [hom, hon]
  simp only [ENat.toNat_natCast]
  let d := m.gcd n
  let R : Set ℂ := {ζ | ζ ^ d = 1}
  have hd : 0 < d := Nat.gcd_pos_of_pos_left n hm
  have hm' : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)) hd
  have hn' : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)) hd
  have hcop : (n / d).Coprime (m / d) := (Nat.coprime_div_gcd_div_gcd hd).symm
  have hmdiv : m / d * d = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
  have hndiv : n / d * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
  obtain ⟨hR, hRcard, α, hα, hνa, hνproper, hνrange, hνfinite, hνzero, hνcard, hνunique⟩ :=
    binomial_curve_finite_normalization (n / d) (m / d) d hn' hm' hd hcop
  let ν : R × ℂ → ℂ × ℂ := fun q => (α q.1 * q.2 ^ (n / d), q.2 ^ (m / d))
  change IsProperMap ν at hνproper
  change range ν = {p : ℂ × ℂ | p.1 ^ (m / d * d) = p.2 ^ (n / d * d)} at hνrange
  rw [hmdiv, hndiv] at hνrange
  let S : Set (ℂ × ℂ) :=
    {p | p.1 ∈ c₁.source ∧ p.2 ∈ c₂.source ∧ f p.1 = g p.2}
  let T : Set (ℂ × ℂ) :=
    {p | p.1 ∈ c₁.target ∧ p.2 ∈ c₂.target ∧ p.1 ^ m = p.2 ^ n}
  let Ω : Set (R × ℂ) := ν ⁻¹' T
  let param : R × ℂ → ℂ × ℂ := fun q => (c₁.symm (ν q).1, c₂.symm (ν q).2)
  have hΩeq : Ω = ν ⁻¹' (c₁.target ×ˢ c₂.target) := by
    ext q
    have hrel : (ν q).1 ^ m = (ν q).2 ^ n := by
      have hmem : ν q ∈ range ν := mem_range_self q
      rwa [hνrange] at hmem
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hrel⟩⟩
  have hΩopen : IsOpen Ω := hΩeq ▸
    (c₁.open_target.prod c₂.open_target).preimage hνproper.continuous
  have hν0 : ∀ ζ : R, ν (ζ, 0) = 0 := by
    intro ζ
    simp [ν, hm'.ne', hn'.ne']
  have hT0 : (0 : ℂ × ℂ) ∈ T := by
    change (0 : ℂ) ∈ c₁.target ∧ (0 : ℂ) ∈ c₂.target ∧ (0 : ℂ) ^ m = 0 ^ n
    exact ⟨hc₁0 ▸ c₁.map_source hx, hc₂0 ▸ c₂.map_source hy, by simp [hm.ne', hn.ne']⟩
  have hΩ0 : ∀ ζ : R, (ζ, 0) ∈ Ω := by
    intro ζ
    change ν (ζ, 0) ∈ T
    rw [hν0 ζ]
    exact hT0
  have hparam0 : ∀ ζ : R, param (ζ, 0) = (x, y) := by
    intro ζ
    dsimp only [param]
    rw [hν0 ζ]
    change (c₁.symm 0, c₂.symm 0) = (x, y)
    exact Prod.ext (by simpa only [hc₁0] using c₁.left_inv hx)
      (by simpa only [hc₂0] using c₂.left_inv hy)
  have hparama : ∀ ζ : R,
      AnalyticOnNhd ℂ (fun t : ℂ => param (ζ, t)) {t | (ζ, t) ∈ Ω} := by
    intro ζ t ht
    have h₁ : AnalyticAt ℂ (fun t : ℂ => (ν (ζ, t)).1) t :=
      analyticAt_fst.comp (hνa ζ t (mem_univ _))
    have h₂ : AnalyticAt ℂ (fun t : ℂ => (ν (ζ, t)).2) t :=
      analyticAt_snd.comp (hνa ζ t (mem_univ _))
    exact ((hai₁ _ ht.1).comp (x := t) h₁).prod
      ((hai₂ _ ht.2.1).comp (x := t) h₂)
  have hmap : MapsTo param Ω S := by
    intro q hq
    have hh := (e.symm ⟨ν q, hq⟩).property
    rwa [hei] at hh
  let N : Ω → S := hmap.restrict param Ω S
  have hN : N = e.symm ∘ T.restrictPreimage ν := by
    funext q
    apply Subtype.ext
    exact (hei (T.restrictPreimage ν q)).symm
  have hNproper : IsProperMap N := by
    rw [hN]
    exact e.symm.isProperMap.comp (hνproper.restrictPreimage T)
  have hNsurj : Function.Surjective N := by
    intro p
    obtain ⟨q, hq⟩ := (show (e p).val ∈ range ν from hνrange ▸ (e p).property.2.2)
    have hqΩ : q ∈ Ω := by
      change ν q ∈ T
      rw [hq]
      exact (e p).property
    refine ⟨⟨q, hqΩ⟩, ?_⟩
    rw [hN]
    change e.symm (T.restrictPreimage ν ⟨q, hqΩ⟩) = p
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext hq
  have hfiber_image : ∀ p : S,
      Subtype.val '' (N ⁻¹' {p}) = ν ⁻¹' {(e p).val} := by
    intro p
    ext q
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : N u = p := hu
      rw [hN] at hu'
      have hval := congrArg (fun v => (e v).val) hu'
      change ν u.val = (e p).val
      simpa only [Function.comp_apply, e.apply_symm_apply, Set.restrictPreimage,
        Set.MapsTo.restrict, Subtype.map] using hval
    · intro hq
      have hqΩ : q ∈ Ω := by
        change ν q ∈ T
        rw [show ν q = (e p).val from hq]
        exact (e p).property
      refine ⟨⟨q, hqΩ⟩, ?_, rfl⟩
      change N ⟨q, hqΩ⟩ = p
      rw [hN]
      apply e.injective
      rw [Function.comp_apply, e.apply_symm_apply]
      exact Subtype.ext hq
  have hNfinite : ∀ p : S, (N ⁻¹' {p}).Finite := by
    intro p
    apply Finite.of_finite_image (f := Subtype.val)
    · rw [hfiber_image]
      exact hνfinite _
    · exact Subtype.val_injective.injOn
  have hNcard : ∀ p : S, (N ⁻¹' {p}).ncard = (ν ⁻¹' {(e p).val}).ncard := by
    intro p
    rw [← hfiber_image p, Subtype.val_injective.injOn.ncard_image]
  have hbase : ∀ p : S, (e p).val = 0 ↔ p.val = (x, y) := by
    intro p
    rw [he p]
    constructor
    · intro hp
      apply Prod.ext
      · exact c₁.injOn p.property.1 hx ((congrArg Prod.fst hp).trans hc₁0.symm)
      · exact c₂.injOn p.property.2.1 hy ((congrArg Prod.snd hp).trans hc₂0.symm)
    · intro hp
      simp only [hp, hc₁0, hc₂0]
      rfl
  have hcoord (p : R × ℂ) (hp : p ∈ Ω) :
      (c₁ (param p).1, c₂ (param p).2) = ν p :=
    Prod.ext (c₁.right_inv hp.1) (c₂.right_inv hp.2.1)
  have hparaminj : ∀ ζ : R,
      InjOn (fun t : ℂ => param (ζ, t)) {t | (ζ, t) ∈ Ω} := by
    intro ζ s hs t ht hst
    have heqν : ν (ζ, s) = ν (ζ, t) :=
      (hcoord _ hs).symm.trans ((congrArg (fun p => (c₁ p.1, c₂ p.2)) hst).trans
        (hcoord _ ht))
    by_cases hz : ν (ζ, s) = 0
    · have hs0 : s = 0 := by
        have hh : (ζ, s) ∈ ν ⁻¹' {0} := hz
        rwa [hνzero] at hh
      have ht0 : t = 0 := by
        have hh : (ζ, t) ∈ ν ⁻¹' {0} := heqν.symm.trans hz
        rwa [hνzero] at hh
      exact hs0.trans ht0.symm
    · have hrel : (ν (ζ, s)).1 ^ (m / d * d) = (ν (ζ, s)).2 ^ (n / d * d) := by
        have hh : ν (ζ, s) ∈ range ν := mem_range_self _
        rw [hνrange] at hh
        simpa only [Set.mem_ofPred_eq, hmdiv, hndiv] using hh
      obtain ⟨p, hp, huniq⟩ := hνunique (ν (ζ, s)) hrel hz
      exact congrArg Prod.snd ((huniq _ rfl).trans (huniq _ heqν.symm).symm)
  have horders : ∀ ζ : R,
      analyticOrderAt (fun t : ℂ => (param (ζ, t)).1 - x) 0 = (n / d : ℕ) ∧
      analyticOrderAt (fun t : ℂ => (param (ζ, t)).2 - y) 0 = (m / d : ℕ) := by
    intro ζ
    have hW : {t : ℂ | (ζ, t) ∈ Ω} ∈ 𝓝 (0 : ℂ) :=
      (hΩopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds (hΩ0 ζ)
    have hrel : ∀ᶠ t in 𝓝 (0 : ℂ), f (param (ζ, t)).1 = g (param (ζ, t)).2 := by
      filter_upwards [hW] with t ht
      exact (hmap ht).2.2
    have ho := analyticAt_fiber_product_primitive_projection_orders f g x y hf hg hxy hfn hgn
      (fun t : ℂ => param (ζ, t)) 0 (hparama ζ 0 (hΩ0 ζ)) (hparam0 ζ)
      hrel {t : ℂ | (ζ, t) ∈ Ω} hW (hparaminj ζ)
    dsimp only at ho
    rw [hom, hon] at ho
    simp only [ENat.toNat_natCast] at ho
    exact ho.2.2
  have huniversal : ∀ (q : ℂ → ℂ × ℂ) (a : ℂ), AnalyticAt ℂ q a → (q a).1 ∈ c₁.source → (q a).2 ∈ c₂.source →
              (∀ᶠ z in 𝓝 a, f (q z).1 = g (q z).2) →
              ∃ (ζ : R) (t : ℂ → ℂ), AnalyticAt ℂ t a ∧ (ζ, t a) ∈ Ω ∧
                (∀ᶠ z in 𝓝 a, (ζ, t z) ∈ Ω ∧ q z = param (ζ, t z)) ∧
                ((¬ ∀ᶠ z in 𝓝 a, q z = (x, y)) →
                  ∀ k : ℂ → R × ℂ, ContinuousAt k a → k a ∈ Ω →
                    (∀ᶠ z in 𝓝 a, q z = param (k z)) →
                      ∀ᶠ z in 𝓝 a, k z = (ζ, t z)) := by
    intro q a hq hq₁ hq₂ hrel
    have haq₁ : AnalyticAt ℂ (fun z => (q z).1) a := analyticAt_fst.comp hq
    have haq₂ : AnalyticAt ℂ (fun z => (q z).2) a := analyticAt_snd.comp hq
    let q' : ℂ → ℂ × ℂ := fun z => (c₁ (q z).1, c₂ (q z).2)
    have haq' : AnalyticAt ℂ q' a :=
      ((ha₁ _ hq₁).comp
        (x := a) haq₁).prod
      ((ha₂ _ hq₂).comp
        (x := a) haq₂)
    have hsource : ∀ᶠ z in 𝓝 a, (q z).1 ∈ c₁.source ∧ (q z).2 ∈ c₂.source := by
      have h₁ : ∀ᶠ z in 𝓝 a, (q z).1 ∈ c₁.source :=
        haq₁.continuousAt.preimage_mem_nhds (c₁.open_source.mem_nhds hq₁)
      have h₂ : ∀ᶠ z in 𝓝 a, (q z).2 ∈ c₂.source :=
        haq₂.continuousAt.preimage_mem_nhds (c₂.open_source.mem_nhds hq₂)
      exact h₁.and h₂
    have hrel' : ∀ᶠ z in 𝓝 a, (q' z).1 ^ (m / d * d) = (q' z).2 ^ (n / d * d) := by
      filter_upwards [hsource, hrel] with z hz hrelz
      simpa only [hmdiv, hndiv] using (heq _ hz.1 _ hz.2).mp hrelz
    obtain ⟨ζ, t, ht, hqt, _ht0, _, _, huniq⟩ :=
      binomial_curve_normalization_universal_lift (n / d) (m / d) d hn' hm' hd hcop α hα q' a haq' hrel'
    change ∀ᶠ z in 𝓝 a, q' z = ν (ζ, t z) at hqt
    have hlift : ∀ᶠ z in 𝓝 a, (ζ, t z) ∈ Ω ∧ q z = param (ζ, t z) := by
      filter_upwards [hsource, hrel, hqt] with z hz hrelz hqtz
      have hΩ : (ζ, t z) ∈ Ω := by
        change ν (ζ, t z) ∈ T
        rw [← hqtz]
        exact ⟨c₁.map_source hz.1, c₂.map_source hz.2, (heq _ hz.1 _ hz.2).mp hrelz⟩
      refine ⟨hΩ, ?_⟩
      change q z = (c₁.symm (ν (ζ, t z)).1, c₂.symm (ν (ζ, t z)).2)
      rw [← hqtz]
      exact Prod.ext (c₁.left_inv hz.1).symm (c₂.left_inv hz.2).symm
    refine ⟨ζ, t, ht, hlift.self_of_nhds.1, hlift, ?_⟩
    intro hnon k hk hka hkq
    have hnon' : ¬ ∀ᶠ z in 𝓝 a, q' z = 0 := by
      intro hzero
      apply hnon
      filter_upwards [hsource, hzero] with z hz hzeroz
      exact Prod.ext (c₁.injOn hz.1 hx ((congrArg Prod.fst hzeroz).trans hc₁0.symm))
        (c₂.injOn hz.2 hy ((congrArg Prod.snd hzeroz).trans hc₂0.symm))
    apply huniq hnon' k hk
    have hkΩ : ∀ᶠ z in 𝓝 a, k z ∈ Ω := hk.preimage_mem_nhds (hΩopen.mem_nhds hka)
    filter_upwards [hkΩ, hkq] with z hz hqz
    change (c₁ (q z).1, c₂ (q z).2) = ν (k z)
    rw [hqz]
    exact hcoord _ hz

  refine ⟨hm, hn, hR, hRcard, c₁.source, c₂.source, Ω, param,
    c₁.open_source, hx, hc₁U, c₂.open_source, hy, hc₂V, hΩopen,
    fun ζ => ⟨hΩ0 ζ, hparam0 ζ⟩, hparama, hparaminj, horders, huniversal,
    hmap, hNproper, hNsurj, ?_⟩
  · intro p
    refine ⟨hNfinite p, ?_⟩
    rw [hNcard]
    by_cases hp : p.val = (x, y)
    · rw [if_pos hp, (hbase p).mpr hp]
      exact hνcard
    · rw [if_neg hp]
      have hrel : (e p).val.1 ^ (m / d * d) = (e p).val.2 ^ (n / d * d) := by
        simpa only [hmdiv, hndiv] using (e p).property.2.2
      obtain ⟨q, hq, huniq⟩ := hνunique (e p).val hrel (fun h => hp ((hbase p).mp h))
      apply ncard_eq_one.mpr
      refine ⟨q, ?_⟩
      ext r
      exact ⟨fun hr => huniq r hr, fun hr => hr ▸ hq⟩

