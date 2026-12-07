import Submission.P2M.Context_1830471b0323477f9249386551297d74
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_fiber_product_power_coordinates
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_primitive_binomial_curve_coordinates
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_openPartialHomeomorph_inverse
                                                                                   
                                                                                        
                                                                                 

open Geometry.Equichordal Set Filter Topology

private theorem order_centered_coordinate (c u : ℂ → ℂ) (a b : ℂ)
    (hu : AnalyticAt ℂ u a) (hu0 : u a = b)
    (hc : AnalyticAt ℂ c b) (hc0 : c b = 0) (hc' : deriv c b ≠ 0) :
    analyticOrderAt (c ∘ u) a = analyticOrderAt (fun z => u z - b) a := by
  have hcu : AnalyticAt ℂ c (u a) := hu0 ▸ hc
  rw [hcu.analyticOrderAt_comp hu, hu0,
    hc.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hc0 hc', one_mul]

theorem _root_.P2M_Sol_18769a7e796346e9b842ab0e6f2e34dd.solution (f g : ℂ → ℂ) (x y : ℂ)
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g y) (hxy : f x = g y)
    (hfn : ¬ ∀ᶠ z in 𝓝 x, f z = f x) (hgn : ¬ ∀ᶠ z in 𝓝 y, g z = g y)
    (q : ℂ → ℂ × ℂ) (a : ℂ) (hq : AnalyticAt ℂ q a) (hqa : q a = (x, y))
    (hrel : ∀ᶠ z in 𝓝 a, f (q z).1 = g (q z).2)
    (V : Set ℂ) (hV : V ∈ 𝓝 a) (hinj : InjOn q V) :
    let m := (analyticOrderAt (fun z => f z - f x) x).toNat
    let n := (analyticOrderAt (fun z => g z - g y) y).toNat
    0 < m ∧ 0 < n ∧
      analyticOrderAt (fun z => (q z).1 - x) a = (n / m.gcd n : ℕ) ∧
      analyticOrderAt (fun z => (q z).2 - y) a = (m / m.gcd n : ℕ) := by
  obtain ⟨m, n, c₁, c₂, hm, hn, hom, hon, hx, _, hc₁0, hy, _, hc₂0,
    ha₁, _, ha₂, _, _, _, heq, _⟩ :=
    analyticAt_fiber_product_power_coordinates f g x y hf hg hxy hfn hgn
      univ univ univ_mem univ_mem
  dsimp only
  rw [hom, hon]
  simp only [ENat.toNat_natCast]
  have hq₁ : (q a).1 = x := congrArg Prod.fst hqa
  have hq₂ : (q a).2 = y := congrArg Prod.snd hqa
  have haq₁ : AnalyticAt ℂ (fun z => (q z).1) a := analyticAt_fst.comp hq
  have haq₂ : AnalyticAt ℂ (fun z => (q z).2) a := analyticAt_snd.comp hq
  let p : ℂ → ℂ × ℂ := fun z => (c₁ (q z).1, c₂ (q z).2)
  have hac₁ : AnalyticAt ℂ c₁ ((q a).1) := hq₁ ▸ ha₁ x hx
  have hac₂ : AnalyticAt ℂ c₂ ((q a).2) := hq₂ ▸ ha₂ y hy
  have hp : AnalyticAt ℂ p a :=
    (hac₁.comp (x := a) haq₁).prod (hac₂.comp (x := a) haq₂)
  have hp0 : p a = 0 := by simp only [p, hq₁, hq₂, hc₁0, hc₂0]; rfl
  let W : Set ℂ := V ∩ {z | (q z).1 ∈ c₁.source ∧ (q z).2 ∈ c₂.source}
  have hsource : ∀ᶠ z in 𝓝 a, (q z).1 ∈ c₁.source ∧ (q z).2 ∈ c₂.source := by
    have h₁ : ∀ᶠ z in 𝓝 a, (q z).1 ∈ c₁.source := haq₁.continuousAt.preimage_mem_nhds
      (c₁.open_source.mem_nhds (hq₁ ▸ hx))
    have h₂ : ∀ᶠ z in 𝓝 a, (q z).2 ∈ c₂.source := haq₂.continuousAt.preimage_mem_nhds
      (c₂.open_source.mem_nhds (hq₂ ▸ hy))
    exact h₁.and h₂
  have hW : W ∈ 𝓝 a := inter_mem hV hsource
  have hp_inj : InjOn p W := by
    intro z hz w hw hzw
    apply hinj hz.1 hw.1
    apply Prod.ext
    · exact c₁.injOn hz.2.1 hw.2.1 (congrArg Prod.fst hzw)
    · exact c₂.injOn hz.2.2 hw.2.2 (congrArg Prod.snd hzw)
  have hp_rel : ∀ᶠ z in 𝓝 a, (p z).1 ^ m = (p z).2 ^ n := by
    filter_upwards [hrel, hsource] with z hz hs
    exact (heq _ hs.1 _ hs.2).mp hz
  obtain ⟨hp₁, hp₂, _⟩ :=
    analyticAt_primitive_binomial_curve_coordinates n m hn hm p a hp hp0 hp_rel W hW hp_inj
  have hd₁ := (analyticAt_openPartialHomeomorph_inverse c₁ x hx (ha₁ x hx)).2
  have hd₂ := (analyticAt_openPartialHomeomorph_inverse c₂ y hy (ha₂ y hy)).2
  have ho₁ := order_centered_coordinate c₁ (fun z => (q z).1) a x haq₁ hq₁
    (ha₁ x hx) hc₁0 hd₁
  have ho₂ := order_centered_coordinate c₂ (fun z => (q z).2) a y haq₂ hq₂
    (ha₂ y hy) hc₂0 hd₂
  refine ⟨hm, hn, ?_, ?_⟩
  · rw [← ho₁]
    simpa only [p, Function.comp_def, Nat.gcd_comm n m] using hp₁
  · rw [← ho₂]
    simpa only [p, Function.comp_def, Nat.gcd_comm n m] using hp₂

