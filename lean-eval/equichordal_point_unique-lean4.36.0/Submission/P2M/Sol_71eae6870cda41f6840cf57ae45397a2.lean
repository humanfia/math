import Submission.P2M.Context_cf64fd3c3a2c4915acf2076db077d09f
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_binomial_curve_normalization_lift
import Submission.Theorems.Thm_Geometry_Equichordal_coprime_monomial_curve_normalization
import Submission.Theorems.Thm_Geometry_Equichordal_primitive_image_germ_biholomorphic_unique
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_openPartialHomeomorph_inverse
import Mathlib.Analysis.Complex.OpenMapping
                                                                                     
                                                                             
                                                                                  
                                                                                 
                                           

open Geometry.Equichordal Set Filter Topology

theorem _root_.P2M_Sol_71eae6870cda41f6840cf57ae45397a2.solution (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (q : ℂ → ℂ × ℂ) (a : ℂ) (hq : AnalyticAt ℂ q a) (hq0 : q a = 0)
    (hrel : ∀ᶠ z in 𝓝 a, (q z).1 ^ n = (q z).2 ^ m)
    (V : Set ℂ) (hV : V ∈ 𝓝 a) (hinj : InjOn q V) :
    let d := m.gcd n
    analyticOrderAt (fun z => (q z).1) a = (m / d : ℕ) ∧
      analyticOrderAt (fun z => (q z).2) a = (n / d : ℕ) ∧
      ∃ (α : ℂ) (e : OpenPartialHomeomorph ℂ ℂ), α ^ n = 1 ∧
        a ∈ e.source ∧ e.source ⊆ V ∧ e a = 0 ∧
        AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
        ∀ z ∈ e.source, q z = (α * e z ^ (m / d), e z ^ (n / d)) := by
  let d := m.gcd n
  let M := m / d
  let N := n / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left n hm
  have hM : 0 < M := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)) hd
  have hN : 0 < N := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)) hd
  have hcop : M.Coprime N := Nat.coprime_div_gcd_div_gcd hd
  obtain ⟨α, t, hαroot, ht, hparam, _, _⟩ :=
    analyticAt_binomial_curve_normalization_lift m n hm hn q a hq hrel
  have hα : α ≠ 0 := by
    intro hzero
    simpa [hzero, hn.ne'] using hαroot
  let γ : ℂ → ℂ × ℂ := fun s => (α * s ^ M, s ^ N)
  have hγa : AnalyticAt ℂ γ 0 :=
    (analyticAt_const.mul (analyticAt_id.pow M)).prod (analyticAt_id.pow N)
  have hγ0 : γ 0 = 0 := by simp [γ, hM.ne', hN.ne']
  have hγinj : Function.Injective γ := by
    have he := (coprime_monomial_curve_normalization M N hM hN hcop).2.1.isEmbedding
    intro s u heq
    have h₁ : α * s ^ M = α * u ^ M := congrArg Prod.fst heq
    have h₂ : s ^ N = u ^ N := congrArg Prod.snd heq
    exact he.injective (Prod.ext (mul_left_cancel₀ hα h₁) h₂)
  have ht0 : t a = 0 := by
    have heq : (q a).2 = t a ^ N := congrArg Prod.snd hparam.self_of_nhds
    apply (pow_eq_zero_iff hN.ne').mp
    rw [← heq, hq0]
    rfl
  have hnonq : ¬ ∀ᶠ z in 𝓝 a, q z = 0 := by
    intro hz
    have hall : ∀ᶠ z in 𝓝[≠] a, z ∈ V ∧ q z = 0 ∧ z ≠ a := by
      filter_upwards [nhdsWithin_le_nhds hV, hz.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with z hzV hz0 hzne
      exact ⟨hzV, hz0, hzne⟩
    obtain ⟨z, hzV, hz0, hzne⟩ := hall.exists
    exact hzne (hinj hzV (mem_of_mem_nhds hV) (hz0.trans hq0.symm))
  have hnont : ¬ ∀ᶠ z in 𝓝 a, t z = t a := by
    intro hconst
    apply hnonq
    filter_upwards [hconst, hparam] with z hz hp
    change q z = γ (t z) at hp
    simpa only [hz, ht0, hγ0] using hp
  have htmap : map t (𝓝 a) = 𝓝 (0 : ℂ) := by
    rw [← ht0]
    exact le_antisymm ht.continuousAt.tendsto
      (ht.eventually_constant_or_nhds_le_map_nhds_aux.resolve_left hnont)
  have himage : map q (𝓝 a) = map γ (𝓝 (0 : ℂ)) := by
    calc
      map q (𝓝 a) = map (γ ∘ t) (𝓝 a) := Filter.map_congr hparam
      _ = map γ (map t (𝓝 a)) := Filter.map_map.symm
      _ = map γ (𝓝 (0 : ℂ)) := by rw [htmap]
  obtain ⟨e, hae, heV, he0, _, hea, heia, heq, _⟩ :=
    primitive_image_germ_biholomorphic_unique q γ a 0 hq hγa V univ hV univ_mem
      hinj hγinj.injOn (hq0.trans hγ0.symm) himage
  have hederiv : deriv e a ≠ 0 :=
    (analyticAt_openPartialHomeomorph_inverse e a hae (hea a hae)).2
  have heorder : analyticOrderAt e a = 1 :=
    (hea a hae).analyticOrderAt_eq_one_of_zero_deriv_ne_zero he0 hederiv
  have hlocal : ∀ᶠ z in 𝓝 a, q z = (α * e z ^ M, e z ^ N) := by
    filter_upwards [e.open_source.mem_nhds hae] with z hz
    exact (heq z hz).symm
  have horder₁ : analyticOrderAt (fun z => (q z).1) a = (M : ℕ∞) := by
    have hc : (fun z => (q z).1) =ᶠ[𝓝 a] (fun z => α * e z ^ M) :=
      hlocal.mono fun z hz => congrArg Prod.fst hz
    rw [analyticOrderAt_congr hc]
    change analyticOrderAt ((fun _ : ℂ => α) * ((fun z => e z) ^ M)) a = _
    rw [analyticOrderAt_mul analyticAt_const ((hea a hae).pow M),
      analyticOrderAt_eq_zero.mpr (Or.inr hα), zero_add,
      analyticOrderAt_pow (hea a hae), heorder]
    simp
  have horder₂ : analyticOrderAt (fun z => (q z).2) a = (N : ℕ∞) := by
    have hc : (fun z => (q z).2) =ᶠ[𝓝 a] (fun z => e z ^ N) :=
      hlocal.mono fun z hz => congrArg Prod.snd hz
    rw [analyticOrderAt_congr hc]
    change analyticOrderAt ((fun z => e z) ^ N) a = _
    rw [analyticOrderAt_pow (hea a hae), heorder]
    simp
  exact ⟨horder₁, horder₂, α, e, hαroot, hae, heV, he0, hea, heia,
    fun z hz => (heq z hz).symm⟩

