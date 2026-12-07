import Submission.Port.RealIrreducible
import Mathlib
import Submission.LeanPool.RiemannMappingTheorem.Montel

/-!
# A Vitali-type convergence criterion

A family of holomorphic maps of a connected open set `V` into the closed unit disc that
converges pointwise near one point of `V` to a holomorphic function converges locally
uniformly on all of `V` (Montel compactness, `LeanPool.RiemannMappingTheorem`, plus the
identity theorem).
-/

open Set Filter Topology Function Metric UniformConvergence

namespace Submission.Obl.attachment_periodic_access_height

theorem tendstoLocallyUniformlyOn_of_bounded {ι : Type*} {l : Filter ι}
    {V : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V) {x₀ : ℂ} (hx₀ : x₀ ∈ V)
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f V)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) V ∧ MapsTo (F i) V (closedBall 0 1))
    (hnear : ∀ᶠ u in 𝓝 x₀, Tendsto (fun i => F i u) l (𝓝 (f u))) :
    TendstoLocallyUniformlyOn F f l V := by
  let G : ι → 𝓒 V := fun i => UniformOnFun.ofFun (compacts V) (F i)
  let g₀ : 𝓒 V := UniformOnFun.ofFun (compacts V) f
  suffices h : Tendsto G l (𝓝 g₀) from (tendsto_𝓒_iff hV).mp h
  -- evaluation at a point of `V` is continuous
  have heval : ∀ u ∈ V, Continuous (fun g : 𝓒 V => g u) :=
    fun u hu => (UniformOnFun.uniformContinuous_eval_of_mem ℂ (compacts V) (mem_singleton u)
      ⟨singleton_subset_iff.2 hu, isCompact_singleton⟩).continuous
  -- every element agreeing with `f` on `V` specializes to `g₀`
  have hspec : ∀ h : 𝓒 V, EqOn (fun y => h y) f V → 𝓝 h ≤ 𝓝 g₀ := by
    intro h heq
    have : Tendsto (fun _ : Unit => h) (pure ()) (𝓝 g₀) := by
      apply (tendsto_𝓒_iff hV).mpr
      intro u hu x _
      refine ⟨V, self_mem_nhdsWithin, Filter.Eventually.of_forall fun _ y hy => ?_⟩
      have hy' : h y = f y := heq hy
      show (f y, h y) ∈ u
      rw [hy']
      exact refl_mem_uniformity hu
    exact specializes_iff_pure.mpr this
  rw [Filter.tendsto_def]
  intro W hW
  by_contra hcon
  have hfreq : ∃ᶠ i in l, G i ∉ W := by
    rw [Filter.Frequently]
    intro hall
    exact hcon (hall.mono fun i hi => by simpa using hi)
  set l' := l ⊓ 𝓟 {i | G i ∉ W}
  haveI : l'.NeBot := frequently_iff_neBot.mp hfreq
  have hGM : ∀ᶠ i in l', G i ∈ 𝓜 V :=
    (hF.filter_mono inf_le_left).mono fun i hi => ⟨hi.1, hi.2⟩
  obtain ⟨h, hhM, hclus⟩ := (isCompact_𝓜 hV).exists_mapClusterPt (f := l') (u := G)
    (le_principal_iff.mpr hGM)
  -- `h` agrees with `f` near `x₀`
  have hnear' : ∀ᶠ u in 𝓝 x₀, h u = f u := by
    filter_upwards [hnear, hV.mem_nhds hx₀] with u hu huV
    have h1 : MapClusterPt (h u) l' (fun i => F i u) :=
      MapClusterPt.tendsto_comp ((heval u huV).continuousAt.tendsto) hclus
    have h2 : Tendsto (fun i => F i u) l' (𝓝 (f u)) := hu.mono_left inf_le_left
    exact eq_of_nhds_neBot (Filter.NeBot.mono h1 (inf_le_inf_left _ h2))
  -- identity theorem
  have hhd : DifferentiableOn ℂ (fun y => h y) V := hhM.1
  have hEq : EqOn (fun y => h y) f V :=
    (hhd.analyticOnNhd hV).eqOn_of_preconnected_of_eventuallyEq (hf.analyticOnNhd hV) hVc hx₀
      hnear'
  have hWh : W ∈ 𝓝 h := hspec h hEq hW
  have hfr : ∃ᶠ i in l', G i ∈ W := mapClusterPt_iff_frequently.mp hclus W hWh
  have hnot : ∀ᶠ i in l', G i ∉ W := mem_inf_of_right (mem_principal_self _)
  obtain ⟨i, hi1, hi2⟩ := (hfr.and_eventually hnot).exists
  exact hi2 hi1

end Submission.Obl.attachment_periodic_access_height
