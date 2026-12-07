import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps

-- v4.36 port: noncomputable section
noncomputable section

set_option linter.unusedVariables false

/-!
# `Submission.symmetric_basin_petal_gluing`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.symmetric_basin_petal_gluing`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/symmetric_basin_petal_gluing/`
belong to this obligation.

## Proof

* By the identity theorem on the connected overlap `V`, which contains the nonempty open set
  `P ∩ ball z δ` where `b = h`, the maps `b` and `h` agree on `U ∩ ball z δ`.
* `H := if w ∈ U then b w else h w` equals `b` on `U` and `h` on a small ball `W` around `z`.
* `N` is the component through `z` of `W ∩ (conj ∘ h)⁻¹ W`; it is invariant under the involution
  `conj ∘ h`. On `D := U ∪ N` (connected, as `z ∈ closure U`) the map `conj ∘ H` is an involution:
  on `U` it is `conj ∘ b`, on `N` it is `conj ∘ h`.
* `ofReflection` turns such an `H` into an open partial homeomorphism with source `D`, target
  `conj '' D` and inverse `conj ∘ H ∘ conj`, which is analytic wherever `H` is.
-/

namespace Submission.Obl.symmetric_basin_petal_gluing

open Set Filter Topology
open scoped ComplexConjugate

/-- `w ↦ conj (f (conj w))` is analytic at `a` when `f` is analytic at `conj a`. -/
theorem analyticAt_conj_comp_conj' {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f (conj a)) :
    AnalyticAt ℂ (fun w => conj (f (conj w))) a := by
  have hc : Tendsto (fun w : ℂ => conj w) (𝓝 a) (𝓝 (conj a)) :=
    Complex.continuous_conj.tendsto a
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hf ⊢
  filter_upwards [hc.eventually hf] with w hw
  exact differentiableAt_conj_conj_iff.2 hw

/-- The open partial homeomorphism given by a map `H` whose composition `conj ∘ H` with complex
conjugation is an involution of the open set `D`. Its target is `conj '' D` and its inverse is
`conj ∘ H ∘ conj`. -/
def ofReflection (H : ℂ → ℂ) (D : Set ℂ) (hD : IsOpen D) (hH : ContinuousOn H D)
    (hmaps : ∀ w ∈ D, conj (H w) ∈ D) (hinv : ∀ w ∈ D, conj (H (conj (H w))) = w) :
    OpenPartialHomeomorph ℂ ℂ where
  toFun := H
  invFun := fun y => conj (H (conj y))
  source := D
  target := conj '' D
  map_source' := fun w hw => ⟨conj (H w), hmaps w hw, Complex.conj_conj _⟩
  map_target' := by
    rintro _ ⟨w, hw, rfl⟩
    simpa only [Complex.conj_conj] using hmaps w hw
  left_inv' := fun w hw => hinv w hw
  right_inv' := by
    rintro _ ⟨w, hw, rfl⟩
    have := congrArg conj (hinv w hw)
    simpa only [Complex.conj_conj] using this
  open_source := hD
  open_target := by
    rw [Set.image_eq_preimage_of_inverse (f := conj) (g := conj) Complex.conj_conj
      Complex.conj_conj]
    exact hD.preimage Complex.continuous_conj
  continuousOn_toFun := hH
  continuousOn_invFun := by
    refine Complex.continuous_conj.comp_continuousOn
      (hH.comp Complex.continuous_conj.continuousOn ?_)
    rintro _ ⟨w, hw, rfl⟩
    simpa only [Complex.conj_conj] using hw

section ofReflection

variable (H : ℂ → ℂ) (D : Set ℂ) (hD : IsOpen D) (hH : ContinuousOn H D)
    (hmaps : ∀ w ∈ D, conj (H w) ∈ D) (hinv : ∀ w ∈ D, conj (H (conj (H w))) = w)

@[simp] theorem ofReflection_apply (w : ℂ) : ofReflection H D hD hH hmaps hinv w = H w := rfl

@[simp] theorem ofReflection_symm_apply (y : ℂ) :
    (ofReflection H D hD hH hmaps hinv).symm y = conj (H (conj y)) := rfl

@[simp] theorem ofReflection_source : (ofReflection H D hD hH hmaps hinv).source = D := rfl

@[simp] theorem ofReflection_target :
    (ofReflection H D hD hH hmaps hinv).target = conj '' D := rfl

end ofReflection

/-- The statement of `Submission.symmetric_basin_petal_gluing`. -/
theorem main : ∀ (U P : Set ℂ) (z : ℂ) (h : ℂ → ℂ), IsOpen U → IsConnected U → z ∈ closure U → (∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧ ∃ V : Set ℂ, IsOpen V ∧ IsConnected V ∧ V ⊆ U ∩ Metric.ball z r ∧ U ∩ Metric.ball z δ ⊆ V) → IsOpen P → P ⊆ U → z ∈ closure P → AnalyticAt ℂ h z → h z = starRingEnd ℂ z → Filter.Eventually (fun w : ℂ => starRingEnd ℂ (h (starRingEnd ℂ (h w))) = w) (nhds z) → ∀ b : OpenPartialHomeomorph ℂ ℂ, b.source = U → b.target = (starRingEnd ℂ) '' U → AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source → AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target → (∀ w : ℂ, w ∈ U → starRingEnd ℂ (b (starRingEnd ℂ (b w))) = w) → Set.EqOn (fun w : ℂ => b w) h P → ∃ e : OpenPartialHomeomorph ℂ ℂ, (U ⊆ e.source ∧ z ∈ e.source ∧ IsConnected e.source ∧ e.target = (starRingEnd ℂ) '' e.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => e w) e.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => e.symm w) e.target ∧ (fun w : ℂ => e w) '' U = (starRingEnd ℂ) '' U ∧ e z = starRingEnd ℂ z ∧ (∀ w : ℂ, w ∈ e.source → starRingEnd ℂ (e (starRingEnd ℂ (e w))) = w)) ∧ Set.EqOn (fun w : ℂ => e w) (fun w : ℂ => b w) U ∧ Filter.Eventually (fun w : ℂ => e w = h w) (nhds z) := by
  intro U P z h hUo hUc hzU hatt hPo hPU hzP hha hhz hhinv b hbs hbt hba hbia hbinv hbh
  classical
  -- `h` is analytic and `conj ∘ h` is an involution on a ball around `z`
  obtain ⟨ε, hε0, hε⟩ : ∃ ε > 0, ∀ w ∈ Metric.ball z ε,
      AnalyticAt ℂ h w ∧ conj (h (conj (h w))) = w :=
    Metric.eventually_nhds_iff_ball.1 (hha.eventually_analyticAt.and hhinv)
  -- the connected overlap near `z`, on which `b = h`
  obtain ⟨δ, hδ0, V, hVo, hVc, hVsub, hUV⟩ := hatt ε hε0
  have hbhV : EqOn (fun w => b w) h V := by
    obtain ⟨p, hpB, hpP⟩ : (Metric.ball z δ ∩ P).Nonempty :=
      mem_closure_iff_nhds.1 hzP _ (Metric.ball_mem_nhds z hδ0)
    have hpV : p ∈ V := hUV ⟨hPU hpP, hpB⟩
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun w hw => hba w (hbs ▸ (hVsub hw).1)) (fun w hw => (hε w (hVsub hw).2).1)
      hVc.isPreconnected hpV ?_
    filter_upwards [hPo.mem_nhds hpP] with w hw using hbh hw
  have hbhδ : ∀ w ∈ U, w ∈ Metric.ball z δ → b w = h w := fun w hwU hwB =>
    hbhV (hUV ⟨hwU, hwB⟩)
  -- a small ball `W` around `z`
  obtain ⟨W, hW⟩ : ∃ W : Set ℂ, W = Metric.ball z (min δ ε) := ⟨_, rfl⟩
  have hWo : IsOpen W := hW ▸ Metric.isOpen_ball
  have hzW : z ∈ W := hW ▸ Metric.mem_ball_self (lt_min hδ0 hε0)
  have hWδ : W ⊆ Metric.ball z δ := hW ▸ Metric.ball_subset_ball (min_le_left _ _)
  have hWε : W ⊆ Metric.ball z ε := hW ▸ Metric.ball_subset_ball (min_le_right _ _)
  have hWa : ∀ w ∈ W, AnalyticAt ℂ h w := fun w hw => (hε w (hWε hw)).1
  have hWi : ∀ w ∈ W, conj (h (conj (h w))) = w := fun w hw => (hε w (hWε hw)).2
  have hRc : ContinuousOn (fun w => conj (h w)) W := fun w hw =>
    (Complex.continuous_conj.continuousAt.comp (hWa w hw).continuousAt).continuousWithinAt
  have hzR : conj (h z) = z := by rw [hhz, Complex.conj_conj]
  -- the `conj ∘ h`-invariant connected neighbourhood `N` of `z`
  obtain ⟨N', hN'⟩ : ∃ N' : Set ℂ, N' = W ∩ (fun w => conj (h w)) ⁻¹' W := ⟨_, rfl⟩
  have hN'o : IsOpen N' := hN' ▸ hRc.isOpen_inter_preimage hWo hWo
  have hzN' : z ∈ N' := hN' ▸ ⟨hzW, by simp only [mem_preimage, hzR]; exact hzW⟩
  obtain ⟨N, hN⟩ : ∃ N : Set ℂ, N = connectedComponentIn N' z := ⟨_, rfl⟩
  have hNo : IsOpen N := hN ▸ hN'o.connectedComponentIn
  have hNc : IsConnected N := hN ▸ isConnected_connectedComponentIn_iff.2 hzN'
  have hzN : z ∈ N := hN ▸ mem_connectedComponentIn hzN'
  have hNN' : N ⊆ N' := hN ▸ connectedComponentIn_subset N' z
  have hNW : N ⊆ W := fun w hw => (hN' ▸ hNN' hw : w ∈ W ∩ _).1
  have hNR : ∀ w ∈ N, conj (h w) ∈ N := by
    have hsub : (fun w => conj (h w)) '' N ⊆ N := by
      have hpre : IsPreconnected ((fun w => conj (h w)) '' N) :=
        hNc.isPreconnected.image _ (hRc.mono hNW)
      have hzim : z ∈ (fun w => conj (h w)) '' N := ⟨z, hzN, hzR⟩
      have hsubN' : (fun w => conj (h w)) '' N ⊆ N' := by
        rintro _ ⟨w, hw, rfl⟩
        have hw' : w ∈ W ∩ (fun w => conj (h w)) ⁻¹' W := hN' ▸ hNN' hw
        rw [hN']
        refine ⟨hw'.2, ?_⟩
        simp only [mem_preimage]
        rw [hWi w hw'.1]
        exact hw'.1
      have := hpre.subset_connectedComponentIn hzim hsubN'
      rwa [← hN] at this
    exact fun w hw => hsub ⟨w, hw, rfl⟩
  -- the glued map
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℂ, H = fun w => if w ∈ U then b w else h w := ⟨_, rfl⟩
  have hHU : ∀ w ∈ U, H w = b w := fun w hw => by rw [hH]; simp only [hw, ↓reduceIte]
  have hHW : ∀ w ∈ W, H w = h w := by
    intro w hw
    by_cases hwU : w ∈ U
    · rw [hHU w hwU, hbhδ w hwU (hWδ hw)]
    · rw [hH]; simp only [hwU, ↓reduceIte]
  have hbU : ∀ w ∈ U, conj (b w) ∈ U := by
    intro w hw
    have : b w ∈ (starRingEnd ℂ) '' U := hbt ▸ b.map_source (hbs ▸ hw)
    obtain ⟨u, hu, hue⟩ := this
    rw [← hue, Complex.conj_conj]
    exact hu
  obtain ⟨D, hD⟩ : ∃ D : Set ℂ, D = U ∪ N := ⟨_, rfl⟩
  have hDo : IsOpen D := hD ▸ hUo.union hNo
  have hUD : U ⊆ D := hD ▸ subset_union_left
  have hND : N ⊆ D := hD ▸ subset_union_right
  have hDa : ∀ w ∈ D, AnalyticAt ℂ H w := by
    intro w hw
    rw [hD] at hw
    rcases hw with hw | hw
    · refine (hba w (hbs ▸ hw)).congr ?_
      filter_upwards [hUo.mem_nhds hw] with y hy using (hHU y hy).symm
    · refine (hWa w (hNW hw)).congr ?_
      filter_upwards [hWo.mem_nhds (hNW hw)] with y hy using (hHW y hy).symm
  have hDmaps : ∀ w ∈ D, conj (H w) ∈ D := by
    intro w hw
    rw [hD] at hw
    rcases hw with hw | hw
    · rw [hHU w hw]; exact hUD (hbU w hw)
    · rw [hHW w (hNW hw)]; exact hND (hNR w hw)
  have hDinv : ∀ w ∈ D, conj (H (conj (H w))) = w := by
    intro w hw
    rw [hD] at hw
    rcases hw with hw | hw
    · rw [hHU w hw, hHU _ (hbU w hw)]; exact hbinv w hw
    · rw [hHW w (hNW hw), hHW _ (hNW (hNR w hw))]; exact hWi w (hNW hw)
  have hDc : ContinuousOn H D := fun w hw => (hDa w hw).continuousAt.continuousWithinAt
  refine ⟨ofReflection H D hDo hDc hDmaps hDinv, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [ofReflection_source] using hUD
  · simpa only [ofReflection_source] using hND hzN
  · simp only [ofReflection_source]
    rw [hD]
    obtain ⟨u, hu⟩ : (N ∩ U).Nonempty := mem_closure_iff_nhds.1 hzU N (hNo.mem_nhds hzN)
    exact hUc.union ⟨u, hu.2, hu.1⟩ hNc
  · rfl
  · intro w hw
    simp only [ofReflection_source] at hw
    simp only [ofReflection_apply]
    exact hDa w hw
  · rintro _ ⟨w, hw, rfl⟩
    simp only [ofReflection_symm_apply]
    refine analyticAt_conj_comp_conj' ?_
    rw [Complex.conj_conj]
    exact hDa w hw
  · simp only [ofReflection_apply]
    have h1 : H '' U = (fun w => b w) '' U := Set.image_congr (fun w hw => hHU w hw)
    have h2 : (fun w => b w) '' U = b.target := by
      rw [← hbs]; exact b.image_source_eq_target
    rw [h1, h2, hbt]
  · simp only [ofReflection_apply]
    rw [hHW z hzW, hhz]
  · intro w hw
    simp only [ofReflection_source] at hw
    simp only [ofReflection_apply]
    exact hDinv w hw
  · intro w hw
    simp only [ofReflection_apply]
    exact hHU w hw
  · filter_upwards [hWo.mem_nhds hzW] with w hw
    simp only [ofReflection_apply]
    exact hHW w hw

end Submission.Obl.symmetric_basin_petal_gluing

theorem Submission.symmetric_basin_petal_gluing : ∀ (U P : Set ℂ) (z : ℂ) (h : ℂ → ℂ), IsOpen U → IsConnected U → z ∈ closure U → (∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧ ∃ V : Set ℂ, IsOpen V ∧ IsConnected V ∧ V ⊆ U ∩ Metric.ball z r ∧ U ∩ Metric.ball z δ ⊆ V) → IsOpen P → P ⊆ U → z ∈ closure P → AnalyticAt ℂ h z → h z = starRingEnd ℂ z → Filter.Eventually (fun w : ℂ => starRingEnd ℂ (h (starRingEnd ℂ (h w))) = w) (nhds z) → ∀ b : OpenPartialHomeomorph ℂ ℂ, b.source = U → b.target = (starRingEnd ℂ) '' U → AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source → AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target → (∀ w : ℂ, w ∈ U → starRingEnd ℂ (b (starRingEnd ℂ (b w))) = w) → Set.EqOn (fun w : ℂ => b w) h P → ∃ e : OpenPartialHomeomorph ℂ ℂ, (U ⊆ e.source ∧ z ∈ e.source ∧ IsConnected e.source ∧ e.target = (starRingEnd ℂ) '' e.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => e w) e.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => e.symm w) e.target ∧ (fun w : ℂ => e w) '' U = (starRingEnd ℂ) '' U ∧ e z = starRingEnd ℂ z ∧ (∀ w : ℂ, w ∈ e.source → starRingEnd ℂ (e (starRingEnd ℂ (e w))) = w)) ∧ Set.EqOn (fun w : ℂ => e w) (fun w : ℂ => b w) U ∧ Filter.Eventually (fun w : ℂ => e w = h w) (nhds z) :=
  Submission.Obl.symmetric_basin_petal_gluing.main
