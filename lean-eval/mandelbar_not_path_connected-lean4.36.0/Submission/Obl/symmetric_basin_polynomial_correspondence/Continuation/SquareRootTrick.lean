import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.GreenPole

/-!
# Koebe's square-root trick

On a connected, simply connected Riemann surface, an injective holomorphic function `G` which
omits a value `w₀` yields a bounded nonconstant holomorphic function: a holomorphic square root
`r` of `G - w₀` (a lift through the covering `z ↦ z²` of `ℂ \ {0}`) is injective and never takes
opposite values, so it omits a disk around `-r a₀`, and `1 / (r + r a₀)` is bounded.
-/

open Set Filter Topology Metric Rado

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

omit [ChartedSpace ℂ X] in
/-- A continuous function whose square is `1` and which is `1` at a point is `1` near it. -/
theorem eventually_eq_one_of_sq {ε : X → ℂ} {x : X} (hε : ContinuousAt ε x) (hεx : ε x = 1)
    (hsq : ∀ᶠ y in 𝓝 x, ε y ^ 2 = 1) : ∀ᶠ y in 𝓝 x, ε y = 1 := by
  have h1 : ∀ᶠ y in 𝓝 x, ‖ε y - 1‖ < 1 := by
    have h0 : Tendsto (fun y ↦ ‖ε y - 1‖) (𝓝 x) (𝓝 0) := by
      have h2 : Tendsto (fun y ↦ ε y - 1) (𝓝 x) (𝓝 (ε x - 1)) :=
        hε.tendsto.sub tendsto_const_nhds
      rw [hεx, sub_self] at h2
      simpa using h2.norm
    exact h0.eventually (eventually_lt_nhds one_pos)
  filter_upwards [h1, hsq] with y hy1 hy2
  have : (ε y - 1) * (ε y + 1) = 0 := by ring_nf; rw [hy2]; ring
  rcases mul_eq_zero.mp this with h | h
  · exact sub_eq_zero.mp h
  · have : ε y = -1 := eq_neg_of_add_eq_zero_left h
    rw [this] at hy1
    norm_num at hy1

/-- A continuous square root of a nonvanishing holomorphic function is holomorphic. -/
theorem holomorphicOn_of_sq_eq {g r : X → ℂ} (hg : HolomorphicOn g univ) (hr : Continuous r)
    (hsq : ∀ x, r x ^ 2 = g x) (hne : ∀ x, g x ≠ 0) : HolomorphicOn r univ := by
  intro x _
  set e := chartAt ℂ x
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  have hga : AnalyticAt ℂ (g ∘ e.symm) (e x) := hg x trivial
  have hrx : r x ≠ 0 := fun h ↦ hne x (by rw [← hsq x, h]; ring)
  -- the local square root `s y = r x * (g y / g x) ^ (1/2)`
  set s : ℂ → ℂ := fun z ↦ r x * ((g ∘ e.symm) z / g x) ^ ((2 : ℕ)⁻¹ : ℂ) with hs
  have hsa : AnalyticAt ℂ s (e x) := by
    refine analyticAt_const.mul (AnalyticAt.cpow (hga.div analyticAt_const (hne x))
      analyticAt_const ?_)
    simp only [Function.comp_apply, e.left_inv hxe, div_self (hne x)]
    exact Complex.one_mem_slitPlane
  have hsq_s : ∀ z, s z ^ 2 = (g ∘ e.symm) z := by
    intro z
    simp only [hs, mul_pow, Complex.cpow_nat_inv_pow _ two_ne_zero]
    rw [hsq x]
    field_simp [hne x]
  have hsx : s (e x) = r x := by
    simp only [hs, Function.comp_apply, e.left_inv hxe, div_self (hne x), Complex.one_cpow,
      mul_one]
  have hs0 : ∀ᶠ z in 𝓝 (e x), s z ≠ 0 :=
    hsa.continuousAt.eventually_ne (by rw [hsx]; exact hrx)
  -- the ratio `ε = (r ∘ e.symm) / s` is a continuous square root of `1`, equal to `1` at `e x`
  have hrc : ContinuousAt (r ∘ e.symm) (e x) :=
    ContinuousAt.comp_of_eq hr.continuousAt (e.continuousAt_symm (e.map_source hxe))
      (e.left_inv hxe)
  have hε : ContinuousAt (fun z ↦ (r ∘ e.symm) z / s z) (e x) :=
    hrc.div hsa.continuousAt (by rw [hsx]; exact hrx)
  have hεx : (fun z ↦ (r ∘ e.symm) z / s z) (e x) = 1 := by
    simp only [Function.comp_apply, e.left_inv hxe, hsx, div_self hrx]
  have hεsq : ∀ᶠ z in 𝓝 (e x), ((fun z ↦ (r ∘ e.symm) z / s z) z) ^ 2 = 1 := by
    filter_upwards [hs0] with z hz
    simp only [div_pow, hsq_s, Function.comp_apply, hsq]
    exact div_self (hne _)
  have hone := eventually_eq_one_of_sq hε hεx hεsq
  refine hsa.congr ?_
  filter_upwards [hone, hs0] with z hz hz0
  exact ((div_eq_one_iff_eq hz0).mp hz).symm

variable [ConnectedSpace X]

/-- **Koebe's square-root trick.** An injective holomorphic function on a connected, simply
connected Riemann surface which omits a value gives a bounded nonconstant holomorphic function. -/
theorem exists_bounded_of_injective_of_omits [SimplyConnectedSpace X] {G : X → ℂ}
    (hG : HolomorphicOn G univ) (hinj : Function.Injective G) {w₀ : ℂ} (hw₀ : ∀ x, G x ≠ w₀) :
    ∃ f : X → ℂ, HolomorphicOn f univ ∧ (∃ B, ∀ x, ‖f x‖ ≤ B) ∧ ∃ x y, f x ≠ f y := by
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  obtain ⟨a₀⟩ : Nonempty X := inferInstance
  have hGc : Continuous G := continuousOn_univ.mp hG.continuousOn
  set g : X → ℂ := fun x ↦ G x - w₀ with hgdef
  have hne : ∀ x, g x ≠ 0 := fun x ↦ sub_ne_zero.mpr (hw₀ x)
  have hgh : HolomorphicOn g univ := fun x hx ↦ (hG x hx).sub analyticAt_const
  -- lift `g` through the squaring covering
  set f₀ : C(X, {z : ℂ // z ≠ 0}) :=
    ⟨fun x ↦ ⟨g x, hne x⟩, (hGc.sub continuous_const).subtype_mk _⟩ with hf₀
  have hcov := isCoveringMap_npow (𝕜 := ℂ) 2 (by norm_num)
  set e₀ : {z : ℂ // z ≠ 0} := ⟨g a₀ ^ ((2 : ℕ)⁻¹ : ℂ), by
    intro h
    have := Complex.cpow_nat_inv_pow (g a₀) two_ne_zero
    rw [h] at this
    exact hne a₀ (by rw [← this]; ring)⟩ with he₀
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts f₀ a₀ e₀
    (Subtype.ext (Complex.cpow_nat_inv_pow (g a₀) two_ne_zero))
  set r : X → ℂ := fun x ↦ (F x : ℂ) with hrdef
  have hrsq : ∀ x, r x ^ 2 = g x := fun x ↦ congrArg Subtype.val (congrFun hF x)
  have hr0 : ∀ x, r x ≠ 0 := fun x ↦ (F x).2
  have hrc : Continuous r := continuous_subtype_val.comp F.continuous
  have hrh : HolomorphicOn r univ := holomorphicOn_of_sq_eq hgh hrc hrsq hne
  have hrinj : Function.Injective r := by
    intro a b hab
    apply hinj
    have : g a = g b := by rw [← hrsq a, ← hrsq b, hab]
    simpa [hgdef] using this
  have hropp : ∀ a b, r a ≠ -r b := by
    intro a b hab
    have hg : g a = g b := by rw [← hrsq a, ← hrsq b, hab]; ring
    have hab' : a = b := hinj (by simpa [hgdef] using hg)
    rw [hab'] at hab
    exact hr0 b (by linear_combination hab / 2)
  -- `r` is open at `a₀`: its range contains a ball around `r a₀`
  set e := chartAt ℂ a₀
  have hxe : a₀ ∈ e.source := mem_chart_source ℂ a₀
  have hra : AnalyticAt ℂ (r ∘ e.symm) (e a₀) := hrh a₀ trivial
  have hnc : ¬ ∀ᶠ z in 𝓝 (e a₀), (r ∘ e.symm) z = (r ∘ e.symm) (e a₀) := by
    intro hev
    have hev' : ∀ᶠ y in 𝓝 a₀, r y = r a₀ := by
      filter_upwards [(e.continuousAt hxe).eventually hev, e.open_source.mem_nhds hxe]
        with y hy hys
      simpa [Function.comp_apply, e.left_inv hys, e.left_inv hxe] using hy
    obtain ⟨N, hN, hNo, haN⟩ := mem_nhds_iff.mp hev'
    obtain ⟨y, hyN, hya⟩ := exists_mem_ne_of_isOpen hNo haN a₀
    exact hya (hrinj (hN hyN))
  have hopen := (hra.eventually_constant_or_nhds_le_map_nhds).resolve_left hnc
  have hval : (r ∘ e.symm) (e a₀) = r a₀ := by simp [e.left_inv hxe]
  have hrange : range r ∈ 𝓝 (r a₀) := by
    rw [← hval]
    apply hopen
    rw [Filter.mem_map]
    exact Filter.Eventually.of_forall fun z ↦ ⟨e.symm z, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hrange
  have hfar : ∀ x, ε ≤ ‖r x + r a₀‖ := by
    intro x
    by_contra hlt
    push Not at hlt
    have hmem : -r x ∈ ball (r a₀) ε := by
      rw [mem_ball, dist_eq_norm]
      calc ‖-r x - r a₀‖ = ‖r x + r a₀‖ := by rw [← norm_neg]; ring_nf
        _ < ε := hlt
    obtain ⟨y, hy⟩ := hball hmem
    exact hropp y x hy
  have hden : ∀ x, r x + r a₀ ≠ 0 := fun x h ↦ by
    have := hfar x
    rw [h, norm_zero] at this
    linarith
  refine ⟨fun x ↦ (r x + r a₀)⁻¹, ?_, ⟨ε⁻¹, fun x ↦ ?_⟩, ?_⟩
  · intro x hx
    have h1 : ((r ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) + r a₀) ≠ 0 := by
      simpa [Function.comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] using hden x
    exact ((hrh x hx).add analyticAt_const).inv h1
  · rw [norm_inv]
    exact inv_anti₀ hε (hfar x)
  · obtain ⟨y, -, hya⟩ := exists_mem_ne_of_isOpen isOpen_univ (mem_univ a₀) a₀
    refine ⟨a₀, y, fun h ↦ hya (hrinj ?_)⟩
    have := inv_injective (show (r a₀ + r a₀)⁻¹ = (r y + r a₀)⁻¹ from h)
    exact (add_right_cancel this).symm

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
