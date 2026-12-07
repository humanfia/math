import Submission.Port.RealIrreducible
import Mathlib
import Submission.LeanPool.Rado.Surface.Germs
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.EtaleMonodromy

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Multiplicative conjugates of harmonic functions with a logarithmic pole

On a simply connected open subset `Ω` of a Riemann surface, a function `g` harmonic on
`Ω \ {p}` whose singularity at `p` is `-log ‖ζ - ζ p‖` plus a harmonic function (for the chart
`ζ` at `p`) is `-log ‖φ‖` for a holomorphic `φ` on `Ω` vanishing at `p`.

The local solutions `φ` with `‖φ‖ = exp (-g)` form a rigid family (two of them differ by a
unimodular constant), so the monodromy theorem `LocalSolutions.exists_global_solution` glues
them.
-/

open Set Filter Topology Rado

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

section Holo

variable {F G : X → ℂ} {s : Set X}

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem holomorphicOn_mul (hF : HolomorphicOn F s) (hG : HolomorphicOn G s) :
    HolomorphicOn (fun x ↦ F x * G x) s := fun x hx ↦ (hF x hx).mul (hG x hx)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem holomorphicOn_const_mul (a : ℂ) (hF : HolomorphicOn F s) :
    HolomorphicOn (fun x ↦ a * F x) s := fun x hx ↦ analyticAt_const.mul (hF x hx)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem holomorphicOn_cexp_neg (hF : HolomorphicOn F s) :
    HolomorphicOn (fun x ↦ Complex.exp (-F x)) s := fun x hx ↦ (hF x hx).neg.cexp

theorem holomorphicOn_chart_sub (p : X) (b : ℂ) :
    HolomorphicOn (fun x ↦ chartAt ℂ p x - b) (chartAt ℂ p).source := by
  intro x hx
  have := transition_analyticAt (chartAt_mem_riemannAtlas x) (chartAt_mem_riemannAtlas p)
    ⟨mem_chart_source ℂ x, hx⟩
  exact this.sub analyticAt_const

end Holo

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- Locally, a holomorphic function with the modulus of a nonvanishing holomorphic function is a
unimodular multiple of it. -/
theorem exists_unimodular_eventuallyEq {F F' : X → ℂ} {a : X} {s : Set X} (hs : IsOpen s)
    (has : a ∈ s) (hF : HolomorphicOn F s) (hF' : HolomorphicOn F' s) (hne : F a ≠ 0)
    (hnorm : ∀ x ∈ s, ‖F' x‖ = ‖F x‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ F' =ᶠ[𝓝 a] fun x ↦ c * F x := by
  set e := chartAt ℂ a with he
  have hae : a ∈ e.source := mem_chart_source ℂ a
  have hf : AnalyticAt ℂ (F ∘ e.symm) (e a) := hF a has
  have hf' : AnalyticAt ℂ (F' ∘ e.symm) (e a) := hF' a has
  have hfa : (F ∘ e.symm) (e a) ≠ 0 := by simpa [e.left_inv hae] using hne
  set Q : ℂ → ℂ := fun w ↦ (F' ∘ e.symm) w / (F ∘ e.symm) w with hQ
  have hQan : AnalyticAt ℂ Q (e a) := hf'.div hf hfa
  -- points near `e a` come from points of `s` in the chart
  have hnear : ∀ᶠ w in 𝓝 (e a), w ∈ e.target ∧ e.symm w ∈ s := by
    have h1 : ∀ᶠ w in 𝓝 (e a), w ∈ e.target := e.open_target.mem_nhds (e.map_source hae)
    have h2 : ∀ᶠ w in 𝓝 (e a), e.symm w ∈ s := by
      have hcont : ContinuousAt e.symm (e a) := e.continuousAt_symm (e.map_source hae)
      have : e.symm (e a) ∈ s := by rwa [e.left_inv hae]
      exact hcont.preimage_mem_nhds (hs.mem_nhds this)
    exact h1.and h2
  have hfne : ∀ᶠ w in 𝓝 (e a), (F ∘ e.symm) w ≠ 0 := hf.continuousAt.eventually_ne hfa
  have hQnorm : ∀ᶠ w in 𝓝 (e a), ‖Q w‖ = 1 := by
    filter_upwards [hnear, hfne] with w hw hw0
    rw [hQ, norm_div, Function.comp_apply, Function.comp_apply, hnorm _ hw.2]
    exact div_self (norm_ne_zero_iff.mpr hw0)
  have hQa : ‖Q (e a)‖ = 1 := hQnorm.self_of_nhds
  have hmax : IsLocalMax (norm ∘ Q) (e a) := by
    filter_upwards [hQnorm] with w hw
    simp only [Function.comp_apply, hw, hQa, le_refl]
  have hconst : ∀ᶠ w in 𝓝 (e a), Q w = Q (e a) :=
    Complex.eventually_eq_of_isLocalMax_norm
      (hQan.eventually_analyticAt.mono fun w hw ↦ hw.differentiableAt) hmax
  refine ⟨Q (e a), hQa, ?_⟩
  have htend : Tendsto e (𝓝 a) (𝓝 (e a)) := e.continuousAt hae
  filter_upwards [htend.eventually hconst, htend.eventually hfne,
    e.open_source.mem_nhds hae] with x hx hx0 hxe
  have hQx : Q (e x) = F' x / F x := by simp only [hQ, Function.comp_apply, e.left_inv hxe]
  have hFx : F x ≠ 0 := by simpa only [Function.comp_apply, e.left_inv hxe] using hx0
  rw [← hx, hQx]
  field_simp

variable [T2Space X]

omit [T2Space X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- A point of a nonempty open set of a Riemann surface has a different point near it. -/
theorem exists_mem_ne_of_isOpen {N : Set X} (hN : IsOpen N) {y : X} (hy : y ∈ N) (p : X) :
    ∃ a ∈ N, a ≠ p := by
  by_cases hyp : y = p
  · subst hyp
    set e := chartAt ℂ y
    have hys : y ∈ e.source := mem_chart_source ℂ y
    have hU : IsOpen (e.target ∩ e.symm ⁻¹' (N ∩ e.source)) :=
      e.isOpen_inter_preimage_symm (hN.inter e.open_source)
    have hey : e y ∈ e.target ∩ e.symm ⁻¹' (N ∩ e.source) :=
      ⟨e.map_source hys, by rw [mem_preimage, e.left_inv hys]; exact ⟨hy, hys⟩⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ hey
    set w := e y + (ε / 2 : ℝ)
    have hw : w ∈ Metric.ball (e y) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [w, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]
      linarith
    obtain ⟨hwt, hwN, hwe⟩ := hball hw
    refine ⟨e.symm w, hwN, fun h ↦ ?_⟩
    have : w = e y := by rw [← h, e.right_inv hwt]
    simp only [w, add_eq_left, Complex.ofReal_eq_zero] at this
    linarith
  · exact ⟨y, hy, hyp⟩

/-- The rigid family of local multiplicative conjugates of `g` vanishing at `p`. -/
def mulConjSolutions (Ω : Set X) (p : X) (g : X → ℝ) : LocalSolutions X where
  Sol V φ := IsOpen V ∧ V ⊆ Ω ∧ HolomorphicOn φ V ∧
    (∀ x ∈ V, x ≠ p → ‖φ x‖ = Real.exp (-g x)) ∧ (p ∈ V → φ p = 0)
  isOpen h := h.1
  mono h hW hWV := ⟨hW, hWV.trans h.2.1, h.2.2.1.mono hWV, fun x hx ↦ h.2.2.2.1 x (hWV hx),
    fun hp ↦ h.2.2.2.2 (hWV hp)⟩
  extend := by
    intro V F W F' y hF hV hF' hyV hyW
    have : LocallyConnectedSpace X := Rado.locallyConnectedSpace
    set N := connectedComponentIn (V ∩ W) y
    have hNsub : N ⊆ V ∩ W := connectedComponentIn_subset _ _
    have hNo : IsOpen N := (hF.1.inter hF'.1).connectedComponentIn
    have hyN : y ∈ N := mem_connectedComponentIn ⟨hyV, hyW⟩
    obtain ⟨a, haN, hap⟩ := exists_mem_ne_of_isOpen hNo hyN p
    have hNp : IsOpen (N \ {p}) := hNo.sdiff isClosed_singleton
    have haF : F a ≠ 0 := by
      intro h0
      have := hF.2.2.2.1 a (hNsub haN).1 hap
      rw [h0, norm_zero] at this
      exact (Real.exp_pos _).ne this
    obtain ⟨c, hc, hev⟩ := exists_unimodular_eventuallyEq hNp ⟨haN, hap⟩
      (hF.2.2.1.mono fun z hz ↦ (hNsub hz.1).1) (hF'.2.2.1.mono fun z hz ↦ (hNsub hz.1).2) haF
      (fun z hz ↦ by rw [hF'.2.2.2.1 z (hNsub hz.1).2 hz.2, hF.2.2.2.1 z (hNsub hz.1).1 hz.2])
    have heqN : EqOn F' (fun x ↦ c * F x) N :=
      HolomorphicOn.eqOn_of_eventuallyEq (hF'.2.2.1.mono fun z hz ↦ (hNsub hz).2)
        (holomorphicOn_const_mul c (hF.2.2.1.mono fun z hz ↦ (hNsub hz).1)) hNo
        isPreconnected_connectedComponentIn haN hev
    refine ⟨fun x ↦ c * F x, ⟨hF.1, hF.2.1, holomorphicOn_const_mul c hF.2.2.1,
      fun x hx hxp ↦ by rw [norm_mul, hc, one_mul]; exact hF.2.2.2.1 x hx hxp,
      fun hp ↦ by simp [hF.2.2.2.2 hp]⟩, ?_⟩
    filter_upwards [hNo.mem_nhds hyN] with z hz
    exact (heqN hz).symm
  ident := by
    intro V F F' hF hF' hV x hx hev
    exact HolomorphicOn.eqOn_of_eventuallyEq hF.2.2.1 hF'.2.2.1 hF.1 hV hx hev

/-- **Multiplicative conjugate.** On a simply connected open set `Ω`, a function harmonic off
`p` with a logarithmic pole at `p` is `-log ‖φ‖` for a holomorphic `φ` vanishing at `p`. -/
theorem exists_holomorphic_norm_eq_exp_neg {Ω : Set X} (hΩ : IsOpen Ω) [SimplyConnectedSpace Ω]
    {p : X} (hp : p ∈ Ω) {g h : X → ℝ} {V₀ : Set X} (hV₀ : IsOpen V₀) (hpV₀ : p ∈ V₀)
    (hV₀Ω : V₀ ⊆ Ω) (hV₀c : V₀ ⊆ (chartAt ℂ p).source)
    (hg : SurfaceHarmonicOn g (Ω \ {p})) (hh : SurfaceHarmonicOn h V₀)
    (hsing : ∀ x ∈ V₀, x ≠ p → g x = h x - Real.log ‖chartAt ℂ p x - chartAt ℂ p p‖) :
    ∃ φ : X → ℂ, HolomorphicOn φ Ω ∧ φ p = 0 ∧
      ∀ x ∈ Ω, x ≠ p → ‖φ x‖ = Real.exp (-g x) := by
  have : LocallyConnectedSpace X := Rado.locallyConnectedSpace
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  have : LocallyPathConnectedSpace Ω := hΩ.locallyPathConnectedSpace
  set L := mulConjSolutions Ω p g
  -- the local solution at `p`
  obtain ⟨V, H, hVo, hVc, hpV, hVV₀, hHconj⟩ := exists_conjugate hh hV₀ hpV₀
  set ζ := chartAt ℂ p
  have hsolp : L.Sol V (fun x ↦ (ζ x - ζ p) * Complex.exp (-H x)) := by
    refine ⟨hVo, hVV₀.trans hV₀Ω, ?_, ?_, fun _ ↦ by simp⟩
    · exact holomorphicOn_mul ((holomorphicOn_chart_sub p (ζ p)).mono (hVV₀.trans hV₀c))
        (holomorphicOn_cexp_neg hHconj.1)
    · intro x hx hxp
      have hxs : x ∈ ζ.source := hV₀c (hVV₀ hx)
      have hne : ζ x - ζ p ≠ 0 := by
        intro h0
        exact hxp (ζ.injOn hxs (mem_chart_source ℂ p) (sub_eq_zero.mp h0))
      rw [norm_mul, Complex.norm_exp, Complex.neg_re, hHconj.2 x hx,
        hsing x (hVV₀ hx) hxp, neg_sub, Real.exp_sub, Real.exp_log (norm_pos_iff.mpr hne)]
      field_simp
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  -- local solutions everywhere in `Ω`
  have hloc : ∀ x ∈ Ω, ∃ V F, L.Sol V F ∧ IsPreconnected V ∧ x ∈ V ∧ V ⊆ Ω := by
    intro x hx
    by_cases hxp : x = p
    · subst hxp
      exact ⟨V, _, hsolp, hVc, hpV, hVV₀.trans hV₀Ω⟩
    · obtain ⟨W, F, hWo, hWc, hxW, hWΩ, hFconj⟩ :=
        exists_conjugate hg (hΩ.sdiff isClosed_singleton) ⟨hx, hxp⟩
      refine ⟨W, fun z ↦ Complex.exp (-F z), ⟨hWo, fun z hz ↦ (hWΩ hz).1,
        holomorphicOn_cexp_neg hFconj.1, fun z hz _ ↦ ?_, fun hpW ↦ ?_⟩, hWc, hxW,
        fun z hz ↦ (hWΩ hz).1⟩
      · rw [Complex.norm_exp, Complex.neg_re, hFconj.2 z hz]
      · exact absurd rfl (hWΩ hpW).2
  obtain ⟨φ, hφp, hφ⟩ := L.exists_global_solution hΩ hloc hsolp hpV (hVV₀.trans hV₀Ω)
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨W, G, hG, hxW, hev⟩ := hφ x hx
    exact (HolomorphicOn.congr_of_eventuallyEq (hG.2.2.1.mono (singleton_subset_iff.mpr hxW))
      fun z hz ↦ by rw [mem_singleton_iff.mp hz]; exact hev) x rfl
  · rw [hφp.self_of_nhds]
    simp
  · intro x hx hxp
    obtain ⟨W, G, hG, hxW, hev⟩ := hφ x hx
    rw [hev.self_of_nhds]
    exact hG.2.2.2.1 x hxW hxp

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
