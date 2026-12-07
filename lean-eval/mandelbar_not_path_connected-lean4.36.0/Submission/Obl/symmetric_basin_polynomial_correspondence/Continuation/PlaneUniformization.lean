import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.CompactCoverLifting
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.KoebeChain
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.SurfaceBridge
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.SquareRootTrick

/-!
# Plane uniformization of a simply connected surface carrying a parabolic self-map

Let `X` be a simply connected Riemann surface with a nonconstant holomorphic `P : X → ℂ` and a
holomorphic `H : X → X` fixing `a`, semiconjugated by `P` (unramified at `a`) to a parabolic germ.
Then there is a holomorphic bijection `g : X → ℂ` with `g a = 0`.

* Near every compact set there is a normalized univalent map (`exists_normUnivalent_near`): lift
  a precompact neighbourhood into the universal cover of a larger precompact domain
  (`exists_lift_to_precompact_cover`), where `P` is bounded, and use the injective disk map of that
  cover (`exists_injective_holomorphic_to_disk`).
* These maps are locally uniformly bounded (`exists_bound_normUnivalent`, Koebe), so they have a
  univalent limit `g` (`exists_univalent_limit`, Montel and Hurwitz).
* `g` is onto: otherwise Koebe's square-root trick gives a bounded nonconstant function on `X`,
  which is excluded by the parabolic self-map (`no_bounded_holomorphic_parabolic_model`).
-/

open Set Filter Topology Metric Rado
open scoped Manifold ContDiff

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X]

/-- A nonconstant holomorphic function is not constant near any point. -/
theorem not_eventually_const_of_contMDiff [ConnectedSpace X] {P : X → ℂ}
    (hP : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω P) (hPc : ∃ x y, P x ≠ P y) (x₀ : X) :
    ¬ ∀ᶠ y in 𝓝 x₀, P y = P x₀ := by
  intro hev
  have hPh : HolomorphicOn P univ := holomorphicOn_univ_iff_contMDiff.mpr hP
  have hconst : HolomorphicOn (fun _ : X ↦ P x₀) univ := fun _ _ ↦ analyticAt_const
  have heq := HolomorphicOn.eqOn_of_eventuallyEq hPh hconst isOpen_univ isPreconnected_univ
    (mem_univ x₀) hev
  obtain ⟨x, y, hxy⟩ := hPc
  exact hxy ((heq (mem_univ x)).trans (heq (mem_univ y)).symm)

/-- **Normalized univalent maps near compact sets.** -/
theorem exists_normUnivalent_near [SimplyConnectedSpace X] {P : X → ℂ}
    (hP : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω P) (hPc : ∃ x y, P x ≠ P y) (a : X) {K : Set X}
    (hK : IsCompact K) : ∃ G : X → ℂ, IsNormUnivalentNear a K G := by
  classical
  obtain ⟨V, U, hKV, haV, hVU, hVc, hUc, hVk, hUk, haU, σ, hσc, hσ⟩ :=
    exists_lift_to_precompact_cover a hK
  haveI : ConnectedSpace U := isConnected_iff_connectedSpace.mp hUc
  -- the bounded nonconstant function on the universal cover of `U`
  set f : PathCover (⟨a, haU⟩ : U) → ℂ := fun q ↦ P (q.proj : U).val with hfdef
  have hfc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f :=
    hP.comp (contMDiff_subtype_val.comp (PathCover.contMDiff_proj _))
  have hfh : HolomorphicOn f univ := holomorphicOn_univ_iff_contMDiff.mpr hfc
  have hfb : ∃ B, ∀ q, ‖f q‖ ≤ B := by
    obtain ⟨B, hB⟩ := (hUk.image_of_continuousOn hP.continuous.continuousOn).isBounded.exists_norm_le
    exact ⟨B, fun q ↦ hB _ ⟨_, subset_closure (q.proj).2, rfl⟩⟩
  have hfnc : ∃ y₁ y₂, f y₁ ≠ f y₂ := by
    by_contra hcon
    push Not at hcon
    apply not_eventually_const_of_contMDiff hP hPc a
    filter_upwards [U.isOpen.mem_nhds haU] with u hu
    obtain ⟨q, hq⟩ := PathCover.complex_proj_surjective (⟨a, haU⟩ : U) ⟨u, hu⟩
    obtain ⟨q₀, hq₀⟩ := PathCover.complex_proj_surjective (⟨a, haU⟩ : U) ⟨a, haU⟩
    have := hcon q q₀
    simp only [hfdef, hq, hq₀] at this
    exact this
  obtain ⟨φ, hφh, hφi, -, hφp, -⟩ :=
    exists_injective_holomorphic_to_disk hfh hfb hfnc (σ ⟨a, haV⟩)
  have hφc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω φ := holomorphicOn_univ_iff_contMDiff.mp hφh
  have hσh : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω σ := PathCover.section_holomorphic hVU _ hσc hσ
  -- the map on `X`
  set G₀ : X → ℂ := fun x ↦ if hx : x ∈ V then φ (σ ⟨x, hx⟩) else 0 with hG₀def
  have hG₀V : (fun y : V ↦ G₀ y) = φ ∘ σ := by
    funext y
    simp only [hG₀def, y.2, ↓reduceDIte, Function.comp_apply]
  have hG₀h : HolomorphicOn G₀ V := by
    refine holomorphicOn_iff_contMDiffAt.mpr fun x hx ↦ ?_
    have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y : V ↦ G₀ y) ⟨x, hx⟩ := by
      rw [hG₀V]; exact (hφc.comp hσh) _
    exact contMDiffAt_subtype_iff.mp h1
  have hG₀i : InjOn G₀ V := by
    intro x hx y hy hxy
    have hx' : G₀ x = φ (σ ⟨x, hx⟩) := by simp only [hG₀def]; exact dif_pos hx
    have hy' : G₀ y = φ (σ ⟨y, hy⟩) := by simp only [hG₀def]; exact dif_pos hy
    rw [hx', hy'] at hxy
    have h1 := congrArg (fun q : PathCover (⟨a, haU⟩ : U) ↦ (q.proj : U).val) (hφi hxy)
    simpa only [hσ] using h1
  have hG₀a : G₀ a = 0 := by simp only [hG₀def, haV, ↓reduceDIte, hφp]
  -- the derivative at `a` is not zero
  set e := chartAt ℂ a with he
  have hae : a ∈ e.source := mem_chart_source ℂ a
  have hN : IsOpen (e.target ∩ e.symm ⁻¹' (V : Set X)) := e.isOpen_inter_preimage_symm V.isOpen
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hN (e a)
    ⟨e.map_source hae, by rw [mem_preimage, e.left_inv hae]; exact haV⟩
  obtain ⟨hfa, hfi⟩ := chart_rep_univalent (x := a) hG₀h hG₀i (fun z hz ↦ (hball hz).1)
    (by rintro _ ⟨z, hz, rfl⟩; exact (hball hz).2)
  have hd : deriv (G₀ ∘ e.symm) (e a) ≠ 0 :=
    deriv_ne_zero_of_inj isOpen_ball hfa.differentiableOn hfi (mem_ball_self hr)
  set d := deriv (G₀ ∘ e.symm) (e a) with hddef
  refine ⟨fun x ↦ d⁻¹ * G₀ x, ⟨V, V.isOpen, hKV, holomorphicOn_const_mul _ hG₀h, ?_⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    exact hG₀i hx hy (mul_left_cancel₀ (inv_ne_zero hd) hxy)
  · simp only [hG₀a, mul_zero]
  · have hda : DifferentiableAt ℂ (G₀ ∘ e.symm) (e a) :=
      (hfa (e a) (mem_ball_self hr)).differentiableAt
    have : ((fun x ↦ d⁻¹ * G₀ x) ∘ e.symm) = fun z ↦ d⁻¹ * (G₀ ∘ e.symm) z := rfl
    rw [this, deriv_const_mul _ hda, ← hddef, inv_mul_cancel₀ hd]

/-- **Plane uniformization** of a simply connected surface with a parabolic self-map. -/
theorem exists_plane_uniformization [SimplyConnectedSpace X] [SecondCountableTopology X]
    {P : X → ℂ} (hP : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω P)
    {H : X → X} (hH : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω H) {a : X} (hfix : H a = a)
    (hpn : deriv (P ∘ (chartAt ℂ a).symm) (chartAt ℂ a a) ≠ 0)
    {F : ℂ → ℂ} (hF : AnalyticAt ℂ F (P a)) (hFd : deriv F (P a) = 1)
    (hFdd : deriv (deriv F) (P a) ≠ 0) (hsemi : ∀ t, P (H t) = F (P t)) :
    ∃ g : X → ℂ, HolomorphicOn g univ ∧ Function.Bijective g ∧ g a = 0 := by
  classical
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  have hPh : HolomorphicOn P univ := holomorphicOn_univ_iff_contMDiff.mpr hP
  -- `P` is not constant
  have hPc : ∃ x y, P x ≠ P y := by
    by_contra hcon
    push Not at hcon
    apply hpn
    have : P ∘ (chartAt ℂ a).symm = fun _ ↦ P a := funext fun z ↦ hcon _ _
    rw [this, deriv_const]
  -- normalized univalent maps near an exhaustion by compact sets
  let Kx : CompactExhaustion X := default
  choose G hG using fun n ↦ exists_normUnivalent_near hP hPc a (Kx.isCompact n)
  choose N hNo hKN hGh hGi using fun n ↦ (hG n).1
  have hmono : ∀ {m n : ℕ}, m ≤ n → Kx m ⊆ Kx n := fun h ↦ Kx.subset h
  have hexh : ∀ K, IsCompact K → ∀ᶠ n in atTop, K ⊆ N n := by
    intro K hK
    obtain ⟨m, hm⟩ := Kx.exists_superset_of_isCompact hK
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hm.trans ((hmono hn).trans (hKN n))
  have hbd : ∀ K, IsCompact K → ∃ M, ∀ᶠ n in atTop, ∀ x ∈ K, ‖G n x‖ ≤ M := by
    intro K hK
    obtain ⟨C, hC, M, hM⟩ := exists_bound_normUnivalent a hK
    obtain ⟨m, hm⟩ := Kx.exists_superset_of_isCompact hC
    refine ⟨M, ?_⟩
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hM (G n) ((hG n).mono (hm.trans (hmono hn)))
  obtain ⟨g, hgh, hgi, -, 𝒰, h𝒰, hgpt⟩ := exists_univalent_limit hexh hGh hGi hbd
    (Filter.Eventually.of_forall fun n ↦ (hG n).2.2)
  have hga : g a = 0 := by
    have := hgpt a
    simp only [(hG _).2.1] at this
    exact tendsto_nhds_unique tendsto_const_nhds this |>.symm
  refine ⟨g, hgh, ⟨hgi, ?_⟩, hga⟩
  -- surjectivity
  intro w₀
  by_contra hw
  push Not at hw
  obtain ⟨f, hfh, hfb, hfc⟩ := exists_bounded_of_injective_of_omits hgh hgi hw
  exact no_bounded_holomorphic_parabolic_model hfh hfb hfc
    (isHolomorphicMap_iff_contMDiff.mpr hH) hfix hPh hpn hF hFd hFdd hsemi

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
