import Submission.Port.RealIrreducible
import Mathlib
import Submission.LeanPool.RiemannMappingTheorem.Montel
import Submission.LeanPool.RiemannMappingTheorem.Hurwitz
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.GreenConjugate

/-!
# Montel and Hurwitz on a Riemann surface

A sequence of functions on a connected Riemann surface, holomorphic and injective on an
exhaustion `N n` (every compact set lies in `N n` for large `n`), locally uniformly bounded, and
with derivative `1` at a point `a` in the chart at `a`, has a univalent limit `g` (with the same
normalization) along an ultrafilter finer than `atTop`.

Compactness: in every chart disk the restrictions lie in a compact set of LeanPool's space `𝓒 U`
of locally uniform convergence (Montel, `isCompact_𝓑`); the product over all points is compact
(Tychonoff), so the sequence converges along an ultrafilter. No countability is needed.
Injectivity: Hurwitz (`local_hurwitz`) in two disjoint chart disks.
-/

open Set Filter Topology Metric Rado UniformConvergence

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

omit [ChartedSpace ℂ X] in
theorem exists_chart_radius' (e : OpenPartialHomeomorph X ℂ) {x : X} (hx : x ∈ e.source) :
    ∃ r > 0, closedBall (e x) r ⊆ e.target := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source hx)
  exact ⟨r / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hball⟩

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
theorem tendstoLocallyUniformlyOn_congr_eventually {ι α β : Type*} [TopologicalSpace α]
    [UniformSpace β] {F F' : ι → α → β} {f : α → β} {p : Filter ι} {s : Set α}
    (hF : TendstoLocallyUniformlyOn F f p s) (h : ∀ᶠ n in p, F' n = F n) :
    TendstoLocallyUniformlyOn F' f p s := by
  intro u hu x hx
  obtain ⟨t, ht, hev⟩ := hF u hu x hx
  refine ⟨t, ht, ?_⟩
  filter_upwards [hev, h] with n hn hn'
  rw [hn']
  exact hn

variable [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] [T2Space X] [ConnectedSpace X]

/-- **Montel and Hurwitz on a Riemann surface.** -/
theorem exists_univalent_limit {G : ℕ → X → ℂ} {N : ℕ → Set X}
    (hexh : ∀ K, IsCompact K → ∀ᶠ n in atTop, K ⊆ N n)
    (hhol : ∀ n, HolomorphicOn (G n) (N n)) (hinj : ∀ n, InjOn (G n) (N n))
    (hbd : ∀ K, IsCompact K → ∃ M, ∀ᶠ n in atTop, ∀ x ∈ K, ‖G n x‖ ≤ M)
    {a : X} (hder : ∀ᶠ n in atTop, deriv (G n ∘ (chartAt ℂ a).symm) (chartAt ℂ a a) = 1) :
    ∃ g : X → ℂ, HolomorphicOn g univ ∧ Function.Injective g ∧
      deriv (g ∘ (chartAt ℂ a).symm) (chartAt ℂ a a) = 1 ∧
      ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop ∧
        ∀ x, Tendsto (fun n ↦ G n x) 𝒰 (𝓝 (g x)) := by
  classical
  -- chart disks at every point
  choose r hr hrt using fun x : X ↦ exists_chart_radius' (chartAt ℂ x) (mem_chart_source ℂ x)
  set K : X → Set X := fun x ↦ (chartAt ℂ x).symm '' closedBall (chartAt ℂ x x) (r x) with hKdef
  have hK : ∀ x, IsCompact (K x) := fun x ↦
    (isCompact_closedBall _ _).image_of_continuousOn ((chartAt ℂ x).continuousOn_symm.mono (hrt x))
  choose M hM using fun x ↦ hbd (K x) (hK x)
  set Good : ℕ → X → Prop := fun n x ↦ K x ⊆ N n ∧ ∀ y ∈ K x, ‖G n y‖ ≤ M x with hGood
  have hev : ∀ x, ∀ᶠ n in atTop, Good n x := fun x ↦ (hexh _ (hK x)).and (hM x)
  set U : X → Set ℂ := fun x ↦ ball (chartAt ℂ x x) (r x) with hUdef
  set B : (x : X) → Set (𝓒 (U x)) := fun x ↦ 𝓑 (U x) (fun _ ↦ closedBall 0 (max (M x) 0))
    with hBdef
  have hBc : ∀ x, IsCompact (B x) := fun x ↦
    isCompact_𝓑 isOpen_ball (fun _ _ ↦ isCompact_closedBall _ _)
  set f : ℕ → (x : X) → 𝓒 (U x) := fun n x ↦
    if Good n x then UniformOnFun.ofFun _ (G n ∘ (chartAt ℂ x).symm)
    else UniformOnFun.ofFun _ (fun _ ↦ 0) with hfdef
  -- holomorphy of the chart representatives on good disks
  have hUK : ∀ x, ∀ z ∈ U x, (chartAt ℂ x).symm z ∈ K x := fun x z hz ↦
    ⟨z, ball_subset_closedBall hz, rfl⟩
  have hUt : ∀ x, U x ⊆ (chartAt ℂ x).target := fun x ↦ ball_subset_closedBall.trans (hrt x)
  have hdiffG : ∀ n x, Good n x → DifferentiableOn ℂ (G n ∘ (chartAt ℂ x).symm) (U x) := by
    intro n x hg z hz
    have hzt := hUt x hz
    have hmem : (chartAt ℂ x).symm z ∈ N n ∩ (chartAt ℂ x).source :=
      ⟨hg.1 (hUK x z hz), (chartAt ℂ x).map_target hzt⟩
    have := (hhol n).analyticAt_comp_symm (chartAt_mem_riemannAtlas x) hmem
    rw [(chartAt ℂ x).right_inv hzt] at this
    exact this.differentiableAt.differentiableWithinAt
  have hfB : ∀ n x, f n x ∈ B x := by
    intro n x
    show f n x ∈ 𝓑 (U x) (fun _ ↦ closedBall 0 (max (M x) 0))
    rw [𝓑_const]
    by_cases hg : Good n x
    · simp only [hfdef, hg, ite_true]
      refine ⟨hdiffG n x hg, fun z hz ↦ ?_⟩
      rw [mem_closedBall, dist_zero_right]
      exact (hg.2 _ (hUK x z hz)).trans (le_max_left _ _)
    · simp only [hfdef, hg, ite_false]
      refine ⟨differentiableOn_const _, fun z _ ↦ ?_⟩
      rw [mem_closedBall, dist_zero_right]
      show ‖(0 : ℂ)‖ ≤ max (M x) 0
      simp
  -- compactness of the product and an ultrafilter limit
  have hS : IsCompact (Set.pi univ B) := isCompact_univ_pi hBc
  set 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop with h𝒰def
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨L, hLS, hL⟩ := hS.ultrafilter_le_nhds (𝒰.map f) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact Filter.Eventually.of_forall fun n x _ ↦ hfB n x)
  have hL' : Tendsto f 𝒰 (𝓝 L) := by
    rw [Tendsto, ← Ultrafilter.coe_map]
    exact hL
  have hconv : ∀ x, TendstoLocallyUniformlyOn (fun n ↦ f n x) (L x) 𝒰 (U x) := fun x ↦
    (tendsto_𝓒_iff isOpen_ball).mp (((continuous_apply x).tendsto L).comp hL')
  have hgood : ∀ x, ∀ᶠ n in (𝒰 : Filter ℕ), Good n x := fun x ↦ h𝒰 (hev x)
  have hfeq : ∀ x, ∀ᶠ n in (𝒰 : Filter ℕ), (f n x : ℂ → ℂ) = G n ∘ (chartAt ℂ x).symm := by
    intro x
    filter_upwards [hgood x] with n hn
    simp only [hfdef, hn, ite_true]
    rfl
  -- pointwise convergence in every chart disk
  have hpt : ∀ x, ∀ z ∈ U x, Tendsto (fun n ↦ G n ((chartAt ℂ x).symm z)) 𝒰 (𝓝 (L x z)) := by
    intro x z hz
    refine ((hconv x).tendsto_at hz).congr' ?_
    filter_upwards [hfeq x] with n hn
    rw [hn]; rfl
  -- the limit function
  set g : X → ℂ := fun y ↦ L y (chartAt ℂ y y) with hgdef
  have hcy : ∀ y, chartAt ℂ y y ∈ U y := fun y ↦ mem_ball_self (hr y)
  have hgpt : ∀ y, Tendsto (fun n ↦ G n y) 𝒰 (𝓝 (g y)) := by
    intro y
    have := hpt y _ (hcy y)
    rwa [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)] at this
  have hgL : ∀ x, ∀ z ∈ U x, g ((chartAt ℂ x).symm z) = L x z := by
    intro x z hz
    exact tendsto_nhds_unique (hgpt _) (hpt x z hz)
  have hLdiff : ∀ x, DifferentiableOn ℂ (L x) (U x) := fun x ↦ (hLS x trivial).1
  have hgchart : ∀ x, g ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)] L x := by
    intro x
    filter_upwards [isOpen_ball.mem_nhds (hcy x)] with z hz
    exact hgL x z hz
  have hgh : HolomorphicOn g univ := by
    intro x _
    have : AnalyticAt ℂ (L x) (chartAt ℂ x x) :=
      (hLdiff x).analyticAt (isOpen_ball.mem_nhds (hcy x))
    exact this.congr (hgchart x).symm
  -- the normalization survives
  have hgder : deriv (g ∘ (chartAt ℂ a).symm) (chartAt ℂ a a) = 1 := by
    rw [(hgchart a).deriv_eq]
    set Fa : ℕ → ℂ → ℂ := fun n ↦ UniformOnFun.toFun _ (f n a) with hFa
    have hca : TendstoLocallyUniformlyOn Fa (UniformOnFun.toFun _ (L a)) 𝒰 (U a) := hconv a
    have hd := hca.deriv (Filter.Eventually.of_forall fun n ↦ (hfB n a).1) isOpen_ball
    have ht := hd.tendsto_at (hcy a)
    have heq1 : ∀ᶠ n in (𝒰 : Filter ℕ), (deriv ∘ Fa) n (chartAt ℂ a a) = 1 := by
      filter_upwards [hfeq a, h𝒰 hder] with n hn hn'
      have : Fa n = G n ∘ (chartAt ℂ a).symm := hn
      simp only [Function.comp_apply, this, hn']
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (heq1.mono fun n hn ↦ hn.symm))
  -- `g` is nowhere locally constant
  have hnc : ∀ x, ¬ ∀ᶠ y in 𝓝 x, g y = g x := by
    intro x hev'
    have hconst : HolomorphicOn (fun _ : X ↦ g x) univ := fun _ _ ↦ analyticAt_const
    have heq := HolomorphicOn.eqOn_of_eventuallyEq hgh hconst isOpen_univ isPreconnected_univ
      (mem_univ x) hev'
    have : g ∘ (chartAt ℂ a).symm = fun _ ↦ g x := funext fun z ↦ heq (mem_univ _)
    rw [this, deriv_const] at hgder
    exact zero_ne_one hgder
  -- Hurwitz: near each point, the approximants take the value of the limit
  have hhur : ∀ x (O : Set X), IsOpen O → x ∈ O → ∀ᶠ n in (𝒰 : Filter ℕ),
      ∃ y ∈ O ∩ K x, G n y = g x := by
    intro x O hO hxO
    -- a small disk inside `O`
    have hN : IsOpen ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' O) :=
      (chartAt ℂ x).isOpen_inter_preimage_symm hO
    obtain ⟨ρ₀, hρ₀, hρball⟩ := Metric.isOpen_iff.mp hN _
      ⟨(chartAt ℂ x).map_source (mem_chart_source ℂ x), by
        rw [mem_preimage, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]; exact hxO⟩
    set ρ := min ρ₀ (r x) with hρdef
    have hρ : 0 < ρ := lt_min hρ₀ (hr x)
    set V := ball (chartAt ℂ x x) ρ with hVdef
    have hVU : V ⊆ U x := ball_subset_ball (min_le_right _ _)
    have hVO : ∀ z ∈ V, (chartAt ℂ x).symm z ∈ O := fun z hz ↦
      (hρball (ball_subset_ball (min_le_left _ _) hz)).2
    set F : ℕ → ℂ → ℂ := fun n z ↦ f n x z - g x with hFdef
    have hFconv : TendstoLocallyUniformlyOn F (fun z ↦ L x z - g x) 𝒰 V :=
      (hurwitz4 (hconv x) (uniformContinuous_id.sub uniformContinuous_const)).mono hVU
    by_contra hcon
    have hnz : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ z ∈ V, F n z ≠ 0 := by
      have := Ultrafilter.eventually_not.mpr hcon
      filter_upwards [this, hfeq x] with n hn hn'
      intro z hz h0
      apply hn
      refine ⟨(chartAt ℂ x).symm z, ⟨hVO z hz, hUK x z (hVU hz)⟩, ?_⟩
      have : f n x z = G n ((chartAt ℂ x).symm z) := by rw [hn']; rfl
      rw [← this]
      exact sub_eq_zero.mp h0
    -- modify the sequence off a set of the ultrafilter so that it never vanishes
    set F' : ℕ → ℂ → ℂ := fun n ↦ if ∀ z ∈ V, F n z ≠ 0 then F n else fun _ ↦ 1 with hF'def
    have hF'eq : ∀ᶠ n in (𝒰 : Filter ℕ), F' n = F n := by
      filter_upwards [hnz] with n hn
      simp only [hF'def]
      split_ifs
      rfl
    have hF'conv : TendstoLocallyUniformlyOn F' (fun z ↦ L x z - g x) 𝒰 V :=
      tendstoLocallyUniformlyOn_congr_eventually hFconv hF'eq
    have hF'holo : ∀ᶠ n in (𝒰 : Filter ℕ), DifferentiableOn ℂ (F' n) V := by
      filter_upwards [hF'eq] with n hn
      rw [hn]
      exact ((hfB n x).1.mono hVU).sub (differentiableOn_const _)
    have hF'noz : ∀ n, ∀ z ∈ V, F' n z ≠ 0 := by
      intro n z hz
      simp only [hF'def]
      split_ifs with h
      · exact h z hz
      · exact one_ne_zero
    have hzero : (fun z ↦ L x z - g x) (chartAt ℂ x x) = 0 := by
      show L x (chartAt ℂ x x) - g x = 0
      rw [← hgL x _ (hcy x), (chartAt ℂ x).left_inv (mem_chart_source ℂ x), sub_self]
    have hloc := local_hurwitz isOpen_ball hF'holo hF'noz hF'conv (mem_ball_self hρ) hzero
    apply hnc x
    have htend : Tendsto (chartAt ℂ x) (𝓝 x) (𝓝 (chartAt ℂ x x)) :=
      (chartAt ℂ x).continuousAt (mem_chart_source ℂ x)
    filter_upwards [htend.eventually hloc, htend.eventually (isOpen_ball.mem_nhds (mem_ball_self hρ)),
      (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy hyV hys
    have h1 := hgL x (chartAt ℂ x y) (hVU hyV)
    rw [(chartAt ℂ x).left_inv hys] at h1
    rw [h1]
    exact sub_eq_zero.mp hy
  -- injectivity of the limit
  have hginj : Function.Injective g := by
    intro x y hxy
    by_contra hne
    obtain ⟨Ox, Oy, hOx, hOy, hxOx, hyOy, hdisj⟩ := t2_separation hne
    have h1 := hhur x Ox hOx hxOx
    have h2 := hhur y Oy hOy hyOy
    obtain ⟨n, ⟨x', hx'O, hx'eq⟩, ⟨y', hy'O, hy'eq⟩, hgx, hgy⟩ :=
      (h1.and (h2.and ((hgood x).and (hgood y)))).exists
    have hx'N : x' ∈ N n := hgx.1 hx'O.2
    have hy'N : y' ∈ N n := hgy.1 hy'O.2
    have hxy' : x' = y' := hinj n hx'N hy'N (by rw [hx'eq, hy'eq, hxy])
    rw [hxy'] at hx'O
    exact Set.disjoint_left.mp hdisj hx'O.1 hy'O.1
  exact ⟨g, hgh, hginj, hgder, 𝒰, h𝒰, hgpt⟩

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
