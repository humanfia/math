import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps

-- v4.36 port: noncomputable section
noncomputable section

set_option linter.unusedVariables false

/-!
# `Submission.symmetric_biholomorphic_boundary_gluing`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.symmetric_biholomorphic_boundary_gluing`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/symmetric_biholomorphic_boundary_gluing/`
belong to this obligation.

## Proof

* `exists_glued`: the charts `v x` agree with each other on overlapping half-discs (identity
  theorem on the convex intersection of the full discs, which meets `U`), so together with `e`
  on `U` they glue to a map `H` that is a biholomorphic chart near every point of an open
  neighbourhood `N` of `closure U`, equals `b` on `closure U`, and equals `e` near `z`.
* `H` is injective on the compact set `closure U` (it is `b` there) and locally injective, so it
  is injective on an open neighbourhood `N₁` (`Set.InjOn.exists_isOpen_superset`).
* With `R = conj ∘ H`, the component `D` of `N₁ ∩ R⁻¹ N₁` containing `z` contains
  `closure U`; `R ∘ R = id` on `D` by the identity theorem from `U`, and `R '' D ⊆ D`
  since it is preconnected and contains `R z = z`.
* `E` is `H` restricted to `D`, an open partial homeomorphism by
  `OpenPartialHomeomorph.ofContinuousOpenRestrict`; its inverse is analytic since locally it is
  the inverse of a chart.
-/

namespace Submission.Obl.symmetric_biholomorphic_boundary_gluing

open Set Filter Topology
open scoped ComplexConjugate

/-- `H` agrees near `w` with an open partial homeomorphism that is analytic with analytic
inverse. -/
def IsChartAt (H : ℂ → ℂ) (w : ℂ) : Prop :=
  ∃ φ : OpenPartialHomeomorph ℂ ℂ, w ∈ φ.source ∧ AnalyticOnNhd ℂ φ φ.source ∧
    AnalyticOnNhd ℂ φ.symm φ.target ∧ H =ᶠ[𝓝 w] φ

theorem IsChartAt.analyticAt {H : ℂ → ℂ} {w : ℂ} (h : IsChartAt H w) : AnalyticAt ℂ H w := by
  obtain ⟨φ, hw, hφ, -, hH⟩ := h
  exact (hφ w hw).congr hH.symm

theorem IsChartAt.continuousAt {H : ℂ → ℂ} {w : ℂ} (h : IsChartAt H w) : ContinuousAt H w :=
  h.analyticAt.continuousAt

theorem IsChartAt.exists_injOn {H : ℂ → ℂ} {w : ℂ} (h : IsChartAt H w) :
    ∃ u ∈ 𝓝 w, InjOn H u := by
  obtain ⟨φ, hw, -, -, hH⟩ := h
  refine ⟨φ.source ∩ {x | H x = φ x}, inter_mem (φ.open_source.mem_nhds hw) hH, ?_⟩
  intro x hx y hy hxy
  apply φ.injOn hx.1 hy.1
  rw [← hx.2, ← hy.2, hxy]

theorem IsChartAt.image_mem_nhds {H : ℂ → ℂ} {w : ℂ} (h : IsChartAt H w) {W : Set ℂ}
    (hW : W ∈ 𝓝 w) : H '' W ∈ 𝓝 (H w) := by
  obtain ⟨φ, hw, -, -, hH⟩ := h
  have h1 : map H (𝓝 w) = 𝓝 (H w) := by
    rw [map_congr hH, φ.map_nhds_eq hw, hH.eq_of_nhds]
  rw [← h1]
  exact image_mem_map hW

theorem isOpen_image_of_isChartAt {H : ℂ → ℂ} {N W : Set ℂ} (hc : ∀ w ∈ N, IsChartAt H w)
    (hW : IsOpen W) (hWN : W ⊆ N) : IsOpen (H '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  exact (hc w (hWN hw)).image_mem_nhds (hW.mem_nhds hw)

theorem analyticAt_symm_of_isChartAt (E : OpenPartialHomeomorph ℂ ℂ) {w : ℂ} (hw : w ∈ E.source)
    (h : IsChartAt E w) : AnalyticAt ℂ E.symm (E w) := by
  obtain ⟨φ, hwφ, -, hφ, hE⟩ := h
  have hEw : E w = φ w := hE.eq_of_nhds
  rw [hEw]
  refine (hφ _ (φ.map_source hwφ)).congr ?_
  have hO : ∀ᶠ x in 𝓝 w, x ∈ E.source ∧ E x = φ x := (E.open_source.eventually_mem hw).and hE
  have hT : Tendsto φ.symm (𝓝 (φ w)) (𝓝 w) := by
    have := φ.continuousAt_symm (φ.map_source hwφ)
    rw [ContinuousAt, φ.left_inv hwφ] at this
    exact this
  filter_upwards [hT.eventually hO, φ.open_target.mem_nhds (φ.map_source hwφ)] with y hy hyt
  rw [φ.right_inv hyt] at hy
  have := E.left_inv hy.1
  rw [hy.2] at this
  exact this.symm

theorem analyticAt_conj_comp_conj {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f (conj a)) :
    AnalyticAt ℂ (fun w => conj (f (conj w))) a := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hf ⊢
  have hc : Tendsto (fun w : ℂ => conj w) (𝓝 a) (𝓝 (conj a)) :=
    Complex.continuous_conj.tendsto a
  filter_upwards [hc.eventually hf] with w hw
  have h2 := hw.conj_conj
  rw [Complex.conj_conj] at h2
  exact h2

theorem exists_glued {U : Set ℂ} {z : ℂ} {e : OpenPartialHomeomorph ℂ ℂ} {b : ℂ → ℂ}
    (hU : IsOpen U) (hUe : U ⊆ e.source) (hze : z ∈ e.source) (hz : z ∈ frontier U)
    (he : AnalyticOnNhd ℂ e e.source) (hei : AnalyticOnNhd ℂ e.symm e.target)
    (hbe : EqOn b e U)
    (hv : ∀ x ∈ frontier U, ∃ v : OpenPartialHomeomorph ℂ ℂ, x ∈ v.source ∧
      AnalyticOnNhd ℂ v v.source ∧ AnalyticOnNhd ℂ v.symm v.target ∧
      EqOn v b (closure U ∩ v.source)) :
    ∃ (H : ℂ → ℂ) (N : Set ℂ), IsOpen N ∧ closure U ⊆ N ∧ EqOn H e U ∧
      EqOn H b (closure U) ∧ (∀ w ∈ N, IsChartAt H w) ∧ H =ᶠ[𝓝 z] e := by
  classical
  have : Nonempty (OpenPartialHomeomorph ℂ ℂ) := ⟨OpenPartialHomeomorph.refl ℂ⟩
  choose! v hxv hva hvi hvb using hv
  have hr : ∀ x ∈ frontier U, ∃ r > 0, Metric.ball x r ⊆ (v x).source := fun x hx =>
    Metric.isOpen_iff.1 (v x).open_source x (hxv x hx)
  choose! r hr0 hrv using hr
  have hfr : frontier U ⊆ closure U := frontier_subset_closure
  -- two charts agree on overlapping half-discs
  have key : ∀ x ∈ frontier U, ∀ y ∈ frontier U, r y ≤ r x → ∀ w,
      w ∈ Metric.ball x (r x / 2) → w ∈ Metric.ball y (r y / 2) → v x w = v y w := by
    intro x hx y hy hxy w hwx hwy
    set Ω := Metric.ball x (r x) ∩ Metric.ball y (r y) with hΩ
    have hΩo : IsOpen Ω := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hΩc : IsPreconnected Ω :=
      ((convex_ball x (r x)).inter (convex_ball y (r y))).isPreconnected
    have hyΩ : y ∈ Ω := by
      refine ⟨?_, Metric.mem_ball_self (hr0 y hy)⟩
      rw [Metric.mem_ball] at hwx hwy ⊢
      calc dist y x ≤ dist y w + dist w x := dist_triangle _ _ _
        _ = dist w y + dist w x := by rw [dist_comm y w]
        _ < r y / 2 + r x / 2 := add_lt_add hwy hwx
        _ ≤ r x := by linarith
    obtain ⟨u, huΩ, huU⟩ : (Ω ∩ U).Nonempty :=
      mem_closure_iff_nhds.1 (hfr hy) Ω (hΩo.mem_nhds hyΩ)
    have hΩx : Ω ⊆ (v x).source := fun p hp => hrv x hx hp.1
    have hΩy : Ω ⊆ (v y).source := fun p hp => hrv y hy hp.2
    have heq : EqOn (v x) (v y) Ω := by
      refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (fun p hp => hva x hx p (hΩx hp)) (fun p hp => hva y hy p (hΩy hp)) hΩc huΩ ?_
      filter_upwards [(hΩo.inter hU).mem_nhds ⟨huΩ, huU⟩] with p hp
      rw [hvb x hx ⟨subset_closure hp.2, hΩx hp.1⟩, hvb y hy ⟨subset_closure hp.2, hΩy hp.1⟩]
    exact heq ⟨Metric.ball_subset_ball (by linarith [hr0 x hx]) hwx,
      Metric.ball_subset_ball (by linarith [hr0 y hy]) hwy⟩
  have key' : ∀ x ∈ frontier U, ∀ y ∈ frontier U, ∀ w,
      w ∈ Metric.ball x (r x / 2) → w ∈ Metric.ball y (r y / 2) → v x w = v y w := by
    intro x hx y hy w hwx hwy
    rcases le_total (r y) (r x) with h | h
    · exact key x hx y hy h w hwx hwy
    · exact (key y hy x hx h w hwy hwx).symm
  -- the glued map
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℂ, H = fun w => if w ∈ U then e w else
      if h : ∃ x ∈ frontier U, w ∈ Metric.ball x (r x / 2) then v h.choose w else e w :=
    ⟨_, rfl⟩
  have hHU : EqOn H e U := fun w hw => by rw [hH]; simp only [hw, ↓reduceIte]
  have hHv : ∀ x ∈ frontier U, ∀ w ∈ Metric.ball x (r x / 2), H w = v x w := by
    intro x hx w hw
    have hwsrc : w ∈ (v x).source :=
      hrv x hx (Metric.ball_subset_ball (by linarith [hr0 x hx]) hw)
    by_cases hwU : w ∈ U
    · rw [hHU hwU, ← hbe hwU, hvb x hx ⟨subset_closure hwU, hwsrc⟩]
    · have h : ∃ x ∈ frontier U, w ∈ Metric.ball x (r x / 2) := ⟨x, hx, hw⟩
      rw [hH]
      simp only [hwU, ↓reduceIte, h, ↓reduceDIte]
      exact key' _ h.choose_spec.1 x hx w h.choose_spec.2 hw
  refine ⟨H, U ∪ ⋃ x ∈ frontier U, Metric.ball x (r x / 2), ?_, ?_, hHU, ?_, ?_, ?_⟩
  · exact hU.union (isOpen_biUnion fun x _ => Metric.isOpen_ball)
  · intro w hw
    by_cases hwU : w ∈ U
    · exact Or.inl hwU
    · have hwf : w ∈ frontier U := by rw [hU.frontier_eq]; exact ⟨hw, hwU⟩
      exact Or.inr (mem_biUnion hwf (Metric.mem_ball_self (half_pos (hr0 w hwf))))
  · intro w hw
    by_cases hwU : w ∈ U
    · rw [hHU hwU, hbe hwU]
    · have hwf : w ∈ frontier U := by rw [hU.frontier_eq]; exact ⟨hw, hwU⟩
      rw [hHv w hwf w (Metric.mem_ball_self (half_pos (hr0 w hwf))),
        hvb w hwf ⟨hw, hxv w hwf⟩]
  · intro w hw
    rcases hw with hwU | hw
    · refine ⟨e, hUe hwU, he, hei, ?_⟩
      filter_upwards [hU.mem_nhds hwU] with p hp using hHU hp
    · obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 hw
      refine ⟨v x, hrv x hx (Metric.ball_subset_ball (by linarith [hr0 x hx]) hwx),
        hva x hx, hvi x hx, ?_⟩
      filter_upwards [Metric.isOpen_ball.mem_nhds hwx] with p hp using hHv x hx p hp
  · -- `H = e` near `z`
    have hzB : z ∈ Metric.ball z (r z / 2) := Metric.mem_ball_self (half_pos (hr0 z hz))
    obtain ⟨ρ, hρ0, hρ⟩ :=
      Metric.isOpen_iff.1 (Metric.isOpen_ball.inter e.open_source) z ⟨hzB, hze⟩
    have hsrc : Metric.ball z ρ ⊆ (v z).source := fun p hp =>
      hrv z hz (Metric.ball_subset_ball (by linarith [hr0 z hz]) (hρ hp).1)
    obtain ⟨u, hu, huU⟩ : (Metric.ball z ρ ∩ U).Nonempty :=
      mem_closure_iff_nhds.1 (hfr hz) _ (Metric.ball_mem_nhds z hρ0)
    have heq : EqOn (v z) e (Metric.ball z ρ) := by
      refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (fun p hp => hva z hz p (hsrc hp)) (fun p hp => he p (hρ hp).2)
        (convex_ball z ρ).isPreconnected hu ?_
      filter_upwards [(Metric.isOpen_ball.inter hU).mem_nhds ⟨hu, huU⟩] with p hp
      rw [hvb z hz ⟨subset_closure hp.2, hsrc hp.1⟩, hbe hp.2]
    filter_upwards [Metric.ball_mem_nhds z hρ0] with p hp
    rw [hHv z hz p (hρ hp).1, heq hp]

/-- The statement of `Submission.symmetric_biholomorphic_boundary_gluing`. -/
theorem main : ∀ (U : Set ℂ) (z : ℂ) (e : OpenPartialHomeomorph ℂ ℂ) (b : ℂ → ℂ), IsOpen U → IsConnected U → Bornology.IsBounded U → z ∈ frontier U → (U ⊆ e.source ∧ z ∈ e.source ∧ IsConnected e.source ∧ e.target = (starRingEnd ℂ) '' e.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => e w) e.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => e.symm w) e.target ∧ (fun w : ℂ => e w) '' U = (starRingEnd ℂ) '' U ∧ e z = starRingEnd ℂ z ∧ (∀ w : ℂ, w ∈ e.source → starRingEnd ℂ (e (starRingEnd ℂ (e w))) = w)) → ContinuousOn b (closure U) → Set.BijOn b (closure U) (closure ((starRingEnd ℂ) '' U)) → Set.EqOn b (fun w : ℂ => e w) U → (∀ x : ℂ, x ∈ frontier U → ∃ v : OpenPartialHomeomorph ℂ ℂ, x ∈ v.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => v w) v.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => v.symm w) v.target ∧ Set.EqOn (fun w : ℂ => v w) b (closure U ∩ v.source)) → ∃ E : OpenPartialHomeomorph ℂ ℂ, (closure U ⊆ E.source ∧ IsConnected E.source ∧ E.target = (starRingEnd ℂ) '' E.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => E w) E.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => E.symm w) E.target ∧ (fun w : ℂ => E w) '' U = (starRingEnd ℂ) '' U ∧ E z = starRingEnd ℂ z ∧ (∀ w : ℂ, w ∈ E.source → starRingEnd ℂ (E (starRingEnd ℂ (E w))) = w)) ∧ Set.EqOn (fun w : ℂ => E w) (fun w : ℂ => e w) U ∧ Filter.Eventually (fun w : ℂ => E w = e w) (nhds z) := by
  intro U z e b hUo hUc hUb hz he_all hbc hbij hbe hv
  obtain ⟨hUe, hze, hsc, htgt, he, hei, heU, hez, hrefl⟩ := he_all
  obtain ⟨H, N, hNo, hKN, hHe, hHb, hch, hHz⟩ := exists_glued hUo hUe hze hz he hei hbe hv
  have hK : IsCompact (closure U) := hUb.isCompact_closure
  have hinjK : Set.InjOn H (closure U) := fun x hx y hy hxy =>
    hbij.injOn hx hy (by rw [← hHb hx, ← hHb hy]; exact hxy)
  obtain ⟨N', hN'o, hKN', hinjN'⟩ := hinjK.exists_isOpen_superset hK
    (fun x hx => (hch x (hKN hx)).continuousAt) (fun x hx => (hch x (hKN hx)).exists_injOn)
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : Set ℂ, N₁ = N ∩ N' := ⟨_, rfl⟩
  have hN₁o : IsOpen N₁ := hN₁ ▸ hNo.inter hN'o
  have hKN₁ : closure U ⊆ N₁ := hN₁ ▸ Set.subset_inter hKN hKN'
  have hinj : Set.InjOn H N₁ := hN₁ ▸ hinjN'.mono Set.inter_subset_right
  have hch₁ : ∀ w ∈ N₁, IsChartAt H w := fun w hw => hch w (hN₁ ▸ hw).1
  have hHcont : ContinuousOn H N₁ := fun w hw => (hch₁ w hw).continuousAt.continuousWithinAt
  -- the antiholomorphic map `R = conj ∘ H`
  obtain ⟨M, hM⟩ : ∃ M : Set ℂ, M = N₁ ∩ (fun w => starRingEnd ℂ (H w)) ⁻¹' N₁ := ⟨_, rfl⟩
  have hMo : IsOpen M :=
    hM ▸ (Complex.continuous_conj.comp_continuousOn hHcont).isOpen_inter_preimage hN₁o hN₁o
  have hconjK : ∀ w ∈ closure U, starRingEnd ℂ (H w) ∈ closure U := by
    intro w hw
    rw [hHb hw]
    have h1 : b w ∈ closure ((starRingEnd ℂ) '' U) := hbij.mapsTo hw
    have h2 := image_closure_subset_closure_image Complex.continuous_conj ⟨b w, h1, rfl⟩
    rwa [Set.image_image, show (fun x => (starRingEnd ℂ) ((starRingEnd ℂ) x)) = id from
      funext Complex.conj_conj, Set.image_id] at h2
  have hKM : closure U ⊆ M := fun w hw => hM ▸ ⟨hKN₁ hw, hKN₁ (hconjK w hw)⟩
  have hMN₁ : M ⊆ N₁ := hM ▸ Set.inter_subset_left
  have hMR : ∀ w ∈ M, starRingEnd ℂ (H w) ∈ N₁ := fun w hw => (hM ▸ hw : _).2
  have hzK : z ∈ closure U := frontier_subset_closure hz
  have hzM : z ∈ M := hKM hzK
  obtain ⟨D, hD⟩ : ∃ D : Set ℂ, D = connectedComponentIn M z := ⟨_, rfl⟩
  have hDo : IsOpen D := hD ▸ hMo.connectedComponentIn
  have hDc : IsConnected D := hD ▸ isConnected_connectedComponentIn_iff.2 hzM
  have hDM : D ⊆ M := hD ▸ connectedComponentIn_subset M z
  have hKD : closure U ⊆ D :=
    hD ▸ hUc.closure.isPreconnected.subset_connectedComponentIn hzK hKM
  have hUD : U ⊆ D := subset_closure.trans hKD
  obtain ⟨u, hu⟩ := hUc.nonempty
  -- `R ∘ R = id` on `U`, hence on `D`
  have hRRU : ∀ w ∈ U, starRingEnd ℂ (H (starRingEnd ℂ (H w))) = w := by
    intro w hw
    have h1 : starRingEnd ℂ (e w) ∈ U := by
      have : e w ∈ (starRingEnd ℂ) '' U := heU ▸ Set.mem_image_of_mem e hw
      obtain ⟨u', hu', hu'e⟩ := this
      rw [← hu'e, Complex.conj_conj]
      exact hu'
    rw [hHe hw, hHe h1]
    exact hrefl w (hUe hw)
  have hRR : Set.EqOn (fun w => starRingEnd ℂ (H (starRingEnd ℂ (H w)))) (fun w => w) D := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq ?_ (analyticOnNhd_id (𝕜 := ℂ))
      hDc.isPreconnected (hUD hu) ?_
    · intro w hw
      have hwM := hDM hw
      have h1 : AnalyticAt ℂ H w := (hch₁ w (hMN₁ hwM)).analyticAt
      have h2 : AnalyticAt ℂ (fun y => starRingEnd ℂ (H (starRingEnd ℂ y))) (H w) := by
        apply analyticAt_conj_comp_conj
        exact (hch₁ _ (hMR w hwM)).analyticAt
      exact h2.comp h1
    · filter_upwards [hUo.mem_nhds hu] with w hw using hRRU w hw
  have hDN₁ : D ⊆ N₁ := hDM.trans hMN₁
  have hRR' : ∀ w ∈ D, starRingEnd ℂ (H (starRingEnd ℂ (H w))) = w := fun w hw => hRR hw
  have hRD : (fun w => starRingEnd ℂ (H w)) '' D ⊆ D := by
    have hpre : IsPreconnected ((fun w => starRingEnd ℂ (H w)) '' D) :=
      hDc.isPreconnected.image _ ((Complex.continuous_conj.comp_continuousOn hHcont).mono hDN₁)
    have hzD : z ∈ D := hKD hzK
    have hzR : z ∈ (fun w => starRingEnd ℂ (H w)) '' D :=
      ⟨z, hzD, by simp only; rw [hHz.eq_of_nhds, hez, Complex.conj_conj]⟩
    have hsub : (fun w => starRingEnd ℂ (H w)) '' D ⊆ M := by
      rintro _ ⟨w, hw, rfl⟩
      rw [hM]
      refine ⟨hMR w (hDM hw), ?_⟩
      show starRingEnd ℂ (H (starRingEnd ℂ (H w))) ∈ N₁
      rw [hRR' w hw]
      exact hDN₁ hw
    have := hpre.subset_connectedComponentIn hzR hsub
    rwa [← hD] at this
  have hinjD : Set.InjOn H D := hinj.mono hDN₁
  have hcontD : ContinuousOn H D := hHcont.mono hDN₁
  have hchD : ∀ w ∈ D, IsChartAt H w := fun w hw => hch₁ w (hDN₁ hw)
  have hopen : IsOpenMap (D.domRestrict H) := by
    intro W hW
    have : D.domRestrict H '' W = H '' (Subtype.val '' W) := by
      rw [Set.image_image]; rfl
    rw [this]
    exact isOpen_image_of_isChartAt hchD (hDo.isOpenMap_subtype_val W hW)
      (by rintro _ ⟨w, -, rfl⟩; exact w.2)
  let E := OpenPartialHomeomorph.ofContinuousOpenRestrict (Set.InjOn.toPartialEquiv H D hinjD)
    hcontD hopen hDo
  have hEs : E.source = D := rfl
  have hEt : E.target = H '' D := rfl
  have hEH : (E : ℂ → ℂ) = H := rfl
  refine ⟨E, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hEs]; exact hKD
  · rw [hEs]; exact hDc
  · rw [hEs, hEt]
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨starRingEnd ℂ (H w), hRD ⟨w, hw, rfl⟩, Complex.conj_conj _⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨starRingEnd ℂ (H w), hRD ⟨w, hw, rfl⟩, ?_⟩
      exact (Complex.conj_conj _).symm.trans (congrArg (starRingEnd ℂ) (hRR' w hw))
  · intro w hw
    rw [hEs] at hw
    rw [hEH]
    exact (hchD w hw).analyticAt
  · intro y hy
    rw [hEt] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    have := analyticAt_symm_of_isChartAt E (hEs ▸ hw) (hEH ▸ hchD w hw)
    rw [hEH] at this
    exact this
  · rw [hEH]
    exact hHe.image_eq.trans heU
  · rw [hEH, hHz.eq_of_nhds, hez]
  · intro w hw
    rw [hEs] at hw
    rw [hEH]
    exact hRR' w hw
  · rw [hEH]; exact hHe
  · rw [hEH]; exact hHz

end Submission.Obl.symmetric_biholomorphic_boundary_gluing

theorem Submission.symmetric_biholomorphic_boundary_gluing : ∀ (U : Set ℂ) (z : ℂ) (e : OpenPartialHomeomorph ℂ ℂ) (b : ℂ → ℂ), IsOpen U → IsConnected U → Bornology.IsBounded U → z ∈ frontier U → (U ⊆ e.source ∧ z ∈ e.source ∧ IsConnected e.source ∧ e.target = (starRingEnd ℂ) '' e.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => e w) e.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => e.symm w) e.target ∧ (fun w : ℂ => e w) '' U = (starRingEnd ℂ) '' U ∧ e z = starRingEnd ℂ z ∧ (∀ w : ℂ, w ∈ e.source → starRingEnd ℂ (e (starRingEnd ℂ (e w))) = w)) → ContinuousOn b (closure U) → Set.BijOn b (closure U) (closure ((starRingEnd ℂ) '' U)) → Set.EqOn b (fun w : ℂ => e w) U → (∀ x : ℂ, x ∈ frontier U → ∃ v : OpenPartialHomeomorph ℂ ℂ, x ∈ v.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => v w) v.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => v.symm w) v.target ∧ Set.EqOn (fun w : ℂ => v w) b (closure U ∩ v.source)) → ∃ E : OpenPartialHomeomorph ℂ ℂ, (closure U ⊆ E.source ∧ IsConnected E.source ∧ E.target = (starRingEnd ℂ) '' E.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => E w) E.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => E.symm w) E.target ∧ (fun w : ℂ => E w) '' U = (starRingEnd ℂ) '' U ∧ E z = starRingEnd ℂ z ∧ (∀ w : ℂ, w ∈ E.source → starRingEnd ℂ (E (starRingEnd ℂ (E w))) = w)) ∧ Set.EqOn (fun w : ℂ => E w) (fun w : ℂ => e w) U ∧ Filter.Eventually (fun w : ℂ => E w = e w) (nhds z) :=
  Submission.Obl.symmetric_biholomorphic_boundary_gluing.main
