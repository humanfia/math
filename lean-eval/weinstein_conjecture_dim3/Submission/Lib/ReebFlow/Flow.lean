import ChallengeDeps

namespace Submission.Lib.ReebFlow

open Set Filter Function Metric Bundle
open scoped Topology Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I 1 M] [I.Boundaryless]
  {R : (x : M) → TangentSpace I x}

/-- The coordinate expression of a vector field in the chart centered at `x`. -/
private noncomputable def chartField (x : M) (R : (y : M) → TangentSpace I y) (p : E) : E :=
  let y := (extChartAt I x).symm p
  tangentCoordChange I y x y (R y)

set_option backward.isDefEq.respectTransparency false in
private theorem hasMFDerivAt_of_chart_ode {x : M} {f : ℝ → E} {t : ℝ}
    (ht : f t ∈ (extChartAt I x).target)
    (hf : HasDerivAt f (chartField x R (f t)) t) :
    HasMFDerivAt 𝓘(ℝ) I ((extChartAt I x).symm ∘ f) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (R ((extChartAt I x).symm (f t)))) := by
  let y := (extChartAt I x).symm (f t)
  have hy : y ∈ (extChartAt I x).source := (extChartAt I x).map_target ht
  have hself := mem_extChartAt_source (I := I) y
  refine ⟨(continuousAt_extChartAt_symm'' ht).comp hf.continuousAt,
    HasDerivWithinAt.hasFDerivWithinAt ?_⟩
  simp only [mfld_simps, hasDerivWithinAt_univ]
  change HasDerivAt ((extChartAt I y ∘ (extChartAt I x).symm) ∘ f) (R y) t
  have hcomp : tangentCoordChange I x y y (chartField x R (f t)) = R y :=
    (tangentCoordChange_comp ⟨⟨hself, hy⟩, hself⟩).trans (tangentCoordChange_self hself)
  rw [← hcomp]
  apply HasFDerivAt.comp_hasDerivAt _ _ hf
  rw [← (extChartAt I x).right_inv ht]
  exact (hasFDerivWithinAt_tangentCoordChange ⟨hy, hself⟩).hasFDerivAt (by simp [I.range_eq_univ])

/-- Near any initial point the Euclidean ODE admits a jointly continuous family
of local solutions. -/
private theorem exists_localFlow_euclidean [CompleteSpace E] {f : E → E} {x : E}
    (hf : ContDiffAt ℝ 1 f x) :
    ∃ F : E × ℝ → E, ∀ᶠ p in 𝓝 (x, (0 : ℝ)),
      ContinuousAt F p ∧ F (p.1, 0) = p.1 ∧ HasDerivAt (fun t ↦ F (p.1, t)) (f (F p)) p.2 := by
  obtain ⟨ε, hε, a, r, L, K, hr, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hf
  obtain ⟨F, hF, hcont⟩ := (hPL 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  simp only [zero_sub, zero_add] at hF hcont
  have hmem : ball x (r : ℝ) ×ˢ Ioo (-ε) ε ∈ 𝓝 (x, (0 : ℝ)) :=
    prod_mem_nhds (ball_mem_nhds _ hr) (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)
  refine ⟨F, ?_⟩
  filter_upwards [hmem] with p hp
  obtain ⟨hy, ht⟩ := hp
  have hy' := ball_subset_closedBall hy
  have ht' := Ioo_subset_Icc_self ht
  refine ⟨hcont.continuousAt (prod_mem_nhds (closedBall_mem_nhds_of_mem hy)
    (Icc_mem_nhds ht.1 ht.2)), (hF _ hy').1, ?_⟩
  exact ((hF _ hy').2 _ ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Local existence with continuous dependence on both initial condition and time. -/
theorem exists_localFlow [CompleteSpace E] (x : M)
    (hR : ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1
      (fun y ↦ (⟨y, R y⟩ : TangentBundle I M)) x) :
    ∃ F : M × ℝ → M, ∀ᶠ p in 𝓝 (x, (0 : ℝ)), ContinuousAt F p ∧ F (p.1, 0) = p.1 ∧
      HasMFDerivAt 𝓘(ℝ) I (fun t ↦ F (p.1, t)) p.2
        ((1 : ℝ →L[ℝ] ℝ).smulRight (R (F p))) := by
  let e := extChartAt I x
  have hfield : ContDiffAt ℝ 1 (chartField x R) (e x) :=
    ((contMDiffAt_iff.mp hR).2.contDiffAt (by simp [I.range_eq_univ])).snd
  obtain ⟨f, hf⟩ := exists_localFlow_euclidean hfield
  have h₀ := hf.self_of_nhds
  let g (p : M × ℝ) : E × ℝ := (e p.1, p.2)
  have hg {p : M × ℝ} (hp : p.1 ∈ e.source) : ContinuousAt g p :=
    ((continuousAt_extChartAt' hp).comp continuousAt_fst).prodMk continuousAt_snd
  have hg₀ := hg (p := (x, 0)) (mem_extChartAt_source x)
  have hf₀ : f (g (x, 0)) = e x := h₀.2.1
  have hfg₀ : ContinuousAt (f ∘ g) (x, 0) := h₀.1.comp_of_eq hg₀ rfl
  have htarget : ∀ᶠ p in 𝓝 (x, (0 : ℝ)), f (g p) ∈ e.target :=
    hfg₀.preimage_mem_nhds (by change e.target ∈ 𝓝 (f (g (x, 0))); rw [hf₀]; exact extChartAt_target_mem_nhds x)
  refine ⟨fun p ↦ e.symm (f (g p)), ?_⟩
  filter_upwards [hg₀.tendsto.eventually hf, continuousAt_fst.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := I) x), htarget] with p h hp ht
  refine ⟨?_, ?_, hasMFDerivAt_of_chart_ode ht h.2.2⟩
  · change ContinuousAt (e.symm ∘ (f ∘ g)) p
    exact (continuousAt_extChartAt_symm'' ht).comp_of_eq (h.1.comp (hg hp)) rfl
  change e.symm (f (e p.1, 0)) = p.1
  rw [h.2.1, e.left_inv hp]

variable [CompleteSpace E] [CompactSpace M]

/-- Compactness makes the time intervals of the local flows uniform over all initial points. -/
theorem exists_uniformLocalFlow
    (hR : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (fun y ↦ (⟨y, R y⟩ : TangentBundle I M))) :
    ∃ ε > (0 : ℝ), ∀ x : M, ∃ F : M × ℝ → M, ∀ᶠ y in 𝓝 x,
      F (y, 0) = y ∧ ∀ t ∈ Ioo (-ε) ε, ContinuousAt F (y, t) ∧
        HasMFDerivAt 𝓘(ℝ) I (fun s ↦ F (y, s)) t ((1 : ℝ →L[ℝ] ℝ).smulRight (R (F (y,t)))) := by
  classical
  choose F hF using fun x ↦ exists_localFlow x (hR x)
  simp only [nhds_prod_eq, Filter.Eventually, Filter.mem_prod_iff] at hF
  choose U hU V hV hF using hF
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ interior (U x))
    (fun x ↦ interior_mem_nhds.mpr (hU x))
  have htime : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ s, t ∈ V x :=
    (eventually_all_finset s).mpr fun x _ ↦ hV x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp htime
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  refine ⟨ε, hε, fun x ↦ ?_⟩
  have hcover : x ∈ ⋃ i ∈ s, interior (U i) := hs ▸ mem_univ x
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hcover
  refine ⟨F i, ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  have h₀ := hF i (show (y, 0) ∈ U i ×ˢ V i from ⟨hy, mem_of_mem_nhds (hV i)⟩)
  refine ⟨h₀.2.1, fun t ht ↦ ?_⟩
  have h := hF i (show (y, t) ∈ U i ×ˢ V i from ⟨hy, hball ht i hi⟩)
  exact ⟨h.1, h.2.2⟩

variable [T2Space M]

/-- A continuously differentiable vector field on a closed manifold is complete. -/
theorem exists_globalIntegralCurve
    (hR : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (fun y ↦ (⟨y, R y⟩ : TangentBundle I M)))
    (x : M) : ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ R := by
  obtain ⟨ε, hε, h⟩ := exists_uniformLocalFlow hR
  apply exists_isMIntegralCurve_of_isMIntegralCurveOn hR hε _ x
  intro y
  obtain ⟨F, hF⟩ := h y
  exact ⟨fun t ↦ F (y, t), hF.self_of_nhds.1,
    fun t ht ↦ (hF.self_of_nhds.2 t ht).2.hasMFDerivWithinAt⟩

/-- The global integral curves of a continuously differentiable field on a compact
boundaryless manifold assemble into a continuous real flow. -/
theorem exists_integratingFlow
    (hR : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (fun y ↦ (⟨y, R y⟩ : TangentBundle I M))) :
    ∃ φ : Flow ℝ M, ∀ x : M, IsMIntegralCurve (fun t ↦ φ t x) R := by
  choose g hg₀ hg using exists_globalIntegralCurve hR
  have hadd (s t : ℝ) (x : M) : g x (s + t) = g (g x t) s := by
    apply congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hR
      ((hg x).comp_add t) (hg (g x t)) (by simp [hg₀])) s
  obtain ⟨ε, hε, hloc⟩ := exists_uniformLocalFlow hR
  have h₀ : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hsmall (x : M) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) : ContinuousAt (uncurry g) (x, t) := by
    obtain ⟨F, hF⟩ := hloc x
    have heq : ∀ᶠ y in 𝓝 x, EqOn (g y) (fun s ↦ F (y, s)) (Ioo (-ε) ε) := by
      filter_upwards [hF] with y hy
      exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h₀ hR
        ((hg y).isMIntegralCurveOn _) (fun t ht ↦ (hy.2 t ht).2.hasMFDerivWithinAt)
        ((hg₀ y).trans hy.1.symm)
    apply (hF.self_of_nhds.2 t ht).1.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.tendsto.eventually heq,
      continuousAt_snd.preimage_mem_nhds (Ioo_mem_nhds ht.1 ht.2)] with p hp hp'
    exact hp hp'
  have hslice (t : ℝ) : Continuous (g · t) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (|t| / ε)
    have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
    let s := t / n
    have hs : s ∈ Ioo (-ε) ε := by
      apply abs_lt.mp
      rw [abs_div, abs_of_pos hn', div_lt_iff₀ hn']
      linarith [(div_lt_iff₀ hε).mp hn]
    have hcs : Continuous (g · s) := continuous_iff_continuousAt.mpr fun x ↦
      (hsmall x hs).comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl
    have hiter (k : ℕ) : Continuous (g · (k * s)) := by
      induction k with
      | zero => simpa [hg₀, Function.id_def] using (continuous_id : Continuous (id : M → M))
      | succ k ih => simpa [Nat.cast_succ, add_mul, hadd, comp_def] using ih.comp hcs
    have : (n : ℝ) * s = t := by dsimp [s]; field_simp
    simpa [this] using hiter n
  refine ⟨⟨fun t x ↦ g x t, ?_, hadd, hg₀⟩, hg⟩
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, x⟩
  let shift (p : ℝ × M) := (g p.2 t, p.1 - t)
  have hshift : Continuous shift :=
    ((hslice t).comp continuous_snd).prodMk (continuous_fst.sub continuous_const)
  have h := (hsmall (g x t) h₀).comp_of_eq (hshift.continuousAt (x := (t, x)))
    (show shift (t, x) = (g x t, 0) by simp [shift])
  apply h.congr
  exact Eventually.of_forall fun p ↦ (hadd (p.1 - t) t p.2).symm.trans (by simp [uncurry])

end Submission.Lib.ReebFlow
