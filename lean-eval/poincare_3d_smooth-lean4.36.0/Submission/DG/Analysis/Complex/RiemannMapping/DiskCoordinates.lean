-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/RiemannMapping/HurwitzInjectivity.lean, DifferentialGeometry/External/RiemannMapping/RiemannMapExtremal.lean, DifferentialGeometry/Analysis/Complex/RiemannMapping/Onto.lean, DifferentialGeometry/Analysis/Complex/RiemannMapping/DiskCoordinates.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.Compactness.SigmaCompact
import Submission.DG.External.RiemannMapping.RiemannMapIncrease
import Mathlib.Analysis.Complex.Conformal
import Submission.DG.Analysis.Complex.Univalent
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Submission.DG.Analysis.Calculus.Inverse.Univalent

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/RiemannMapping/HurwitzInjectivity.lean ======
section


/-!
# Hurwitz limits and injectivity

Extracted from Yury Kudryashov's Riemann mapping theorem draft,
Mathlib pull request 33505. Local compatibility changes are recorded in
MODIFICATIONS.md next to this source. Upstream comments are preserved.
-/

noncomputable section

open Set Metric Function Filter
open scoped Pointwise Topology ComplexConjugate Real BigOperators Uniformity

namespace Complex

theorem _root_.AnalyticOnNhd.exists_finset_eq_prod_smul_nonzero
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {s : Set 𝕜}
    (hfs : AnalyticOnNhd 𝕜 f s) (hs_comp : IsCompact s) (hs_conn : IsPreconnected s)
    (hf₀ : ¬EqOn f 0 s) :
    ∃ (t : Finset 𝕜), (∀ x, x ∈ t ↔ x ∈ s ∧ f x = 0) ∧
      ∃ (g : 𝕜 → E), AnalyticOnNhd 𝕜 g s ∧
        (f = fun z ↦ (∏ x ∈ t, (z - x) ^ analyticOrderNatAt f x) • g z) ∧
        (∀ z ∈ s, g z ≠ 0) := by
  have hf_top : ∀ {f : 𝕜 → E}, AnalyticOnNhd 𝕜 f s → ¬EqOn f 0 s → ∀ x ∈ s,
      analyticOrderAt f x ≠ ⊤ := by
    intro f hfs hf₀ x hx hfx
    rw [analyticOrderAt_eq_top] at hfx
    exact hf₀ <| hfs.eqOn_zero_of_preconnected_of_eventuallyEq_zero hs_conn hx hfx
  obtain ⟨t, hts⟩ : ∃ t : Finset 𝕜, ∀ x, x ∈ t ↔ x ∈ s ∧ f x = 0 := by
    use hs_comp.finite_sdiff_of_mem_codiscreteWithin
      hfs.codiscreteWithin_setOfPred_analyticOrderAt_eq_zero_or_top |>.toFinset
    simp only [Finite.mem_toFinset, Set.mem_sdiff, mem_ofPred_eq, not_or, analyticOrderAt_eq_zero,
      and_congr_right_iff]
    push Not
    intro x hx
    simp [hfs _ hx, hf_top hfs hf₀ x hx]
  use t, hts
  induction t using Finset.cons_induction generalizing f with
  | empty =>
    use f, hfs
    simpa using hts
  | cons a t hat iht =>
    simp only [Finset.mem_cons] at hts
    have has : a ∈ s := (hts a).mp (.inl rfl) |>.1
    -- TODO: upgrade `AnalyticAt.analyticOrderAt_ne_top`
    obtain ⟨g, hga, hg₀, hfg⟩ : ∃ g, AnalyticOnNhd 𝕜 g s ∧ g a ≠ 0 ∧
        f = fun z ↦ (z - a) ^ analyticOrderNatAt f a • g z := by
      classical
      rcases hfs a has |>.analyticOrderAt_ne_top |>.mp
        (hf_top hfs hf₀ a has) with ⟨g, hga, hg₀, hfg⟩
      set g' := update (fun z ↦ (z - a) ^ (-analyticOrderNatAt f a : ℤ) • f z) a (g a)
      have hgg' : g =ᶠ[𝓝 a] g' := by
        refine hfg.mono fun z hz ↦ ?_
        rcases eq_or_ne z a with rfl | hza
        · simp [g']
        · simp [g', hza, hz, sub_eq_zero]
      refine ⟨g', ?_, ?_, ?_⟩
      · intro z hz
        rcases eq_or_ne z a with rfl | hza
        · exact hga.congr hgg'
        · have : g' =ᶠ[𝓝 z] fun z ↦ (z - a) ^ (-analyticOrderNatAt f a : ℤ) • f z :=
            eventually_ne_nhds hza |>.mono fun w hw ↦ by simp [g', hw]
          rw [analyticAt_congr this]
          refine .smul (.zpow ?_ (by rwa [sub_ne_zero])) (hfs z hz)
          fun_prop
      · simp [g', hg₀]
      · ext z
        rcases eq_or_ne z a with rfl | hza
        · simpa [g'] using hfg.self_of_nhds
        · simp [g', hza, sub_eq_zero]
    have hgt : ∀ z, z ∈ t ↔ z ∈ s ∧ g z = 0 := by
      rw [hfg] at hts
      intro z
      rcases eq_or_ne z a with rfl | hza
      · simp [hg₀, hat]
      · simpa [hza, sub_eq_zero] using hts z
    have hgs₀ : ¬EqOn g 0 s := by
      intro hgs₀
      exact hg₀ <| hgs₀ has
    rcases iht hga hgs₀ hgt with ⟨g', hg's, hgg', hg'₀⟩
    use g', hg's, ?_, hg'₀
    ext z
    rw [congrFun hfg, congrFun hgg', Finset.prod_cons, mul_smul]
    congr 2
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    congr 1
    -- TODO: avoid unfolding `analyticOrderNatAt` by adding lemmas
    conv_rhs => rw [hfg, analyticOrderNatAt]
    rw [← Pi.smul_def', analyticOrderAt_smul]
    · suffices analyticOrderAt (fun z ↦ (z - a) ^ analyticOrderNatAt f a) x = 0 by
        rw [this]; simp [analyticOrderNatAt]
      rw [analyticOrderAt_eq_zero]
      right
      simp [sub_eq_zero, ne_of_mem_of_not_mem hx hat]
    · fun_prop
    · exact hga _ <| ((hts _).mp <| .inr hx).1

-- TODO: replace `AnalyticOnNhd` with `AnalyticOn`?
theorem circleIntegral_logDeriv_eq_finsum_analyticOrderNatAdd {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hf₀ : ∀ z ∈ sphere c R, f z ≠ 0) (hR : 0 ≤ R) :
    ∮ z in C(c, R), logDeriv f z = (2 * π * I) * ∑ᶠ z ∈ ball c R, analyticOrderNatAt f z := by
  rcases hf.exists_finset_eq_prod_smul_nonzero (isCompact_closedBall _ _) isPreconnected_closedBall
    (fun hf₀' ↦ ((NormedSpace.sphere_nonempty (x := c)).mpr hR).elim fun x hx ↦
      hf₀ x hx <| hf₀' <| sphere_subset_closedBall hx)
    with ⟨t, htR, g, hgR, hfg, hg₀⟩
  have hne : ∀ z ∈ sphere c R, ∀ w ∈ t, z - w ≠ 0 := by
    intro z hz w hw
    rw [sub_ne_zero]
    rintro rfl
    rw [htR] at hw
    exact hf₀ _ hz hw.2
  have ht_sub : ↑t ⊆ ball c R := by
    intro w hw
    rw [Finset.mem_coe, htR, ← sphere_union_ball, mem_union] at hw
    exact hw.1.resolve_left fun hw' ↦ hf₀ w hw' hw.2
  have hleft : EqOn (logDeriv f)
      (fun z ↦ (∑ w ∈ t, analyticOrderNatAt f w / (z - w)) + logDeriv g z) (sphere c R) := by
    intro z hz
    conv_lhs => rw [hfg]
    simp only [smul_eq_mul]
    rw [logDeriv_fun_mul, logDeriv_fun_prod]
    · congr 1
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [logDeriv_fun_pow (by fun_prop), logDeriv, Pi.div_apply, deriv_sub_const, deriv_id'']
      simp [div_eq_mul_inv]
    · intro w hw
      apply pow_ne_zero
      exact hne z hz w hw
    · intros
      fun_prop
    · rw [Finset.prod_ne_zero_iff]
      exact fun w hw ↦ pow_ne_zero _ (hne z hz w hw)
    · exact hg₀ z (sphere_subset_closedBall hz)
    · fun_prop
    · exact hgR _ (sphere_subset_closedBall hz) |>.differentiableAt
  rw [finsum_mem_eq_sum_of_subset (t := t), circleIntegral.integral_congr hR hleft]
  · have hdg : AnalyticOnNhd ℂ (logDeriv g) (closedBall c R) :=
      hgR.deriv.div hgR hg₀
    have hi : ∀ w ∈ t, CircleIntegrable (fun z ↦ analyticOrderNatAt f w / (z - w)) c R := by
      intro w hw
      simp only [div_eq_mul_inv]
      refine .const_mul (circleIntegrable_sub_inv_iff.mpr <| .inr fun hw' ↦ ?_) _
      rw [abs_of_nonneg hR] at hw'
      exact hne w hw' w hw (sub_self _)
    rw [circleIntegral.integral_add, circleIntegral.integral_fun_sum,
      DiffContOnCl.circleIntegral_eq_zero hR, add_zero, Nat.cast_sum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [circleIntegral_div_sub_of_differentiable_on_off_countable countable_empty]
      · exact ht_sub hw
      · fun_prop
      · intros; fun_prop
    · exact hdg.differentiableOn.diffContOnCl_ball subset_rfl
    · exact hi
    · exact .fun_sum _ hi
    · exact hdg.continuousOn.mono sphere_subset_closedBall |>.circleIntegrable hR
  · rintro z ⟨hzc, hz⟩
    rw [mem_support, analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero, not_or,
      analyticOrderAt_eq_zero, not_or, not_not, ne_eq, not_not] at hz
    replace hz := hz.1.2
    rw [hfg, smul_eq_zero, Finset.prod_eq_zero_iff] at hz
    rcases hz.resolve_right (hg₀ z <| ball_subset_closedBall hzc) with ⟨w, hwt, hzw⟩
    have hzw₀ : z = w := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hzw)
    simpa only [hzw₀, Finset.mem_coe] using hwt
  · exact ht_sub

theorem eqOn_zero_or_forall_ne_zero_of_tendstoLocallyUniformlyOn {ι : Type*} {U : Set ℂ}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hF : ∀ᶠ i in l, ∀ x ∈ U, F i x ≠ 0)
    (hFd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U) (hf : TendstoLocallyUniformlyOn F f l U) :
    EqOn f 0 U ∨ ∀ x ∈ U, f x ≠ 0 := by
  have hfd : DifferentiableOn ℂ f U := hf.differentiableOn hFd hUo
  rw [or_iff_not_imp_left]
  intro hf₀ c hc hfc
  rcases hfd.analyticAt (hUo.mem_nhds hc) |>.eventually_eq_zero_or_eventually_ne_zero
    with hfc₀ | hfc₀
  · exact hf₀ <| hfd.analyticOnNhd hUo |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hc hfc₀
  · obtain ⟨R, hR₀, hRU, hfR⟩ : ∃ R > 0, closedBall c R ⊆ U ∧ ∀ w ∈ sphere c R, f w ≠ 0 := by
      rw [eventually_nhdsWithin_iff] at hfc₀
      rcases Metric.nhds_basis_closedBall.eventually_iff.mp (hfc₀.and <| hUo.eventually_mem hc)
        with ⟨R, hR₀, hR⟩
      refine ⟨R, hR₀, fun w hw ↦ (hR hw).2, fun w hw ↦ (hR <| sphere_subset_closedBall hw).1 ?_⟩
      exact ne_of_mem_sphere hw hR₀.ne'
    have hRU' : sphere c R ⊆ U := sphere_subset_closedBall.trans hRU
    have hlogDeriv : TendstoUniformlyOn (fun i ↦ logDeriv (F i)) (logDeriv f) l (sphere c R) := by
      simp only [logDeriv]
      have := (hf.deriv hFd hUo).mono hRU'
      rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_sphere c R)]
      refine this.fun_div₀ (hf.mono hRU') ?_ ?_ ?_
      · exact hfd.analyticOnNhd hUo |>.deriv |>.continuousOn |>.mono hRU'
      · exact hfd.continuousOn.mono hRU'
      · exact hfR
    have hcirc : Tendsto (fun i ↦ ∮ z in C(c, R), logDeriv (F i) z) l
        (𝓝 (∮ z in C(c, R), logDeriv f z)) := by
      apply hlogDeriv.tendsto_circleIntegral_of_continuousOn hR₀.le
      filter_upwards [hF, hFd] with i hi₀ hiD
      refine .div ?_ (hiD.continuousOn.mono hRU') ?_
      · exact hiD.analyticOnNhd hUo |>.deriv |>.continuousOn |>.mono hRU'
      · exact fun x hx ↦ hi₀ x (hRU' hx)
    have H₀ : ∀ᶠ i in l, ∮ (z : ℂ) in C(c, R), logDeriv (F i) z = 0 := by
      filter_upwards [hF, hFd] with i hi hid
      apply DiffContOnCl.circleIntegral_eq_zero hR₀.le
      exact (hid.deriv hUo).div hid hi |>.diffContOnCl_ball hRU
    have := hcirc.congr' H₀
    rw [tendsto_const_nhds_iff, eq_comm,
      circleIntegral_logDeriv_eq_finsum_analyticOrderNatAdd, mul_eq_zero] at this
    · replace this := this.resolve_left (by simp)
      norm_cast at this
      refine ne_of_gt ?_ this
      apply finsum_cond_pos
      · simp
      · use c
        suffices ∃ᶠ (x : ℂ) in 𝓝 c, f x ≠ 0 by
          simpa [pos_iff_ne_zero, analyticOrderNatAt, analyticOrderAt_eq_zero, hfc,
            analyticOrderAt_eq_top, hfd.analyticAt (hUo.mem_nhds hc), hR₀]
        rw [eventually_nhdsWithin_iff] at hfc₀
        refine Frequently.mp ?_ hfc₀
        rw [frequently_iff_neBot, ofPred_mem_eq, ← nhdsWithin]
        infer_instance
      · have := (isCompact_closedBall c R).finite_sdiff_of_mem_codiscreteWithin
          ((hfd.analyticOnNhd hUo).mono
            hRU).codiscreteWithin_setOfPred_analyticOrderAt_eq_zero_or_top
        refine this.subset ?_
        simp +contextual [subset_def, analyticOrderNatAt, le_of_lt]
    · exact hfd.analyticOnNhd hUo |>.mono hRU
    · exact hfR
    · exact hR₀.le

theorem eqOn_const_or_injOn_of_tendstoLocallyUniformlyOn {ι : Type*} {U : Set ℂ}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hF : ∀ᶠ i in l, InjOn (F i) U)
    (hFd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U) (hf : TendstoLocallyUniformlyOn F f l U) :
    (∃ C, ∀ x ∈ U, f x = C) ∨ InjOn f U := by
  rw [or_iff_not_imp_left]
  intro hfU x hx y hy hxy
  by_contra! hne
  obtain ⟨r, hr₀, hrU, hry⟩ : ∃ r > 0, ball x r ⊆ U ∧ y ∉ ball x r := by
    simp_rw [← subset_compl_singleton_iff, ← subset_inter_iff, ← Metric.mem_nhds_iff]
    simp [hUo.mem_nhds hx, hne]
  have hf_sub : TendstoLocallyUniformlyOn (fun i z ↦ F i z - F i y) (f · - f y) l (ball x r) := by
    refine (hf.mono hrU).fun_sub <|
      (Tendsto.tendstoUniformly_const ?_).tendstoUniformlyOn.tendstoLocallyUniformlyOn
    exact hf.tendsto_at hy
  refine eqOn_zero_or_forall_ne_zero_of_tendstoLocallyUniformlyOn isOpen_ball isPreconnected_ball
    (hF.mono fun i hi z hz ↦ ?_) ?_ hf_sub |>.resolve_left ?_ x (by simpa) (by rwa [sub_eq_zero])
  · rw [sub_ne_zero, hi.ne_iff (hrU hz) hy]
    exact ne_of_mem_of_not_mem hz hry
  · exact hFd.mono fun i hi ↦ hi.mono hrU |>.sub_const _
  · intro heq
    refine hfU ⟨f y, ?_⟩
    refine hf.differentiableOn hFd hUo |>.analyticOnNhd hUo
      |>.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hUc hx ?_
    exact heq.eventuallyEq_of_mem (ball_mem_nhds _ hr₀) |>.mono fun z hz ↦ sub_eq_zero.mp hz

end Complex
end
end
-- ====== end DifferentialGeometry/External/RiemannMapping/HurwitzInjectivity.lean ======

-- ====== begin DifferentialGeometry/External/RiemannMapping/RiemannMapExtremal.lean ======
section


/-!
# Riemann mapping theorem (draft)
-/


open Set Metric Function Filter
open scoped Pointwise Topology ComplexConjugate Real BigOperators Uniformity

namespace Complex

theorem uniformEquicontinuousOn_of_thickening_subset_of_forall_norm_le {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ι → E → F} {s U : Set E} {r : ℝ} (hr₀ : 0 < r) (hU : thickening r s ⊆ U)
    (hfd : ∀ i, DifferentiableOn ℂ (f i) U) (hf : ∃ C, ∀ i, ∀ z ∈ U, ‖f i z‖ ≤ C) :
    UniformEquicontinuousOn f s := by
  have hsU : s ⊆ U := (self_subset_thickening hr₀ _).trans hU
  rw [(uniformity_basis_dist.inf_principal _).uniformEquicontinuousOn_iff uniformity_basis_dist_le]
  intro ε hε
  rcases hf with ⟨C, hC⟩
  rcases exists_pos_mul_lt hε (2 * C / r) with ⟨δ, hδ₀, hδ⟩
  use min δ r, by positivity
  simp only [mem_ofPred, mem_inter_iff, prodMk_mem_set_prod_eq]
  rintro x y ⟨hdist, hx, hy⟩ i
  rw [lt_min_iff] at hdist
  rw [thickening_eq_biUnion_ball, iUnion₂_subset_iff] at hU
  calc
    dist (f i x) (f i y) ≤ (2 * C / r) * dist x y := by
      apply dist_le_div_mul_dist_of_mapsTo_ball
      · exact (hfd i).mono (hU _ hy)
      · intro z hz
        rw [mem_closedBall, two_mul]
        exact dist_le_norm_add_norm _ _ |>.trans <|
          add_le_add (hC _ _ <| hU y hy hz) (hC _ _ <| hsU hy)
      · exact hdist.2
    _ ≤ _ := by
      grw [hdist.1]
      · exact hδ.le
      · have := (norm_nonneg _).trans (hC i x (hsU hx))
        positivity

theorem equicontinuousAt_of_forall_norm_le {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ι → E → F} {U : Set E} {x : E} (hU : U ∈ 𝓝 x)
    (hfd : ∀ i, DifferentiableOn ℂ (f i) U) (hf : ∃ C, ∀ i, ∀ z ∈ U, ‖f i z‖ ≤ C) :
    EquicontinuousAt f x := by
  rcases nhds_basis_ball.mem_iff.mp hU with ⟨r, hr₀, hr⟩
  have : thickening (r / 2) (ball x (r / 2)) ⊆ U := by
    grw [Metric.thickening_ball]
    rwa [add_halves]
  have := uniformEquicontinuousOn_of_thickening_subset_of_forall_norm_le (by positivity) this
    hfd hf |>.equicontinuousOn x (by simpa)
  rwa [EquicontinuousWithinAt, nhdsWithin_eq_nhds.mpr (ball_mem_nhds _ (by positivity))] at this

open scoped UniformConvergence in
theorem exists_bijOn_unitBall_map_eq_zero {U : Set ℂ} (hUo : IsOpen U) (hUc : IsSimplyConnected U)
    (hU : U ≠ univ) {x₀ : ℂ} (hx₀ : x₀ ∈ U) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ BijOn f U (ball 0 1) ∧ f x₀ = 0 := by
  set 𝔖 : Set (Set ℂ) := {K | K ⊆ U ∧ IsCompact K}
  have h𝔖K : ∀ K ∈ 𝔖, IsCompact K := fun _ ↦ And.right
  have hcnt : (𝓤 (ℂ →ᵤ[𝔖] ℂ)).IsCountablyGenerated := by
    have := hUo.locallyCompactSpace
    have : SigmaCompactSpace U := sigmaCompactSpace_of_locallyCompact_secondCountable
    set φ : CompactExhaustion U := default
    apply UniformOnFun.isCountablyGenerated_uniformity (t := fun n ↦ (↑) '' φ n)
    · intro n
      exact ⟨image_val_subset, φ.isCompact n |>.image continuous_subtype_val⟩
    · exact monotone_image.comp φ.subset
    · rintro K ⟨hKU, hKc⟩
      lift K to Set U using hKU
      rw [← Subtype.isCompact_iff] at hKc
      exact (φ.exists_superset_of_isCompact hKc).imp fun n hn ↦ by gcongr
  set F : (ℂ →ᵤ[𝔖] ℂ) → (ℂ → ℂ) := fun f ↦ UniformOnFun.toFun _ f
  have hF : ∀ {f : ℂ →ᵤ[𝔖] ℂ} {s}, TendstoLocallyUniformlyOn F (F f) (𝓝[s] f) U := by
    intro f s
    have : Tendsto id (𝓝[s] f) (𝓝 f) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa [tendstoLocallyUniformlyOn_iff_forall_isCompact hUo,
      UniformOnFun.tendsto_iff_tendstoUniformlyOn, 𝔖] using this
  set s : Set (ℂ →ᵤ[𝔖] ℂ) :=
    {f : ℂ →ᵤ[𝔖] ℂ |
      MapsTo (F f) U (ball 0 1) ∧
      InjOn (F f) U ∧
      DifferentiableOn ℂ (F f) U ∧
      deriv (F f) x₀ ≠ 0 ∧
      F f x₀ = 0}
  have hsd : ∀ f ∈ s, DifferentiableOn ℂ (F f) U := fun f hf ↦ hf.2.2.1
  have hs_ne : s.Nonempty := by
    rcases exists_map_unitDisc_injOn_deriv_ne_zero₀ hUo hUc hU x₀ with ⟨f, hf₀, hf_inj, hfd⟩
    exact ⟨UniformOnFun.ofFun 𝔖 (f ·), fun x hx ↦ (f x).2,
      by simpa [F, InjOn] using hf_inj, fun z hz ↦
        differentiableAt_of_deriv_ne_zero (hfd z hz) |>.differentiableWithinAt,
      hfd x₀ hx₀, by simp [F, hf₀]⟩
  have hcmpct := ArzelaAscoli.isCompact_closure_of_isClosedEmbedding h𝔖K (α := ℂ) (s := s) (F := F)
    .id ?eqcont ?bdd
  case eqcont =>
    rintro K ⟨hKU, -⟩ z hz
    refine equicontinuousAt_of_forall_norm_le (hUo.mem_nhds <| hKU hz) (fun i ↦ hsd _ i.2)
      ⟨1, fun i z hz ↦ le_of_lt ?_⟩ |>.equicontinuousWithinAt _
    simpa using i.2.1 hz
  case bdd =>
    intro K hK x hx
    exact ⟨closedBall 0 1, isCompact_closedBall _ _, fun i hi ↦
      ball_subset_closedBall <| hi.1 (hK.1 hx)⟩
  have hcl : closure s ⊆
      {f | MapsTo (F f) U (ball 0 1) ∧
           ((∃ C, EqOn (F f) (const ℂ C) U) ∨ InjOn (F f) U) ∧
           DifferentiableOn ℂ (F f) U ∧
           F f x₀ = 0} := by
    intro f hf
    rw [mem_closure_iff_nhdsWithin_neBot] at hf
    have htendsto : TendstoLocallyUniformlyOn F (F f) (𝓝[s] f) U := hF
    have hdf : DifferentiableOn ℂ (F f) U := htendsto.differentiableOn
      (eventually_mem_nhdsWithin.mono hsd) hUo
    have hf_le : ∀ z ∈ U, ‖F f z‖ ≤ 1 := by
      intro z hz
      refine le_of_tendsto (htendsto.tendsto_at hz).norm <| eventually_mem_nhdsWithin.mono ?_
      intro g hg
      apply le_of_lt
      simpa using hg.1 hz
    have hfx₀ : F f x₀ = 0 := by
      refine tendsto_nhds_unique (htendsto.tendsto_at hx₀) ?_
      refine tendsto_const_nhds.congr' <| eventually_mem_nhdsWithin.mono fun g hg ↦ ?_
      exact hg.2.2.2.2.symm
    refine ⟨?_, ?_, hdf, hfx₀⟩
    · by_contra hf_ball
      obtain ⟨z, hzU, hz⟩ : ∃ z ∈ U, 1 ≤ ‖F f z‖ := by simpa [MapsTo] using hf_ball
      have : IsMaxOn (‖F f ·‖) U z := by
        intro y hy
        simpa using (hf_le y hy).trans hz
      have : F f x₀ = F f z := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        hUc.isPathConnected.isConnected.isPreconnected hUo hdf hzU this hx₀
      norm_num [← this, hfx₀] at hz
    · exact eqOn_const_or_injOn_of_tendstoLocallyUniformlyOn hUo
        hUc.isPathConnected.isConnected.isPreconnected
        (eventually_mem_nhdsWithin.mono fun g (hg : g ∈ s) ↦ hg.2.1)
        (eventually_mem_nhdsWithin.mono hsd)
        htendsto
  have hcont : ContinuousOn (fun f ↦ ‖deriv (F f) x₀‖) (closure s) := by
    refine .mono (.norm fun f hf ↦ ?_) hcl
    refine TendstoLocallyUniformlyOn.tendsto_at (.deriv hF ?_ hUo) hx₀
    refine eventually_mem_nhdsWithin.mono fun g hg ↦ ?_
    exact hg.2.2.1
  rcases hcmpct.exists_isMaxOn hs_ne.closure hcont with ⟨f₀, hf₀_mem, hf₀_max⟩
  have hdf₀_x₀ : 0 < ‖deriv (F f₀) x₀‖ := by
    rcases hs_ne with ⟨f', hf'⟩
    refine lt_of_lt_of_le ?_ (hf₀_max <| subset_closure hf')
    simpa using hf'.2.2.2.1
  rcases hcl hf₀_mem with ⟨hf₀_mapsTo, hf₀_inj, hf₀_diff, hf₀_x₀⟩
  replace hf₀_inj : InjOn (F f₀) U := by
    refine hf₀_inj.resolve_left ?_
    rintro ⟨C, hC⟩
    rw [hC.eventuallyEq_of_mem (hUo.mem_nhds hx₀) |>.deriv_eq] at hdf₀_x₀
    unfold const at hdf₀_x₀
    simp at hdf₀_x₀
  refine ⟨F f₀, hf₀_diff, ⟨hf₀_mapsTo, hf₀_inj, ?_⟩, hf₀_x₀⟩
  by_contra! hsurj
  clear hf₀_mem hdf₀_x₀
  rw [isMaxOn_iff] at hf₀_max
  wlog hf₀_lt : ∀ z, ‖F f₀ z‖ < 1 generalizing f₀
  · classical
    apply this (UniformOnFun.ofFun _ <| U.indicator (F f₀))
    · have : deriv (U.indicator (F f₀)) x₀ = deriv (F f₀) x₀ :=
        U.eqOn_indicator.eventuallyEq_of_mem (hUo.mem_nhds hx₀) |>.deriv_eq
      simpa [this, F] using hf₀_max
    · simpa [F, U.eqOn_indicator.mapsTo_iff]
    · simpa [F, differentiableOn_congr U.eqOn_indicator]
    · simp [F, hf₀_x₀]
    · simpa [F, U.eqOn_indicator.injOn_iff]
    · simpa [F, U.eqOn_indicator.surjOn_iff]
    · intro z
      by_cases hz : z ∈ U <;> simp [F, hz, mem_ball_zero_iff.mp (hf₀_mapsTo _)]
  lift F f₀ to ℂ → UnitDisc using hf₀_lt with f hf
  replace hsurj : ¬SurjOn f U univ := by
    simpa [SurjOn, eq_univ_iff_forall, subset_def, UnitDisc.exists, ← UnitDisc.coe_inj] using hsurj
  rcases exist_map_unitDisc_injOn_norm_deriv_gt hUo hUc hU hx₀ hf₀_diff (by simpa using hf₀_x₀)
    (by simpa [InjOn] using hf₀_inj) hsurj with ⟨g, hg₀, hg_inj, hdg, hg_lt⟩
  refine hf₀_max (UniformOnFun.ofFun _ (g · : ℂ → ℂ)) (subset_closure ?_) |>.not_gt hg_lt
  refine ⟨fun z _ ↦ (g z).2, by simpa [F, InjOn] using hg_inj, hdg, ?_, by simpa [F] using hg₀⟩
  rw [← norm_pos_iff]
  exact (norm_nonneg _).trans_lt hg_lt

end Complex
end
-- ====== end DifferentialGeometry/External/RiemannMapping/RiemannMapExtremal.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/RiemannMapping/Onto.lean ======
section


section

noncomputable section

open Set Metric
open scoped Topology

namespace Complex

theorem riemann_mapping
    {U : Set ℂ} (hU : IsOpen U) (hsc : IsSimplyConnected U) (hproper : U ≠ univ)
    {p : ℂ} (hp : p ∈ U) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, e.source = U ∧ e.target = ball 0 1 ∧ e p = 0 ∧
      DifferentiableOn ℂ e U ∧ DifferentiableOn ℂ e.symm (ball 0 1) ∧
      (∀ z ∈ U, deriv e z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, deriv e.symm z ≠ 0) := by
  obtain ⟨f, hf, hbij, hfp⟩ := exists_bijOn_unitBall_map_eq_zero hU hsc hproper hp
  obtain ⟨e, hes, het, heq, he, hei⟩ :=
    exists_openPartialHomeomorph_of_differentiableOn_of_bijOn hU hf hbij
  refine ⟨e, hes, het, (heq p).trans hfp, hes ▸ he, het ▸ hei, ?_, ?_⟩
  · intro z hz
    exact deriv_ne_zero_of_differentiableOn_of_injOn hU (hes ▸ he)
      (hes ▸ e.injOn) hz
  · intro z hz
    exact deriv_ne_zero_of_differentiableOn_of_injOn isOpen_ball (het ▸ hei)
      (het ▸ e.symm.injOn) hz

theorem exists_biholomorphic_map_to_unit_disk
    {U : Set ℂ} (hU : IsOpen U) (hsc : IsSimplyConnected U) (hproper : U ≠ univ) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, e.source = U ∧ e.target = ball 0 1 ∧
      DifferentiableOn ℂ e U ∧ DifferentiableOn ℂ e.symm (ball 0 1) ∧
      ∀ z ∈ U, deriv e z ≠ 0 := by
  obtain ⟨p, hp⟩ := hsc.nonempty
  obtain ⟨e, hes, het, _, he, hei, hne, _⟩ := riemann_mapping hU hsc hproper hp
  exact ⟨e, hes, het, he, hei, hne⟩

end Complex

end

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/RiemannMapping/Onto.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/RiemannMapping/DiskCoordinates.lean ======
section


section

noncomputable section
open Set Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_smooth_univalent_disk_image
    {R r : ℝ} (hR : 0 < R) (hr : R < r) {W : ℂ → ℂ} (hW : ContDiffOn ℝ ∞ W (Metric.ball (0 : ℂ) r))
    (hi : InjOn W (Metric.ball (0 : ℂ) r))
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) r, (fderiv ℝ W z).toLinearMap.det ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      e.source = Metric.ball (0 : ℂ) R ∧ e.target = W '' Metric.ball (0 : ℂ) R ∧
      (e : ℂ → ℂ) = W ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      Bornology.IsBounded e.target ∧ IsSimplyConnected e.target ∧ e.target ≠ univ := by
  have hsub : Metric.ball (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) r := Metric.ball_subset_ball hr.le
  obtain ⟨e, hes, het, heW, he, hei⟩ := exists_smooth_openPartialHomeomorph_of_injOn_det_ne_zero
    Metric.isOpen_ball (hW.mono hsub) (hi.mono hsub) (fun z hz => hd z (hsub hz))
  have hclsub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) r :=
    Metric.closedBall_subset_ball hr
  have hbounded : Bornology.IsBounded e.target := by
    rw [het]
    exact ((isCompact_closedBall (0 : ℂ) R).image_of_continuousOn
      (hW.continuousOn.mono hclsub)).isBounded.subset (image_mono Metric.ball_subset_closedBall)
  have hsc : IsSimplyConnected e.target := by
    let : ContractibleSpace e.source := by
      rw [hes]
      exact (convex_ball (0 : ℂ) R).contractibleSpace ⟨0, Metric.mem_ball_self hR⟩
    let : SimplyConnectedSpace e.source := inferInstance
    exact e.toHomeomorphSourceTarget.toHomotopyEquiv.symm.simplyConnectedSpace
  have hproper : e.target ≠ univ := by
    intro h
    obtain ⟨C, hC, hbound⟩ := hbounded.exists_pos_norm_le
    have hh := hbound ((C + 1 : ℝ) : ℂ) (h.symm ▸ mem_univ _)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ C + 1)] at hh
    linarith
  exact ⟨e, hes, het, heW, he, hei, hbounded, hsc, hproper⟩

theorem exists_riemann_map_on_univalent_disk_image
    {r : ℝ} (hr : 1 < r) {W : ℂ → ℂ} (hW : ContDiffOn ℝ ∞ W (Metric.ball (0 : ℂ) r))
    (hi : InjOn W (Metric.ball (0 : ℂ) r))
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) r, (fderiv ℝ W z).toLinearMap.det ≠ 0) :
    ∃ (e f : OpenPartialHomeomorph ℂ ℂ),
      e.source = Metric.ball (0 : ℂ) 1 ∧ e.target = W '' Metric.ball (0 : ℂ) 1 ∧
      (e : ℂ → ℂ) = W ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      f.source = e.target ∧ f.target = Metric.ball (0 : ℂ) 1 ∧ f (W 0) = 0 ∧
      DifferentiableOn ℂ f e.target ∧ DifferentiableOn ℂ f.symm (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ e.target, deriv f z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f.symm z ≠ 0 := by
  obtain ⟨e, hes, het, heW, he, hei, _, hsc, hproper⟩ :=
    exists_smooth_univalent_disk_image zero_lt_one hr hW hi hd
  have hp : W 0 ∈ e.target := by
    rw [het]
    exact mem_image_of_mem W (Metric.mem_ball_self zero_lt_one)
  obtain ⟨f, hfs, hft, hfp, hf, hfi, hfd, hfid⟩ :=
    Complex.riemann_mapping e.open_target hsc hproper hp
  exact ⟨e, f, hes, het, heW, he, hei, hfs, hft, hfp, hf, hfi, hfd, hfid⟩


theorem exists_buffered_univalent_disk_riemann_map
    {r : ℝ} (hr : 1 < r) {W : ℂ → ℂ} (hW : ContDiffOn ℝ ∞ W (Metric.ball (0 : ℂ) r))
    (hi : InjOn W (Metric.ball (0 : ℂ) r))
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) r, (fderiv ℝ W z).toLinearMap.det ≠ 0) :
    ∃ (e f : OpenPartialHomeomorph ℂ ℂ),
      e.source = Metric.ball (0 : ℂ) r ∧ e.target = W '' Metric.ball (0 : ℂ) r ∧
      (e : ℂ → ℂ) = W ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      f.source = W '' Metric.ball (0 : ℂ) 1 ∧ f.target = Metric.ball (0 : ℂ) 1 ∧ f (W 0) = 0 ∧
      DifferentiableOn ℂ f (W '' Metric.ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ f.symm (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ W '' Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f.symm z ≠ 0 := by
  obtain ⟨e, hes, het, heW, he, hei⟩ :=
    exists_smooth_openPartialHomeomorph_of_injOn_det_ne_zero Metric.isOpen_ball hW hi hd
  obtain ⟨e₁, f, _, hU, _, _, _, hfs, hft, hf0, hf, hfi, hfd, hfid⟩ :=
    exists_riemann_map_on_univalent_disk_image hr hW hi hd
  rw [hU] at hfs hf hfd
  exact ⟨e, f, hes, het, heW, he, hei, hfs, hft, hf0, hf, hfi, hfd, hfid⟩

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_normalized_smooth_disk_coordinate
    {r : ℝ} (hr : 1 < r) {W : ℂ → ℂ} (hW : ContDiffOn ℝ ∞ W (Metric.ball (0 : ℂ) r))
    (hi : InjOn W (Metric.ball (0 : ℂ) r))
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) r, (fderiv ℝ W z).toLinearMap.det ≠ 0) :
    ∃ (e f ψ : OpenPartialHomeomorph ℂ ℂ),
      e.source = Metric.ball (0 : ℂ) r ∧ e.target = W '' Metric.ball (0 : ℂ) r ∧
      (e : ℂ → ℂ) = W ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      f.source = W '' Metric.ball (0 : ℂ) 1 ∧ f.target = Metric.ball (0 : ℂ) 1 ∧ f (W 0) = 0 ∧
      DifferentiableOn ℂ f f.source ∧ DifferentiableOn ℂ f.symm f.target ∧
      (∀ z ∈ f.source, deriv f z ≠ 0) ∧
      ψ.source = Metric.ball (0 : ℂ) 1 ∧ ψ.target = Metric.ball (0 : ℂ) 1 ∧
      ψ 0 = 0 ∧ ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      (∀ z, ψ z = f (W z)) ∧ ∀ z, ψ.symm z = e.symm (f.symm z) := by
  obtain ⟨e, f, hes, het, heW, he, hei, hfs, hft, hf0, hf, hfi, hfd, _⟩ :=
    exists_buffered_univalent_disk_riemann_map hr hW hi hd
  let e₁ := e.restrOpen (Metric.ball (0 : ℂ) 1) Metric.isOpen_ball
  have he₁s : e₁.source = Metric.ball (0 : ℂ) 1 := by
    change e.source ∩ Metric.ball (0 : ℂ) 1 = _
    rw [hes, inter_eq_right.mpr (Metric.ball_subset_ball hr.le)]
  have he₁t : e₁.target = W '' Metric.ball (0 : ℂ) 1 := by
    rw [← e₁.image_source_eq_target, he₁s]
    exact congrArg (fun k : ℂ → ℂ => k '' Metric.ball (0 : ℂ) 1) heW
  let ψ := e₁.trans' f (he₁t.trans hfs.symm)
  have hψs : ψ.source = Metric.ball (0 : ℂ) 1 := he₁s
  have hψt : ψ.target = Metric.ball (0 : ℂ) 1 := hft
  have hfR : ContDiffOn ℝ ∞ f f.source :=
    (hf.contDiffOn (hfs ▸ f.open_source)).restrict_scalars ℝ |>.mono (by rw [hfs])
  have hfiR : ContDiffOn ℝ ∞ f.symm f.target :=
    (hfi.contDiffOn Metric.isOpen_ball).restrict_scalars ℝ |>.mono (by rw [hft])
  have he₁ : ContDiffOn ℝ ∞ e₁ e₁.source := he.mono (fun z hz => hz.1)
  have he₁i : ContDiffOn ℝ ∞ e₁.symm e₁.target := hei.mono (fun z hz => hz.1)
  have hψ : ContDiffOn ℝ ∞ ψ ψ.source :=
    hfR.comp he₁ (fun z hz => (he₁t.trans hfs.symm) ▸ e₁.map_source hz)
  have hψi : ContDiffOn ℝ ∞ ψ.symm ψ.target :=
    he₁i.comp hfiR (fun z hz => (hfs.trans he₁t.symm) ▸ f.map_target hz)
  have hψ0 : ψ 0 = 0 := by change f (e 0) = 0; rw [heW]; exact hf0
  exact ⟨e, f, ψ, hes, het, heW, he, hei, hfs, hft, hf0,
    hfs.symm ▸ hf, hft.symm ▸ hfi, hfs.symm ▸ hfd, hψs, hψt, hψ0, hψ, hψi,
    fun z => by change f (e z) = _; rw [heW], fun _ => rfl⟩

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/RiemannMapping/DiskCoordinates.lean ======
