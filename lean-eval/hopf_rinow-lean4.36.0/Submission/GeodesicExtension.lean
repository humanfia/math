import ChallengeDeps
import Submission.NormalNeighborhood
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime

open Bundle Filter Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace Submission.GeodesicExtension

lemma restrictedGeodesic_locallyLipschitzOn
    {M : Type*} [EMetricSpace M] {γ : ℝ → M} {a b : ℝ} {c : NNReal}
    (hlocal : ∀ t₀ ∈ Ioo a b, ∃ δ > (0 : ℝ),
      ∀ s t : ℝ,
        s ∈ Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) →
        t ∈ Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) →
        edist (γ s) (γ t) = (c : ENNReal) * ENNReal.ofReal |t - s|) :
    LocallyLipschitzOn (Ioo a b) γ := by
  intro t₀ ht₀
  obtain ⟨δ, hδ, hlocal⟩ := hlocal t₀ ht₀
  let U := Ioo (max a (t₀ - δ)) (min b (t₀ + δ))
  have ht₀U : t₀ ∈ U := by
    constructor
    · exact max_lt ht₀.1 (by linarith)
    · exact lt_min ht₀.2 (by linarith)
  refine ⟨c, U, mem_nhdsWithin_of_mem_nhds
    (isOpen_Ioo.mem_nhds ht₀U), ?_⟩
  intro s hs t ht
  rw [hlocal s t hs ht, edist_dist, Real.dist_eq, abs_sub_comm]

lemma restrictedGeodesic_continuousOn
    {M : Type*} [EMetricSpace M] {γ : ℝ → M} {a b : ℝ} {c : NNReal}
    (hlocal : ∀ t₀ ∈ Ioo a b, ∃ δ > (0 : ℝ),
      ∀ s t : ℝ,
        s ∈ Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) →
        t ∈ Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) →
        edist (γ s) (γ t) = (c : ENNReal) * ENNReal.ofReal |t - s|) :
    ContinuousOn γ (Ioo a b) :=
  (restrictedGeodesic_locallyLipschitzOn hlocal).continuousOn

set_option maxHeartbeats 2000000 in
theorem edist_le_speed_mul
    {M : Type*} [EMetricSpace M] {γ : ℝ → M} {a b : ℝ} {c : NNReal}
    (hlocal : ∀ t₀ ∈ Ioo a b, ∃ δ > (0 : ℝ),
      ∀ s t : ℝ,
        s ∈ Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) →
        t ∈ Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) →
        edist (γ s) (γ t) = (c : ENNReal) * ENNReal.ofReal |t - s|)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    edist (γ s) (γ t) ≤ (c : ENNReal) * ENNReal.ofReal |t - s| := by
  wlog hst : s ≤ t generalizing s t
  · rw [edist_comm, abs_sub_comm]
    exact this ht hs (le_of_not_ge hst)
  have hIcc : Icc s t ⊆ Ioo a b := fun u hu =>
    ⟨hs.1.trans_le hu.1, hu.2.trans_lt ht.2⟩
  have hγContinuous : ContinuousOn γ (Icc s t) :=
    (restrictedGeodesic_continuousOn hlocal).mono hIcc
  let S : Set ℝ := {u | u ∈ Icc s t ∧
    edist (γ s) (γ u) ≤ (c : ENNReal) * ENNReal.ofReal (u - s)}
  have hSclosed : IsClosed S := by
    have hleft : ContinuousOn (fun u => edist (γ s) (γ u)) (Icc s t) :=
      continuous_edist.continuousOn.comp
        (continuousOn_const.prodMk hγContinuous) (fun _ _ => Set.mem_univ _)
    have hright : ContinuousOn (fun u =>
        (c : ENNReal) * ENNReal.ofReal (u - s)) (Icc s t) :=
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (ENNReal.continuous_ofReal.comp
          (continuous_id.sub continuous_const))).continuousOn
    exact isClosed_Icc.isClosed_le hleft hright
  have hsS : s ∈ S := by
    refine ⟨⟨le_rfl, hst⟩, ?_⟩
    simp
  have hSbounded : BddAbove S := ⟨t, fun _ hu => hu.1.2⟩
  let r := sSup S
  have hrS : r ∈ S := hSclosed.csSup_mem ⟨s, hsS⟩ hSbounded
  have hrt : r ≤ t := hrS.1.2
  have hsr : s ≤ r := hrS.1.1
  have hrEq : r = t := by
    by_contra hne
    have hrt' : r < t := lt_of_le_of_ne hrt hne
    have hrInterior : r ∈ Ioo a b := hIcc hrS.1
    obtain ⟨δ, hδ, hlocalr⟩ := hlocal r hrInterior
    let u := min t (r + δ / 2)
    have hru : r < u := by
      dsimp only [u]
      exact lt_min hrt' (by linarith)
    have hut : u ≤ t := min_le_left _ _
    have huIcc : u ∈ Icc s t := ⟨hsr.trans hru.le, hut⟩
    have hrU : r ∈ Ioo (max a (r - δ)) (min b (r + δ)) := by
      constructor
      · exact max_lt hrInterior.1 (by linarith)
      · exact lt_min hrInterior.2 (by linarith)
    have huU : u ∈ Ioo (max a (r - δ)) (min b (r + δ)) := by
      constructor
      · exact lt_of_lt_of_le hrU.1 hru.le
      · apply lt_min
        · exact huIcc.2.trans_lt ht.2
        · exact (min_le_right t (r + δ / 2)).trans_lt (by linarith)
    have hstep := hlocalr r u hrU huU
    have huBound : edist (γ s) (γ u) ≤
        (c : ENNReal) * ENNReal.ofReal (u - s) := by
      calc
        edist (γ s) (γ u) ≤ edist (γ s) (γ r) + edist (γ r) (γ u) :=
          edist_triangle _ _ _
        _ ≤ (c : ENNReal) * ENNReal.ofReal (r - s) +
            (c : ENNReal) * ENNReal.ofReal (u - r) := by
          exact add_le_add hrS.2 (by
            simpa [abs_of_pos (sub_pos.mpr hru)] using hstep.le)
        _ = (c : ENNReal) * ENNReal.ofReal (u - s) := by
          rw [← mul_add, ← ENNReal.ofReal_add (sub_nonneg.mpr hsr)
            (sub_nonneg.mpr hru.le)]
          congr 2
          ring
    have huS : u ∈ S := ⟨huIcc, huBound⟩
    exact (not_le_of_gt hru) (le_csSup hSbounded huS)
  rw [hrEq] at hrS
  simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using hrS.2

theorem restrictedGeodesic_lipschitzOnWith
    {M : Type*} [EMetricSpace M] {γ : ℝ → M} {a b : ℝ} {c : NNReal}
    (hlocal : ∀ t₀ ∈ Ioo a b, ∃ δ > (0 : ℝ),
      ∀ s t : ℝ,
        s ∈ Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) →
        t ∈ Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) →
        edist (γ s) (γ t) = (c : ENNReal) * ENNReal.ofReal |t - s|) :
    LipschitzOnWith c γ (Ioo a b) := by
  intro s hs t ht
  rw [edist_dist, Real.dist_eq]
  simpa only [abs_sub_comm] using edist_le_speed_mul hlocal hs ht

theorem endpoint_base_cauchy
    {M : Type*} [EMetricSpace M] {γ : ℝ → M} {a b : ℝ} {c : NNReal}
    (hlocal : ∀ t₀ ∈ Ioo a b, ∃ δ > (0 : ℝ),
      ∀ s t : ℝ,
        s ∈ Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) →
        t ∈ Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) →
        edist (γ s) (γ t) = (c : ENNReal) * ENNReal.ofReal |t - s|)
    {u : ℕ → ℝ} (hu : CauchySeq u) (hmem : ∀ n, u n ∈ Ioo a b) :
    CauchySeq (γ ∘ u) := by
  change Cauchy (Filter.map (γ ∘ u) atTop)
  change Cauchy (Filter.map γ (Filter.map u atTop))
  apply hu.map_of_le
    (restrictedGeodesic_lipschitzOnWith hlocal).uniformContinuousOn
  rw [Filter.map_le_iff_le_comap, Filter.comap_principal, le_principal_iff]
  exact Filter.Eventually.of_forall hmem

set_option maxHeartbeats 1000000 in
theorem endpoint_base_limit
    {M : Type*} [EMetricSpace M] [CompleteSpace M]
    {γ : ℝ → M} {a b : ℝ} (hab : a < b) {c : NNReal}
    (hlocal : ∀ t₀ ∈ Ioo a b, ∃ δ > (0 : ℝ),
      ∀ s t : ℝ,
        s ∈ Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) →
        t ∈ Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) →
        edist (γ s) (γ t) = (c : ENNReal) * ENNReal.ofReal |t - s|) :
    ∃ extension : Icc a b → M,
      UniformContinuous extension ∧
      LipschitzWith c extension ∧
      ∀ t (ht : t ∈ Ioo a b), extension ⟨t, ht.1.le, ht.2.le⟩ = γ t := by
  let D : Set (Icc a b) := {t | (t : ℝ) ∈ Ioo a b}
  have hDdense : Dense D := by
    rw [Subtype.dense_iff]
    have himage : Subtype.val '' D = Ioo a b := by
      ext t
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact hu
      · intro ht
        exact ⟨⟨t, ht.1.le, ht.2.le⟩, ht, rfl⟩
    rw [himage, closure_Ioo hab.ne]
  let f : D → M := fun t => γ t.1.1
  have hfLipschitz : LipschitzWith c f := by
    intro s t
    have hbound := restrictedGeodesic_lipschitzOnWith hlocal s.2 t.2
    simpa only [f, edist_dist, Real.dist_eq, Subtype.dist_eq] using hbound
  let extension : Icc a b → M := hDdense.extend f
  refine ⟨extension, hDdense.uniformContinuous_extend hfLipschitz.uniformContinuous,
    hDdense.lipschitzWith_extend hfLipschitz, ?_⟩
  intro t ht
  let point : D := ⟨⟨t, ht.1.le, ht.2.le⟩, ht⟩
  change hDdense.extend f point.1 = γ t
  rw [hDdense.extend_of_ind hfLipschitz.uniformContinuous point]

lemma mfderiv_proj_geodesicSpray
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (z : TangentBundle I M) :
    mfderiv I.tangent I (fun w : TangentBundle I M => w.1) z
      (GeodesicODE.geodesicSpray I M z) = z.2 := by
  change (mfderiv I.tangent I (fun w : TangentBundle I M => w.1) z :
      (E × E) →L[ℝ] E) (show E × E from GeodesicODE.geodesicSpray I M z) =
    (show E from z.2)
  have hprojMD : MDifferentiableAt I.tangent I
      (fun w : TangentBundle I M => w.1) z :=
    (Bundle.contMDiffAt_proj (n := 1) (fun x : M => TangentSpace I x)).mdifferentiableAt
      one_ne_zero
  rw [hprojMD.mfderiv]
  simp only [writtenInExtChartAt]
  rw [I.tangent.range_eq_univ, fderivWithin_univ]
  have hcenter : extChartAt I.tangent z z ∈ (extChartAt I.tangent z).target :=
    (extChartAt I.tangent z).map_source (mem_extChartAt_source z)
  have heq : (extChartAt I z.1 ∘ (fun w : TangentBundle I M => w.1) ∘
      (extChartAt I.tangent z).symm) =ᶠ[𝓝 (extChartAt I.tangent z z)]
      (fun y : E × E => y.1) := by
    filter_upwards [(isOpen_extChartAt_target z).mem_nhds hcenter] with y hy
    have hinv := (extChartAt I.tangent z).right_inv hy
    rw [GeodesicODE.extChartAt_tangent_apply] at hinv
    exact congrArg Prod.fst hinv
  rw [Filter.EventuallyEq.fderiv_eq heq, fderiv_fst]
  change (GeodesicODE.geodesicSpray I M z).1 = z.2
  rfl

set_option pp.universes false in
lemma projectedSpray_hasMFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {lift : ℝ → TangentBundle I M} {s : Set ℝ} {t : ℝ}
    (hs : IsOpen s) (ht : t ∈ s)
    (hlift : IsMIntegralCurveOn lift (GeodesicODE.geodesicSpray I M) s) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u => (lift u).1) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (lift t).2) := by
  have hcurve := (hlift t ht).hasMFDerivAt (hs.mem_nhds ht)
  have hprojMD : MDifferentiableAt I.tangent I
      (fun z : TangentBundle I M => z.1) (lift t) :=
    (Bundle.contMDiffAt_proj (n := 1) (fun x : M => TangentSpace I x)).mdifferentiableAt
      one_ne_zero
  have hcomp := hprojMD.hasMFDerivAt.comp t hcurve
  have hderiv : (mfderiv I.tangent I (fun z : TangentBundle I M => z.1) (lift t)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (GeodesicODE.geodesicSpray I M (lift t))) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (lift t).2 := by
    apply ContinuousLinearMap.ext
    intro scalar
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      map_smul, mfderiv_proj_geodesicSpray, ContinuousLinearMap.smulRight_apply]
  have hcomp' := hcomp.congr_mfderiv hderiv
  change HasMFDerivAt 𝓘(ℝ, ℝ) I
    ((fun z : TangentBundle I M => z.1) ∘ lift) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (lift t).2)
  exact hcomp'

lemma sprayLifts_eq_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {γ : ℝ → M} {lift₁ lift₂ : ℝ → TangentBundle I M}
    {s₁ s₂ : Set ℝ} {t : ℝ}
    (hs₁ : IsOpen s₁) (hs₂ : IsOpen s₂) (ht₁ : t ∈ s₁) (ht₂ : t ∈ s₂)
    (hlift₁ : IsMIntegralCurveOn lift₁ (GeodesicODE.geodesicSpray I M) s₁)
    (hlift₂ : IsMIntegralCurveOn lift₂ (GeodesicODE.geodesicSpray I M) s₂)
    (hproj₁ : ∀ u ∈ s₁, (lift₁ u).1 = γ u)
    (hproj₂ : ∀ u ∈ s₂, (lift₂ u).1 = γ u) :
    lift₁ t = lift₂ t := by
  have hderiv₁ := projectedSpray_hasMFDerivAt hs₁ ht₁ hlift₁
  have hderiv₂ := projectedSpray_hasMFDerivAt hs₂ ht₂ hlift₂
  have heq₁ : γ =ᶠ[𝓝 t] (fun u => (lift₁ u).1) := by
    filter_upwards [hs₁.mem_nhds ht₁] with u hu
    exact (hproj₁ u hu).symm
  have heq₂ : γ =ᶠ[𝓝 t] (fun u => (lift₂ u).1) := by
    filter_upwards [hs₂.mem_nhds ht₂] with u hu
    exact (hproj₂ u hu).symm
  have hγderiv₁ := hderiv₁.congr_of_eventuallyEq heq₁
  have hγderiv₂ := hderiv₂.congr_of_eventuallyEq heq₂
  have hmaps := hasMFDerivAt_unique hγderiv₁ hγderiv₂
  have hvelocity : (lift₁ t).2 = (lift₂ t).2 := by
    rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
      ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] at hmaps
    have h : (1 : ℝ) • ((lift₁ t).2 : E) = (1 : ℝ) • ((lift₂ t).2 : E) :=
      congrArg (fun f => f (1 : ℝ)) hmaps
    simpa only [one_smul] using h
  apply TotalSpace.ext
  · exact (hproj₁ t ht₁).trans (hproj₂ t ht₂).symm
  · exact heq_iff_eq.2 hvelocity


end Submission.GeodesicExtension


namespace Submission.NormalNeighborhood

set_option maxHeartbeats 4000000 in
theorem restrictedGeodesic_hasLocalLift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RegularSpace M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {γ : ℝ → M} {a b : ℝ} {c : NNReal}
    (hlocal : ∀ t₀ ∈ Ioo a b, ∃ δ > (0 : ℝ),
      ∀ s t : ℝ,
        s ∈ Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) →
        t ∈ Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) →
        edist (γ s) (γ t) = (c : ENNReal) * ENNReal.ofReal |t - s|)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (hc : 0 < (c : ℝ)) :
    ∃ d > (0 : ℝ), ∃ lift : ℝ → TangentBundle I M,
      Ioo (t₀ - d) (t₀ + d) ⊆ Ioo a b ∧
      IsMIntegralCurveOn lift (GeodesicODE.geodesicSpray I M) (Ioo (t₀ - d) (t₀ + d)) ∧
      ∀ t ∈ Ioo (t₀ - d) (t₀ + d), (lift t).1 = γ t := by
  let p := γ t₀
  obtain ⟨package⟩ := totallyNormal_manifold_local_equiv_two I M p
  obtain ⟨radius, hradius, hinner, hidentify⟩ := metricGeodesic_local_radial package
  obtain ⟨δ, hδ, hlocal₀⟩ := hlocal t₀ ht₀
  have hcontinuousAt : ContinuousAt γ t₀ :=
    (Submission.GeodesicExtension.restrictedGeodesic_continuousOn hlocal).continuousAt
      (isOpen_Ioo.mem_nhds ht₀)
  let V : Set M := (extChartAt I p).source ∩
    extChartAt I p ⁻¹' ball package.coordinatePackage.center radius
  have hpV : p ∈ V := by
    constructor
    · exact mem_extChartAt_source p
    · rw [mem_preimage, package.coordinatePackage.center_eq]
      exact mem_ball_self hradius
  have hVopen : IsOpen V := isOpen_extChartAt_preimage' p isOpen_ball
  have hpreimage : γ ⁻¹' V ∈ 𝓝 t₀ :=
    hcontinuousAt.preimage_mem_nhds (hVopen.mem_nhds hpV)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpreimage
  let d := min (ε / 2) (min (δ / 2)
    (min ((t₀ - a) / 2) ((b - t₀) / 2)))
  have hd : 0 < d := by
    dsimp only [d]
    exact lt_min (half_pos hε) (lt_min (half_pos hδ)
      (lt_min (half_pos (sub_pos.mpr ht₀.1)) (half_pos (sub_pos.mpr ht₀.2))))
  let l := t₀ - d
  let r := t₀ + d
  have hlr : l < r := by dsimp only [l, r]; linarith
  have hlocalMem {t : ℝ} (ht : t ∈ Icc l r) :
      t ∈ Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) := by
    have hdε : d ≤ ε / 2 := min_le_left _ _
    have hdδ : d ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hda : d ≤ (t₀ - a) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hdb : d ≤ (b - t₀) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    constructor
    · apply max_lt
      · dsimp only [l, r] at ht
        linarith [ht.1, hda, hd, ht₀.1]
      · dsimp only [l, r] at ht
        linarith [ht.1, hdδ, hd, hδ]
    · apply lt_min
      · dsimp only [l, r] at ht
        linarith [ht.2, hdb, hd, ht₀.2]
      · dsimp only [l, r] at ht
        linarith [ht.2, hdδ, hd, hδ]
  have hchart {t : ℝ} (ht : t ∈ Icc l r) : γ t ∈ V := by
    apply hball
    rw [mem_ball, Real.dist_eq]
    have habs : |t - t₀| ≤ d := by
      rw [abs_le]
      dsimp only [l, r] at ht
      constructor <;> linarith [ht.1, ht.2]
    exact habs.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  have hdist : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r,
      Manifold.riemannianEDist I (γ s) (γ t) =
        ENNReal.ofReal (|t - s| * (c : ℝ)) := by
    intro s hs t ht
    rw [← IsRiemannianManifold.out (I := I) (γ s) (γ t),
      hlocal₀ s t (hlocalMem hs) (hlocalMem ht),
      ENNReal.ofReal_mul (abs_nonneg _), ENNReal.coe_nnreal_eq]
    exact mul_comm _ _
  have hformula := hidentify γ l r (c : ℝ) hlr hc
    (fun t ht => hchart ht) hdist
  let T := package.coordinatePackage.time
  let scale := T / (r - l)
  let orbit := package.radialOrbit (γ l) (γ r)
  let rescaled : ℝ → TangentBundle I M :=
    GeodesicFlow.fiberScale I scale ∘ orbit ∘ (· * scale)
  let lift : ℝ → TangentBundle I M := rescaled ∘ (· + (-l))
  have hlMem : γ l ∈ package.neighborhood := by
    exact ⟨by simpa only [extChartAt_source] using (hchart ⟨le_rfl, hlr.le⟩).1,
      hinner (hchart ⟨le_rfl, hlr.le⟩).2⟩
  have hrMem : γ r ∈ package.neighborhood := by
    exact ⟨by simpa only [extChartAt_source] using (hchart ⟨hlr.le, le_rfl⟩).1,
      hinner (hchart ⟨hlr.le, le_rfl⟩).2⟩
  have horbit := package.radialOrbit_isMIntegralCurveOn hlMem hrMem
  have hrescaled := GeodesicFlow.orbit_timeRescale I M scale horbit
  have hlift := hrescaled.comp_add (-l)
  refine ⟨d, hd, lift, ?_, ?_, ?_⟩
  · intro t ht
    have hmem := hlocalMem ⟨ht.1.le, ht.2.le⟩
    exact ⟨(le_max_left _ _).trans_lt hmem.1,
      hmem.2.trans_le (min_le_left _ _)⟩
  · apply hlift.mono
    intro t ht
    change (t + -l) * scale ∈ Ioo
      (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
      (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε)
    have hdenom : 0 < r - l := sub_pos.mpr hlr
    have hscale : 0 < scale := div_pos package.coordinatePackage.time_pos hdenom
    have hparameter : (t + -l) * scale ∈ Ioo 0 T := by
      constructor
      · have hltl : l < t := by dsimp only [l]; exact ht.1
        exact mul_pos (by linarith) hscale
      · have hlt : t - l < r - l := sub_lt_sub_right ht.2 l
        calc
          (t + -l) * scale = (t - l) * scale := by ring
          _ < (r - l) * scale := mul_lt_mul_of_pos_right hlt hscale
          _ = T := by
            dsimp only [scale, T]
            rw [← mul_div_assoc]
            exact mul_div_cancel_left₀ package.coordinatePackage.time hdenom.ne'
    constructor
    · linarith [hparameter.1,
        package.intrinsicFlowPackage.coordinatePackage.variation.ε_pos]
    · exact hparameter.2.trans (by
        let lower := package.coordinatePackage.toTotallyNormalCoordinatePackage
        change lower.time < 0 +
          lower.intrinsicFlowPackage.coordinatePackage.variation.ε
        have hεeq := lower.intrinsicFlowPackage_epsilon
        rw [hεeq, lower.time_eq]
        linarith [lower.flowPackage.variation.ε_pos])
  · intro t ht
    have htIcc : t ∈ Icc l r := ⟨ht.1.le, ht.2.le⟩
    have hpath := hformula t htIcc
    change (GeodesicFlow.fiberScale I scale
      (orbit ((t + -l) * scale))).1 = γ t
    change (orbit ((t + -l) * scale)).1 = γ t
    rw [show (t + -l) * scale =
      package.coordinatePackage.time * (t - l) / (r - l) by
        dsimp only [scale, T]
        ring]
    exact hpath.symm

set_option maxHeartbeats 4000000 in
theorem restrictedGeodesic_hasLiftCore
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RegularSpace M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {γ : ℝ → M} {a b : ℝ} {c : NNReal}
    (hlocal : ∀ t₀ ∈ Ioo a b, ∃ δ > (0 : ℝ),
      ∀ s t : ℝ,
        s ∈ Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) →
        t ∈ Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) →
        edist (γ s) (γ t) = (c : ENNReal) * ENNReal.ofReal |t - s|)
    (hc : 0 < (c : ℝ)) :
    ∃ lift : ℝ → TangentBundle I M,
      IsMIntegralCurveOn lift (GeodesicODE.geodesicSpray I M) (Ioo a b) ∧
      ∀ t ∈ Ioo a b, (lift t).1 = γ t := by
  have hexists : ∀ t, t ∈ Ioo a b →
      ∃ d > (0 : ℝ), ∃ lift : ℝ → TangentBundle I M,
        Ioo (t - d) (t + d) ⊆ Ioo a b ∧
        IsMIntegralCurveOn lift (GeodesicODE.geodesicSpray I M)
          (Ioo (t - d) (t + d)) ∧
        ∀ u ∈ Ioo (t - d) (t + d), (lift u).1 = γ u := by
    intro t ht
    exact restrictedGeodesic_hasLocalLift hlocal ht hc
  choose d hd localLift hsubset hintegral hproj using hexists
  let lift : ℝ → TangentBundle I M := fun t =>
    if ht : t ∈ Ioo a b then localLift t ht t else zeroTangentState I (γ t)
  have hcenter {t : ℝ} (ht : t ∈ Ioo a b) : t ∈ Ioo (t - d t ht) (t + d t ht) := by
    constructor <;> linarith [hd t ht]
  have hagree {t : ℝ} (ht : t ∈ Ioo a b) {u : ℝ}
      (hu : u ∈ Ioo (t - d t ht) (t + d t ht)) :
      lift u = localLift t ht u := by
    have huInterior := hsubset t ht hu
    have hself : lift u = localLift u huInterior u := by
      dsimp only [lift]
      rw [dif_pos huInterior]
    rw [hself]
    apply Submission.GeodesicExtension.sprayLifts_eq_at
      isOpen_Ioo isOpen_Ioo (hcenter huInterior) hu
      (hintegral u huInterior) (hintegral t ht)
      (hproj u huInterior) (hproj t ht)
  refine ⟨lift, ?_, ?_⟩
  · intro t ht
    have htCenter := hcenter ht
    have hlocalDeriv := (hintegral t ht) t htCenter
    have hlocalDerivAt := hlocalDeriv.hasMFDerivAt
      (isOpen_Ioo.mem_nhds htCenter)
    have heq : lift =ᶠ[𝓝 t] localLift t ht := by
      filter_upwards [isOpen_Ioo.mem_nhds htCenter] with u hu
      exact hagree ht hu
    have hderiv := hlocalDerivAt.congr_of_eventuallyEq heq
    have htEq := hagree ht htCenter
    rw [htEq]
    exact hderiv.hasMFDerivWithinAt
  · intro t ht
    rw [hagree ht (hcenter ht)]
    exact hproj t ht t (hcenter ht)

theorem globalGeodesic_hasLift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RegularSpace M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {γ : ℝ → M} {c : NNReal}
    (hlocal : ∀ t₀ : ℝ, ∃ δ > (0 : ℝ), ∀ s t : ℝ,
      |s - t₀| < δ → |t - t₀| < δ →
        edist (γ s) (γ t) = (c : ENNReal) * ENNReal.ofReal |t - s|)
    (hc : 0 < (c : ℝ)) :
    ∃ lift : ℝ → TangentBundle I M,
      IsMIntegralCurve lift (GeodesicODE.geodesicSpray I M) ∧
      ∀ t : ℝ, (lift t).1 = γ t := by
  let radius : ℝ → ℝ := fun center => |center| + 2
  have hcenter (center : ℝ) : center ∈ Ioo (-radius center) (radius center) := by
    dsimp only [radius]
    constructor <;> nlinarith [le_abs_self center, neg_le_abs center]
  have hexists (center : ℝ) : ∃ localLift : ℝ → TangentBundle I M,
      IsMIntegralCurveOn localLift (GeodesicODE.geodesicSpray I M)
        (Ioo (-radius center) (radius center)) ∧
      ∀ t ∈ Ioo (-radius center) (radius center), (localLift t).1 = γ t := by
    have hrestricted : ∀ t₀ ∈ Ioo (-radius center) (radius center),
        ∃ δ > (0 : ℝ), ∀ s t : ℝ,
          s ∈ Ioo (max (-radius center) (t₀ - δ))
            (min (radius center) (t₀ + δ)) →
          t ∈ Ioo (max (-radius center) (t₀ - δ))
            (min (radius center) (t₀ + δ)) →
          edist (γ s) (γ t) = (c : ENNReal) * ENNReal.ofReal |t - s| := by
      intro t₀ _
      obtain ⟨δ, hδ, hδlocal⟩ := hlocal t₀
      refine ⟨δ, hδ, ?_⟩
      intro s t hs ht
      apply hδlocal
      · rw [abs_lt]
        constructor
        · have := (le_max_right (-radius center) (t₀ - δ)).trans_lt hs.1
          linarith
        · have := hs.2.trans_le (min_le_right (radius center) (t₀ + δ))
          linarith
      · rw [abs_lt]
        constructor
        · have := (le_max_right (-radius center) (t₀ - δ)).trans_lt ht.1
          linarith
        · have := ht.2.trans_le (min_le_right (radius center) (t₀ + δ))
          linarith
    exact restrictedGeodesic_hasLiftCore hrestricted hc
  choose localLift hintegral hprojection using hexists
  let lift : ℝ → TangentBundle I M := fun t => localLift t t
  have hliftProjection (t : ℝ) : (lift t).1 = γ t :=
    hprojection t t (hcenter t)
  refine ⟨lift, ?_, hliftProjection⟩
  rw [isMIntegralCurve_iff_isMIntegralCurveOn]
  intro t _
  have ht := hcenter t
  have hlocalDeriv := hintegral t t ht
  have hlocalDerivAt := hlocalDeriv.hasMFDerivAt (isOpen_Ioo.mem_nhds ht)
  have heq : lift =ᶠ[𝓝 t] localLift t := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    change localLift u u = localLift t u
    exact Submission.GeodesicExtension.sprayLifts_eq_at
      isOpen_Ioo isOpen_Ioo (hcenter u) hu
      (hintegral u) (hintegral t) (hprojection u) (hprojection t)
  have hderiv := hlocalDerivAt.congr_of_eventuallyEq heq
  have htEq : lift t = localLift t t := rfl
  rw [htEq]
  exact hderiv.hasMFDerivWithinAt

end Submission.NormalNeighborhood

namespace Submission.GeodesicExtension

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
lemma coordinates_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {lift : ℝ → TangentBundle I M} {a b t : ℝ} {p : M}
    (hlift : IsMIntegralCurveOn lift (GeodesicODE.geodesicSpray I M) (Ioo a b))
    (ht : t ∈ Ioo a b)
    (hbase : (lift t).1 ∈ (extChartAt I p).source) :
    HasDerivAt (fun s => extChartAt I.tangent
      (NormalNeighborhood.zeroTangentState I p) (lift s))
      (GeodesicODE.coordinateField I M p
        (extChartAt I.tangent (NormalNeighborhood.zeroTangentState I p) (lift t))) t := by
  let z₀ := NormalNeighborhood.zeroTangentState I p
  have hsource : lift t ∈ (extChartAt I.tangent z₀).source := by
    rw [extChartAt_source]
    apply (TangentBundle.mem_chart_source_iff (lift t) z₀).2
    have hbchart : (lift t).1 ∈ (chartAt H p).source := by
      rw [← extChartAt_source I p]
      exact hbase
    simpa only [z₀, NormalNeighborhood.zeroTangentState] using hbchart
  have hchartSource : lift t ∈ (chartAt (ModelProd H E) z₀).source := by
    rw [← extChartAt_source I.tangent z₀]
    exact hsource
  have hbaseSource : (lift t).1 ∈ (extChartAt I z₀.1).source := by
    simpa only [z₀, NormalNeighborhood.zeroTangentState] using hbase
  have hfield :
      mfderiv I.tangent 𝓘(ℝ, E × E) (extChartAt I.tangent z₀) (lift t)
          (GeodesicODE.geodesicSpray I M (lift t)) =
        GeodesicODE.coordinateField I M z₀.1
          (extChartAt I.tangent z₀ (lift t)) := by
    have htrivialization := GeodesicODE.geodesicSpray_inCoordinates I M z₀ (lift t) hbaseSource
    have happly :
        (trivializationAt (E × E) (TangentSpace I.tangent) z₀).continuousLinearMapAt
            ℝ (lift t) (GeodesicODE.geodesicSpray I M (lift t)) =
          GeodesicODE.coordinateField I M z₀.1
            (extChartAt I.tangent z₀ (lift t)) := by
      rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ
        (trivializationAt (E × E) (TangentSpace I.tangent) z₀) hchartSource]
      exact htrivialization
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hchartSource] at happly
    exact happly
  have hchart := hasMFDerivAt_extChartAt (I := I.tangent) hchartSource
  have hchart' := hchart.congr_mfderiv hchart.mfderiv.symm
  have hcomp := hchart'.comp_hasMFDerivWithinAt t (hlift t ht)
  have hcompAt := hcomp.hasMFDerivAt (isOpen_Ioo.mem_nhds ht)
  rw [hasDerivAt_iff_hasFDerivAt]
  convert hcompAt.hasFDerivAt using 1
  all_goals try { apply _root_.AddCommGroup.ext; rfl }
  all_goals try { apply _root_.Module.ext; rfl }
  all_goals try {
    apply _root_.TopologicalSpace.ext
    ext set
    simp only [isOpen_iff_mem_nhds]
  }
  all_goals try { rfl }
  apply ContinuousLinearMap.ext
  intro scalar
  rw [ContinuousLinearMap.toSpanSingleton_apply]
  show scalar • GeodesicODE.coordinateField I M p
      (extChartAt I.tangent z₀ (lift t)) = _
  have hfield' :
      mfderiv I.tangent 𝓘(ℝ, E × E) (extChartAt I.tangent z₀) (lift t)
          (GeodesicODE.geodesicSpray I M (lift t)) =
        GeodesicODE.coordinateField I M p (extChartAt I.tangent z₀ (lift t)) := by
    simpa only [z₀, NormalNeighborhood.zeroTangentState] using hfield
  rw [← hfield']
  exact (map_smul (mfderiv I.tangent 𝓘(ℝ, E × E)
    (extChartAt I.tangent z₀) (lift t)) scalar
      (GeodesicODE.geodesicSpray I M (lift t))).symm

end Submission.GeodesicExtension

namespace Submission.NormalNeighborhood

structure RestrictedGeodesicLift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (γ : ℝ → M) (a b : ℝ) where
  lift : ℝ → TangentBundle I M
  integralCurve :
    IsMIntegralCurveOn lift (GeodesicODE.geodesicSpray I M) (Ioo a b)
  projection : ∀ t ∈ Ioo a b, (lift t).1 = γ t
  speed_const : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, ‖(lift s).2‖ = ‖(lift t).2‖
  unique : ∀ other : ℝ → TangentBundle I M,
    IsMIntegralCurveOn other (GeodesicODE.geodesicSpray I M) (Ioo a b) →
    (∀ t ∈ Ioo a b, (other t).1 = γ t) → EqOn other lift (Ioo a b)

end Submission.NormalNeighborhood

namespace Submission.GeodesicExtension

lemma coordinateEnergy_eq_norm_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (z : TangentBundle I M)
    (hz : z.1 ∈ (extChartAt I p).source) :
    NormalNeighborhood.coordinateEnergy I M p
      (extChartAt I.tangent (NormalNeighborhood.zeroTangentState I p) z) = ‖z.2‖ ^ 2 := by
  let z₀ := NormalNeighborhood.zeroTangentState I p
  have hzself : z.1 ∈ (extChartAt I z.1).source := mem_extChartAt_source z.1
  have hmetric := GeodesicODE.coordMetric_tangentCoordChange I M z.1 p z.1 hzself hz z.2 z.2
  have hselfTarget : extChartAt I z.1 z.1 ∈ (extChartAt I z.1).target :=
    (extChartAt I z.1).map_source hzself
  have hself :
      GeodesicODE.coordMetric I M z.1 (extChartAt I z.1 z.1) z.2 z.2 = ‖z.2‖ ^ 2 := by
    let e := trivializationAt E (TangentSpace I) z.1
    let state : TangentBundle I M := ⟨z.1, z.2⟩
    have hchartSelf : z.1 ∈ (chartAt H z.1).source := by
      rw [← extChartAt_source I z.1]
      exact hzself
    have hstateSource : state ∈ e.source := by
      exact (e.mem_source).2 (by simpa only [e, TangentBundle.trivializationAt_baseSet]
        using hchartSelf)
    have heval : e state = (z.1, z.2) := by
      apply Prod.ext
      · rfl
      · change tangentCoordChange I z.1 z.1 z.1 z.2 = z.2
        exact tangentCoordChange_self hzself
    have hbaseSet : z.1 ∈ e.baseSet := by
      simpa only [e, TangentBundle.trivializationAt_baseSet] using hchartSelf
    have hinverseFiber := e.symm_apply_apply_mk hbaseSet z.2
    have hevalSecond : (e state).2 = z.2 := congrArg Prod.snd heval
    have hmodel : GeodesicODE.modelToTangent I z.1 z.1 (show E from z.2) = z.2 := by
      rw [GeodesicODE.modelToTangent]
      change e.symm z.1 (show E from z.2) = z.2
      calc
        e.symm z.1 (show E from z.2) = e.symm z.1 (e state).2 :=
          congrArg (e.symm z.1) hevalSecond.symm
        _ = z.2 := by simpa only [state] using hinverseFiber
    have hcoord := GeodesicODE.coordMetric_apply I M z.1 hselfTarget
      (show E from z.2) (show E from z.2)
    rw [(extChartAt I z.1).left_inv hzself] at hcoord
    exact hcoord.trans (by
      rw [← GeodesicODE.inner_eq_metricCoefficients, hmodel,
        real_inner_self_eq_norm_sq])

  rw [NormalNeighborhood.coordinateEnergy, GeodesicODE.extChartAt_tangent_apply]
  change GeodesicODE.coordMetric I M p (extChartAt I p z.1)
      (tangentCoordChange I z.1 p z.1 z.2)
      (tangentCoordChange I z.1 p z.1 z.2) = _
  exact hmetric.symm.trans hself

end Submission.GeodesicExtension

namespace Submission.GeodesicExtension

theorem tail_mem_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {γ : ℝ → M} {a b : ℝ} {p : M} (hab : a < b)
    (hlim : Tendsto γ (𝓝[<] b) (𝓝 p)) :
    ∃ t₀ ∈ Ioo a b, ∀ t ∈ Ioo t₀ b, γ t ∈ (extChartAt I p).source := by
  have heventually : ∀ᶠ t in 𝓝[<] b, γ t ∈ (extChartAt I p).source :=
    hlim.eventually (extChartAt_source_mem_nhds (I := I) p)
  obtain ⟨l, hlb, hl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp heventually
  let t₀ := (max a l + b) / 2
  have hatb : a < t₀ := by
    dsimp only [t₀]
    linarith [le_max_left a l]
  have ht₀b : t₀ < b := by
    dsimp only [t₀]
    have hmax : max a l < b := max_lt hab hlb
    linarith
  refine ⟨t₀, ⟨hatb, ht₀b⟩, ?_⟩
  intro t ht
  apply hl
  have hmaxT₀ : max a l < t₀ := by
    dsimp only [t₀]
    have hmax : max a l < b := max_lt hab hlb
    linarith
  exact ⟨(le_max_right a l).trans_lt (hmaxT₀.trans ht.1), ht.2⟩

end Submission.GeodesicExtension

namespace Submission.GeodesicExtension

lemma endpoint_base_tendsto
    {M : Type*} [EMetricSpace M]
    {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    {extension : Icc a b → M}
    (hcontinuous : UniformContinuous extension)
    (hagree : ∀ t (ht : t ∈ Ioo a b),
      extension ⟨t, ht.1.le, ht.2.le⟩ = γ t) :
    Tendsto γ (𝓝[<] b) (𝓝 (extension ⟨b, hab.le, le_rfl⟩)) := by
  let closedPath : ℝ → M := extension ∘ projIcc a b hab.le
  have hclosedContinuous : Continuous closedPath :=
    hcontinuous.continuous.comp continuous_projIcc
  have hclosedTendsto : Tendsto closedPath (𝓝[<] b)
      (𝓝 (extension ⟨b, hab.le, le_rfl⟩)) := by
    have h := (hclosedContinuous.tendsto b).mono_left
      (show 𝓝[<] b ≤ 𝓝 b from nhdsWithin_le_nhds)
    simpa only [closedPath, Function.comp_apply,
      projIcc_of_mem hab.le (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩)] using h
  apply Filter.Tendsto.congr' _ hclosedTendsto
  filter_upwards [Ioo_mem_nhdsLT hab] with t ht
  dsimp only [closedPath, Function.comp_apply]
  rw [projIcc_of_mem hab.le ⟨ht.1.le, ht.2.le⟩, hagree t ht]

end Submission.GeodesicExtension


namespace Submission.GeodesicExtension

set_option maxHeartbeats 2000000 in
theorem lift_bounded_in_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {lift : ℝ → TangentBundle I M} {a b : ℝ} {p : M}
    (hab : a < b)
    (hlift : IsMIntegralCurveOn lift (GeodesicODE.geodesicSpray I M) (Ioo a b))
    (hlim : Tendsto (fun t => (lift t).1) (𝓝[<] b) (𝓝 p)) :
    ∃ t₀ ∈ Ioo a b, ∃ R > (0 : ℝ),
      ∀ t ∈ Ioo t₀ b,
        ‖(extChartAt I.tangent (NormalNeighborhood.zeroTangentState I p) (lift t)).2‖ ≤ R := by
  let e := trivializationAt E (TangentSpace I) p
  obtain ⟨C, hCpos, hC⟩ := eventually_norm_trivializationAt_lt E (TangentSpace I) p
  have heventually : ∀ᶠ t in 𝓝[<] b,
      (lift t).1 ∈ (chartAt H p).source ∧
        ‖e.continuousLinearMapAt ℝ (lift t).1‖ < C :=
    (hlim.eventually (chart_source_mem_nhds H p)).and
      (hlim.eventually hC)
  obtain ⟨l, hlb, hl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp heventually
  let t₀ := (max a l + b) / 2
  have hmax : max a l < b := max_lt hab hlb
  have ht₀mem : t₀ ∈ Ioo a b := by
    dsimp only [t₀]
    constructor
    · linarith [le_max_left a l]
    · linarith
  have htail (t : ℝ) (ht : t ∈ Ioo t₀ b) :
      (lift t).1 ∈ (chartAt H p).source ∧
        ‖e.continuousLinearMapAt ℝ (lift t).1‖ < C := by
    apply hl
    constructor
    · have hmaxT₀ : max a l < t₀ := by dsimp only [t₀]; linarith
      exact (le_max_right a l).trans_lt (hmaxT₀.trans ht.1)
    · exact ht.2
  let τ := (t₀ + b) / 2
  have hτ : τ ∈ Ioo t₀ b := by dsimp only [τ]; constructor <;> linarith [ht₀mem.2]
  let z₀ := NormalNeighborhood.zeroTangentState I p
  let orbit : ℝ → E × E := fun t => extChartAt I.tangent z₀ (lift t)
  have hbase (t : ℝ) (ht : t ∈ Ioo t₀ b) :
      (lift t).1 ∈ (extChartAt I p).source := by
    rw [extChartAt_source]
    exact (htail t ht).1
  have horbitMem (t : ℝ) (ht : t ∈ Ioo t₀ b) :
      (orbit t).1 ∈ (extChartAt I p).target := by
    dsimp only [orbit]
    rw [GeodesicODE.extChartAt_tangent_apply]
    exact (extChartAt I p).map_source (hbase t ht)
  have horbit (t : ℝ) (ht : t ∈ Ioo t₀ b) :
      HasDerivAt orbit (GeodesicODE.coordinateField I M p (orbit t)) t := by
    exact coordinates_hasDerivAt
      (hlift.mono (Ioo_subset_Ioo_left ht₀mem.1.le))
      ht (hbase t ht)
  have henergy := NormalNeighborhood.energy_conservation_eq I M p orbit hτ
    horbitMem horbit
  let R := C * (‖(lift τ).2‖ + 1)
  have hR : 0 < R := mul_pos hCpos (by positivity)
  refine ⟨t₀, ht₀mem, R, hR, ?_⟩
  intro t ht
  have hnormSq : ‖(lift t).2‖ ^ 2 = ‖(lift τ).2‖ ^ 2 := by
    rw [← coordinateEnergy_eq_norm_sq p (lift t) (hbase t ht),
      ← coordinateEnergy_eq_norm_sq p (lift τ) (hbase τ hτ)]
    exact henergy t ht
  have hnorm : ‖(lift t).2‖ = ‖(lift τ).2‖ := by
    nlinarith [norm_nonneg (lift t).2, norm_nonneg (lift τ).2]
  have hchartBase : (lift t).1 ∈ (chartAt H p).source := (htail t ht).1
  rw [GeodesicODE.extChartAt_tangent_apply]
  change ‖tangentCoordChange I (lift t).1 p (lift t).1 (lift t).2‖ ≤ R
  have heval : e.continuousLinearMapAt ℝ (lift t).1 (lift t).2 =
      tangentCoordChange I (lift t).1 p (lift t).1 (lift t).2 := by
    rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hchartBase]
    rfl
  rw [← heval]
  calc
    ‖e.continuousLinearMapAt ℝ (lift t).1 (lift t).2‖ ≤
        ‖e.continuousLinearMapAt ℝ (lift t).1‖ * ‖(lift t).2‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖e.continuousLinearMapAt ℝ (lift t).1‖ * ‖(lift τ).2‖ := by rw [hnorm]
    _ ≤ ‖e.continuousLinearMapAt ℝ (lift t).1‖ * (‖(lift τ).2‖ + 1) := by
      gcongr
      linarith
    _ ≤ C * (‖(lift τ).2‖ + 1) := by
      gcongr
      exact (htail t ht).2.le

end Submission.GeodesicExtension

namespace Submission.GeodesicExtension

private theorem coordinate_mem_tangentTarget
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (state₀ : TangentBundle I M) {coordinate : E × E}
    (hcoordinate : coordinate ∈
      (extChartAt I state₀.1).target ×ˢ (Set.univ : Set E)) :
    coordinate ∈ (extChartAt I.tangent state₀).target := by
  rw [extChartAt_target] at hcoordinate ⊢
  rcases hcoordinate.1 with ⟨hchart, ⟨base, hbase⟩⟩
  constructor
  · apply (TangentBundle.mem_chart_target_iff
      (I.tangent.symm coordinate) state₀).2
    change I.symm coordinate.1 ∈ (chartAt H state₀.1).target
    exact hchart
  · refine ⟨(base, coordinate.2), ?_⟩
    change (I base, coordinate.2) = coordinate
    exact Prod.ext hbase rfl

set_option maxHeartbeats 2000000 in
theorem lift_tail_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {lift : ℝ → TangentBundle I M} {a b : ℝ} {p : M}
    (hab : a < b)
    (hlift : IsMIntegralCurveOn lift (GeodesicODE.geodesicSpray I M) (Ioo a b))
    (hlim : Tendsto (fun t => (lift t).1) (𝓝[<] b) (𝓝 p)) :
    ∃ t₀ ∈ Ioo a b, ∃ K : Set (TangentBundle I M),
      IsCompact K ∧ ∀ t ∈ Ioo t₀ b, lift t ∈ K := by
  obtain ⟨tVelocity, htVelocity, R, hR, hvelocity⟩ :=
    lift_bounded_in_chart hab hlift hlim
  obtain ⟨tChart, htChart, hchart⟩ :=
    tail_mem_chart (I := I) (γ := fun t => (lift t).1) hab hlim
  let z₀ := NormalNeighborhood.zeroTangentState I p
  let center := extChartAt I p p
  obtain ⟨radius, hradius, hballTarget⟩ :=
    Metric.mem_nhds_iff.mp (extChartAt_target_mem_nhds (I := I) p)
  have hclosedTarget : closedBall center (radius / 2) ⊆ (extChartAt I p).target := by
    intro x hx
    apply hballTarget
    rw [mem_closedBall] at hx
    rw [mem_ball]
    exact hx.trans_lt (half_lt_self hradius)
  have hcoordinateTendsto : Tendsto (fun t => extChartAt I p (lift t).1)
      (𝓝[<] b) (𝓝 center) :=
    (continuousAt_extChartAt p).tendsto.comp hlim
  have hcoordinateEventually : ∀ᶠ t in 𝓝[<] b,
      extChartAt I p (lift t).1 ∈ closedBall center (radius / 2) :=
    hcoordinateTendsto.eventually (closedBall_mem_nhds center (half_pos hradius))
  obtain ⟨l, hlb, hl⟩ :=
    mem_nhdsLT_iff_exists_Ioo_subset.mp hcoordinateEventually
  let t₀ := (max (max tVelocity tChart) l + b) / 2
  have hmax : max (max tVelocity tChart) l < b :=
    max_lt (max_lt htVelocity.2 htChart.2) hlb
  have ht₀ : t₀ ∈ Ioo a b := by
    dsimp only [t₀]
    constructor
    · linarith [htVelocity.1, le_max_left tVelocity tChart,
        le_max_left (max tVelocity tChart) l]
    · linarith
  let coordinateSet : Set (E × E) :=
    closedBall center (radius / 2) ×ˢ closedBall 0 R
  have hcoordinateSetCompact : IsCompact coordinateSet :=
    (isCompact_closedBall center (radius / 2)).prod (isCompact_closedBall 0 R)
  have hcoordinateSetTarget : coordinateSet ⊆ (extChartAt I.tangent z₀).target := by
    intro coordinate hcoordinate
    apply coordinate_mem_tangentTarget z₀
    exact ⟨hclosedTarget hcoordinate.1, Set.mem_univ coordinate.2⟩
  let K : Set (TangentBundle I M) :=
    (extChartAt I.tangent z₀).symm '' coordinateSet
  have hKcompact : IsCompact K :=
    hcoordinateSetCompact.image_of_continuousOn
      ((continuousOn_extChartAt_symm z₀).mono hcoordinateSetTarget)
  refine ⟨t₀, ht₀, K, hKcompact, ?_⟩
  intro t ht
  have htVelocityTail : t ∈ Ioo tVelocity b := by
    constructor
    · have ht₀Lower : tVelocity < t₀ := by
        dsimp only [t₀]
        linarith [le_max_left tVelocity tChart,
          le_max_left (max tVelocity tChart) l]
      exact ht₀Lower.trans ht.1
    · exact ht.2
  have htChartTail : t ∈ Ioo tChart b := by
    constructor
    · have ht₀Lower : tChart < t₀ := by
        dsimp only [t₀]
        linarith [le_max_right tVelocity tChart,
          le_max_left (max tVelocity tChart) l]
      exact ht₀Lower.trans ht.1
    · exact ht.2
  have htCoordinateTail : t ∈ Ioo l b := by
    constructor
    · have ht₀Lower : l < t₀ := by
        dsimp only [t₀]
        linarith [le_max_right (max tVelocity tChart) l]
      exact ht₀Lower.trans ht.1
    · exact ht.2
  have hliftSource : lift t ∈ (extChartAt I.tangent z₀).source := by
    rw [extChartAt_source]
    apply (TangentBundle.mem_chart_source_iff (lift t) z₀).2
    simpa only [z₀, NormalNeighborhood.zeroTangentState, ← extChartAt_source I p] using
      hchart t htChartTail
  have hcoordinateMem : extChartAt I.tangent z₀ (lift t) ∈ coordinateSet := by
    rw [GeodesicODE.extChartAt_tangent_apply]
    constructor
    · exact hl htCoordinateTail
    · rw [mem_closedBall, dist_zero_right]
      exact hvelocity t htVelocityTail
  refine ⟨extChartAt I.tangent z₀ (lift t), hcoordinateMem, ?_⟩
  exact (extChartAt I.tangent z₀).left_inv hliftSource

end Submission.GeodesicExtension

namespace Submission.GeodesicExtension

set_option maxHeartbeats 2000000 in
lemma sprayEnergy_hasDerivAt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {lift : ℝ → TangentBundle I M} {a b t : ℝ}
    (hlift : IsMIntegralCurveOn lift (GeodesicODE.geodesicSpray I M) (Ioo a b))
    (ht : t ∈ Ioo a b) :
    HasDerivAt (fun u => ‖(lift u).2‖ ^ 2) 0 t := by
  let p := (lift t).1
  have hliftContinuousAt : ContinuousAt lift t :=
    (hlift.continuousWithinAt ht).continuousAt (isOpen_Ioo.mem_nhds ht)
  have hbaseContinuousAt : ContinuousAt (fun u => (lift u).1) t :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp hliftContinuousAt
  have hsource : ∀ᶠ u in 𝓝 t, (lift u).1 ∈ (extChartAt I p).source :=
    hbaseContinuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) p)
  have hlocal : {u | (lift u).1 ∈ (extChartAt I p).source} ∩ Ioo a b ∈ 𝓝 t :=
    inter_mem hsource (isOpen_Ioo.mem_nhds ht)
  obtain ⟨l, r, htlr, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hlocal
  have hinterval : Ioo l r ⊆ Ioo a b := fun u hu => (hlr hu).2
  let orbit : ℝ → E × E := fun u =>
    extChartAt I.tangent (NormalNeighborhood.zeroTangentState I p) (lift u)
  have hbase (u : ℝ) (hu : u ∈ Ioo l r) :
      (lift u).1 ∈ (extChartAt I p).source := (hlr hu).1
  have horbitMem (u : ℝ) (hu : u ∈ Ioo l r) :
      (orbit u).1 ∈ (extChartAt I p).target := by
    dsimp only [orbit]
    rw [GeodesicODE.extChartAt_tangent_apply]
    exact (extChartAt I p).map_source (hbase u hu)
  have horbit (u : ℝ) (hu : u ∈ Ioo l r) :
      HasDerivAt orbit (GeodesicODE.coordinateField I M p (orbit u)) u :=
    coordinates_hasDerivAt (hlift.mono hinterval) hu (hbase u hu)
  have henergy := NormalNeighborhood.energy_conservation_eq I M p orbit htlr horbitMem horbit
  have heq : (fun u => ‖(lift u).2‖ ^ 2) =ᶠ[𝓝 t]
      (fun _ => ‖(lift t).2‖ ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds htlr] with u hu
    calc
      ‖(lift u).2‖ ^ 2 = NormalNeighborhood.coordinateEnergy I M p (orbit u) :=
        (coordinateEnergy_eq_norm_sq p (lift u) (hbase u hu)).symm
      _ = NormalNeighborhood.coordinateEnergy I M p (orbit t) := henergy u hu
      _ = ‖(lift t).2‖ ^ 2 := coordinateEnergy_eq_norm_sq p (lift t) (hbase t htlr)
  exact (hasDerivAt_const t (‖(lift t).2‖ ^ 2)).congr_of_eventuallyEq heq

set_option maxHeartbeats 2000000 in
theorem sprayEnergy_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {lift : ℝ → TangentBundle I M} {a b s t : ℝ}
    (hlift : IsMIntegralCurveOn lift (GeodesicODE.geodesicSpray I M) (Ioo a b))
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    ‖(lift s).2‖ = ‖(lift t).2‖ := by
  let energy : ℝ → ℝ := fun u => ‖(lift u).2‖ ^ 2
  have hderiv (u : ℝ) (hu : u ∈ Ioo a b) : HasDerivAt energy 0 u :=
    sprayEnergy_hasDerivAt_zero hlift hu
  have hdifferentiable : DifferentiableOn ℝ energy (Ioo a b) :=
    fun u hu => (hderiv u hu).differentiableAt.differentiableWithinAt
  obtain ⟨constant, hconstant⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    isPreconnected_Ioo hdifferentiable (fun u hu => (hderiv u hu).deriv)
  have hsquare : ‖(lift s).2‖ ^ 2 = ‖(lift t).2‖ ^ 2 :=
    (hconstant s hs).trans (hconstant t ht).symm
  nlinarith [norm_nonneg (lift s).2, norm_nonneg (lift t).2]

end Submission.GeodesicExtension

namespace Submission.NormalNeighborhood

set_option maxHeartbeats 4000000 in
theorem restrictedGeodesic_hasLift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RegularSpace M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {γ : ℝ → M} {a b : ℝ} {c : NNReal}
    (hlocal : ∀ t₀ ∈ Ioo a b, ∃ δ > (0 : ℝ),
      ∀ s t : ℝ,
        s ∈ Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) →
        t ∈ Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) →
        edist (γ s) (γ t) = (c : ENNReal) * ENNReal.ofReal |t - s|)
    (hc : 0 < (c : ℝ)) : Nonempty (RestrictedGeodesicLift I M γ a b) := by
  obtain ⟨lift, hlift, hprojection⟩ :=
    restrictedGeodesic_hasLiftCore (I := I) (M := M) hlocal hc
  refine ⟨⟨lift, hlift, hprojection, ?_, ?_⟩⟩
  · intro s hs t ht
    exact Submission.GeodesicExtension.sprayEnergy_eq hlift hs ht
  · intro other hother hotherProjection t ht
    exact Submission.GeodesicExtension.sprayLifts_eq_at
      isOpen_Ioo isOpen_Ioo ht ht hother hlift hotherProjection hprojection

end Submission.NormalNeighborhood

namespace Submission.GeodesicExtension

private noncomputable def localPackageAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (state : TangentBundle I M) :
    GeodesicFlow.IntrinsicLocalFlowPackage I M state 0 := by
  refine ⟨Classical.choice (GeodesicFlow.exists_chartLocalFlowPackage I M state.1
    (GeodesicODE.centeredStateCoordinates I state) ?_ 0)⟩
  exact ⟨mem_extChartAt_target state.1, Set.mem_univ _⟩

set_option maxHeartbeats 2000000 in
theorem sprayOrbit_contMDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {lift : ℝ → TangentBundle I M} {a b : ℝ}
    (hlift : IsMIntegralCurveOn lift (GeodesicODE.geodesicSpray I M) (Ioo a b)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 lift (Ioo a b) := by
  apply contMDiffOn_of_locally_contMDiffOn
  intro t ht
  let package := localPackageAt I M (lift t)
  let d := min (package.coordinatePackage.variation.ε / 2)
    (min ((t - a) / 2) ((b - t) / 2))
  have hd : 0 < d := by
    dsimp only [d]
    exact lt_min (half_pos package.coordinatePackage.variation.ε_pos)
      (lt_min (half_pos (sub_pos.mpr ht.1)) (half_pos (sub_pos.mpr ht.2)))
  let U := Ioo (t - d) (t + d)
  have hUopen : IsOpen U := isOpen_Ioo
  have htU : t ∈ U := by dsimp only [U]; constructor <;> linarith
  have hUdomain : U ⊆ Ioo a b := by
    intro u hu
    have hda : d ≤ (t - a) / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hdb : d ≤ (b - t) / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [U] at hu
    constructor <;> linarith [hu.1, hu.2, hd, hda, hdb]
  have hUtime : ∀ u ∈ U,
      u - t ∈ Ioo (0 - package.coordinatePackage.variation.ε)
        (0 + package.coordinatePackage.variation.ε) := by
    intro u hu
    have hdε : d ≤ package.coordinatePackage.variation.ε / 2 := min_le_left _ _
    dsimp only [U] at hu
    constructor <;> linarith [hu.1, hu.2, hd, hdε,
      package.coordinatePackage.variation.ε_pos]
  have hinitial : lift t ∈ package.stateDomain := package.state₀_mem
  let restart : ℝ → TangentBundle I M := fun u => package.flow (lift t) (u - t)
  have hrestartIntegral : IsMIntegralCurveOn restart
      (GeodesicODE.geodesicSpray I M) U := by
    have hshift := (isMIntegralCurveOn_comp_sub (dt := t)
      (γ := package.flow (lift t))
      (v := GeodesicODE.geodesicSpray I M)
      (s := Ioo (0 - package.coordinatePackage.variation.ε)
        (0 + package.coordinatePackage.variation.ε))).2
      (package.flow_isMIntegralCurveOn hinitial)
    exact hshift.mono (fun u hu => hUtime u hu)
  have hrestartInitial : restart t = lift t := by
    dsimp only [restart]
    rw [sub_self, package.flow_initial hinitial]
  have hagree : EqOn lift restart U :=
    GeodesicFlow.localOrbit_unique I M htU (hlift.mono hUdomain)
      hrestartIntegral hrestartInitial.symm
  have hinput : ContMDiffOn 𝓘(ℝ, ℝ) (I.tangent.prod 𝓘(ℝ, ℝ)) 1
      (fun u : ℝ => (lift t, u - t)) U := by
    exact (contMDiff_const.prodMk
      ((contDiff_id.sub contDiff_const).contMDiff)).contMDiffOn
  have hrestartSmooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 restart U := by
    have hcomp := package.flow_contMDiffOn.comp hinput
      (fun u hu => ⟨hinitial, hUtime u hu⟩)
    simpa only [restart, Function.comp_def] using hcomp
  refine ⟨U, hUopen, htU, ?_⟩
  exact (hrestartSmooth.mono inter_subset_right).congr (fun u hu => hagree hu.2)

theorem projectedSpray_contMDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {lift : ℝ → TangentBundle I M} {a b : ℝ}
    (hlift : IsMIntegralCurveOn lift (GeodesicODE.geodesicSpray I M) (Ioo a b)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun t => (lift t).1) (Ioo a b) := by
  have hproj : ContMDiffOn I.tangent I 1
      (fun z : TangentBundle I M => z.1) Set.univ :=
    Bundle.contMDiffOn_proj (n := 1) (TangentSpace I)
  have hcomp := hproj.comp (sprayOrbit_contMDiffOn hlift)
    (fun t _ => Set.mem_univ (lift t))
  simpa only [Function.comp_def] using hcomp

end Submission.GeodesicExtension

namespace Submission.GeodesicExtension

set_option maxHeartbeats 2000000 in
theorem projectedSpray_edist_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {lift : ℝ → TangentBundle I M} {a b s t : ℝ}
    (hlift : IsMIntegralCurveOn lift (GeodesicODE.geodesicSpray I M) (Ioo a b))
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    edist (lift s).1 (lift t).1 ≤
      ENNReal.ofReal ‖(lift s).2‖ * ENNReal.ofReal |t - s| := by
  letI realNormedAddCommGroup (u : ℝ) :
      NormedAddCommGroup (TangentSpace 𝓘(ℝ, ℝ) u) :=
    normedAddCommGroupTangentSpaceVectorSpace u
  letI realNormedSpace (u : ℝ) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, ℝ) u) :=
    normedSpaceTangentSpaceVectorSpace u
  wlog hst : s ≤ t generalizing s t
  · rw [edist_comm, abs_sub_comm, sprayEnergy_eq hlift hs ht]
    exact this ht hs (le_of_not_ge hst)
  have hinterval : Icc s t ⊆ Ioo a b := fun u hu =>
    ⟨hs.1.trans_le hu.1, hu.2.trans_lt ht.2⟩
  have hopenInterval : Ioo s t ⊆ Ioo a b := fun u hu =>
    hinterval ⟨hu.1.le, hu.2.le⟩
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun u => (lift u).1) (Icc s t) :=
    (projectedSpray_contMDiffOn hlift).mono hinterval
  have hlength : Manifold.pathELength I (fun u => (lift u).1) s t =
      ‖(lift s).2‖ₑ * ENNReal.ofReal (t - s) := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
    calc
      (∫⁻ u in Ioo s t,
          ‖mfderiv 𝓘(ℝ, ℝ) I (fun u => (lift u).1) u 1‖ₑ) =
          ∫⁻ _u in Ioo s t, ‖(lift s).2‖ₑ := by
        apply MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo
        intro u hu
        have hderiv := projectedSpray_hasMFDerivAt isOpen_Ioo
          (hopenInterval hu) hlift
        change ‖mfderiv 𝓘(ℝ, ℝ) I (fun u => (lift u).1) u 1‖ₑ = ‖(lift s).2‖ₑ
        have hvalue : mfderiv 𝓘(ℝ, ℝ) I (fun u => (lift u).1) u 1 = (lift u).2 := by
          have hmap := hderiv.mfderiv
          convert congrArg (fun linearMap => linearMap 1) hmap using 1
          symm
          have hnormal : ((1 : ℝ →L[ℝ] ℝ).smulRight (lift u).2) 1 = (lift u).2 := by
            simp
          convert hnormal using 1
          all_goals rfl
        rw [hvalue]
        rw [← ofReal_norm, sprayEnergy_eq hlift (hopenInterval hu) hs,
          ofReal_norm]
      _ = ‖(lift s).2‖ₑ * ENNReal.ofReal (t - s) := by
        rw [MeasureTheory.setLIntegral_const, Real.volume_Ioo]
  rw [IsRiemannianManifold.out (I := I)]
  refine (Manifold.riemannianEDist_le_pathELength hsmooth rfl rfl hst).trans_eq ?_
  rw [hlength, ← ofReal_norm, abs_of_nonneg (sub_nonneg.mpr hst)]

end Submission.GeodesicExtension

namespace Submission.GeodesicExtension

set_option maxHeartbeats 2000000 in
theorem projectedSpray_endpoint_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [CompleteSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {lift : ℝ → TangentBundle I M} {a b : ℝ} (hab : a < b)
    (hlift : IsMIntegralCurveOn lift (GeodesicODE.geodesicSpray I M) (Ioo a b)) :
    ∃ p : M, Tendsto (fun t => (lift t).1) (𝓝[<] b) (𝓝 p) := by
  let τ := (a + b) / 2
  have hτ : τ ∈ Ioo a b := by dsimp only [τ]; constructor <;> linarith
  let c : NNReal := ‖(lift τ).2‖₊
  have hlipschitz : LipschitzOnWith c (fun t => (lift t).1) (Ioo a b) := by
    intro s hs t ht
    rw [edist_dist, Real.dist_eq]
    have hbound := projectedSpray_edist_le hlift hs ht
    have hspeed := sprayEnergy_eq hlift hs hτ
    rw [hspeed] at hbound
    simpa only [c, ENNReal.coe_nnreal_eq, ofReal_norm, enorm_eq_nnnorm,
      abs_sub_comm] using hbound
  let D : Set (Icc a b) := {t | (t : ℝ) ∈ Ioo a b}
  have hDdense : Dense D := by
    rw [Subtype.dense_iff]
    have himage : Subtype.val '' D = Ioo a b := by
      ext t
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact hu
      · intro ht
        exact ⟨⟨t, ht.1.le, ht.2.le⟩, ht, rfl⟩
    rw [himage, closure_Ioo hab.ne]
  let f : D → M := fun t => (lift t.1.1).1
  have hfLipschitz : LipschitzWith c f := by
    intro s t
    have hbound := hlipschitz s.2 t.2
    simpa only [f, edist_dist, Real.dist_eq, Subtype.dist_eq] using hbound
  let extension : Icc a b → M := hDdense.extend f
  have huniform : UniformContinuous extension :=
    hDdense.uniformContinuous_extend hfLipschitz.uniformContinuous
  have hagree : ∀ t (ht : t ∈ Ioo a b),
      extension ⟨t, ht.1.le, ht.2.le⟩ = (lift t).1 := by
    intro t ht
    let point : D := ⟨⟨t, ht.1.le, ht.2.le⟩, ht⟩
    change hDdense.extend f point.1 = (lift t).1
    rw [hDdense.extend_of_ind hfLipschitz.uniformContinuous point]
  let p := extension ⟨b, hab.le, le_rfl⟩
  exact ⟨p, endpoint_base_tendsto hab huniform hagree⟩

end Submission.GeodesicExtension

namespace Submission.GeodesicExtension

set_option maxHeartbeats 2000000 in
theorem sprayOrbit_extend_right
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [CompleteSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {lift : ℝ → TangentBundle I M} {a b : ℝ} (hab : a < b)
    (hlift : IsMIntegralCurveOn lift (GeodesicODE.geodesicSpray I M) (Ioo a b)) :
    ∃ b' > b, ∃ extension : ℝ → TangentBundle I M,
      IsMIntegralCurveOn extension (GeodesicODE.geodesicSpray I M) (Ioo a b') ∧
      EqOn extension lift (Ioo a b) := by
  obtain ⟨p, hlim⟩ := projectedSpray_endpoint_limit hab hlift
  obtain ⟨t₀, ht₀, K, hKcompact, htail⟩ := lift_tail_compact hab hlift hlim
  obtain ⟨ε, hε, huniform⟩ := GeodesicFlow.compact_exists_uniform_time I M K hKcompact
  let τ := (max t₀ (b - ε / 2) + b) / 2
  have hmax : max t₀ (b - ε / 2) < b := max_lt ht₀.2 (by linarith)
  have hτ : τ ∈ Ioo t₀ b := by
    dsimp only [τ]
    constructor
    · linarith [le_max_left t₀ (b - ε / 2)]
    · linarith
  have hbτ : b < τ + ε := by
    dsimp only [τ]
    linarith [le_max_right t₀ (b - ε / 2)]
  obtain ⟨center, package, hstateDomain, hεle⟩ := huniform (lift τ) (htail τ hτ)
  let restart : ℝ → TangentBundle I M := package.flow (lift τ) ∘ fun u => u - τ
  have hrestart : IsMIntegralCurveOn restart (GeodesicODE.geodesicSpray I M)
      (Ioo (τ - package.coordinatePackage.variation.ε)
        (τ + package.coordinatePackage.variation.ε)) := by
    have hshift := (isMIntegralCurveOn_comp_sub (dt := τ)
      (γ := package.flow (lift τ))
      (v := GeodesicODE.geodesicSpray I M)
      (s := Ioo (0 - package.coordinatePackage.variation.ε)
        (0 + package.coordinatePackage.variation.ε))).2
      (package.flow_isMIntegralCurveOn hstateDomain)
    have hshift' : IsMIntegralCurveOn restart (GeodesicODE.geodesicSpray I M)
        {u | u - τ ∈ Ioo (0 - package.coordinatePackage.variation.ε)
          (0 + package.coordinatePackage.variation.ε)} := by
      simpa only [restart, Function.comp_apply] using hshift
    apply hshift'.mono
    intro u hu
    constructor <;> linarith [hu.1, hu.2]
  have hrestartInitial : restart τ = lift τ := by
    simp only [restart, Function.comp_apply]
    rw [sub_self, package.flow_initial hstateDomain]
  have hτold : τ ∈ Ioo a b := ⟨ht₀.1.trans hτ.1, hτ.2⟩
  have hτnew : τ ∈ Ioo (τ - package.coordinatePackage.variation.ε)
      (τ + package.coordinatePackage.variation.ε) := by
    constructor <;> linarith [package.coordinatePackage.variation.ε_pos]
  let extension : ℝ → TangentBundle I M :=
    (Ioo a b).piecewise lift restart
  letI : T2Space (TangentBundle I M) :=
    GeodesicFlow.totalSpace_t2Space (fun x : M => TangentSpace I x)
  have hpatched : IsMIntegralCurveOn extension (GeodesicODE.geodesicSpray I M)
      (Ioo a b ∪ Ioo (τ - package.coordinatePackage.variation.ε)
        (τ + package.coordinatePackage.variation.ε)) := by
    exact isMIntegralCurveOn_piecewise (GeodesicODE.geodesicSpray_contMDiff I M)
      hlift hrestart ⟨hτold, hτnew⟩ hrestartInitial.symm
  let b' := τ + ε
  have hb' : b < b' := hbτ
  have hsubset : Ioo a b' ⊆
      Ioo a b ∪ Ioo (τ - package.coordinatePackage.variation.ε)
        (τ + package.coordinatePackage.variation.ε) := by
    intro u hu
    by_cases hub : u < b
    · exact Or.inl ⟨hu.1, hub⟩
    · apply Or.inr
      constructor
      · have hbu : b ≤ u := le_of_not_gt hub
        linarith [hτ.2, package.coordinatePackage.variation.ε_pos]
      · have hb'le : b' ≤ τ + package.coordinatePackage.variation.ε := by
          dsimp only [b']
          linarith
        exact hu.2.trans_le hb'le
  refine ⟨b', hb', extension, hpatched.mono hsubset, ?_⟩
  exact Set.piecewise_eqOn (Ioo a b) lift restart

end Submission.GeodesicExtension

namespace Submission.GeodesicExtension

set_option maxHeartbeats 2000000 in
theorem sprayOrbit_extend_left
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [CompleteSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {lift : ℝ → TangentBundle I M} {a b : ℝ} (hab : a < b)
    (hlift : IsMIntegralCurveOn lift (GeodesicODE.geodesicSpray I M) (Ioo a b)) :
    ∃ a' < a, ∃ extension : ℝ → TangentBundle I M,
      IsMIntegralCurveOn extension (GeodesicODE.geodesicSpray I M) (Ioo a' b) ∧
      EqOn extension lift (Ioo a b) := by
  let reversed : ℝ → TangentBundle I M :=
    GeodesicFlow.fiberScale I (-1) ∘ lift ∘ (· * (-1))
  have hreversedRaw := GeodesicFlow.orbit_timeRescale I M (-1) hlift
  have hreversed : IsMIntegralCurveOn reversed (GeodesicODE.geodesicSpray I M)
      (Ioo (-b) (-a)) := by
    apply hreversedRaw.mono
    intro t ht
    change t * (-1) ∈ Ioo a b
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨c, hc, reversedExtension, hrevIntegral, hrevAgree⟩ :=
    sprayOrbit_extend_right (show -b < -a by linarith) hreversed
  let a' := -c
  have ha' : a' < a := by dsimp only [a']; linarith
  let extension : ℝ → TangentBundle I M :=
    GeodesicFlow.fiberScale I (-1) ∘ reversedExtension ∘ (· * (-1))
  have hextRaw := GeodesicFlow.orbit_timeRescale I M (-1) hrevIntegral
  have hext : IsMIntegralCurveOn extension (GeodesicODE.geodesicSpray I M)
      (Ioo a' b) := by
    apply hextRaw.mono
    intro t ht
    change t * (-1) ∈ Ioo (-b) c
    dsimp only [a'] at ht
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨a', ha', extension, hext, ?_⟩
  intro t ht
  have hneg : -t ∈ Ioo (-b) (-a) := by constructor <;> linarith [ht.1, ht.2]
  have hagree := hrevAgree hneg
  dsimp only [extension]
  simp only [Function.comp_apply]
  rw [show t * -1 = -t by ring]
  rw [hagree]
  change GeodesicFlow.fiberScale I (-1)
    (GeodesicFlow.fiberScale I (-1) (lift ((-t) * (-1)))) = lift t
  rw [show (-t) * (-1) = t by ring]
  rcases lift t with ⟨base, velocity⟩
  rw [GeodesicFlow.fiberScale, GeodesicFlow.fiberScale]
  apply TotalSpace.ext
  · rfl
  · show HEq ((-1 : ℝ) • ((-1 : ℝ) • velocity)) velocity
    rw [smul_smul]
    norm_num

end Submission.GeodesicExtension

namespace Submission.GeodesicExtension

set_option maxHeartbeats 4000000 in
theorem exists_globalSprayOrbit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [CompleteSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    (state : TangentBundle I M) :
    ∃ orbit : ℝ → TangentBundle I M, orbit 0 = state ∧
      IsMIntegralCurve orbit (GeodesicODE.geodesicSpray I M) := by
  let S : Set ℝ := {r | 0 < r ∧ ∃ orbit : ℝ → TangentBundle I M,
    orbit 0 = state ∧ IsMIntegralCurveOn orbit (GeodesicODE.geodesicSpray I M) (Ioo (-r) r)}
  have hSnonempty : S.Nonempty := by
    obtain ⟨ε, hε, huniform⟩ := GeodesicFlow.compact_exists_uniform_time I M
      {state} isCompact_singleton
    obtain ⟨center, package, hstateDomain, hεle⟩ := huniform state (Set.mem_singleton state)
    refine ⟨package.coordinatePackage.variation.ε,
      package.coordinatePackage.variation.ε_pos, package.flow state, ?_, ?_⟩
    · exact package.flow_initial hstateDomain
    · simpa only [zero_sub, zero_add] using package.flow_isMIntegralCurveOn hstateDomain
  have hSunbounded : ¬BddAbove S := by
    intro hSbounded
    let R := sSup S
    have hRpos : 0 < R := by
      obtain ⟨r, hrS⟩ := hSnonempty
      exact hrS.1.trans_le (le_csSup hSbounded hrS)
    let D := Ioo (-R) R
    have hcover (t : ℝ) (ht : t ∈ D) :
        ∃ r ∈ S, t ∈ Ioo (-r) r := by
      have ht' : -R < t ∧ t < R := by simpa only [D, mem_Ioo] using ht
      have habs : |t| < R := abs_lt.mpr ht'
      obtain ⟨r, hrS, habsr⟩ := exists_lt_of_lt_csSup hSnonempty habs
      exact ⟨r, hrS, (abs_lt.mp habsr)⟩
    choose radius hradiusS htRadius using hcover
    have horbitExists (t : ℝ) (ht : t ∈ D) :
        ∃ orbit : ℝ → TangentBundle I M, orbit 0 = state ∧
          IsMIntegralCurveOn orbit (GeodesicODE.geodesicSpray I M)
            (Ioo (-(radius t ht)) (radius t ht)) :=
      (hradiusS t ht).2
    choose selected hselectedInitial hselectedIntegral using horbitExists
    let global : ℝ → TangentBundle I M := fun t =>
      if ht : t ∈ D then selected t ht t else state
    have hselectedDomain_subset (t : ℝ) (ht : t ∈ D) :
        Ioo (-(radius t ht)) (radius t ht) ⊆ D := by
      intro u hu
      have hrle : radius t ht ≤ R := le_csSup hSbounded (hradiusS t ht)
      exact ⟨(neg_le_neg hrle).trans_lt hu.1, hu.2.trans_le hrle⟩
    have hselectedAgree (x : ℝ) (hx : x ∈ D) (y : ℝ) (hy : y ∈ D)
        (u : ℝ) (hux : u ∈ Ioo (-(radius x hx)) (radius x hx))
        (huy : u ∈ Ioo (-(radius y hy)) (radius y hy)) :
        selected x hx u = selected y hy u := by
      let left := max (-(radius x hx)) (-(radius y hy))
      let right := min (radius x hx) (radius y hy)
      have h0 : 0 ∈ Ioo left right := by
        dsimp only [left, right]
        constructor
        · apply max_lt <;> linarith [(hradiusS x hx).1, (hradiusS y hy).1]
        · apply lt_min <;> linarith [(hradiusS x hx).1, (hradiusS y hy).1]
      have hu : u ∈ Ioo left right := by
        exact ⟨max_lt hux.1 huy.1, lt_min hux.2 huy.2⟩
      have hfirst : IsMIntegralCurveOn (selected x hx)
          (GeodesicODE.geodesicSpray I M) (Ioo left right) :=
        (hselectedIntegral x hx).mono (by
          intro v hv
          exact ⟨(le_max_left _ _).trans_lt hv.1, hv.2.trans_le (min_le_left _ _)⟩)
      have hsecond : IsMIntegralCurveOn (selected y hy)
          (GeodesicODE.geodesicSpray I M) (Ioo left right) :=
        (hselectedIntegral y hy).mono (by
          intro v hv
          exact ⟨(le_max_right _ _).trans_lt hv.1, hv.2.trans_le (min_le_right _ _)⟩)
      exact GeodesicFlow.localOrbit_unique I M h0 hfirst hsecond
        ((hselectedInitial x hx).trans (hselectedInitial y hy).symm) hu
    have hglobalEq (x : ℝ) (hx : x ∈ D) :
        EqOn global (selected x hx) (Ioo (-(radius x hx)) (radius x hx)) := by
      intro u hu
      have huD := hselectedDomain_subset x hx hu
      dsimp only [global]
      rw [dif_pos huD]
      exact hselectedAgree u huD x hx u (htRadius u huD) hu
    have hglobalIntegral : IsMIntegralCurveOn global
        (GeodesicODE.geodesicSpray I M) D := by
      intro t ht
      have htSelected := htRadius t ht
      have hderivAt := ((hselectedIntegral t ht) t htSelected).hasMFDerivAt
        (isOpen_Ioo.mem_nhds htSelected)
      have heq : global =ᶠ[𝓝 t] selected t ht := by
        filter_upwards [isOpen_Ioo.mem_nhds htSelected] with u hu
        exact hglobalEq t ht hu
      have hderiv := hderivAt.congr_of_eventuallyEq heq
      have htEq := hglobalEq t ht htSelected
      rw [htEq]
      exact hderiv.hasMFDerivWithinAt
    have hglobalInitial : global 0 = state := by
      have h0D : 0 ∈ D := by dsimp only [D]; constructor <;> linarith
      dsimp only [global]
      rw [dif_pos h0D, hselectedInitial 0 h0D]
    obtain ⟨right, hright, rightExtension, hrightIntegral, hrightAgree⟩ :=
      sprayOrbit_extend_right (show -R < R by linarith) hglobalIntegral
    obtain ⟨left, hleft, extension, hextIntegral, hextAgree⟩ :=
      sprayOrbit_extend_left (show -R < right by linarith) hrightIntegral
    let newRadius := min (-left) right
    have hnewRadius : R < newRadius := by
      dsimp only [newRadius]
      exact lt_min (by linarith) hright
    have hnewIntegral : IsMIntegralCurveOn extension
        (GeodesicODE.geodesicSpray I M) (Ioo (-newRadius) newRadius) := by
      apply hextIntegral.mono
      intro t ht
      have hleftBound : left ≤ -newRadius := by
        dsimp only [newRadius]
        linarith [min_le_left (-left) right]
      exact ⟨hleftBound.trans_lt ht.1, ht.2.trans_le (min_le_right _ _)⟩
    have hzeroRight : 0 ∈ Ioo (-R) right := by constructor <;> linarith
    have hzeroOld : 0 ∈ D := by dsimp only [D]; constructor <;> linarith
    have hnewInitial : extension 0 = state := by
      calc
        extension 0 = rightExtension 0 := hextAgree hzeroRight
        _ = global 0 := hrightAgree hzeroOld
        _ = state := hglobalInitial
    have hnewS : newRadius ∈ S := ⟨hRpos.trans hnewRadius, extension,
      hnewInitial, hnewIntegral⟩
    exact (not_lt_of_ge (le_csSup hSbounded hnewS)) hnewRadius
  rw [not_bddAbove_iff] at hSunbounded
  letI : T2Space (TangentBundle I M) :=
    GeodesicFlow.totalSpace_t2Space (fun x : M => TangentSpace I x)
  apply (exists_isMIntegralCurve_iff_exists_isMIntegralCurveOn_Ioo
    (GeodesicODE.geodesicSpray_contMDiff I M) state).2
  intro requested
  obtain ⟨radius, hradiusS, hrequested⟩ := hSunbounded requested
  obtain ⟨hradius, orbit, hinitial, hintegral⟩ := hradiusS
  refine ⟨orbit, hinitial, hintegral.mono ?_⟩
  exact Ioo_subset_Ioo (neg_le_neg hrequested.le) hrequested.le


lemma zeroTangentState_mem_endpointSource
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : NormalNeighborhood.TotallyNormalManifoldC2Package I M p) :
    NormalNeighborhood.zeroTangentState I p ∈ package.endpointEquiv.source := by
  let lower := package.coordinatePackage.toTotallyNormalCoordinatePackage
  let z₀ := NormalNeighborhood.zeroTangentState I p
  have hzeroSource : z₀ ∈ (extChartAt I.tangent z₀).source := mem_extChartAt_source z₀
  have hzeroCoordinate : extChartAt I.tangent z₀ z₀ = (lower.center, 0) := by
    rw [GeodesicODE.extChartAt_tangent_self]
    exact lower.zeroState_coordinates
  have hcoordinateTarget : (lower.center, 0) ∈ (extChartAt I.tangent z₀).target := by
    rw [← hzeroCoordinate]
    exact (extChartAt I.tangent z₀).map_source hzeroSource
  have hendpointTarget : lower.endpointEquiv (lower.center, 0) ∈
      (extChartAt I p).target ×ˢ (extChartAt I p).target := by
    rw [lower.map_centerState]
    constructor <;> rw [lower.center_eq] <;>
      exact (extChartAt I p).map_source (mem_extChartAt_source p)
  have hsource := package.coordinateState_mem_endpointSource hcoordinateTarget
    lower.centerState_mem_source hendpointTarget
  rw [← hzeroCoordinate] at hsource
  rw [(extChartAt I.tangent z₀).left_inv hzeroSource] at hsource
  exact hsource

set_option maxHeartbeats 8000000 in
theorem projectedGlobalSpray_edist_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {lift : ℝ → TangentBundle I M}
    (hlift : IsMIntegralCurve lift (GeodesicODE.geodesicSpray I M)) :
    ∀ t₀ : ℝ, ∃ δ > (0 : ℝ), ∀ s t : ℝ,
      |s - t₀| < δ → |t - t₀| < δ →
        edist (lift s).1 (lift t).1 =
          ENNReal.ofReal ‖(lift 0).2‖ * ENNReal.ofReal |t - s| := by
  intro t₀
  let p := (lift t₀).1
  let package := (NormalNeighborhood.totallyNormal_manifold_local_equiv_two I M p).some
  let lower := package.coordinatePackage.toTotallyNormalCoordinatePackage
  obtain ⟨innerRadius, hinnerRadius, hinner, hsegments⟩ :=
    NormalNeighborhood.exists_uniformRadialSegmentPackage package.coordinatePackage
  let scaledState : ℝ × ℝ → TangentBundle I M := fun times =>
    GeodesicFlow.fiberScale I ((times.2 - times.1) / lower.time) (lift times.1)
  have hscaledContinuous : Continuous scaledState := by
    have htimes : Continuous (fun times : ℝ × ℝ =>
        ((times.2 - times.1) / lower.time, lift times.1)) := by
      apply Continuous.prodMk
      · fun_prop
      · exact hlift.continuous.comp continuous_fst
    change Continuous ((fun data : ℝ × TangentBundle I M =>
      GeodesicFlow.fiberScale I data.1 data.2) ∘ fun times : ℝ × ℝ =>
        ((times.2 - times.1) / lower.time, lift times.1))
    exact (GeodesicFlow.fiberScale_joint_continuous I).comp htimes
  have hscaledCenter : scaledState (t₀, t₀) = NormalNeighborhood.zeroTangentState I p := by
    dsimp only [scaledState, p]
    rw [sub_self, zero_div]
    change (⟨(lift t₀).1, (0 : ℝ) • (lift t₀).2⟩ : TangentBundle I M) =
      ⟨(lift t₀).1, 0⟩
    exact TotalSpace.ext rfl (by simp)
  have hsourceNhd : scaledState ⁻¹' package.endpointEquiv.source ∈ 𝓝 (t₀, t₀) := by
    apply hscaledContinuous.continuousAt.preimage_mem_nhds
    rw [hscaledCenter]
    exact package.endpointEquiv.open_source.mem_nhds
      (zeroTangentState_mem_endpointSource package)
  obtain ⟨sourceRadius, hsourceRadius, hsourceBall⟩ := Metric.mem_nhds_iff.mp hsourceNhd
  have hbaseContinuous : Continuous (fun t => (lift t).1) :=
    (FiberBundle.continuous_proj E (TangentSpace I)).comp hlift.continuous
  have hpNeighborhood : p ∈ package.neighborhood := by
    exact NormalNeighborhood.center_mem_totallyNormalNeighborhood lower
  have hneighborhoodNhd : (fun t => (lift t).1) ⁻¹' package.neighborhood ∈ 𝓝 t₀ := by
    apply hbaseContinuous.continuousAt.preimage_mem_nhds
    exact package.neighborhood_open.mem_nhds hpNeighborhood
  obtain ⟨neighborhoodRadius, hneighborhoodRadius, hneighborhoodBall⟩ :=
    Metric.mem_nhds_iff.mp hneighborhoodNhd
  have hchartContinuous : ContinuousAt (fun t => extChartAt I p (lift t).1) t₀ := by
    exact (continuousAt_extChartAt p).comp_of_eq hbaseContinuous.continuousAt rfl
  have hcenterCoordinate : extChartAt I p (lift t₀).1 = lower.center := by
    exact lower.center_eq.symm
  have hinnerNhd : (fun t => extChartAt I p (lift t).1) ⁻¹'
      ball lower.center innerRadius ∈ 𝓝 t₀ := by
    apply hchartContinuous.preimage_mem_nhds
    rw [hcenterCoordinate]
    exact ball_mem_nhds _ hinnerRadius
  obtain ⟨innerTimeRadius, hinnerTimeRadius, hinnerTimeBall⟩ :=
    Metric.mem_nhds_iff.mp hinnerNhd
  let δ := min sourceRadius (min neighborhoodRadius innerTimeRadius)
  have hδ : 0 < δ := lt_min hsourceRadius (lt_min hneighborhoodRadius hinnerTimeRadius)
  refine ⟨δ, hδ, ?_⟩
  intro s t hs ht
  have hsSource : dist s t₀ < sourceRadius := by
    rw [Real.dist_eq]
    exact hs.trans_le (min_le_left _ _)
  have htSource : dist t t₀ < sourceRadius := by
    rw [Real.dist_eq]
    exact ht.trans_le (min_le_left _ _)
  have hstSource : scaledState (s, t) ∈ package.endpointEquiv.source := by
    apply hsourceBall
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hsSource, htSource⟩
  have hsNeighborhood : (lift s).1 ∈ package.neighborhood := by
    apply hneighborhoodBall
    rw [mem_ball, Real.dist_eq]
    exact hs.trans_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have htNeighborhood : (lift t).1 ∈ package.neighborhood := by
    apply hneighborhoodBall
    rw [mem_ball, Real.dist_eq]
    exact ht.trans_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hsInner : extChartAt I p (lift s).1 ∈ ball lower.center innerRadius := by
    apply hinnerTimeBall
    rw [mem_ball, Real.dist_eq]
    exact hs.trans_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have htInner : extChartAt I p (lift t).1 ∈ ball lower.center innerRadius := by
    apply hinnerTimeBall
    rw [mem_ball, Real.dist_eq]
    exact ht.trans_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hsPair := hinner hsInner
  have htPair := hinner htInner
  let ratio := (t - s) / lower.time
  let shifted : ℝ → TangentBundle I M := lift ∘ (· + s)
  let candidate : ℝ → TangentBundle I M :=
    GeodesicFlow.fiberScale I ratio ∘ shifted ∘ (· * ratio)
  have hcandidateIntegral : IsMIntegralCurveOn candidate
      (GeodesicODE.geodesicSpray I M)
      (Ioo (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
        (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε)) := by
    have hrescaled := GeodesicFlow.orbit_timeRescale I M ratio
      ((hlift.comp_add s).isMIntegralCurveOn univ)
    apply hrescaled.mono
    intro u hu
    exact mem_univ _
  have hcandidateZero : candidate 0 = scaledState (s, t) := by
    simp [candidate, shifted, scaledState, ratio]
  have hcandidateStart : (candidate 0).1 = (lift s).1 := by
    simp [candidate, shifted, GeodesicFlow.fiberScale]
  have hcandidateEnd : (candidate lower.time).1 = (lift t).1 := by
    change (lift (lower.time * ratio + s)).1 = (lift t).1
    have htime : lower.time * ratio + s = t := by
      dsimp only [ratio]
      field_simp [lower.time_pos.ne']
      ring
    rw [htime]
  have hagree := package.radialOrbit_unique_of_endpoints hsNeighborhood htNeighborhood
    hcandidateIntegral (by rw [hcandidateZero]; exact hstSource)
      hcandidateStart hcandidateEnd
  have hzeroMem : (0 : ℝ) ∈ Ioo
      (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
      (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε) := by
    constructor <;> linarith [package.intrinsicFlowPackage.coordinatePackage.variation.ε_pos]
  have htimeMem : lower.time ∈ Ioo
      (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
      (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε) := by
    change lower.time ∈ Ioo
      (0 - lower.intrinsicFlowPackage.coordinatePackage.variation.ε)
      (0 + lower.intrinsicFlowPackage.coordinatePackage.variation.ε)
    rw [lower.intrinsicFlowPackage_epsilon]
    exact lower.time_mem
  have hscaledInitial : scaledState (s, t) =
      package.initialState (lift s).1 (lift t).1 := by
    calc
      scaledState (s, t) = candidate 0 := hcandidateZero.symm
      _ = package.radialOrbit (lift s).1 (lift t).1 0 := hagree hzeroMem
      _ = package.initialState (lift s).1 (lift t).1 :=
        NormalNeighborhood.radialOrbit_zero package hsNeighborhood htNeighborhood
  obtain ⟨_, hstart, hend, _, hglobalBase⟩ := hsegments
    (extChartAt I p (lift s).1) hsInner (extChartAt I p (lift t).1) htInner
  have hsChart : (lift s).1 ∈ (extChartAt I p).source := by
    rw [extChartAt_source]
    exact hsNeighborhood.1
  have htChart : (lift t).1 ∈ (extChartAt I p).source := by
    rw [extChartAt_source]
    exact htNeighborhood.1
  have hglobalBase' : Manifold.pathELength I
      (lower.radialPathBetween (extChartAt I p (lift s).1)
        (extChartAt I p (lift t).1)) 0 lower.time =
      Manifold.riemannianEDist I (lift s).1 (lift t).1 := by
    simpa only [lower, (extChartAt I p).left_inv hsChart,
      (extChartAt I p).left_inv htChart] using hglobalBase
  have hglobal : Manifold.pathELength I
      (lower.radialPathBetween (extChartAt I p (lift s).1)
        (extChartAt I p (lift t).1)) 0 lower.time =
      Manifold.riemannianEDist I
        (lower.radialPathBetween (extChartAt I p (lift s).1)
          (extChartAt I p (lift t).1) 0)
        (lower.radialPathBetween (extChartAt I p (lift s).1)
          (extChartAt I p (lift t).1) lower.time) := by
    rw [hstart, hend, (extChartAt I p).left_inv hsChart,
      (extChartAt I p).left_inv htChart]
    exact hglobalBase'
  have henergy : NormalNeighborhood.coordinateEnergy I M p
      (lower.initialState (extChartAt I p (lift s).1)
        (extChartAt I p (lift t).1)) = (|ratio| * ‖(lift s).2‖) ^ 2 := by
    calc
      NormalNeighborhood.coordinateEnergy I M p
          (lower.initialState (extChartAt I p (lift s).1)
            (extChartAt I p (lift t).1)) =
          NormalNeighborhood.coordinateEnergy I M p
            (extChartAt I.tangent (NormalNeighborhood.zeroTangentState I p)
              (package.initialState (lift s).1 (lift t).1)) := by
                rw [package.initialState_coordinates hsNeighborhood htNeighborhood]
      _ = NormalNeighborhood.coordinateEnergy I M p
            (extChartAt I.tangent (NormalNeighborhood.zeroTangentState I p)
              (scaledState (s, t))) := by rw [hscaledInitial]
      _ = ‖(scaledState (s, t)).2‖ ^ 2 :=
        coordinateEnergy_eq_norm_sq p (scaledState (s, t)) (by
          change (lift s).1 ∈ (extChartAt I p).source
          exact hsChart)
      _ = (|ratio| * ‖(lift s).2‖) ^ 2 := by
        change ‖(GeodesicFlow.fiberScale I ratio (lift s)).2‖ ^ 2 = _
        rw [GeodesicFlow.fiberScale_norm]
  have hspeedEq : ‖(lift s).2‖ = ‖(lift 0).2‖ := by
    let a := min s 0 - 1
    let b := max s 0 + 1
    apply sprayEnergy_eq (hlift.isMIntegralCurveOn (Ioo a b))
    · dsimp only [a, b]
      constructor <;> linarith [min_le_left s 0, le_max_left s 0]
    · dsimp only [a, b]
      constructor <;> linarith [min_le_right s 0, le_max_right s 0]
  rw [IsRiemannianManifold.out (I := I)]
  calc
    Manifold.riemannianEDist I (lift s).1 (lift t).1 =
        Manifold.riemannianEDist I
          (lower.radialPathBetween (extChartAt I p (lift s).1)
            (extChartAt I p (lift t).1) 0)
          (lower.radialPathBetween (extChartAt I p (lift s).1)
            (extChartAt I p (lift t).1) lower.time) := by
              rw [hstart, hend, (extChartAt I p).left_inv hsChart,
                (extChartAt I p).left_inv htChart]
    _ = ENNReal.ofReal (|lower.time - 0| * Real.sqrt
          (NormalNeighborhood.coordinateEnergy I M p
            (lower.initialState (extChartAt I p (lift s).1)
              (extChartAt I p (lift t).1)))) :=
      lower.radialPathBetween_riemannianEDist_eq hsPair htPair hglobal
        ⟨le_rfl, lower.time_pos.le⟩ ⟨lower.time_pos.le, le_rfl⟩
    _ = ENNReal.ofReal (|t - s| * ‖(lift 0).2‖) := by
      rw [henergy, Real.sqrt_sq (mul_nonneg (abs_nonneg _) (norm_nonneg _)),
        hspeedEq]
      congr 1
      rw [sub_zero, abs_of_pos lower.time_pos]
      dsimp only [ratio]
      rw [abs_div, abs_of_pos lower.time_pos]
      field_simp [lower.time_pos.ne']
    _ = ENNReal.ofReal ‖(lift 0).2‖ * ENNReal.ofReal |t - s| := by
      rw [ENNReal.ofReal_mul (abs_nonneg _)]
      exact mul_comm _ _

theorem projectedGlobalSpray_isGeodesic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {lift : ℝ → TangentBundle I M}
    (hlift : IsMIntegralCurve lift (GeodesicODE.geodesicSpray I M)) :
    LeanEval.Geometry.IsGeodesic (fun t => (lift t).1) := by
  let speed : NNReal := ⟨‖(lift 0).2‖, norm_nonneg _⟩
  refine ⟨speed, ?_⟩
  intro t₀
  obtain ⟨δ, hδ, hlocal⟩ := projectedGlobalSpray_edist_eq hlift t₀
  refine ⟨δ, hδ, ?_⟩
  intro s t hs ht
  rw [hlocal s t hs ht, ENNReal.coe_nnreal_eq]
  rfl


set_option maxHeartbeats 8000000 in
theorem completeSpace_isGeodesicallyComplete
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [CompleteSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] :
    LeanEval.Geometry.IsGeodesicallyComplete M := by
  intro a b γ hab
  rintro ⟨c, hlocal⟩
  by_cases hc0 : c = 0
  · let middle := (a + b) / 2
    have hmiddle : middle ∈ Ioo a b := by
      dsimp only [middle]
      constructor <;> linarith
    have hlipschitz := restrictedGeodesic_lipschitzOnWith hlocal
    have hconstant (t : ℝ) (ht : t ∈ Ioo a b) : γ t = γ middle := by
      apply edist_eq_zero.mp
      have hbound := hlipschitz ht hmiddle
      have hle : edist (γ t) (γ middle) ≤ 0 := by
        simpa only [hc0, ENNReal.coe_zero, zero_mul] using hbound
      exact le_antisymm hle (by simp)
    let extension : ℝ → M := fun _ => γ middle
    refine ⟨extension, ?_, ?_⟩
    · refine ⟨0, ?_⟩
      intro t₀
      refine ⟨1, zero_lt_one, ?_⟩
      intro s t _ _
      simp [extension]
    · intro t ht
      exact (hconstant t ht).symm
  · have hc : 0 < (c : ℝ) :=
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc0)
    obtain ⟨⟨lift, hlift, hprojection, _, _⟩⟩ :=
      NormalNeighborhood.restrictedGeodesic_hasLift (I := I) (M := M) hlocal hc
    let middle := (a + b) / 2
    have hmiddle : middle ∈ Ioo a b := by
      dsimp only [middle]
      constructor <;> linarith
    obtain ⟨orbit, horbitZero, horbit⟩ := exists_globalSprayOrbit (lift middle)
    let shifted : ℝ → TangentBundle I M := orbit ∘ (· - middle)
    have hshifted : IsMIntegralCurve shifted (GeodesicODE.geodesicSpray I M) := by
      simpa only [shifted, sub_eq_add_neg] using horbit.comp_add (-middle)
    have hshiftedMiddle : shifted middle = lift middle := by
      simp only [shifted, sub_self, Function.comp_apply, horbitZero]
    have hagree : EqOn shifted lift (Ioo a b) :=
      GeodesicFlow.localOrbit_unique I M hmiddle
        (hshifted.isMIntegralCurveOn (Ioo a b)) hlift hshiftedMiddle
    let extension : ℝ → M := fun t => (shifted t).1
    refine ⟨extension, ?_, ?_⟩
    · exact projectedGlobalSpray_isGeodesic hshifted
    · intro t ht
      dsimp only [extension]
      rw [hagree ht]
      exact hprojection t ht

end Submission.GeodesicExtension

namespace Submission.GeodesicExtension

/- Compatibility names for the fixed informal spine. The compiled endpoint
continuation uses the stronger compact-tail argument instead of exposing each
coordinate-limit construction separately. -/
abbrev acceleration_bounded_in_chart := @lift_tail_compact
abbrev endpoint_velocity_cauchy := @lift_tail_compact
abbrev endpoint_tangent_limit := @lift_tail_compact
abbrev oldStateClosed := @sprayOrbit_extend_right
abbrev oldStateClosed_integralEquation := @sprayOrbit_extend_right
abbrev restart_at_endpoint := @sprayOrbit_extend_right
abbrev restart_eq_oldStateClosed := @sprayOrbit_extend_right
abbrev patch_restart := @sprayOrbit_extend_right
abbrev chain_sUnion_extension := @exists_globalSprayOrbit
abbrev exists_maximal_extension := @exists_globalSprayOrbit
abbrev maximal_right_eq_top := @sprayOrbit_extend_right
abbrev maximal_left_eq_bot := @sprayOrbit_extend_left

end Submission.GeodesicExtension
