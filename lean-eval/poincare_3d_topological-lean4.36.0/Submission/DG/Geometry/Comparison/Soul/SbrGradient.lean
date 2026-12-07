-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Soul/SbrRightTangent.lean, DifferentialGeometry/Geometry/Comparison/Soul/SbrDirectionalConcavity.lean, DifferentialGeometry/Geometry/Comparison/Soul/SbrGradient.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Submission.DG.Geometry.Comparison.Soul.SbrDirectional
import Submission.DG.Geometry.Comparison.Soul.NormalExpDerivative
import Submission.DG.Geometry.Geodesic.Maximal.Rescaling
import Submission.DG.Geometry.Comparison.Soul.SbrGradientAlgebra
import Submission.DG.Geometry.Exponential.MinimizingGeodesic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/SbrRightTangent.lean ======
section


set_option autoImplicit false

noncomputable section

open Asymptotics Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold NNReal ENNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

section ChartDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
theorem exists_lipschitzOnWith_extChartAt_symm (p : M) :
    ∃ C : ℝ≥0, 0 < C ∧ ∃ r : ℝ, 0 < r ∧
      Metric.ball (extChartAt I p p) r ⊆ (extChartAt I p).target ∧
      LipschitzOnWith C (extChartAt I p).symm
        (Metric.ball (extChartAt I p p) r) := by
  obtain ⟨C, hCpos, hC⟩ := eventually_enorm_mfderivWithin_symm_extChartAt_lt I p
  have hC' : ∀ᶠ y in 𝓝 (extChartAt I p p),
      ‖mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) y‖ₑ < C := by
    simpa only [ModelWithCorners.Boundaryless.range_eq_univ, nhdsWithin_univ] using hC
  have htarget : (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) := by
    simpa only [ModelWithCorners.Boundaryless.range_eq_univ, nhdsWithin_univ] using
      extChartAt_target_mem_nhdsWithin (I := I) p
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem htarget hC')
  refine ⟨C, hCpos, r, hr, fun z hz => (hball hz).1, ?_⟩
  intro u hu v hv
  let η := ContinuousAffineMap.lineMap (R := ℝ) u v
  let γ : ℝ → M := (extChartAt I p).symm ∘ η
  have hη : ∀ t ∈ Icc (0 : ℝ) 1,
      η t ∈ (extChartAt I p).target ∧
      ‖mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) (η t)‖ₑ < C := by
    intro t ht
    apply hball
    exact (convex_ball (extChartAt I p p) r).lineMap_mem hu hv ht
  have hηsmooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η (Icc 0 1) := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have hlength : riemannianEDist I ((extChartAt I p).symm u)
      ((extChartAt I p).symm v) ≤ pathELength I γ 0 1 := by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm p).comp hηsmooth (fun t ht => (hη t ht).1)
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
  rw [IsRiemannianManifold.out (I := I)]
  apply hlength.trans
  rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc (fun t ht => ?_)
  have hchain : mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t =
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) (η t)).comp
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η (Icc 0 1) t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (hη t ht).1
    · exact hηsmooth.mdifferentiableOn one_ne_zero t ht
    · exact fun t ht => extChartAt_target_subset_range p (hη t ht).1
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have happly : mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t (1 : ℝ) =
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) (η t))
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η (Icc 0 1) t (1 : ℝ)) :=
    congrArg (fun A => A (1 : ℝ)) hchain
  rw [happly]
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  gcongr
  · exact (hη t ht).2.le
  · simp only [mfderivWithin_eq_fderivWithin]
    exact le_of_eq rfl

theorem exists_dist_le_extChartAt (p : M) :
    ∃ C : ℝ≥0, 0 < C ∧ ∃ U : Set M, U ∈ 𝓝 p ∧
      ∀ x ∈ U, ∀ y ∈ U,
        dist x y ≤ C * ‖extChartAt I p x - extChartAt I p y‖ := by
  obtain ⟨C, hC, r, hr, _, hLip⟩ := exists_lipschitzOnWith_extChartAt_symm (I := I) p
  let U := (extChartAt I p).source ∩
    (extChartAt I p) ⁻¹' Metric.ball (extChartAt I p p) r
  have hU : U ∈ 𝓝 p := inter_mem (extChartAt_source_mem_nhds (I := I) p)
    ((continuousAt_extChartAt (I := I) p).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  refine ⟨C, hC, U, hU, ?_⟩
  intro x hx y hy
  have h := hLip.dist_le_mul _ hx.2 _ hy.2
  rw [(extChartAt I p).left_inv hx.1, (extChartAt I p).left_inv hy.1,
    dist_eq_norm] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem tendsto_dist_div_sub_of_same_right_velocity
    {α β : ℝ → M} {t₀ : ℝ}
    {A : TangentSpace 𝓘(ℝ, ℝ) t₀ →L[ℝ] TangentSpace I (α t₀)}
    {B : TangentSpace 𝓘(ℝ, ℝ) t₀ →L[ℝ] TangentSpace I (β t₀)}
    (hα : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I α (Ici t₀) t₀ A)
    (hβ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I β (Ici t₀) t₀ B)
    (hab : α t₀ = β t₀) (hvel : (A (1 : ℝ) : E) = (B (1 : ℝ) : E)) :
    Tendsto (fun t => dist (α t) (β t) / (t - t₀)) (𝓝[>] t₀) (𝓝 0) := by
  let p := α t₀
  let φ := extChartAt I p
  have hφa : MDifferentiableAt I 𝓘(ℝ, E) φ (α t₀) :=
    mdifferentiableAt_extChartAt (mem_chart_source H p)
  have hφb : MDifferentiableAt I 𝓘(ℝ, E) φ (β t₀) := by
    rw [← hab]
    exact hφa
  have hca := ((hφa.hasMFDerivAt.comp_hasMFDerivWithinAt t₀ hα).hasFDerivWithinAt
    (E := ℝ) (E' := E)).hasDerivWithinAt (F := E)
  have hcb := ((hφb.hasMFDerivAt.comp_hasMFDerivWithinAt t₀ hβ).hasFDerivWithinAt
    (E := ℝ) (E' := E)).hasDerivWithinAt (F := E)
  have hchartB : mfderiv I 𝓘(ℝ, E) (extChartAt I (α t₀)) (β t₀) =
      ContinuousLinearMap.id ℝ E := by
    rw [← hab]
    exact mfderiv_extChartAt_self
  have ha : HasDerivWithinAt (φ ∘ α) (show E from A (1 : ℝ)) (Ici t₀) t₀ := by
    convert! hca using 1
    simp only [φ, p, mfderiv_extChartAt_self]
    rfl
  have hb : HasDerivWithinAt (φ ∘ β) (show E from B (1 : ℝ)) (Ici t₀) t₀ := by
    convert! hcb using 1
    simp only [φ, p, hchartB]
    rfl
  have hzero : (fun t => φ (α t) - φ (β t)) =o[𝓝[Ici t₀] t₀] fun t => t - t₀ := by
    have h := (ha.sub hb).isLittleO
    simpa only [Pi.sub_apply, Function.comp_apply, hab, hvel, sub_self, smul_zero, sub_zero]
      using h
  obtain ⟨C, _, U, hU, hbound⟩ := exists_dist_le_extChartAt (I := I) p
  have hαU := hα.continuousWithinAt.preimage_mem_nhdsWithin hU
  have hUβ : U ∈ 𝓝 (β t₀) := by simpa only [p, hab] using hU
  have hβU := hβ.continuousWithinAt.preimage_mem_nhdsWithin hUβ
  have hO : (fun t => dist (α t) (β t)) =O[𝓝[Ici t₀] t₀]
      (fun t => φ (α t) - φ (β t)) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [hαU, hβU] with t htα htβ
    simpa only [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using hbound _ htα _ htβ
  exact ((hO.trans_isLittleO hzero).mono
    (nhdsWithin_mono _ Ioi_subset_Ici_self)).tendsto_div_nhds_zero

end ChartDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem tendsto_intrinsicRightDerivative_of_right_velocity
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    {γ : ℝ → M}
    {A : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] TangentSpace I (γ 0)}
    (hγ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ (Ici 0) 0 A)
    (hconc : ConcaveOn ℝ univ (fun t =>
      F (intrinsicGeodesic g hEnorm (γ 0) (A (1 : ℝ)) t))) :
    Tendsto (fun t => (F (γ t) - F (γ 0)) / t) (𝓝[>] 0)
      (𝓝 (intrinsicRightDerivative g hEnorm F (γ 0) (A (1 : ℝ)))) := by
  let η := intrinsicGeodesic g hEnorm (γ 0) (A (1 : ℝ))
  have hη : MDifferentiableAt 𝓘(ℝ, ℝ) I η (0 : ℝ) :=
    (intrinsicGeodesic_contMDiff g hEnorm (γ 0) (A (1 : ℝ))).contMDiffAt
      |>.mdifferentiableAt (by simp)
  have hdist : Tendsto (fun t => dist (γ t) (η t) / t) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_dist_div_sub_of_same_right_velocity hγ
      hη.hasMFDerivAt.hasMFDerivWithinAt
      (by simp [η]) (intrinsicGeodesic_mfderiv_zero g hEnorm (γ 0) (A (1 : ℝ))).symm
    simpa only [sub_zero] using h
  have herr : Tendsto (fun t => (F (γ t) - F (η t)) / t) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hupper := (tendsto_const_nhds.mul hdist :
      Tendsto (fun t => (L : ℝ) * (dist (γ t) (η t) / t)) (𝓝[>] 0) (𝓝 ((L : ℝ) * 0)))
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [mul_zero] using hupper)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    have h := hF.dist_le_mul (γ t) (η t)
    rw [Real.dist_eq] at h
    simpa only [Real.norm_eq_abs, abs_div, abs_of_pos htpos, mul_div_assoc] using
      div_le_div_of_nonneg_right h htpos.le
  have hlim := tendsto_intrinsicRightDerivative g hEnorm F (γ 0) (A (1 : ℝ)) hconc
  have h := herr.add hlim
  simp only [zero_add] at h
  apply h.congr'
  exact Eventually.of_forall fun t => by dsimp only [η]; ring

end DifferentialGeometry.Geometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/SbrRightTangent.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/SbrDirectionalConcavity.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

section CurveCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [I.Boundaryless] in
private theorem contMDiffAt_scaled_tangent_curve
    {ζ : ℝ → TangentBundle I M} {t : ℝ}
    (hζ : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1 ζ t) (a : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1
      (fun s => (⟨(ζ s).proj, a • (ζ s).snd⟩ : TangentBundle I M)) t := by
  have hs := Bundle.contMDiffAt_totalSpace.mp hζ
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨hs.1, ?_⟩
  have hcoord : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1
      (fun s => a • (trivializationAt E (TangentSpace I) (ζ t).proj (ζ s)).2) t := by
    rw [contMDiffAt_iff_contDiffAt]
    exact (contMDiffAt_iff_contDiffAt.mp hs.2).const_smul a
  apply hcoord.congr_of_eventuallyEq
  have hsrc : ∀ᶠ s in 𝓝 t, (ζ s).proj ∈ (chartAt H (ζ t).proj).source :=
    hs.1.continuousAt.preimage_mem_nhds
      ((chartAt H (ζ t).proj).open_source.mem_nhds (mem_chart_source H (ζ t).proj))
  filter_upwards [hsrc] with s hs
  exact chartFiberCoord_fiberScale (I := I) (ζ t).proj a hs

omit [I.Boundaryless] in
set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_fixedChart_curve
    {γ : ℝ → M} {p : M} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0)
    (hγ0 : γ 0 = p) :
    HasDerivAt (fun t => extChartAt I p (γ t))
      (show E from mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) 0 := by
  have hchart : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I p) (γ 0) := by
    rw [hγ0]
    exact mdifferentiableAt_extChartAt (mem_chart_source H p)
  have h := ((hchart.hasMFDerivAt.comp 0 hγ.hasMFDerivAt).hasFDerivAt
    (E := ℝ) (E' := E)).hasDerivAt (F := E)
  have hchartId : mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ 0) =
      ContinuousLinearMap.id ℝ E := by
    rw [hγ0]
    exact mfderiv_extChartAt_self
  convert! h using 1
  rw [hchartId]
  rfl

end CurveCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

set_option backward.isDefEq.respectTransparency false in
theorem exists_intrinsicGeodesic_interpolation_at_zero
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (p : M) (v w : TangentSpace I p) (a : ℝ) :
    ∃ γ : ℝ → M, γ 0 = p ∧ ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ 0 ∧
      (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) : E) = (1 - a) • v + a • w ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∃ q : M, ∃ u : TangentSpace I q,
        intrinsicGeodesic g hEnorm q u 0 = intrinsicGeodesic g hEnorm p v t ∧
        intrinsicGeodesic g hEnorm q u 1 = intrinsicGeodesic g hEnorm p w t ∧
        γ t = intrinsicGeodesic g hEnorm q u a := by
  let α := intrinsicGeodesic g hEnorm p v
  let β := intrinsicGeodesic g hEnorm p w
  let τ : ℝ → M × M := fun t => (α t, β t)
  let ζ : ℝ → TangentBundle I M := fun t => diagExpInv g hEnorm p (τ t)
  let p₀ : TangentBundle I M := ⟨p, (0 : E)⟩
  let z : ℝ → E × E := fun t => extChartAt I.tangent p₀ (ζ t)
  let Θ : ℝ → ℝ → M := fun c t =>
    expMapIntrinsic g hEnorm (ζ t).proj (c • (ζ t).snd)
  have hα0 : α 0 = p := intrinsicGeodesic_zero g hEnorm p v
  have hβ0 : β 0 = p := intrinsicGeodesic_zero g hEnorm p w
  have hτ0 : τ 0 = (p, p) := Prod.ext hα0 hβ0
  have hα : ContMDiffAt 𝓘(ℝ, ℝ) I 1 α 0 :=
    ((intrinsicGeodesic_contMDiff g hEnorm p v).of_le (by simp)).contMDiffAt
  have hβ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 β 0 :=
    ((intrinsicGeodesic_contMDiff g hEnorm p w).of_le (by simp)).contMDiffAt
  have hτ : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod I) 1 τ 0 := hα.prodMk hβ
  have hζ0 : ζ 0 = p₀ := by
    dsimp only [ζ]
    rw [hτ0]
    exact diagExpInv_center g hEnorm p
  have hζ : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1 ζ 0 := by
    have hInv : ContMDiffAt (I.prod I) I.tangent 1 (diagExpInv g hEnorm p) (τ 0) := by
      rw [hτ0]
      exact diagExpInv_contMDiffAt g hEnorm p
    exact hInv.comp 0 hτ
  have hz0 : z 0 = (extChartAt I p p, 0) := by
    dsimp only [z]
    rw [hζ0]
    rw [TangentBundle.extChartAt_tangent_zero_apply_chartFiber (I := I) p
      (p := p₀) (mem_chart_source H p)]
    exact Prod.ext rfl (TangentBundle.chartFiberCoord_self_zero (I := I) p)
  have hz : ContDiffAt ℝ 1 z 0 := by
    have hchart : ContMDiffAt I.tangent 𝓘(ℝ, E × E) 1
        (extChartAt I.tangent p₀) (ζ 0) := by
      rw [hζ0]
      exact contMDiffAt_extChartAt
    exact contMDiffAt_iff_contDiffAt.mp (hchart.comp 0 hζ)
  let z' : E × E := deriv z 0
  have hzd : HasDerivAt z z' 0 := (hz.differentiableAt one_ne_zero).hasDerivAt
  have hzd₁ : HasDerivAt (fun t => (z t).1) z'.1 0 :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E) (p := z 0)).comp_hasDerivAt 0 hzd
  have hzd₂ : HasDerivAt (fun t => (z t).2) z'.2 0 :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := E) (p := z 0)).comp_hasDerivAt 0 hzd
  have hscale (c : ℝ) : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1
      (fun t => (⟨(ζ t).proj, c • (ζ t).snd⟩ : TangentBundle I M)) 0 :=
    contMDiffAt_scaled_tangent_curve hζ c
  have hΘ (c : ℝ) : ContMDiffAt 𝓘(ℝ, ℝ) I 1 (Θ c) 0 :=
    ((intrinsicExp_smooth g hEnorm).of_le (by simp)).contMDiffAt.comp 0 (hscale c)
  have hΘ0 (c : ℝ) : Θ c 0 = p := by
    dsimp only [Θ]
    rw [hζ0]
    change expMapIntrinsic g hEnorm p (c • (0 : TangentSpace I p)) = p
    rw [smul_zero, expMapIntrinsic_zero]
  have hbase : ∀ᶠ t in 𝓝 (0 : ℝ), (ζ t).proj ∈ (chartAt H p).source := by
    have hproj := (Bundle.contMDiffAt_totalSpace.mp hζ).1.continuousAt
    apply hproj.preimage_mem_nhds
    simpa only [hζ0, p₀] using
      (chartAt H p).open_source.mem_nhds (mem_chart_source H p)
  have hΘd (c : ℝ) : HasDerivAt (fun t => extChartAt I p (Θ c t))
      (z'.1 + c • z'.2) 0 := by
    have hsource : ∀ᶠ t in 𝓝 (0 : ℝ),
        (⟨(ζ t).proj, c • (ζ t).snd⟩ : TangentBundle I M) ∈
          (extChartAt I.tangent p₀).source := by
      apply (hscale c).continuousAt.preimage_mem_nhds
      rw [hζ0]
      simpa only [p₀, smul_zero] using
        extChartAt_source_mem_nhds (I := I.tangent) p₀
    have hgerm : (fun t => extChartAt I p (Θ c t)) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => tangentChartExp g hEnorm p ((z t).1, c • (z t).2)) := by
      filter_upwards [hbase, hsource] with t ht hs
      have hrescale :
          extChartAt I.tangent p₀
              (⟨(ζ t).proj, c • (ζ t).snd⟩ : TangentBundle I M) =
            ((z t).1, c • (z t).2) :=
        extChartAt_tangent_zero_fiberScale (I := I) p c ht
      rw [← hrescale, tangentChartExp_apply,
        (extChartAt I.tangent p₀).left_inv hs]
    have he : HasFDerivAt (tangentChartExp g hEnorm p)
        (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)
        ((z 0).1, c • (z 0).2) := by
      rw [hz0]
      simpa only [smul_zero] using tangentChartExp_hasFDerivAt_zero g hEnorm p
    have hd := he.comp_hasDerivAt 0 (hzd₁.prodMk (hzd₂.const_smul c))
    change HasDerivAt
      (fun t => tangentChartExp g hEnorm p ((z t).1, c • (z t).2))
      (z'.1 + c • z'.2) 0 at hd
    exact hd.congr_of_eventuallyEq hgerm
  have hproj : ∀ᶠ t in 𝓝 (0 : ℝ), (ζ t).proj = α t := by
    have ht : Tendsto τ (𝓝 (0 : ℝ)) (𝓝 (p, p)) := by
      simpa only [ContinuousAt, hτ0] using hτ.continuousAt
    exact ht.eventually (diagExpInv_proj g hEnorm p)
  have hend : ∀ᶠ t in 𝓝 (0 : ℝ),
      expMapIntrinsic g hEnorm (ζ t).proj (ζ t).snd = β t := by
    have ht : Tendsto τ (𝓝 (0 : ℝ)) (𝓝 (p, p)) := by
      simpa only [ContinuousAt, hτ0] using hτ.continuousAt
    exact ht.eventually (expIntr_diagExpInv g hEnorm p)
  have hΘzero : Θ 0 =ᶠ[𝓝 (0 : ℝ)] α := by
    filter_upwards [hproj] with t ht
    simpa only [Θ, zero_smul, expMapIntrinsic_zero] using ht
  have hΘone : Θ 1 =ᶠ[𝓝 (0 : ℝ)] β := by
    filter_upwards [hend] with t ht
    simpa only [Θ, one_smul] using ht
  have hαd : HasDerivAt (fun t => extChartAt I p (α t)) v 0 := by
    simpa only [α, intrinsicGeodesic_mfderiv_zero] using
      hasDerivAt_fixedChart_curve (hα.mdifferentiableAt one_ne_zero) hα0
  have hβd : HasDerivAt (fun t => extChartAt I p (β t)) w 0 := by
    simpa only [β, intrinsicGeodesic_mfderiv_zero] using
      hasDerivAt_fixedChart_curve (hβ.mdifferentiableAt one_ne_zero) hβ0
  have ha : z'.1 = v := by
    have hd := (hΘd 0).congr_of_eventuallyEq (hΘzero.symm.fun_comp (extChartAt I p))
    simpa only [zero_smul, add_zero] using hd.unique hαd
  have hab : z'.1 + z'.2 = w := by
    have hd := (hΘd 1).congr_of_eventuallyEq (hΘone.symm.fun_comp (extChartAt I p))
    simpa only [one_smul] using hd.unique hβd
  have hb : z'.2 = w - v := by
    rw [ha] at hab
    apply eq_sub_iff_add_eq.mpr
    simpa only [add_comm] using hab
  refine ⟨Θ a, hΘ0 a, hΘ a, ?_, ?_⟩
  · have hv := (hΘd a).unique
      (hasDerivAt_fixedChart_curve ((hΘ a).mdifferentiableAt one_ne_zero) (hΘ0 a))
    rw [ha, hb] at hv
    calc
      (mfderiv 𝓘(ℝ, ℝ) I (Θ a) 0 (1 : ℝ) : E) = v + a • (w - v) := hv.symm
      _ = (1 - a) • v + a • w := by
        rw [smul_sub, sub_smul, one_smul]
        abel
  · filter_upwards [hproj, hend] with t ht he
    refine ⟨(ζ t).proj, (ζ t).snd, ?_, ?_, ?_⟩
    · simpa only [intrinsicGeodesic_zero] using ht
    · simpa only [expMapIntrinsic_def] using he
    · exact intrinsicGeodesic_smul g hEnorm (ζ t).proj (ζ t).snd a

set_option backward.isDefEq.respectTransparency false in
theorem concaveOn_intrinsicRightDerivative
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hconc : ∀ (q : M) (u : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q u t)))
    (p : M) : ConcaveOn ℝ univ (intrinsicRightDerivative g hEnorm F p) := by
  refine ⟨convex_univ, ?_⟩
  intro v _ w _ a b ha hb hab
  obtain ⟨γ, hγ0, hγ, hvel, hsegments⟩ :=
    exists_intrinsicGeodesic_interpolation_at_zero g hEnorm p v w b
  have hvel' : (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) : E) = a • v + b • w := by
    simpa only [show 1 - b = a by linarith] using hvel
  have hright := tendsto_intrinsicRightDerivative_of_right_velocity g hEnorm hF
    (hγ.mdifferentiableAt one_ne_zero).hasMFDerivAt.hasMFDerivWithinAt (hconc _ _)
  have hright' : Tendsto (fun t => (F (γ t) - F p) / t) (𝓝[>] 0)
      (𝓝 (intrinsicRightDerivative g hEnorm F p (a • v + b • w))) := by
    rw [hvel'] at hright
    rw [hγ0] at hright
    exact hright
  have hv := tendsto_intrinsicRightDerivative g hEnorm F p v (hconc p v)
  have hw := tendsto_intrinsicRightDerivative g hEnorm F p w (hconc p w)
  have hleft : Tendsto
      (fun t => a * ((F (intrinsicGeodesic g hEnorm p v t) - F p) / t) +
        b * ((F (intrinsicGeodesic g hEnorm p w t) - F p) / t)) (𝓝[>] 0)
      (𝓝 (a * intrinsicRightDerivative g hEnorm F p v +
        b * intrinsicRightDerivative g hEnorm F p w)) :=
    (tendsto_const_nhds.mul hv).add (tendsto_const_nhds.mul hw)
  change a * intrinsicRightDerivative g hEnorm F p v +
    b * intrinsicRightDerivative g hEnorm F p w ≤
      intrinsicRightDerivative g hEnorm F p (a • v + b • w)
  apply le_of_tendsto_of_tendsto hleft hright'
  filter_upwards [hsegments.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with t ht htpos
  obtain ⟨q, u, hu0, hu1, hub⟩ := ht
  have hpoint := (hconc q u).2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) ha hb hab
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hpoint
  rw [hu0, hu1, ← hub] at hpoint
  have hsum : a * F p + b * F p = F p := by rw [← add_mul, hab, one_mul]
  have hnum : a * (F (intrinsicGeodesic g hEnorm p v t) - F p) +
      b * (F (intrinsicGeodesic g hEnorm p w t) - F p) ≤ F (γ t) - F p := by
    nlinarith [hpoint, hsum]
  simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right hnum htpos.le

theorem intrinsicRightDerivative_superadditive
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hconc : ∀ (q : M) (u : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q u t)))
    (p : M) (v w : TangentSpace I p) :
    intrinsicRightDerivative g hEnorm F p v + intrinsicRightDerivative g hEnorm F p w ≤
      intrinsicRightDerivative g hEnorm F p (v + w) := by
  have hc := concaveOn_intrinsicRightDerivative g hEnorm hF hconc p
  have hm : (1 / 2 : ℝ) • intrinsicRightDerivative g hEnorm F p v +
      (1 / 2 : ℝ) • intrinsicRightDerivative g hEnorm F p w ≤
        intrinsicRightDerivative g hEnorm F p ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w) :=
    hc.2 (mem_univ v) (mem_univ w) (by norm_num) (by norm_num) (by norm_num)
  have hh := intrinsicRightDerivative_smul g hEnorm F p
    ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w) (hconc p _) (a := 2) (by norm_num)
  have hdouble : (2 : ℝ) • ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w) = v + w := by
    simp only [smul_add, smul_smul]
    norm_num
  rw [hdouble] at hh
  simp only [smul_eq_mul] at hm
  linarith

theorem abs_intrinsicRightDerivative_sub_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hconc : ∀ (q : M) (u : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q u t)))
    (p : M) (v w : TangentSpace I p) :
    |intrinsicRightDerivative g hEnorm F p v - intrinsicRightDerivative g hEnorm F p w| ≤
      L * Real.sqrt (g.inner p (v - w) (v - w)) := by
  have hv := intrinsicRightDerivative_superadditive g hEnorm hF hconc p w (v - w)
  have hw := intrinsicRightDerivative_superadditive g hEnorm hF hconc p v (w - v)
  rw [show w + (v - w) = v by abel] at hv
  rw [show v + (w - v) = w by abel] at hw
  have hnv := abs_intrinsicRightDerivative_le g hEnorm hF p (v - w) (hconc p _)
  have hnw := abs_intrinsicRightDerivative_le g hEnorm hF p (w - v) (hconc p _)
  have hinner : g.inner p (w - v) (w - v) = g.inner p (v - w) (v - w) := by
    rw [show w - v = -(v - w) by abel]
    simp only [map_neg, neg_apply, neg_neg]
  rw [hinner] at hnw
  apply abs_le.mpr
  constructor
  · have hlow := (abs_le.mp hnv).1
    linarith
  · have hlow := (abs_le.mp hnw).1
    linarith

end DifferentialGeometry.Geometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/SbrDirectionalConcavity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/SbrGradient.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal ENNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem existsUnique_intrinsicGeneralizedGradient
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hconc : ∀ (q : M) (u : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q u t)))
    (p : M) :
    ∃! G : TangentSpace I p,
      (∀ v : TangentSpace I p, intrinsicRightDerivative g hEnorm F p v ≤ g.inner p G v) ∧
      intrinsicRightDerivative g hEnorm F p G = g.inner p G G := by
  let D : TangentSpace I p → ℝ := intrinsicRightDerivative g hEnorm F p
  have hzero : D 0 = 0 := intrinsicRightDerivative_zero g hEnorm F p
  have hsmul : ∀ (a : ℝ), 0 ≤ a → ∀ v : TangentSpace I p, D (a • v) = a * D v := by
    intro a ha v
    exact intrinsicRightDerivative_smul g hEnorm F p v (hconc p v) ha
  have hadd : ∀ v w : TangentSpace I p, D v + D w ≤ D (v + w) :=
    intrinsicRightDerivative_superadditive g hEnorm hF hconc p
  have hbound : ∀ v w : TangentSpace I p,
      |D v - D w| ≤ L * Real.sqrt (g.inner p (v - w) (v - w)) :=
    abs_intrinsicRightDerivative_sub_le g hEnorm hF hconc p
  let K : InnerProductSpace.Core ℝ (TangentSpace I p) := g.toRiemannianMetric.toCore p
  have hKcont : ContinuousAt (fun v : TangentSpace I p => K.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt p
  have hKbounded : Bornology.IsVonNBounded ℝ
      {v : TangentSpace I p | RCLike.re (K.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded p
  let : NormedAddCommGroup (TangentSpace I p) :=
    K.toNormedAddCommGroupOfTopology hKcont hKbounded
  let : InnerProductSpace ℝ (TangentSpace I p) :=
    InnerProductSpace.ofCoreOfTopology K hKcont hKbounded
  have hinner (v w : TangentSpace I p) : inner ℝ v w = g.inner p v w := rfl
  have hnorm (v : TangentSpace I p) : ‖v‖ = Real.sqrt (g.inner p v v) := by
    rw [norm_eq_sqrt_real_inner, hinner]
  have hsq (v : TangentSpace I p) : ‖v‖ ^ 2 = g.inner p v v :=
    (real_inner_self_eq_norm_sq v).symm
  have hD : LipschitzWith L D := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, hnorm] using hbound v w
  obtain ⟨G, hG, huniq⟩ := existsUnique_superadditive_gradient hD hzero hsmul hadd
  refine ⟨G, ⟨?_, ?_⟩, ?_⟩
  · intro v
    simpa only [hinner] using hG.1 v
  · simpa only [hsq] using hG.2
  · intro G' hG'
    apply huniq G'
    constructor
    · intro v
      simpa only [hinner] using hG'.1 v
    · simpa only [hsq] using hG'.2

def intrinsicGeneralizedGradient
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hconc : ∀ (q : M) (u : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q u t)))
    (p : M) : TangentSpace I p :=
  Classical.choose (existsUnique_intrinsicGeneralizedGradient g hEnorm hF hconc p).exists

theorem intrinsicGeneralizedGradient_spec
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hconc : ∀ (q : M) (u : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q u t)))
    (p : M) :
    let G := intrinsicGeneralizedGradient g hEnorm hF hconc p
    (∀ v : TangentSpace I p, intrinsicRightDerivative g hEnorm F p v ≤ g.inner p G v) ∧
      intrinsicRightDerivative g hEnorm F p G = g.inner p G G :=
  Classical.choose_spec (existsUnique_intrinsicGeneralizedGradient g hEnorm hF hconc p).exists

theorem intrinsicGeneralizedGradient_eq_iff
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hconc : ∀ (q : M) (u : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q u t)))
    (p : M) (G : TangentSpace I p) :
    G = intrinsicGeneralizedGradient g hEnorm hF hconc p ↔
      (∀ v : TangentSpace I p, intrinsicRightDerivative g hEnorm F p v ≤ g.inner p G v) ∧
      intrinsicRightDerivative g hEnorm F p G = g.inner p G G := by
  constructor
  · intro hG
    rw [hG]
    exact intrinsicGeneralizedGradient_spec g hEnorm hF hconc p
  · intro hG
    exact (existsUnique_intrinsicGeneralizedGradient g hEnorm hF hconc p).unique hG
      (intrinsicGeneralizedGradient_spec g hEnorm hF hconc p)

theorem intrinsicRightDerivative_le_gradient_norm_mul
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hconc : ∀ (q : M) (u : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q u t)))
    (p : M) (v : TangentSpace I p) :
    let G := intrinsicGeneralizedGradient g hEnorm hF hconc p
    intrinsicRightDerivative g hEnorm F p v ≤
      Real.sqrt (g.inner p G G) * Real.sqrt (g.inner p v v) := by
  let D : TangentSpace I p → ℝ := intrinsicRightDerivative g hEnorm F p
  let G := intrinsicGeneralizedGradient g hEnorm hF hconc p
  have hs : ∀ w : TangentSpace I p, D w ≤ g.inner p G w :=
    (intrinsicGeneralizedGradient_spec g hEnorm hF hconc p).1
  let K : InnerProductSpace.Core ℝ (TangentSpace I p) := g.toRiemannianMetric.toCore p
  have hKcont : ContinuousAt (fun v : TangentSpace I p => K.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt p
  have hKbounded : Bornology.IsVonNBounded ℝ
      {v : TangentSpace I p | RCLike.re (K.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded p
  let : NormedAddCommGroup (TangentSpace I p) :=
    K.toNormedAddCommGroupOfTopology hKcont hKbounded
  let : InnerProductSpace ℝ (TangentSpace I p) :=
    InnerProductSpace.ofCoreOfTopology K hKcont hKbounded
  have hnorm (w : TangentSpace I p) : ‖w‖ = Real.sqrt (g.inner p w w) :=
    norm_eq_sqrt_real_inner w
  have hs' : ∀ w : TangentSpace I p, D w ≤ inner ℝ G w := hs
  simpa only [hnorm] using superadditive_gradient_le_norm_mul hs' v

theorem intrinsicGeneralizedGradient_norm_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hconc : ∀ (q : M) (u : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q u t)))
    (p : M) :
    let G := intrinsicGeneralizedGradient g hEnorm hF hconc p
    Real.sqrt (g.inner p G G) ≤ L := by
  let G := intrinsicGeneralizedGradient g hEnorm hF hconc p
  change Real.sqrt (g.inner p G G) ≤ L
  by_cases hG : G = 0
  · simpa only [hG, map_zero, zero_apply, Real.sqrt_zero] using L.coe_nonneg
  · have hpos := g.pos p G hG
    have hnpos := Real.sqrt_pos.mpr hpos
    have hsq := Real.sq_sqrt hpos.le
    have hc := (intrinsicGeneralizedGradient_spec g hEnorm hF hconc p).2
    have hb := (le_abs_self (intrinsicRightDerivative g hEnorm F p G)).trans
      (abs_intrinsicRightDerivative_le g hEnorm hF p G (hconc p G))
    rw [hc] at hb
    nlinarith

theorem intrinsicGeneralizedGradient_eq_zero_iff
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hconc : ∀ (q : M) (u : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q u t)))
    (p : M) :
    intrinsicGeneralizedGradient g hEnorm hF hconc p = 0 ↔
      ∀ v : TangentSpace I p, intrinsicRightDerivative g hEnorm F p v ≤ 0 := by
  let G := intrinsicGeneralizedGradient g hEnorm hF hconc p
  have hG := intrinsicGeneralizedGradient_spec g hEnorm hF hconc p
  constructor
  · intro hzero v
    simpa only [hzero, map_zero, zero_apply] using hG.1 v
  · intro hnonpos
    by_contra hne
    have hvalue := hnonpos G
    rw [hG.2] at hvalue
    exact (not_le_of_gt (g.pos p G hne)) hvalue

theorem intrinsicGeneralizedGradient_unit_maximizer
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hconc : ∀ (q : M) (u : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q u t)))
    (p : M) (hG : intrinsicGeneralizedGradient g hEnorm hF hconc p ≠ 0) :
    let G := intrinsicGeneralizedGradient g hEnorm hF hconc p
    let U := (Real.sqrt (g.inner p G G))⁻¹ • G
    Real.sqrt (g.inner p U U) = 1 ∧
      intrinsicRightDerivative g hEnorm F p U = Real.sqrt (g.inner p G G) ∧
      (∀ v : TangentSpace I p, Real.sqrt (g.inner p v v) ≤ 1 →
        intrinsicRightDerivative g hEnorm F p v ≤ Real.sqrt (g.inner p G G)) ∧
      (∀ v : TangentSpace I p, Real.sqrt (g.inner p v v) ≤ 1 →
        intrinsicRightDerivative g hEnorm F p v = Real.sqrt (g.inner p G G) → v = U) := by
  let D : TangentSpace I p → ℝ := intrinsicRightDerivative g hEnorm F p
  let G := intrinsicGeneralizedGradient g hEnorm hF hconc p
  have hsmul : ∀ (a : ℝ), 0 ≤ a → ∀ v : TangentSpace I p, D (a • v) = a * D v := by
    intro a ha v
    exact intrinsicRightDerivative_smul g hEnorm F p v (hconc p v) ha
  have hs : ∀ v : TangentSpace I p, D v ≤ g.inner p G v :=
    (intrinsicGeneralizedGradient_spec g hEnorm hF hconc p).1
  have hc : D G = g.inner p G G :=
    (intrinsicGeneralizedGradient_spec g hEnorm hF hconc p).2
  let K : InnerProductSpace.Core ℝ (TangentSpace I p) := g.toRiemannianMetric.toCore p
  have hKcont : ContinuousAt (fun v : TangentSpace I p => K.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt p
  have hKbounded : Bornology.IsVonNBounded ℝ
      {v : TangentSpace I p | RCLike.re (K.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded p
  let : NormedAddCommGroup (TangentSpace I p) :=
    K.toNormedAddCommGroupOfTopology hKcont hKbounded
  let : InnerProductSpace ℝ (TangentSpace I p) :=
    InnerProductSpace.ofCoreOfTopology K hKcont hKbounded
  have hnorm (v : TangentSpace I p) : ‖v‖ = Real.sqrt (g.inner p v v) :=
    norm_eq_sqrt_real_inner v
  have hs' : ∀ v : TangentSpace I p, D v ≤ inner ℝ G v := hs
  have hc' : D G = ‖G‖ ^ 2 := hc.trans (real_inner_self_eq_norm_sq G)
  simpa only [hnorm] using superadditive_gradient_unit_maximizer hsmul hs' hc' hG

theorem exists_minimizing_intrinsic_directional_secant
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (F : M → ℝ)
    (hconc : ∀ (q : M) (u : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q u t)))
    (p q : M) :
    ∃ v : TangentSpace I p, expMapIntrinsic g hEnorm p v = q ∧
      Real.sqrt (g.inner p v v) = dist p q ∧
      F q - F p ≤ intrinsicRightDerivative g hEnorm F p v := by
  obtain ⟨v, hv, hlen⟩ := minExp_of_ne_top g hEnorm p q (by
    rw [← IsRiemannianManifold.out (I := I)]
    exact edist_ne_top p q)
  rw [← IsRiemannianManifold.out (I := I), edist_dist,
    ENNReal.toReal_ofReal dist_nonneg] at hlen
  refine ⟨v, hv, hlen, ?_⟩
  have hsec := slope_le_intrinsicRightDerivative g hEnorm F p v (hconc p v)
    (t := 1) zero_lt_one
  simpa only [← expMapIntrinsic_def, hv, div_one] using hsec

theorem intrinsicGeneralizedGradient_secant_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hconc : ∀ (q : M) (u : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q u t)))
    (p q : M) :
    let G := intrinsicGeneralizedGradient g hEnorm hF hconc p
    F q - F p ≤ Real.sqrt (g.inner p G G) * dist p q := by
  obtain ⟨v, _, hlen, hsec⟩ :=
    exists_minimizing_intrinsic_directional_secant g hEnorm F hconc p q
  have hbound := intrinsicRightDerivative_le_gradient_norm_mul g hEnorm hF hconc p v
  rw [hlen] at hbound
  exact hsec.trans hbound

theorem secant_div_dist_le_intrinsicGeneralizedGradient_norm
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hconc : ∀ (q : M) (u : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q u t)))
    {p q : M} (hpq : p ≠ q) :
    let G := intrinsicGeneralizedGradient g hEnorm hF hconc p
    (F q - F p) / dist p q ≤ Real.sqrt (g.inner p G G) :=
  (div_le_iff₀ (dist_pos.mpr hpq)).mpr
    (intrinsicGeneralizedGradient_secant_le g hEnorm hF hconc p q)

theorem intrinsicGeneralizedGradient_ne_zero_of_lt
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hconc : ∀ (q : M) (u : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q u t)))
    {p q : M} (hpq : F p < F q) :
    intrinsicGeneralizedGradient g hEnorm hF hconc p ≠ 0 := by
  intro hzero
  obtain ⟨v, _, _, hsec⟩ :=
    exists_minimizing_intrinsic_directional_secant g hEnorm F hconc p q
  have hnonpos := (intrinsicGeneralizedGradient_eq_zero_iff g hEnorm hF hconc p).mp hzero v
  exact (not_le_of_gt (sub_pos.mpr hpq)) (hsec.trans hnonpos)

theorem intrinsicGeneralizedGradient_norm_pos_le_of_lt
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hconc : ∀ (q : M) (u : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q u t)))
    {p q : M} (hpq : F p < F q) :
    let G := intrinsicGeneralizedGradient g hEnorm hF hconc p
    0 < Real.sqrt (g.inner p G G) ∧ Real.sqrt (g.inner p G G) ≤ L := by
  refine ⟨Real.sqrt_pos.mpr (g.pos p _ ?_),
    intrinsicGeneralizedGradient_norm_le g hEnorm hF hconc p⟩
  exact intrinsicGeneralizedGradient_ne_zero_of_lt g hEnorm hF hconc hpq

end DifferentialGeometry.Geometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/SbrGradient.lean ======
