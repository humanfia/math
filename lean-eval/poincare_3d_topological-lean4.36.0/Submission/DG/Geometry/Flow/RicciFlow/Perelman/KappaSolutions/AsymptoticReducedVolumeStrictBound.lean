-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/BoundedScalar.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/CanonicalCurvatureBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/CanonicalIdentification.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedVolume/Rigidity/Scalar.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientNonflatness.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AsymptoticReducedVolumeStrictBound.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Soliton.Solution
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Scaling
import Submission.DG.Geometry.Flow.RicciFlow.Uniqueness.Forward.BufferedReference
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.MetricComparison
import Submission.DG.Geometry.Curvature.Bounds.ScalarNorm
import Submission.DG.Bundle.FiberBundleHausdorff
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Rigidity.RicciSoliton
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.UpperBound
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientCurvatureBounds
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ForwardFlatness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardSliceMass

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/BoundedScalar.lean ======
section



noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Soliton

open Filter Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

theorem metricScalarAt_eq_zero_of_canonicalMetricFamily_scalar_bounded
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    {sigma C : ℝ} (hsigma : 0 < sigma)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f sigma)
    (hbound : ∀ᶠ t in 𝓝[<] sigma⁻¹, ∀ x : M,
      |metricScalarAt (canonicalMetricFamily g f sigma hcomplete hsol t) x| ≤ C)
    (x : M) : metricScalarAt (I := I) g x = 0 := by
  have htime : Tendsto (fun c : ℝ => (1 - c) / sigma)
      (𝓝[>] (0 : ℝ)) (𝓝[<] sigma⁻¹) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Tendsto (fun c : ℝ => c) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) :=
        tendsto_const_nhds
      simpa only [sub_zero, one_div] using (hconst.sub hc).div_const sigma
    · filter_upwards [self_mem_nhdsWithin] with c hc
      change (1 - c) / sigma < sigma⁻¹
      rw [inv_eq_one_div]
      exact div_lt_div_of_pos_right (sub_lt_self 1 hc) hsigma
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), |metricScalarAt (I := I) g x| ≤ c * C := by
    filter_upwards [self_mem_nhdsWithin, htime.eventually hbound] with c hc hboundc
    let t := (1 - c) / sigma
    have hscale : 1 - sigma * t = c := by
      dsimp only [t]
      field_simp [hsigma.ne']
      ring
    have ht : t ∈ canonicalTimeDomain sigma := by
      change 0 < 1 - sigma * t
      rwa [hscale]
    let Phi := canonicalFlowDiffeomorph g f sigma hcomplete hsol
      (canonicalFlowParameter sigma t)
    have hPhi : canonicalFlowMap g f sigma hcomplete hsol
        (canonicalFlowParameter sigma t) (Phi.symm x) = x := by
      rw [← canonicalFlowDiffeomorph_apply]
      exact Phi.apply_symm_apply x
    have h := hboundc (Phi.symm x)
    rw [canonicalMetricFamily_eq g f sigma hcomplete hsol ht,
      canonicalMetric_scalar, hscale, hPhi, abs_mul,
      abs_of_pos (inv_pos.mpr hc)] at h
    have hdiv : |metricScalarAt (I := I) g x| / c ≤ C := by
      simpa only [div_eq_mul_inv, mul_comm] using h
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hdiv
  have hlim : Tendsto (fun c : ℝ => c * C) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hc : Tendsto (fun c : ℝ => c) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using hc.mul_const C
  have hzero : |metricScalarAt (I := I) g x| ≤ 0 := ge_of_tendsto hlim hsmall
  exact abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _))

end DifferentialGeometry.PDE.RicciFlow.Soliton
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/BoundedScalar.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/CanonicalCurvatureBounds.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Soliton

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M]

theorem canonicalMetric_riemannNormSq
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (sigma : ℝ) (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f sigma)
    {t : ℝ} (ht : t ∈ canonicalTimeDomain sigma) (x : M) :
    Tensor0SBundle.normSq0S
        (canonicalMetric g f sigma hcomplete hsol ht) x 4
        (metricRm04At (canonicalMetric g f sigma hcomplete hsol ht) x) =
      ((1 - sigma * t)⁻¹) ^ 2 * Tensor0SBundle.normSq0S g
        (canonicalFlowDiffeomorph g f sigma hcomplete hsol
          (canonicalFlowParameter sigma t) x) 4
        (metricRm04At g (canonicalFlowDiffeomorph g f sigma hcomplete hsol
          (canonicalFlowParameter sigma t) x)) := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let Phi := canonicalFlowDiffeomorph g f sigma hcomplete hsol
    (canonicalFlowParameter sigma t)
  let gt := scaleMetric (I := I) (1 - sigma * t)
    (mem_canonicalTimeDomain_iff.mp ht) g
  have hpull : Tensor0SBundle.normSq0S (Diffeomorph.pullbackMetric gt Phi) x 4
      (metricRm04At (Diffeomorph.pullbackMetric gt Phi) x) =
        Tensor0SBundle.normSq0S gt (Phi x) 4 (metricRm04At gt (Phi x)) := by
    obtain ⟨basis, hON⟩ := Tensor0SBundle.exists_orthonormal_basis
      (Diffeomorph.pullbackMetric gt Phi) x
    apply DifferentialGeometry.CheegerGromovCompactness.normSq0S_pullback_eval_of_orthonormal
      gt Phi x 4 basis hON
    intro slots
    simpa only [metricRm04_apply] using metricRm04_pullback_eval gt Phi x slots
  change Tensor0SBundle.normSq0S (Diffeomorph.pullbackMetric gt Phi) x 4
      (metricRm04At (Diffeomorph.pullbackMetric gt Phi) x) = _
  rw [hpull]
  change Tensor0SBundle.normSq0S
      (scaleMetric (I := I) (1 - sigma * t) (mem_canonicalTimeDomain_iff.mp ht) g)
      (Phi x) 4
      (metricRm04 (scaleMetric (I := I) (1 - sigma * t)
        (mem_canonicalTimeDomain_iff.mp ht) g) (Phi x)) = _
  rw [metricRm_scale, Tensor0SBundle.normSq0S_scale, Tensor0SBundle.normSq0S_smul]
  field_simp [(mem_canonicalTimeDomain_iff.mp ht).ne']
  rfl

theorem canonicalMetricFamily_riemannNormSq_le
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (sigma : ℝ) (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f sigma)
    {c K : ℝ} (hc : 0 < 1 - sigma * c) (hK : 0 ≤ K)
    (hbound : ∀ x : M, Tensor0SBundle.normSq0S g x 4 (metricRm04At g x) ≤ K)
    {t : ℝ} (ht : t ∈ Icc 0 c) (x : M) :
    Tensor0SBundle.normSq0S
        (canonicalMetricFamily g f sigma hcomplete hsol t) x 4
        (metricRm04At (canonicalMetricFamily g f sigma hcomplete hsol t) x) ≤
      K / (min 1 (1 - sigma * c)) ^ 2 := by
  have hd : 0 < min 1 (1 - sigma * c) := lt_min (by norm_num) hc
  have hscale : min 1 (1 - sigma * c) ≤ 1 - sigma * t := by
    by_cases hsigma : 0 ≤ sigma
    · exact (min_le_right _ _).trans
        (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 hsigma) 1)
    · have hst : sigma * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsigma) ht.1
      exact (min_le_left _ _).trans (by linarith)
  have htpos : 0 < 1 - sigma * t := hd.trans_le hscale
  have htdomain : t ∈ canonicalTimeDomain sigma :=
    mem_canonicalTimeDomain_iff.mpr htpos
  rw [canonicalMetricFamily_eq g f sigma hcomplete hsol htdomain,
    canonicalMetric_riemannNormSq]
  have hinv : (1 - sigma * t)⁻¹ ≤ (min 1 (1 - sigma * c))⁻¹ :=
    (inv_le_inv₀ htpos hd).mpr hscale
  have hsq : ((1 - sigma * t)⁻¹) ^ 2 ≤ ((min 1 (1 - sigma * c))⁻¹) ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr htpos.le) hinv 2
  calc
    _ ≤ ((1 - sigma * t)⁻¹) ^ 2 * K :=
      mul_le_mul_of_nonneg_left (hbound _) (sq_nonneg _)
    _ ≤ ((min 1 (1 - sigma * c))⁻¹) ^ 2 * K := mul_le_mul_of_nonneg_right hsq hK
    _ = _ := by rw [inv_pow, div_eq_mul_inv, mul_comm]

theorem canonicalMetricFamily_curvature_bound_on_Icc
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (sigma : ℝ) (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f sigma)
    {K c : ℝ} (hK : 0 ≤ K) (hscale : 0 < 1 - sigma * c)
    (hbound : ∀ x : M, Tensor0SBundle.normSq0S g x 4 (metricRm04At g x) ≤ K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc 0 c, ∀ x : M,
      Tensor0SBundle.normSq0S
          (canonicalMetricFamily g f sigma hcomplete hsol t) x 4
          (metricRm04At (canonicalMetricFamily g f sigma hcomplete hsol t) x) ≤ R := by
  refine ⟨K / (min 1 (1 - sigma * c)) ^ 2, div_nonneg hK (sq_nonneg _), ?_⟩
  intro t ht x
  exact canonicalMetricFamily_riemannNormSq_le g f sigma hcomplete hsol
    hscale hK hbound ht x

theorem canonicalSolutionOn_riemannNormSq_le
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (sigma : ℝ) (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f sigma)
    (D : RealTimeInterval) {c K : ℝ} (hc : 0 < 1 - sigma * c) (hK : 0 ≤ K)
    (hbound : ∀ x : M, Tensor0SBundle.normSq0S g x 4 (metricRm04At g x) ≤ K)
    {t : ℝ} (ht : t ∈ Icc 0 c) (x : M) :
    Tensor0SBundle.normSq0S
        ((canonicalSolutionOn g f sigma hcomplete hsol D).base.metric t) x 4
        (metricRm04At
          ((canonicalSolutionOn g f sigma hcomplete hsol D).base.metric t) x) ≤
      K / (min 1 (1 - sigma * c)) ^ 2 :=
  canonicalMetricFamily_riemannNormSq_le g f sigma hcomplete hsol hc hK hbound ht x

end DifferentialGeometry.PDE.RicciFlow.Soliton
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/CanonicalCurvatureBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/CanonicalIdentification.lean ======
section



noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Soliton

open Bundle Filter Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {D : RealTimeInterval}

theorem metric_eq_canonicalMetricFamily_of_gradientRicciSoliton
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a₀ a b sigma R : ℝ} (hbuffer : a₀ < a)
    (hcarrier : Icc a₀ b ⊆ D.carrier)
    (hregular : Ioo a₀ b ⊆ D.regular)
    (hcurv : ∀ t ∈ Icc a₀ b, ∀ x : M,
      normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) ≤ R)
    (hcomplete : RiemannianMetricComplete (S.base.metric a))
    (f : C^∞⟮I, M; ℝ⟯)
    (hsol : gradientRicciSoliton (S.base.metric a) f sigma)
    {t : ℝ} (ht : t ∈ Icc a b) (hscale : 0 < 1 - sigma * (t - a)) :
    S.base.metric t =
      canonicalMetricFamily (S.base.metric a) f sigma hcomplete hsol (t - a) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  rcases ht.1.eq_or_lt with hat | hat
  · subst t
    simp only [sub_self, canonicalMetricFamily_zero]
  have hta : 0 < t - a := sub_pos.mpr hat
  have ha : a ∈ Icc a₀ b := ⟨hbuffer.le, ht.1.trans ht.2⟩
  have hcomplete₀ : RiemannianMetricComplete (S.base.metric a₀) :=
    complete_of_curvature_bound S hS hcarrier hregular hcurv
      ⟨le_rfl, hbuffer.le.trans ha.2⟩ ha hcomplete
  have hR : 0 ≤ max R 0 := le_max_right _ _
  have hcurv' : ∀ q ∈ Icc a₀ b, ∀ x : M,
      normSq0S (S.base.metric q) x 4 (S.base.rm04 q x) ≤ max R 0 :=
    fun q hq x => (hcurv q hq x).trans (le_max_left _ _)
  obtain ⟨K, hK, hcanonical⟩ := canonicalMetricFamily_curvature_bound_on_Icc
    (S.base.metric a) f sigma hcomplete hsol hR hscale
    (fun x => hcurv' a ha x)
  let C := RealTimeInterval.closed 0 (t - a) hta.le
  let U := canonicalSolutionOn (S.base.metric a) f sigma hcomplete hsol C
  have hC : C.carrier ⊆ canonicalTimeDomain sigma := by
    intro q hq
    change 0 < 1 - sigma * q
    change q ∈ Icc 0 (t - a) at hq
    by_cases hsigma : 0 ≤ sigma
    · have hm := mul_le_mul_of_nonneg_left hq.2 hsigma
      linarith only [hscale, hm]
    · have hm := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsigma) hq.1
      linarith only [hm]
  have hU : IsSolutionOn U :=
    canonicalSolutionOn_isSolutionOn (S.base.metric a) f sigma hcomplete hsol C hC
  have hshift : IsSolutionOn (S.timeShift a) := isSolutionOn_timeShift hS a
  have hshift_carrier : Icc (a₀ - a) (t - a) ⊆ (D.timeShift a).carrier := by
    intro q hq
    change q + a ∈ D.carrier
    exact hcarrier ⟨by linarith only [hq.1], by linarith only [hq.2, ht.2]⟩
  have hshift_regular : Ioo (a₀ - a) (t - a) ⊆ (D.timeShift a).regular := by
    intro q hq
    change q + a ∈ D.regular
    exact hregular ⟨by linarith only [hq.1], by linarith only [hq.2, ht.2]⟩
  have hshift_complete : RiemannianMetricComplete
      ((S.timeShift a).base.metric (a₀ - a)) := by
    simpa only [SolutionOn.timeShift_base_metric, sub_add_cancel] using hcomplete₀
  have hshift_curv : ∀ q ∈ Icc (a₀ - a) (t - a), ∀ x : M,
      normSq0S ((S.timeShift a).base.metric q) x 4
        ((S.timeShift a).base.rm04 q x) ≤ max R 0 := by
    intro q hq x
    exact hcurv' (q + a)
      ⟨by linarith only [hq.1], by linarith only [hq.2, ht.2]⟩ x
  have hinitial : U.base.metric 0 = (S.timeShift a).base.metric 0 := by
    change canonicalMetricFamily (S.base.metric a) f sigma hcomplete hsol 0 =
      S.base.metric (0 + a)
    rw [canonicalMetricFamily_zero, zero_add]
  have heq := forward_unique_on_closed_slab_of_complete_bounded_curvature_of_buffered_reference
    U (S.timeShift a) hU hshift (by linarith only [hbuffer] : a₀ - a < 0) hta
    (fun _ hq => hq) hshift_carrier (fun _ hq => hq) hshift_regular
    hshift_complete hK hR hcanonical hshift_curv hinitial
    (t - a) ⟨hta.le, le_rfl⟩
  change canonicalMetricFamily (S.base.metric a) f sigma hcomplete hsol (t - a) =
    S.base.metric (t - a + a) at heq
  simpa only [sub_add_cancel] using heq.symm

theorem metricScalarAt_eq_zero_of_gradientRicciSoliton_slice
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T r rho R : ℝ} (hr : 0 < r) (hrrho : r < rho)
    (hcarrier : Icc (T - rho) T ⊆ D.carrier)
    (hregular : Ioo (T - rho) T ⊆ D.regular)
    (hcurv : ∀ t ∈ Icc (T - rho) T, ∀ x : M,
      normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) ≤ R)
    (hcomplete : RiemannianMetricComplete (S.base.metric T))
    (f : C^∞⟮I, M; ℝ⟯)
    (hsol : gradientRicciSoliton (S.base.metric (T - r)) f r⁻¹)
    (x : M) : metricScalarAt (S.base.metric (T - r)) x = 0 := by
  have hslice : T - r ∈ Icc (T - rho) T := by
    constructor <;> linarith only [hr, hrrho]
  have hT : T ∈ Icc (T - rho) T := by
    constructor <;> linarith only [hr, hrrho]
  have hcompleteSlice : RiemannianMetricComplete (S.base.metric (T - r)) :=
    complete_of_curvature_bound S hS hcarrier hregular hcurv hslice hT hcomplete
  have hcanonical : ∀ q ∈ Ico 0 r,
      canonicalMetricFamily (S.base.metric (T - r)) f r⁻¹ hcompleteSlice hsol q =
        S.base.metric (q + (T - r)) := by
    intro q hq
    have hscale : 0 < 1 - r⁻¹ * q := by
      have hm : r⁻¹ * q < 1 := by
        calc
          r⁻¹ * q < r⁻¹ * r := mul_lt_mul_of_pos_left hq.2 (inv_pos.mpr hr)
          _ = 1 := inv_mul_cancel₀ hr.ne'
      linarith only [hm]
    have htime : q + (T - r) ∈ Icc (T - r) T := by
      constructor <;> linarith only [hq.1, hq.2]
    have heq := metric_eq_canonicalMetricFamily_of_gradientRicciSoliton S hS
      (by linarith only [hrrho] : T - rho < T - r)
      hcarrier hregular hcurv hcompleteSlice f hsol htime
      (by simpa only [add_sub_cancel_right] using hscale)
    simpa only [add_sub_cancel_right] using heq.symm
  apply metricScalarAt_eq_zero_of_canonicalMetricFamily_scalar_bounded
    (S.base.metric (T - r)) f (inv_pos.mpr hr) hcompleteSlice hsol
    (C := (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt R) ?_ x
  rw [inv_inv]
  have hpositive : ∀ᶠ q in 𝓝[<] r, 0 < q :=
    (eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpositive, self_mem_nhdsWithin] with q hq0 hqr
  intro y
  change q < r at hqr
  rw [hcanonical q ⟨hq0.le, hqr⟩]
  have htime : q + (T - r) ∈ Icc (T - rho) T := by
    constructor <;> linarith only [hq0, hqr, hrrho]
  exact (scalar_abs_le_rm (S.base.metric (q + (T - r))) y).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hcurv _ htime y)) (sq_nonneg _))

end DifferentialGeometry.PDE.RicciFlow.Soliton
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/CanonicalIdentification.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedVolume/Rigidity/Scalar.lean ======
section



noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff

section InnerProductModel

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [ConnectedSpace M] {D : RealTimeInterval}

private theorem scalar_eq_zero_of_redVolume_eq_one_of_innerProductSpace
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (hg : RiemannianMetricComplete (S.base.metric T)) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
        normSq0S (S.base.metric t) y 4 (S.base.rm04 t y) ≤ K)
    {tau s : ℝ} (hs : 0 < s) (hstau : s < tau)
    (hslab : Icc (T - tau) T ⊆ D.regular)
    (hvol : redVolume S T x tau = 1) (y : M) :
    S.scalar (T - s) y = 0 := by
  obtain ⟨hf, hsol, _hnormal⟩ :=
    gradientRicciSoliton_and_hamiltonNormalized_of_redVolume_eq_one
      S hS T hg x hRm hs hstau hslab hvol
  obtain ⟨K, hK⟩ := hRm tau (hs.trans hstau) hslab
  exact Soliton.metricScalarAt_eq_zero_of_gradientRicciSoliton_slice
    S hS hs hstau (hslab.trans D.regular_subset)
    (Ioo_subset_Icc_self.trans hslab) hK hg
    ⟨fun z => redLength S T x z s, hf⟩ (by simpa only [one_div] using hsol) y

end InnerProductModel

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {D : RealTimeInterval}

theorem scalar_eq_zero_of_redVolume_eq_one
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (hg : RiemannianMetricComplete (S.base.metric T)) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
        normSq0S (S.base.metric t) y 4 (S.base.rm04 t y) ≤ K)
    {tau s : ℝ} (hs : 0 < s) (hstau : s < tau)
    (hslab : Icc (T - tau) T ⊆ D.regular)
    (hvol : redVolume S T x tau = 1) (y : M) :
    S.scalar (T - s) y = 0 := by
  by_cases hdim : Module.finrank ℝ E = 0
  · exact metricScalarAt_eq_zero_of_finrank_eq_zero (S.base.metric (T - s)) hdim y
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm
  let J := I.transContinuousLinearEquiv e
  let Phi := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e
  let U : SolutionOn (I := J) (M := M) D := S.pullback Phi.symm
  let _ : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
    ⟨by simpa using (NeZero.ne (Module.finrank ℝ E))⟩
  have hU : IsSolutionOn U := hS.pullback S Phi.symm
  have hcomplete : RiemannianMetricComplete (I := J) (U.base.metric T) :=
    RiemannianMetricComplete.pullbackCross (S.base.metric T) Phi.symm hg
  have hRmU : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := J) (U.base.metric t) z 4 (U.base.rm04 t z) ≤ K := by
    intro sigma hsigma hreg
    obtain ⟨K, hK⟩ := hRm sigma hsigma hreg
    refine ⟨K, fun t ht z => ?_⟩
    change normSq0S (Diffeomorph.pullbackMetricCross (S.base.metric t) Phi.symm) z 4
      (metricRm04At (Diffeomorph.pullbackMetricCross (S.base.metric t) Phi.symm) z) ≤ K
    rw [riemannNormSq_cross]
    exact hK t ht z
  have hvolU : redVolume U T x tau = 1 := by
    rw [redVolume_transContinuousLinearEquiv S e T x tau]
    exact hvol
  have h := scalar_eq_zero_of_redVolume_eq_one_of_innerProductSpace
    U hU T hcomplete x hRmU hs hstau hslab hvolU y
  change (S.pullback Phi.symm).scalar (T - s) y = 0 at h
  rw [SolutionOn.pullback_scalar] at h
  exact h

theorem redVolume_lt_one_of_scalar_ne_zero
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (hg : RiemannianMetricComplete (S.base.metric T)) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
        normSq0S (S.base.metric t) y 4 (S.base.rm04 t y) ≤ K)
    {tau s : ℝ} (hs : 0 < s) (hstau : s < tau)
    (hslab : Icc (T - tau) T ⊆ D.regular)
    (y : M) (hscalar : S.scalar (T - s) y ≠ 0) :
    redVolume S T x tau < 1 := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨fun hdim => hscalar
    (metricScalarAt_eq_zero_of_finrank_eq_zero (S.base.metric (T - s)) hdim y)⟩
  refine lt_of_le_of_ne (redVolume_le_one_of_rm S hS T hg x hRm
    (hs.trans hstau) hslab) ?_
  intro hvol
  exact hscalar (scalar_eq_zero_of_redVolume_eq_one
    S hS T hg x hRm hs hstau hslab hvol y)

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedVolume/Rigidity/Scalar.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientNonflatness.lean ======
section



noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.IsAncientKappaSolution

open Set
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} {F : PointedFlowData.{u, uE, uH} (I := I) D}

private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : T2Space F.M := F.t2
private local instance : SigmaCompactSpace F.M := F.sigmaCompact

theorem exists_rmNormSq_ne_zero_before
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (b : ℝ) :
    ∃ t : ℝ, t < b ∧ t ∈ D.carrier ∧ ∃ x : F.M, F.rmNormSq (I := I) t x ≠ 0 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨tw, htw, y, hy⟩ := hF.notFlat
  have htw0 : tw ≤ 0 := by
    simpa only [hF.carrier_eq, mem_Iic] using htw
  let a : ℝ := min tw b - 1
  have hatw : a < tw := by
    dsimp only [a]
    linarith [min_le_left tw b]
  have hab : a < b := by
    dsimp only [a]
    linarith [min_le_right tw b]
  have hcarrier : Icc a tw ⊆ D.carrier := by
    intro t ht
    simpa only [hF.carrier_eq, mem_Iic] using ht.2.trans htw0
  have hregular : Ico a tw ⊆ D.regular := by
    intro t ht
    simpa only [hF.regular_eq, mem_Iio] using ht.2.trans_le htw0
  obtain ⟨K, hK⟩ := hF.exists_rmNormSq_le
  have hbound : ∃ C : ℝ, ∀ t ∈ Icc a tw, ∀ x : F.M,
      F.rmNormSq (I := I) t x ≤ C :=
    ⟨K, fun t ht x => hK t (hcarrier ht) x⟩
  have hnotflat : ¬ ∀ x : F.M, F.rmNormSq (I := I) a x = 0 := by
    intro hflat
    have hprop := complete_forward_flatness F hatw hcarrier hregular
      (fun t ht => hF.complete t (hcarrier ht)) hbound hflat
    exact hy (hprop tw ⟨hatw.le, le_rfl⟩ y)
  obtain ⟨x, hx⟩ := not_forall.mp hnotflat
  exact ⟨a, hab, hcarrier ⟨le_rfl, hatw.le⟩, x, hx⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.IsAncientKappaSolution
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientNonflatness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AsymptoticReducedVolumeStrictBound.lean ======
section



noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Set
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : T2Space F.M := F.t2
private local instance : SigmaCompactSpace F.M := F.sigmaCompact

theorem asymptoticReducedVolume_lt_one_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    {b : ℝ} (hb : b < 0) :
    asymptoticReducedVolume F.S b p < 1 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : ConnectedSpace F.M := hF.connected
  obtain ⟨t, htb, ht, y, hy⟩ := hF.exists_rmNormSq_ne_zero_before b
  have hsqrt : 0 < Real.sqrt (F.rmNormSq (I := I) t y) := by
    apply Real.sqrt_pos.2
    exact lt_of_le_of_ne
      (by
        simpa only [PointedFlowData.rmNormSq, SolutionOn.family] using
          normSq0S_nonneg (I := I) (F.S.base.metric t) y 4 (F.S.base.rm04 t y))
      (Ne.symm hy)
  have hscalar : 0 < F.S.scalar t y := by
    have hbound := hF.rmNorm_le_scalar t ht y
    by_contra h
    have hnonpos : (Module.finrank ℝ E : ℝ) ^ 2 * F.S.scalar t y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt h)
    exact (not_lt_of_ge (hbound.trans hnonpos)) hsqrt
  let s : ℝ := b - t
  have hs : 0 < s := sub_pos.mpr htb
  have htime : b - s = t := by
    dsimp only [s]
    ring
  have hbmem : b ∈ D.carrier := by
    simpa only [hF.carrier_eq, mem_Iic] using hb.le
  have hcomplete : RiemannianMetricComplete (I := I) (F.S.base.metric b) :=
    ⟨hF.complete b hbmem⟩
  have hslab : Icc (b - 2 * s) b ⊆ D.regular := by
    intro u hu
    simpa only [hF.regular_eq, mem_Iio] using hu.2.trans_lt hb
  obtain ⟨K, hK⟩ := hF.exists_rmNormSq_le
  have hstrict : intrinsicReducedVolume F.S b p (2 * s) < 1 := by
    change redVolume F.S b p (2 * s) < 1
    apply redVolume_lt_one_of_scalar_ne_zero F.S F.isSolution b hcomplete p
      (fun _ _ hreg => ⟨K, fun u hu z => hK u (D.regular_subset (hreg hu)) z⟩)
      hs (by linarith only [hs]) hslab y
    rw [htime]
    exact hscalar.ne'
  have hinf : asymptoticReducedVolume F.S b p ≤
      intrinsicReducedVolume F.S b p (2 * s) :=
    iInf_le (fun tau : Ioi (0 : ℝ) => intrinsicReducedVolume F.S b p tau)
      ⟨2 * s, mul_pos (by norm_num : (0 : ℝ) < 2) hs⟩
  exact hinf.trans_lt hstrict

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AsymptoticReducedVolumeStrictBound.lean ======
