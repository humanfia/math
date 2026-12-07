-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalCarrierBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalLocalBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalCovariantBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Basic
import Submission.DG.Analysis.TimeInterval
import Submission.DG.Geometry.Metric.Family.Basic
import Submission.DG.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessBallCapture
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Shi.CompleteGlobal
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Trace
import Submission.DG.Geometry.Comparison.DistanceHessianLocal
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.Tail
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Tower

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalCarrierBounds.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local instance terminalCarrierC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

omit [CompleteSpace E] in
theorem metricFamily_uniform_comparison_on_compact_carrier
    {D : RealTimeInterval} (G : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) D G)
    {J : Set ℝ} (hJ : IsCompact J) (hJD : J ⊆ D.carrier)
    (gRef : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t ∈ J, ∀ x ∈ K, ∀ v : TangentSpace I x,
      gRef.inner x v v ≤ L ^ 2 * (G t).inner x v v ∧
      (G t).inner x v v ≤ L ^ 2 * gRef.inner x v v := by
  classical
  let P := {t : ℝ // t ∈ J} × MetricUnitTangent (I := I) gRef
  let Q : Set P := Set.univ ×ˢ {v : MetricUnitTangent (I := I) gRef |
    MetricUnitTangent.base v ∈ K}
  let f : P → ℝ := metricUnitTimeSlabRefQuad G J gRef
  have hf : Continuous f := metricUnitTimeSlabRefQuad_cont_of_bundle G J gRef
    (metricTimeBundleQuad_cont_of_metricFamilySmoothOn G hG hJD)
  have hpos (q : P) : 0 < f q := metricUnitTimeSlabRefQuad_pos G J gRef q
  have hc : IsCompact Q := by
    have : CompactSpace {t : ℝ // t ∈ J} := isCompact_iff_compactSpace.mp hJ
    exact isCompact_univ.prod (metricUnitOn_compact gRef hK)
  obtain ⟨B₁, hB₁⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨B₂, hB₂⟩ := hc.exists_bound_of_continuousOn
    (hf.inv₀ (fun q => (hpos q).ne')).continuousOn
  let L := |B₁| + |B₂| + 1
  have hL : 1 ≤ L := by dsimp [L]; linarith [abs_nonneg B₁, abs_nonneg B₂]
  have hB₁L : B₁ ≤ L ^ 2 := by
    have hB : B₁ ≤ L := by dsimp [L]; linarith [le_abs_self B₁, abs_nonneg B₂]
    nlinarith [sq_nonneg (L - 1)]
  have hB₂L : B₂ ≤ L ^ 2 := by
    have hB : B₂ ≤ L := by dsimp [L]; linarith [le_abs_self B₂, abs_nonneg B₁]
    nlinarith [sq_nonneg (L - 1)]
  refine ⟨L, hL, ?_⟩
  intro t ht x hx v
  by_cases hv : v = 0
  · subst v
    simp
  have hvpos : 0 < gRef.inner x v v := gRef.pos x v hv
  let r := Real.sqrt (gRef.inner x v v)
  have hr : 0 < r := Real.sqrt_pos.mpr hvpos
  have hrsq : r ^ 2 = gRef.inner x v v := Real.sq_sqrt hvpos.le
  let u : TangentSpace I x := r⁻¹ • v
  have hunit : gRef.inner x u u = 1 := by
    dsimp [u]
    rw [metric_smul2]
    rw [← hrsq]
    field_simp [hr.ne']
  let q : P := (⟨t, ht⟩, ⟨(⟨x, u⟩ : TangentBundle I M), hunit⟩)
  have hq : q ∈ Q := ⟨Set.mem_univ _, hx⟩
  have hfB₁ : |f q| ≤ B₁ := by simpa only [Real.norm_eq_abs] using hB₁ q hq
  have hfB₂ : |(f q)⁻¹| ≤ B₂ := by
    simpa only [Real.norm_eq_abs, Pi.inv_apply] using hB₂ q hq
  have hfupper : f q ≤ L ^ 2 := (le_abs_self _).trans (hfB₁.trans hB₁L)
  have hinv : (f q)⁻¹ ≤ L ^ 2 := (le_abs_self _).trans (hfB₂.trans hB₂L)
  have hflower : 1 ≤ L ^ 2 * f q := by
    have hh := mul_le_mul_of_nonneg_right hinv (hpos q).le
    simpa only [inv_mul_cancel₀ (hpos q).ne'] using hh
  have hscale : r ^ 2 * f q = (G t).inner x v v := by
    change r ^ 2 * (G t).inner x u u = _
    dsimp [u]
    rw [metric_smul2]
    field_simp [hr.ne']
  constructor
  · calc
      gRef.inner x v v = r ^ 2 := hrsq.symm
      _ ≤ r ^ 2 * (L ^ 2 * f q) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hflower (sq_nonneg r)
      _ = L ^ 2 * (G t).inner x v v := by rw [mul_left_comm, hscale]
  · calc
      (G t).inner x v v = r ^ 2 * f q := hscale.symm
      _ ≤ r ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left hfupper (sq_nonneg r)
      _ = L ^ 2 * gRef.inner x v v := by rw [mul_comm, hrsq]

theorem solution_compact_carrier_metric_curvature_bounds
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hslab : Set.Icc a b ⊆ D.carrier)
    (gRef : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K) :
    ∃ L C : ℝ, 1 ≤ L ∧ 0 < C ∧
      (∀ t ∈ Set.Icc a b, ∀ x ∈ K, ∀ v : TangentSpace I x,
        gRef.inner x v v ≤ L ^ 2 * (S.base.metric t).inner x v v ∧
        (S.base.metric t).inner x v v ≤ L ^ 2 * gRef.inner x v v) ∧
      ∀ t ∈ Set.Icc a b, ∀ x ∈ K,
        normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C ^ 2 := by
  obtain ⟨L, hL, heq⟩ := metricFamily_uniform_comparison_on_compact_carrier
    S.base.metric hS.smoothMetric isCompact_Icc hslab gRef hK
  let P := {t : ℝ // t ∈ Set.Icc a b} × M
  have hRm : tensor0SFamilyContinuousOnSet (I := I) (M := M) 4
      (Set.Icc a b) (fun t x => S.base.rm04 t x) :=
    tensor0SFamilyContinuousOnSet.mono (I := I) (M := M) hS.rm04Cont hslab
  have hcont := (normSq0S_total_cont (I := I) gRef (s := 4)).comp hRm
  have hcpt : IsCompact (Set.univ ×ˢ K : Set P) := isCompact_univ.prod hK
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn hcont.continuousOn
  let C := (L ^ 2) ^ 4 * max B 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨L, C, hL, hC, heq, ?_⟩
  intro t ht x hx
  have hfixedB : |normSq0S (I := I) gRef x 4 (S.base.rm04 t x)| ≤ B := by
    simpa only [Real.norm_eq_abs, Function.comp_apply] using
      hB (⟨t, ht⟩, x) ⟨Set.mem_univ _, hx⟩
  have hfixed : normSq0S (I := I) gRef x 4 (S.base.rm04 t x) ≤ max B 0 :=
    (le_abs_self _).trans (hfixedB.trans (le_max_left _ _))
  have hLsq : 1 ≤ L ^ 2 := by nlinarith
  have hLpos : 0 < L ^ 2 := lt_of_lt_of_le zero_lt_one hLsq
  have hcompare := normSq0S_upper_le_of_equiv (I := I)
    gRef (S.base.metric t) x 4 hLsq (fun v => ⟨by
      rw [inv_mul_le_iff₀ hLpos]
      exact (heq t ht x hx v).1, (heq t ht x hx v).2⟩) (S.base.rm04 t x)
  have hbound := hcompare.trans (mul_le_mul_of_nonneg_left hfixed (by positivity))
  have hnonneg : 0 ≤ (L ^ 2) ^ 4 * max B 0 := by positivity
  dsimp [C]
  nlinarith [sq_nonneg ((L ^ 2) ^ 4 * max B 0)]

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalCarrierBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalLocalBounds.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local instance terminalLocalC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
local instance terminalLocalC2 : IsManifold I 2 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

omit [CompleteSpace E] [I.Boundaryless] in
theorem closedBall_isCompact_subset_of_local_metric_lower
    (h g : SmoothRiemannianMetric I M) (p : M) {R L r : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hr : r < R / L)
    (hcpt : IsCompact (riemannianClosedBallOf (I := I) h p R))
    (hlower : ∀ y ∈ riemannianClosedBallOf (I := I) h p R,
      ∀ v : TangentSpace I y, h.inner y v v ≤ L ^ 2 * g.inner y v v) :
    IsCompact (riemannianClosedBallOf (I := I) g p r) ∧
      riemannianClosedBallOf (I := I) g p r ⊆ riemannianClosedBallOf (I := I) h p R := by
  let F := PartialDiffeomorph.refl (I := I) M
  have hsub := closedBall_subset_image_of_metric_lower h g F p hR hL hr hcpt
    (Set.subset_univ _) (fun y hy v => by
      change h.inner y v v ≤ L ^ 2 * g.inner y
        (mfderiv I I (id : M → M) y v) (mfderiv I I (id : M → M) y v)
      simpa only [mfderiv_id, ContinuousLinearMap.id_apply] using hlower y hy v)
  have hsub' : riemannianClosedBallOf (I := I) g p r ⊆
      riemannianClosedBallOf (I := I) h p R := by
    change riemannianClosedBallOf (I := I) g p r ⊆
      (id : M → M) '' riemannianClosedBallOf (I := I) h p R at hsub
    simpa only [Set.image_id] using hsub
  refine ⟨hcpt.of_isClosed_subset ?_ hsub', hsub'⟩
  exact isClosed_le (continuous_riemannianEDist g p) continuous_const

omit [CompleteSpace E] [I.Boundaryless] in
theorem fixed_inner_ball_subset_of_local_metric_bounds
    (h g : SmoothRiemannianMetric I M) (p : M) {R L : ℝ}
    (hR : 0 < R) (hL : 0 < L)
    (hcpt : IsCompact (riemannianClosedBallOf (I := I) h p R))
    (hlower : ∀ y ∈ riemannianClosedBallOf (I := I) h p R,
      ∀ v : TangentSpace I y, h.inner y v v ≤ L ^ 2 * g.inner y v v)
    (hupper : ∀ y ∈ riemannianClosedBallOf (I := I) h p R,
      ∀ v : TangentSpace I y, g.inner y v v ≤ L ^ 2 * h.inner y v v) :
    IsCompact (riemannianClosedBallOf (I := I) g p (R / (2 * L))) ∧
      riemannianClosedBallOf (I := I) g p (R / (2 * L)) ⊆
        riemannianClosedBallOf (I := I) h p R ∧
      riemannianClosedBallOf (I := I) h p (R / (8 * L ^ 2)) ⊆
        riemannianClosedBallOf (I := I) g p (R / (4 * L)) := by
  have hhalf : R / (2 * L) < R / L := by
    apply div_lt_div_of_pos_left hR hL
    linarith
  have hquarter : R / (4 * L) < R / L := by
    apply div_lt_div_of_pos_left hR hL
    linarith
  obtain ⟨hfull, hfullsub⟩ := closedBall_isCompact_subset_of_local_metric_lower
    h g p hR hL hhalf hcpt hlower
  obtain ⟨hsmall, hsmallsub⟩ := closedBall_isCompact_subset_of_local_metric_lower
    h g p hR hL hquarter hcpt hlower
  have hinner : R / (8 * L ^ 2) < (R / (4 * L)) / L := by
    rw [div_div]
    apply div_lt_div_of_pos_left hR (by positivity)
    nlinarith [sq_pos_of_pos hL]
  exact ⟨hfull, hfullsub,
    (closedBall_isCompact_subset_of_local_metric_lower g h p (by positivity) hL hinner
      hsmall (fun y hy v => hupper y (hsmallsub hy) v)).2⟩

section Flow

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]

omit [I.Boundaryless] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
private theorem curvature_normSq_timeRestrict
    {D D' : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (k : ℕ) (t : ℝ) (x : M) :
    nablaKRm04NormSqIntrinsic (I := I) (S.timeRestrict D') k t x =
      nablaKRm04NormSqIntrinsic (I := I) S k t x := by
  simp only [nablaKRm04NormSqIntrinsic, nablaKRm_eq_iterCov, SolutionOn.timeRestrict]

theorem shi_bound_on_sliding_regular_window
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b tau K R t : ℝ} (hab : a < b) (htau : 0 < tau) (hK : 0 < K) (hR : 0 < R)
    (hslab : Set.Icc a b ⊆ D.carrier) (hreg : Set.Ioo a b ⊆ D.regular)
    (ht : t ∈ Set.Ioo (a + tau) b) (p : M)
    (hball : IsCompact {y : M | riemannianEDistOf (I := I)
      (S.base.metric (t - tau)) p y ≤ ENNReal.ofReal (R / Real.sqrt K)})
    (hcurv : ∀ s ∈ Set.Icc (t - tau) t, ∀ y : M,
      riemannianEDistOf (I := I) (S.base.metric (t - tau)) p y ≤
        ENNReal.ofReal (R / Real.sqrt K) →
      nablaKRm04NormSqIntrinsic (I := I) S 0 s y ≤ K ^ 2) :
    ∀ m : ℕ, ∀ x : M,
      riemannianEDistOf (I := I) (S.base.metric (t - tau)) p x ≤
        ENNReal.ofReal (R / (2 * Real.sqrt K)) →
      Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S m t x) ≤
        shiLocalUniformBound (Module.finrank ℝ E) m (K * tau) R * K / Real.sqrt tau ^ m := by
  let Sco := S.timeRestrict (RealTimeInterval.closedOpen a b hab)
  have hSco : IsSolutionOn Sco := isSolutionOn_timeRestrict hS
    (fun s hs => hslab ⟨hs.1, hs.2.le⟩) hreg
  let F := timeShiftSolution (I := I) Sco (t - tau)
  have hF : IsSolutionOn F := isSolutionOn_timeShiftSolution hSco (t - tau)
  have hleft : a - (t - tau) < 0 := by linarith [ht.1]
  have hright : tau < b - (t - tau) := by linarith [ht.2]
  have h0 : (0 : ℝ) ∈
      (RealTimeInterval.closedOpen (a - (t - tau)) (b - (t - tau))
        (sub_lt_sub_right hab (t - tau))).carrier := ⟨hleft.le, htau.trans hright⟩
  have hmetric : F.base.metric 0 = S.base.metric (t - tau) := by
    change S.base.metric (0 + (t - tau)) = _
    rw [zero_add]
  have hnorm (k : ℕ) (s : ℝ) (x : M) :
      nablaKRm04NormSqIntrinsic (I := I) F k s x =
        nablaKRm04NormSqIntrinsic (I := I) S k (s + (t - tau)) x := by
    dsimp only [F]
    rw [nablaKRm04NormSqIntrinsic_timeShiftSolution, curvature_normSq_timeRestrict]
  have hball' : IsCompact {y : M | riemannianEDistOf (I := I) (F.base.metric 0) p y ≤
      ENNReal.ofReal (R / Real.sqrt K)} := by simpa only [hmetric] using hball
  have hcurv' : ∀ s ∈ Set.Icc (0 : ℝ) tau, ∀ y : M,
      riemannianEDistOf (I := I) (F.base.metric 0) p y ≤
        ENNReal.ofReal (R / Real.sqrt K) →
      nablaKRm04NormSqIntrinsic (I := I) F 0 s y ≤ K ^ 2 := by
    intro s hs y hy
    rw [hnorm]
    exact hcurv _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ y (hmetric ▸ hy)
  intro m x hx
  have hh := (shi_local_all_orders_curvature_scale_of_solution_uniform F hF p
    hleft hK htau hright hR h0 hball' hcurv' m tau ⟨htau, le_rfl⟩ x
      (by simpa only [hmetric] using hx)).2
  simpa only [hnorm, show tau + (t - tau) = t by ring] using hh

theorem curvature_derivative_bound_on_fixed_inner_ball
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b tau K R L : ℝ} (hab : a < b) (htau : 0 < tau) (hK : 0 < K)
    (hR : 0 < R) (hL : 0 < L)
    (hslab : Set.Icc a b ⊆ D.carrier) (hreg : Set.Ioo a b ⊆ D.regular)
    (h : SmoothRiemannianMetric I M) (p : M)
    (hcpt : IsCompact (riemannianClosedBallOf (I := I) h p R))
    (hlower : ∀ s ∈ Set.Icc a b, ∀ y ∈ riemannianClosedBallOf (I := I) h p R,
      ∀ v : TangentSpace I y, h.inner y v v ≤ L ^ 2 * (S.base.metric s).inner y v v)
    (hupper : ∀ s ∈ Set.Icc a b, ∀ y ∈ riemannianClosedBallOf (I := I) h p R,
      ∀ v : TangentSpace I y, (S.base.metric s).inner y v v ≤ L ^ 2 * h.inner y v v)
    (hcurv : ∀ s ∈ Set.Icc a b, ∀ y ∈ riemannianClosedBallOf (I := I) h p R,
      nablaKRm04NormSqIntrinsic (I := I) S 0 s y ≤ K ^ 2) :
    ∀ m : ℕ, ∀ t ∈ Set.Ioo (a + tau) b,
      ∀ x ∈ riemannianClosedBallOf (I := I) h p (R / (8 * L ^ 2)),
      Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S m t x) ≤
        shiLocalUniformBound (Module.finrank ℝ E) m (K * tau)
          (R * Real.sqrt K / (2 * L)) * K / Real.sqrt tau ^ m := by
  intro m t ht x hx
  have hstart : t - tau ∈ Set.Icc a b := by
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨hball, hcapture, hinner⟩ := fixed_inner_ball_subset_of_local_metric_bounds
    h (S.base.metric (t - tau)) p hR hL hcpt (hlower _ hstart) (hupper _ hstart)
  have hsk : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
  have hfull : (R * Real.sqrt K / (2 * L)) / Real.sqrt K = R / (2 * L) := by
    field_simp [hsk, hL.ne']
  have hhalf : (R * Real.sqrt K / (2 * L)) / (2 * Real.sqrt K) = R / (4 * L) := by
    field_simp [hsk, hL.ne']
    ring
  apply shi_bound_on_sliding_regular_window S hS hab htau hK (by positivity)
    hslab hreg ht p
    (by simpa only [hfull, riemannianClosedBallOf] using hball) ?_ m x
    (by simpa only [hhalf, riemannianClosedBallOf, Set.mem_ofPred_eq] using hinner hx)
  intro s hs y hy
  apply hcurv s ⟨hstart.1.trans hs.1, hs.2.trans ht.2.le⟩ y
  exact hcapture (by simpa only [hfull, riemannianClosedBallOf, Set.mem_ofPred_eq] using hy)

theorem exists_local_curvature_derivative_bounds_before_terminal
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (p : M) :
    ∃ (U : Set M) (c : ℝ) (C : ℕ → ℝ), IsOpen U ∧ p ∈ U ∧
      IsCompact (closure U) ∧ a < c ∧ c < b ∧
      ∀ m : ℕ, ∀ t ∈ Set.Ioo c b, ∀ x ∈ U,
        Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S m t x) ≤ C m := by
  obtain ⟨h, _V, hcomplete, _hV, _hpV, _heq, _hdom⟩ :=
    exists_riemannianMetricComplete_eqOn_of_isCompact (I := I)
      (S.base.metric b) (K := {p}) isCompact_singleton
  have hcpt : IsCompact (riemannianClosedBallOf (I := I) h p 1) :=
    hcomplete.closedEBall_isCompact p 1
  obtain ⟨L, K, hL, hK, hmetric, hcurv⟩ :=
    solution_compact_carrier_metric_curvature_bounds S hS hslab h hcpt
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let tau := (b - a) / 4
  have htau : 0 < tau := by dsimp [tau]; linarith
  let r := 1 / (8 * L ^ 2)
  have hr : 0 < r := by dsimp [r]; positivity
  let U := riemannianBallOf (I := I) h p r
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist h p) continuous_const
  have hp : p ∈ U := by
    change riemannianEDistOf (I := I) h p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  have hUclosed : U ⊆ {x : M | riemannianEDistOf (I := I) h p x ≤ ENNReal.ofReal r} := by
    intro x hx
    change riemannianEDistOf (I := I) h p x ≤ ENNReal.ofReal r
    exact le_of_lt hx
  have hclosure : IsCompact (closure U) :=
    (hcomplete.closedEBall_isCompact p r).of_isClosed_subset isClosed_closure
      (closure_minimal hUclosed
        (isClosed_le (continuous_riemannianEDist h p) continuous_const))
  let C : ℕ → ℝ := fun m => shiLocalUniformBound (Module.finrank ℝ E) m (K * tau)
    (1 * Real.sqrt K / (2 * L)) * K / Real.sqrt tau ^ m
  refine ⟨U, a + 2 * tau, C, hU, hp, hclosure, by linarith,
    by dsimp [tau]; linarith, ?_⟩
  intro m t ht x hx
  apply curvature_derivative_bound_on_fixed_inner_ball S hS hab htau hK zero_lt_one
    hLp hslab hreg h p hcpt
    (fun s hs y hy v => (hmetric s hs y hy v).1)
    (fun s hs y hy v => (hmetric s hs y hy v).2)
    (fun s hs y hy => by
      simpa only [nablaKRm04NormSqIntrinsic, nablaKRm04Field_zero] using hcurv s hs y hy)
    m t ⟨by linarith [ht.1], ht.2⟩ x
  change riemannianEDistOf (I := I) h p x ≤ ENNReal.ofReal r
  change riemannianEDistOf (I := I) h p x < ENNReal.ofReal r at hx
  exact le_of_lt hx

end Flow

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalLocalBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalCovariantBounds.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Manifold ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

local instance terminalCovariantC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
local instance terminalCovariantC2 : IsManifold I 2 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

omit [SigmaCompactSpace M] in
theorem metric_covariant_bounds_of_local_curvature_bounds
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ico a b ⊆ D.regular)
    {U : Set M} (hU : IsOpen U) (hUc : IsCompact (closure U))
    (gRef : SmoothRiemannianMetric I M) (C : ℕ → ℝ)
    (hcurv : ∀ m : ℕ, ∀ t ∈ Set.Ico a b, ∀ x ∈ U,
      Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S m t x) ≤ C m)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ico a b, ∀ x ∈ K,
      metricCovDerivNorm (I := I) r (S.base.metric t) gRef x ≤ B := by
  classical
  obtain ⟨L, hL, hmet⟩ := metricFamily_uniform_comparison_on_compact_carrier
    (fun t => S.base.metric t) hS.smoothMetric isCompact_Icc hslab gRef hUc
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have heq (t : ℝ) (ht : t ∈ Set.Ico a b) :
      MetricUniformEquivalentOn (I := I) U gRef (S.base.metric t) (L ^ 2) := by
    refine ⟨hL2, ?_⟩
    intro x hx v
    have hh := hmet t ⟨ht.1, ht.2.le⟩ x (subset_closure hx) v
    refine ⟨?_, hh.2⟩
    exact (inv_mul_le_iff₀ (zero_lt_one.trans_le hL2)).mpr hh.1
  let gSeq : ℕ → ℝ → SmoothRiemannianMetric I M := fun _ t => S.base.metric t
  have hequiv (ψ : ℝ) (hψ : ψ ∈ Set.Ico a b) :
      MetricUniformEquivalentOnWindow (I := I) U a ψ gRef gSeq (fun _ => L ^ 2) :=
    fun _ t ht => heq t ⟨ht.1, ht.2.trans_lt hψ.2⟩
  choose init hinit using fun q => metricCovDerivNorm_bddOn (I := I) hUc q
    (S.base.metric a) gRef
  have hev (ψ : ℝ) (hψ : ψ ∈ Set.Ico a b) (q : ℕ) :
      ∀ i : ℕ, ∀ x : M, ∀ s ∈ Set.Icc a ψ,
        ∀ v : Fin (q + 2) → TangentSpace I x,
          HasDerivAt (fun t => metricCovDeriv (I := I) (gSeq i t) gRef q x v)
            (((-2 : ℝ) • nablaRicReal (I := I) gSeq gRef q i s x) v) s := by
    exact hevComp_of_solutions (I := I) (β := a) (ψ := ψ) (N := q)
      (fun _ => D) (fun _ => S) (fun _ => hS) (fun _ _ => rfl)
      (fun _ t ht => hreg ⟨ht.1, ht.2.trans_lt hψ.2⟩)
      (fun _ p hp V x₀ => solutionTowerSwap_regularity (I := I) gRef S hS q
        (fun {_t} ht => D.regular_isOpen.mem_nhds ht) p hp V x₀)
  let A : ℕ → ℝ := fun q =>
    Real.sqrt ((Module.finrank ℝ E : ℝ) ^ ((2 + q) + 2)) * max (C q) 0
  have hA0 (q : ℕ) : 0 ≤ A q := mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)
  have hric (q : ℕ) (t : ℝ) (ht : t ∈ Set.Ico a b) (x : M) (hx : x ∈ U) :
      Real.sqrt (normSq0S (I := I) (S.base.metric t) x (2 + q)
        (ricCovTower (I := I) (S.base.metric t) (S.base.metric t) q x)) ≤ A q := by
    calc
      _ ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) ^ ((2 + q) + 2) *
          normSq0S (I := I) (S.base.metric t) x (4 + q)
            (nablaKRm04Field (I := I) S t q x)) :=
        Real.sqrt_le_sqrt (ricTower_normSq_le S t q x)
      _ = Real.sqrt ((Module.finrank ℝ E : ℝ) ^ ((2 + q) + 2)) *
          Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S q t x) := by
        rw [Real.sqrt_mul (by positivity)]
        rfl
      _ ≤ A q := mul_le_mul_of_nonneg_left
        ((hcurv q t ht x hx).trans (le_max_left _ _)) (Real.sqrt_nonneg _)
  intro r
  by_cases hr : r = 0
  · subst r
    refine ⟨L ^ 2 * Real.sqrt (Module.finrank ℝ E : ℝ), by positivity, ?_⟩
    intro t ht x hx
    exact covOrder_zero_le (S.base.metric t) gRef (heq t ht) x (hKU hx)
  let KShi := ∑ q ∈ Finset.range (r + 1), A q
  have hKShi : 0 ≤ KShi := Finset.sum_nonneg fun q _ => hA0 q
  have hShi (ψ : ℝ) (hψ : ψ ∈ Set.Ico a b) :
      MovingShiBoundOn (I := I) U a ψ gSeq r KShi := by
    intro q hq _ t ht x hx
    exact (hric q t ⟨ht.1, ht.2.trans_lt hψ.2⟩ x hx).trans
      (Finset.single_le_sum (fun j _ => hA0 j) (Finset.mem_range.mpr (by omega)))
  obtain ⟨B, hB⟩ := covOrder_Ico_tail (I := I) hK hU hKU r (L ^ 2) hL2
    KShi hKShi (fun q => max (init q) 0) (fun q => le_max_right _ _)
    (b - a) (fun _ => L ^ 2) hequiv (fun _ _ => le_rfl) hShi
    (fun ψ hψ q _ _ i x _ => hev ψ hψ q i x)
    (fun q _ _ _ x hx => (hinit q x (subset_closure hx)).trans (le_max_left _ _))
    (fun t ht => by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2])
    r (by omega) le_rfl
  exact ⟨max B 0, le_max_right _ _, fun t ht x hx =>
    (hB 0 t ht x hx).trans (le_max_left _ _)⟩

theorem exists_local_metric_covariant_bounds_before_terminal
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (p : M) :
    ∃ (U : Set M) (c : ℝ) (C : ℕ → ℝ), IsOpen U ∧ p ∈ U ∧
      IsCompact (closure U) ∧ a < c ∧ c < b ∧ (∀ r, 0 ≤ C r) ∧
      ∀ r : ℕ, ∀ t ∈ Set.Ico c b, ∀ x ∈ closure U,
        metricCovDerivNorm (I := I) r (S.base.metric t) (S.base.metric c) x ≤ C r := by
  classical
  obtain ⟨V, d, C₀, hV, hpV, hVc, had, hdb, hcurv⟩ :=
    exists_local_curvature_derivative_bounds_before_terminal S hS hab hslab hreg p
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K, hK, hpK, hKV⟩ := exists_compact_between isCompact_singleton hV
    (Set.singleton_subset_iff.mpr hpV)
  let c := (d + b) / 2
  have hdc : d < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hbound := metric_covariant_bounds_of_local_curvature_bounds S hS
    (a := c) (b := b) (fun t ht => hslab ⟨had.le.trans (hdc.le.trans ht.1), ht.2⟩)
    (fun t ht => hreg ⟨had.trans (hdc.trans_le ht.1), ht.2⟩)
    hV hVc (S.base.metric c) C₀
    (fun m t ht x hx => hcurv m t ⟨hdc.trans_le ht.1, ht.2⟩ x hx) hK hKV
  choose C hC0 hC using hbound
  have hclosure : closure (interior K) ⊆ K :=
    closure_minimal interior_subset hK.isClosed
  exact ⟨interior K, c, C, isOpen_interior, hpK (Set.mem_singleton p),
    hK.of_isClosed_subset isClosed_closure hclosure, had.trans hdc, hcb, hC0,
    fun r t ht x hx => hC r t ht x (hclosure hx)⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalCovariantBounds.lean ======
