-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Nonnegative/BoundaryShift.lean, DifferentialGeometry/Geometry/Comparison/Nonnegative/FocalJacobi.lean, DifferentialGeometry/Geometry/Comparison/Soul/SoulShaving.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.Nonnegative.BoundaryConcavity
import Submission.DG.Geometry.Comparison.Nonnegative.FocalRiccati
import Submission.DG.Geometry.Comparison.ConvexBoundarySupport
import Submission.DG.Geometry.Comparison.Variation.PerpendicularFrame.IndexForm
import Submission.DG.Geometry.Curvature.Metric.SectionalCone
import Submission.DG.Geometry.Curvature.Coordinates.RiemannTensorBridge
import Submission.DG.Geometry.Curvature.Bounds.RicciOperatorNorm
import Submission.DG.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
import Submission.DG.Geometry.Comparison.ConvexTangentSpace

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Nonnegative/BoundaryShift.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Riemannian.Variation

namespace DifferentialGeometry.Geometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
private theorem shift_toReal_eq_dist (p q : M) :
    (riemannianEDist I p q).toReal = dist p q := by
  rw [← IsRiemannianManifold.out (I := I), edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
private theorem shift_dist_intrinsicGeodesic_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) {s t : ℝ} (hst : s ≤ t) :
    dist (intrinsicGeodesic (I := I) g hEnorm p v s)
        (intrinsicGeodesic (I := I) g hEnorm p v t)
      ≤ Real.sqrt (g.inner p v v) * (t - s) := by
  have h := intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p v hst
  rw [← shift_toReal_eq_dist (I := I)]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (by linarith))]

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
private theorem shift_dist_le_radius
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) {t : ℝ} (ht : 0 ≤ t) :
    dist p (intrinsicGeodesic (I := I) g hEnorm p v t)
      ≤ Real.sqrt (g.inner p v v) * t := by
  have h := shift_dist_intrinsicGeodesic_le (I := I) g hEnorm p v ht
  rwa [intrinsicGeodesic_zero, sub_zero] at h

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M] [CompleteSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
theorem diff_relBoundary (C : Set M) : C \ relBoundary I C = maxSliceLocus I C := by
  rw [relBoundary, sdiff_sdiff_right_self,
    inter_eq_self_of_subset_right (maxSliceLocus_subset (I := I) (C := C))]

theorem isOpen_maxSliceLocus_of_maxSliceDim
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C)
    (hdim : maxSliceDim I C = Module.finrank ℝ E) :
    IsOpen (maxSliceLocus I C) := by
  have h := isEmbeddedSlice_maxSliceLocus (I := I) hEnorm hC
  rw [hdim] at h
  exact h.isOpen

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
theorem maxSliceDim_eq_finrank_of_interior_nonempty {C : Set M}
    (hC : (interior C).Nonempty) : maxSliceDim I C = Module.finrank ℝ E :=
  le_antisymm (maxSliceDim_le (I := I) C)
    (le_maxSliceDim (I := I)
      ⟨interior C, hC, interior_subset, IsEmbeddedSlice.of_isOpen isOpen_interior⟩)

theorem interior_nonempty_of_maxSliceDim_eq
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCne : C.Nonempty)
    (hdim : maxSliceDim I C = Module.finrank ℝ E) : (interior C).Nonempty := by
  obtain ⟨z, hz⟩ := maxSliceLocus_nonempty (I := I) hCne
  exact ⟨z, ((isOpen_maxSliceLocus_of_maxSliceDim (I := I) hEnorm hC
    hdim).subset_interior_iff).2 maxSliceLocus_subset hz⟩



omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
private theorem shift_source_tube
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm (I := I) g}
    {p : M} (B : DiagonalInverseBranch (I := I) g hEnorm p) :
    ∃ A ∈ 𝓝 p, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ A, ∀ v : TangentSpace I y,
      Real.sqrt (g.inner y v v) < r → (⟨y, v⟩ : TangentBundle I M) ∈ B.hom.source := by
  let e := trivializationAt E (TangentSpace I) p
  let O : Set (M × E) := e '' (e.source ∩ B.hom.source)
  have hpbase : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have hO : IsOpen O := e.toOpenPartialHomeomorph.isOpen_image_source_inter B.hom.open_source
  have hpO : (p, (0 : E)) ∈ O := by
    refine ⟨⟨p, 0⟩, ⟨?_, B.zero_mem⟩, e.zeroSection ℝ hpbase⟩
    rwa [e.mem_source]
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds hpO)
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨Cb, hCb, hbound⟩ :=
    eventually_norm_trivializationAt_lt E (fun x : M => TangentSpace I x) p
  change ∀ᶠ y in 𝓝 p, ‖e.continuousLinearMapAt ℝ y‖ < Cb at hbound
  let A := (U ∩ {y | ‖e.continuousLinearMapAt ℝ y‖ < Cb}) ∩ e.baseSet
  have hA : A ∈ 𝓝 p := inter_mem (inter_mem hU hbound) (e.open_baseSet.mem_nhds hpbase)
  refine ⟨A, hA, r / Cb, div_pos hr hCb, ?_⟩
  intro y hy v hv
  have hnorm : ‖v‖ = Real.sqrt (g.inner y v v) := by
    have h := hEnorm y v
    rw [← ofReal_norm] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg v) (Real.sqrt_nonneg _)).1 h
  let w := e.continuousLinearMapAt ℝ y v
  have hw : ‖w‖ < r := by
    calc
      ‖w‖ ≤ ‖e.continuousLinearMapAt ℝ y‖ * ‖v‖ := (e.continuousLinearMapAt ℝ y).le_opNorm v
      _ ≤ Cb * ‖v‖ := mul_le_mul_of_nonneg_right hy.1.2.le (norm_nonneg v)
      _ < Cb * (r / Cb) := mul_lt_mul_of_pos_left (by rwa [hnorm]) hCb
      _ = r := mul_div_cancel₀ r hCb.ne'
  have hwV : w ∈ V := hrV (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
  obtain ⟨z, hz, hez⟩ := hUV (Set.mk_mem_prod hy.1.1 hwV)
  have hvsource : (⟨y, v⟩ : TangentBundle I M) ∈ e.source := by
    rw [e.mem_source]
    exact hy.2
  have hev : e (⟨y, v⟩ : TangentBundle I M) = (y, w) := by
    rw [e.apply_eq_prod_continuousLinearEquivAt ℝ y hy.2 v]
    exact congrArg (fun a : E => (y, a)) (congrFun (e.coe_continuousLinearEquivAt_eq hy.2) v)
  have hzv := e.toOpenPartialHomeomorph.injOn hz.1 hvsource (hez.trans hev.symm)
  exact hzv ▸ hz.2

private theorem exists_minimizingVec_radius_near
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M) :
    ∃ A ∈ 𝓝 p, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ A, ∀ v : TangentSpace I y,
      Real.sqrt (g.inner y v v) < r →
      minimizingVec (I := I) g hEnorm y (expMapIntrinsic (I := I) g hEnorm y v) = v := by
  obtain ⟨A, hA, r, hr, hsrc⟩ := shift_source_tube (standardDiagonalInverseBranch (I := I) g hEnorm p)
  refine ⟨A, hA, r, hr, ?_⟩
  intro y hy v hv
  have hvsrc : (⟨y, v⟩ : TangentBundle I M) ∈ (standardDiagonalInverseBranch (I := I) g hEnorm p).hom.source :=
    hsrc y hy v hv
  have h1 : (standardDiagonalInverseBranch (I := I) g hEnorm p).inv (y, expMapIntrinsic (I := I) g hEnorm y v)
      = (⟨y, v⟩ : TangentBundle I M) :=
    (standardDiagonalInverseBranch (I := I) g hEnorm p).inv_eq_of_exp hvsrc rfl
  have hdist : dist y (expMapIntrinsic (I := I) g hEnorm y v)
      ≤ Real.sqrt (g.inner y v v) := by
    have h := shift_dist_le_radius (I := I) g hEnorm y v (show (0 : ℝ) ≤ 1 by norm_num)
    rwa [mul_one, ← expMapIntrinsic_def] at h
  have hlen : Real.sqrt (g.inner y
      (minimizingVec (I := I) g hEnorm y (expMapIntrinsic (I := I) g hEnorm y v))
      (minimizingVec (I := I) g hEnorm y (expMapIntrinsic (I := I) g hEnorm y v)))
      = dist y (expMapIntrinsic (I := I) g hEnorm y v) := by
    rw [minimizingVec_len, shift_toReal_eq_dist (I := I)]
  have hmsrc : (⟨y, minimizingVec (I := I) g hEnorm y
      (expMapIntrinsic (I := I) g hEnorm y v)⟩ : TangentBundle I M)
      ∈ (standardDiagonalInverseBranch (I := I) g hEnorm p).hom.source :=
    hsrc y hy _ (by rw [hlen]; exact lt_of_le_of_lt hdist hv)
  have h2 : (standardDiagonalInverseBranch (I := I) g hEnorm p).inv (y, expMapIntrinsic (I := I) g hEnorm y v)
      = (⟨y, minimizingVec (I := I) g hEnorm y (expMapIntrinsic (I := I) g hEnorm y v)⟩ :
        TangentBundle I M) :=
    (standardDiagonalInverseBranch (I := I) g hEnorm p).inv_eq_of_exp hmsrc
      (minimizingVec_exp (I := I) g hEnorm y (expMapIntrinsic (I := I) g hEnorm y v))
  exact congrArg (fun b : TangentBundle I M => (b.snd : E)) (h2.symm.trans h1)

private theorem exists_uniform_cone_radius
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) {K : Set M} (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ K, p ∈ C → ∀ v : TangentSpace I p,
      Real.sqrt (g.inner p v v) < r →
      expMapIntrinsic (I := I) g hEnorm p v ∈ maxSliceLocus I C →
      ∀ s ∈ Ioc (0 : ℝ) 1,
        expMapIntrinsic (I := I) g hEnorm p (s • v) ∈ maxSliceLocus I C := by
  classical
  have hloc : ∀ c : M, ∃ δ : ℝ, 0 < δ ∧
      (∀ y ∈ Metric.ball c (2 * δ), ∀ v : TangentSpace I y,
        Real.sqrt (g.inner y v v) < 2 * δ →
        minimizingVec (I := I) g hEnorm y (expMapIntrinsic (I := I) g hEnorm y v) = v) ∧
      (∀ q ∈ Metric.ball c (2 * δ), ∀ p ∈ Metric.ball c (2 * δ),
        q ∈ maxSliceLocus I C → p ∈ C → ∀ t ∈ Ioc (0 : ℝ) 1,
          minJoin (I := I) g hEnorm p q t ∈ maxSliceLocus I C) := by
    intro c
    obtain ⟨A, hA, r₀, hr₀, hmin⟩ := exists_minimizingVec_radius_near (I := I) g hEnorm c
    obtain ⟨P, Q, hP, hcP, hQ, hcQ, hPQ⟩ := mem_nhds_prod_iff'.1
      (maxSliceLocus_pair (I := I) hEnorm hC (standardDiagonalInverseBranch (I := I) g hEnorm c))
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.mem_nhds_iff.1 hA
    obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.mem_nhds_iff.1 (hP.mem_nhds hcP)
    obtain ⟨ε₃, hε₃, hb₃⟩ := Metric.mem_nhds_iff.1 (hQ.mem_nhds hcQ)
    have hmul : 2 * (min (min ε₁ ε₂) (min ε₃ r₀) / 2) = min (min ε₁ ε₂) (min ε₃ r₀) := by ring
    refine ⟨min (min ε₁ ε₂) (min ε₃ r₀) / 2, by positivity, ?_, ?_⟩
    · intro y hy v hv
      rw [hmul] at hy hv
      exact hmin y (hb₁ (Metric.ball_subset_ball
        (le_trans (min_le_left _ _) (min_le_left _ _)) hy)) v
        (lt_of_lt_of_le hv (le_trans (min_le_right _ _) (min_le_right _ _)))
    · intro q hq p hp hqN hpC t ht
      rw [hmul] at hq hp
      exact hPQ (Set.mk_mem_prod
        (hb₂ (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)) hq))
        (hb₃ (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hp)))
        hqN hpC t ht
  choose δ hδpos hδmin hδjoin using hloc
  obtain ⟨tt, _, hsub⟩ := hK.elim_nhds_subcover (fun c => Metric.ball c (δ c))
    fun c _ => Metric.ball_mem_nhds c (hδpos c)
  rcases tt.eq_empty_or_nonempty with rfl | htne
  · refine ⟨1, one_pos, ?_⟩
    intro p hp
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] at hsub
    exact absurd (hsub hp) (by simp)
  refine ⟨tt.inf' htne δ, (Finset.lt_inf'_iff htne).2 fun c _ => hδpos c, ?_⟩
  intro p hp hpC v hv hexp s hs
  obtain ⟨c, hct, hpc⟩ : ∃ c ∈ tt, p ∈ Metric.ball c (δ c) := by
    simpa only [mem_iUnion, exists_prop] using hsub hp
  have hδle : tt.inf' htne δ ≤ δ c := Finset.inf'_le δ hct
  have hpball : p ∈ Metric.ball c (2 * δ c) :=
    Metric.ball_subset_ball (by linarith [hδpos c]) hpc
  have hpq : dist p (expMapIntrinsic (I := I) g hEnorm p v) ≤ Real.sqrt (g.inner p v v) := by
    have h := shift_dist_le_radius (I := I) g hEnorm p v (show (0 : ℝ) ≤ 1 by norm_num)
    rwa [mul_one, ← expMapIntrinsic_def] at h
  have hvδ : Real.sqrt (g.inner p v v) < δ c := lt_of_lt_of_le hv hδle
  have hqball : expMapIntrinsic (I := I) g hEnorm p v ∈ Metric.ball c (2 * δ c) := by
    have h1 : dist c p < δ c := by
      rw [dist_comm]
      simpa only [Metric.mem_ball] using hpc
    have h2 : dist c (expMapIntrinsic (I := I) g hEnorm p v)
        ≤ dist c p + dist p (expMapIntrinsic (I := I) g hEnorm p v) := dist_triangle _ _ _
    have h3 : dist (expMapIntrinsic (I := I) g hEnorm p v) c < 2 * δ c := by
      rw [dist_comm]; linarith
    simpa only [Metric.mem_ball] using h3
  have hvmin : minimizingVec (I := I) g hEnorm p (expMapIntrinsic (I := I) g hEnorm p v) = v :=
    hδmin c p hpball v (by linarith [hδpos c])
  have hjoin := hδjoin c _ hqball p hpball hexp hpC s hs
  rw [minJoin, hvmin] at hjoin
  rw [expMapIntrinsic_def, intrinsicGeodesic_smul]
  exact hjoin



omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
private theorem shift_geodesicSegment_eqOn_intrinsic
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {gamma : ℝ → M} {a b : ℝ} (hab : a < b)
    (hgeo : Geodesic.IsGeodesicOn (I := I) g gamma (Icc a b))
    (hcont : ContinuousOn gamma (Icc a b)) :
    ∃ (q : M) (v : TangentSpace I q) (r : ℝ),
      EqOn gamma (fun t => intrinsicGeodesic (I := I) g hEnorm q v (t - r)) (Icc a b) := by
  let r : ℝ := (a + b) / 2
  let delta : ℝ → M := fun t => gamma (t + r)
  let q : M := delta 0
  let v : TangentSpace I q := mfderiv 𝓘(ℝ, ℝ) I delta 0 1
  let eta := intrinsicGeodesic (I := I) g hEnorm q v
  have hrleft : a < r := by dsimp [r]; linarith
  have hrright : r < b := by dsimp [r]; linarith
  have hmap : MapsTo (fun t : ℝ => t + r) (Icc (a - r) (b - r)) (Icc a b) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hdcont : ContinuousOn delta (Icc (a - r) (b - r)) :=
    hcont.comp (continuous_id.add continuous_const).continuousOn hmap
  have hdgeo : Geodesic.IsGeodesicOn (I := I) g delta (Ioo (a - r) (b - r)) := by
    have h := Geodesic.isGeodesicOn_comp_affine (I := I) (c := 1) (d := r) hgeo
    intro t ht
    simpa only [one_mul] using h t (by
      change 1 * t + r ∈ Icc a b
      simpa only [one_mul] using hmap (Ioo_subset_Icc_self ht))
  have heq : EqOn delta eta (Ioo (a - r) (b - r)) := by
    apply geo_eqOn_of_initial (I := I) g isOpen_Ioo isPreconnected_Ioo
      (show (0 : ℝ) ∈ Ioo (a - r) (b - r) by constructor <;> linarith)
      hdgeo ((intrinsicGeodesic_isGeodesic (I := I) g hEnorm q v).isGeodesicOn _)
      (hdcont.mono Ioo_subset_Icc_self)
      (intrinsicGeodesic_continuous g hEnorm q v).continuousOn
    · exact (intrinsicGeodesic_zero (I := I) g hEnorm q v).symm
    · exact (intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm q v).symm
  have heqClosed : EqOn delta eta (Icc (a - r) (b - r)) := by
    apply heq.of_subset_closure hdcont
      (intrinsicGeodesic_continuous g hEnorm q v).continuousOn Ioo_subset_Icc_self
    rw [closure_Ioo (by linarith : a - r ≠ b - r)]
  refine ⟨q, v, r, ?_⟩
  intro t ht
  have ht' : t - r ∈ Icc (a - r) (b - r) := by constructor <;> linarith [ht.1, ht.2]
  simpa only [delta, sub_add_cancel] using heqClosed ht'

private theorem exists_locus_propagation
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (q : M) (v : TangentSpace I q)
    (t₀ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s₁ s₂ : ℝ, |s₁ - t₀| < δ → |s₂ - t₀| < δ →
      intrinsicGeodesic (I := I) g hEnorm q v s₁ ∈ maxSliceLocus I C →
      intrinsicGeodesic (I := I) g hEnorm q v s₂ ∈ C →
      ∀ t ∈ Ioc (0 : ℝ) 1,
        intrinsicGeodesic (I := I) g hEnorm q v (t * (s₁ - s₂) + s₂)
          ∈ maxSliceLocus I C := by
  have hcont : Continuous (intrinsicGeodesic (I := I) g hEnorm q v) :=
    intrinsicGeodesic_continuous (I := I) g hEnorm q v
  have h1 := minJoin_intrinsicGeodesic_near (I := I) (g := g) (hEnorm := hEnorm) v t₀
    (standardDiagonalInverseBranch (I := I) g hEnorm (intrinsicGeodesic (I := I) g hEnorm q v t₀))
  have hmap : Tendsto (fun st : ℝ × ℝ => (intrinsicGeodesic (I := I) g hEnorm q v st.1,
        intrinsicGeodesic (I := I) g hEnorm q v st.2)) (𝓝 (t₀, t₀))
      (𝓝 (intrinsicGeodesic (I := I) g hEnorm q v t₀,
        intrinsicGeodesic (I := I) g hEnorm q v t₀)) :=
    ((hcont.comp continuous_fst).continuousAt).prodMk
      ((hcont.comp continuous_snd).continuousAt)
  have h2 := hmap.eventually (maxSliceLocus_pair (I := I) hEnorm hC
    (standardDiagonalInverseBranch (I := I) g hEnorm (intrinsicGeodesic (I := I) g hEnorm q v t₀)))
  obtain ⟨P, Q, hP, hcP, hQ, hcQ, hPQ⟩ := mem_nhds_prod_iff'.1 (h1.and h2)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ((hP.inter hQ).mem_nhds ⟨hcP, hcQ⟩)
  refine ⟨δ, hδ, ?_⟩
  intro s₁ s₂ hs₁ hs₂ hN hCmem t ht
  have hm₁ : s₁ ∈ P ∩ Q := hball (by simpa only [Metric.mem_ball, Real.dist_eq] using hs₁)
  have hm₂ : s₂ ∈ P ∩ Q := hball (by simpa only [Metric.mem_ball, Real.dist_eq] using hs₂)
  obtain ⟨he1, he2⟩ := hPQ (Set.mk_mem_prod hm₁.1 hm₂.2)
  rw [← he1 t]
  exact he2 hN hCmem t ht

theorem hasOpenCore_relBoundary
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) :
    HasOpenCore (I := I) g C (relBoundary I C) := by
  intro γ a b _ hgeo hcont hmaps hex t ht
  have hab : a < b := lt_trans ht.1 ht.2
  obtain ⟨q, v, r, heq⟩ :=
    shift_geodesicSegment_eqOn_intrinsic (I := I) g hEnorm hab hgeo hcont
  have hγeq : ∀ y ∈ Icc a b, γ y = intrinsicGeodesic (I := I) g hEnorm q v (y - r) :=
    fun y hy => heq hy
  have hmapsσ : ∀ s : ℝ, s ∈ Icc (a - r) (b - r) →
      intrinsicGeodesic (I := I) g hEnorm q v s ∈ C := by
    intro s hs
    have hmem : s + r ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hC' := hmaps hmem
    rwa [hγeq (s + r) hmem, add_sub_cancel_right] at hC'
  obtain ⟨O, hO, hOeq⟩ := exists_isOpen_inter_eq_maxSliceLocus (I := I) hEnorm hC
  have hUsub : ∀ s : ℝ, s ∈ Icc (a - r) (b - r) →
      intrinsicGeodesic (I := I) g hEnorm q v s ∈ maxSliceLocus I C →
      s ∈ intrinsicGeodesic (I := I) g hEnorm q v ⁻¹' O := by
    intro s _ hsN
    have h : intrinsicGeodesic (I := I) g hEnorm q v s ∈ C ∩ O := by rw [hOeq]; exact hsN
    exact h.2
  set V : Set ℝ := {x : ℝ | ∃ δ : ℝ, 0 < δ ∧
    ∀ z : ℝ, z ∈ Ioo (a - r) (b - r) → |z - x| < δ →
      intrinsicGeodesic (I := I) g hEnorm q v z ∉ maxSliceLocus I C} with hVdef
  have hVopen : IsOpen V := by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨δ, hδ, hkey⟩ := hx
    refine ⟨δ / 2, by linarith, ?_⟩
    intro x' hx'
    refine ⟨δ / 2, by linarith, fun z hz hzx' => hkey z hz ?_⟩
    have hxx : |x' - x| < δ / 2 := by simpa only [Metric.mem_ball, Real.dist_eq] using hx'
    rw [abs_lt] at hxx hzx' ⊢
    exact ⟨by linarith [hzx'.1, hxx.1], by linarith [hzx'.2, hxx.2]⟩
  have hVmem : ∀ s : ℝ, s ∈ Ioo (a - r) (b - r) →
      intrinsicGeodesic (I := I) g hEnorm q v s ∉ maxSliceLocus I C → s ∈ V := by
    intro s hs hsN
    obtain ⟨δ, hδ, hkey⟩ := exists_locus_propagation (I := I) g hEnorm hC q v s
    refine ⟨min δ (min (s - (a - r)) ((b - r) - s)), lt_min hδ
      (lt_min (by linarith [hs.1]) (by linarith [hs.2])), ?_⟩
    intro z hz hzs hzN
    have hz₁ : |z - s| < δ := lt_of_lt_of_le hzs (min_le_left _ _)
    have hz₂ : |z - s| < s - (a - r) :=
      lt_of_lt_of_le hzs (le_trans (min_le_right _ _) (min_le_left _ _))
    have hz₃ : |z - s| < (b - r) - s :=
      lt_of_lt_of_le hzs (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [abs_lt] at hz₂ hz₃
    have hrefl : |(2 * s - z) - s| < δ := by
      rw [show (2 * s - z) - s = -(z - s) by ring, abs_neg]
      exact hz₁
    have hreflIcc : 2 * s - z ∈ Icc (a - r) (b - r) :=
      ⟨by linarith [hz₃.2], by linarith [hz₂.1]⟩
    have hmid := hkey z (2 * s - z) hz₁ hrefl hzN (hmapsσ _ hreflIcc)
      (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [show (1 / 2 : ℝ) * (z - (2 * s - z)) + (2 * s - z) = s by ring] at hmid
    exact hsN hmid
  have hcover : Ioo (a - r) (b - r) ⊆ (intrinsicGeodesic (I := I) g hEnorm q v ⁻¹' O) ∪ V := by
    intro s hs
    by_cases hsN : intrinsicGeodesic (I := I) g hEnorm q v s ∈ maxSliceLocus I C
    · exact Or.inl (hUsub s (Ioo_subset_Icc_self hs) hsN)
    · exact Or.inr (hVmem s hs hsN)
  have hUne : (Ioo (a - r) (b - r) ∩ (intrinsicGeodesic (I := I) g hEnorm q v ⁻¹' O)).Nonempty := by
    obtain ⟨t₀, ht₀, ht₀B⟩ := hex
    have hs₀N : intrinsicGeodesic (I := I) g hEnorm q v (t₀ - r) ∈ maxSliceLocus I C := by
      have hmem : γ t₀ ∈ maxSliceLocus I C := by
        rw [← diff_relBoundary (I := I) C]
        exact ⟨hmaps ht₀, ht₀B⟩
      rwa [hγeq t₀ ht₀] at hmem
    have hs₀ : t₀ - r ∈ Icc (a - r) (b - r) := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    obtain ⟨δ, hδ, hkey⟩ :=
      exists_locus_propagation (I := I) g hEnorm hC q v (t₀ - r)
    set m : ℝ := ((a - r) + (b - r)) / 2 with hm
    have hmIoo : m ∈ Ioo (a - r) (b - r) := ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
    set η : ℝ := min 1 (δ / (|m - (t₀ - r)| + 1)) with hη
    have hηpos : 0 < η := lt_min one_pos (by positivity)
    have hηle : η ≤ 1 := min_le_left _ _
    have hηbound : |(t₀ - r + η * (m - (t₀ - r))) - (t₀ - r)| < δ := by
      rw [show (t₀ - r + η * (m - (t₀ - r))) - (t₀ - r) = η * (m - (t₀ - r)) by ring,
        abs_mul, abs_of_pos hηpos]
      have hpos : (0 : ℝ) < |m - (t₀ - r)| + 1 := by positivity
      have h1 : η ≤ δ / (|m - (t₀ - r)| + 1) := min_le_right _ _
      have h2 : η * (|m - (t₀ - r)| + 1) ≤ δ := by rw [le_div_iff₀ hpos] at h1; exact h1
      nlinarith [abs_nonneg (m - (t₀ - r)), hηpos]
    have hs₂Icc : t₀ - r + η * (m - (t₀ - r)) ∈ Icc (a - r) (b - r) := by
      constructor
      · nlinarith [hs₀.1, hmIoo.1, hηpos, hηle]
      · nlinarith [hs₀.2, hmIoo.2, hηpos, hηle]
    have hmidN := hkey (t₀ - r) (t₀ - r + η * (m - (t₀ - r)))
      (by simp only [sub_self, abs_zero]; exact hδ) hηbound hs₀N (hmapsσ _ hs₂Icc)
      (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [show (1 / 2 : ℝ) * ((t₀ - r) - (t₀ - r + η * (m - (t₀ - r))))
        + (t₀ - r + η * (m - (t₀ - r))) = t₀ - r + (η / 2) * (m - (t₀ - r)) by ring] at hmidN
    have hmidIoo : t₀ - r + (η / 2) * (m - (t₀ - r)) ∈ Ioo (a - r) (b - r) := by
      constructor
      · nlinarith [hs₀.1, hmIoo.1, hηpos, hηle]
      · nlinarith [hs₀.2, hmIoo.2, hηpos, hηle]
    exact ⟨_, hmidIoo, hUsub _ (Ioo_subset_Icc_self hmidIoo) hmidN⟩
  rw [hγeq t (Ioo_subset_Icc_self ht)]
  intro hmemB
  have htIoo : t - r ∈ Ioo (a - r) (b - r) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htN : intrinsicGeodesic (I := I) g hEnorm q v (t - r) ∉ maxSliceLocus I C :=
    (mem_relBoundary.1 hmemB).2
  obtain ⟨s, hs, hsU, hsV⟩ := isPreconnected_Ioo (intrinsicGeodesic (I := I) g hEnorm q v ⁻¹' O)
    V (hO.preimage (intrinsicGeodesic_continuous (I := I) g hEnorm q v)) hVopen hcover hUne
    ⟨t - r, htIoo, hVmem _ htIoo htN⟩
  obtain ⟨δ, _, hkey⟩ := hsV
  exact hkey s hs (by simp only [sub_self, abs_zero]; assumption)
    (by rw [← hOeq]; exact ⟨hmapsσ s (Ioo_subset_Icc_self hs), hsU⟩)



theorem hasOrthogonalBoundaryShift_relBoundary
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    (hdim : maxSliceDim I C = Module.finrank ℝ E)
    (hBne : (relBoundary I C).Nonempty)
    (hsupp : HasSupportingHalfSpaces (I := I) g hEnorm C (relBoundary I C))
    (hrauch : HasParallelShiftBound (I := I) g hEnorm) :
    HasOrthogonalBoundaryShift (I := I) g hEnorm C (relBoundary I C) := by
  have hNopen : IsOpen (maxSliceLocus I C) :=
    isOpen_maxSliceLocus_of_maxSliceDim (I := I) hEnorm hC hdim
  have hBclosed : IsClosed (relBoundary I C) := isClosed_relBoundary (I := I) hEnorm hC hCclosed
  have hproper : ProperSpace M := ⟨soul_isCompact_closedBall (I := I) g hEnorm⟩
  intro x hx
  have hxN : x ∈ maxSliceLocus I C := by rwa [← diff_relBoundary (I := I) C]
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.isOpen_iff.1 hNopen x hxN
  set L : ℝ := Metric.infDist x (relBoundary I C) + 1 with hLdef
  have hL : 0 < L := by
    have h := Metric.infDist_nonneg (x := x) (s := relBoundary I C)
    rw [hLdef]; linarith
  obtain ⟨ρ₂, hρ₂, hrb⟩ := hrauch x L hL
  obtain ⟨r, hr, hcone⟩ := exists_uniform_cone_radius (I := I) g hEnorm hC
    (isCompact_closedBall x (L + 1))
  refine ⟨min (min (ρ₁ / 2) ρ₂) (min r 1), by positivity, ?_⟩
  intro y hy hxy u w hu hw huw hend h hh0 hhρ
  have hmin1 : min (min (ρ₁ / 2) ρ₂) (min r 1) ≤ ρ₁ / 2 :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hmin2 : min (min (ρ₁ / 2) ρ₂) (min r 1) ≤ ρ₂ :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hmin3 : min (min (ρ₁ / 2) ρ₂) (min r 1) ≤ r :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hmin4 : min (min (ρ₁ / 2) ρ₂) (min r 1) ≤ 1 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  set l : ℝ := Metric.infDist y (relBoundary I C) with hldef
  have hlpos : 0 < l := (hBclosed.notMem_iff_infDist_pos hBne).1 hy.2
  have hlL : l < L := by
    have h1 : Metric.infDist y (relBoundary I C)
        ≤ Metric.infDist x (relBoundary I C) + dist y x := Metric.infDist_le_infDist_add_dist
    rw [dist_comm] at h1
    have h2 : dist x y < 1 := lt_of_lt_of_le hxy hmin4
    rw [hldef, hLdef]
    linarith
  rcases hh0.eq_or_lt with hzero | hhpos
  · rw [← hzero, intrinsicGeodesic_zero]
  obtain ⟨ξ, hξ0, hξ⟩ := exists_isParallelPerpUnitField (I := I) g hEnorm u w hw huw hL
  have hlIcc : l ∈ Icc (0 : ℝ) L := ⟨hlpos.le, hlL.le⟩
  have hdistc : ∀ t₁ ∈ Icc (0 : ℝ) L, ∀ t₂ ∈ Icc (0 : ℝ) L,
      dist (parallelShift (I := I) g hEnorm y u ξ h t₁)
        (parallelShift (I := I) g hEnorm y u ξ h t₂) ≤ |t₁ - t₂| :=
    hrb y (lt_of_lt_of_le hxy hmin2) u hu ξ hξ h hh0 (lt_of_lt_of_le hhρ hmin2)
  have hc0 : parallelShift (I := I) g hEnorm y u ξ h 0
      = intrinsicGeodesic (I := I) g hEnorm y w h :=
    parallelShift_zero_time (I := I) g hEnorm y u w ξ hξ0 h
  have hc0N : parallelShift (I := I) g hEnorm y u ξ h 0 ∈ maxSliceLocus I C := by
    refine hball₁ ?_
    rw [Metric.mem_ball, dist_comm]
    have h1 : dist y (parallelShift (I := I) g hEnorm y u ξ h 0) ≤ h := by
      rw [hc0]
      have h := shift_dist_le_radius (I := I) g hEnorm y w hh0
      rwa [hw, Real.sqrt_one, one_mul] at h
    have h2 : dist x (parallelShift (I := I) g hEnorm y u ξ h 0)
        ≤ dist x y + dist y (parallelShift (I := I) g hEnorm y u ξ h 0) := dist_triangle _ _ _
    have h3 : dist x y < ρ₁ / 2 := lt_of_lt_of_le hxy hmin1
    have h4 : h < ρ₁ / 2 := lt_of_lt_of_le hhρ hmin1
    linarith
  have hclN : parallelShift (I := I) g hEnorm y u ξ h l ∉ maxSliceLocus I C := by
    intro hmem
    have hpC : intrinsicGeodesic (I := I) g hEnorm y u l ∈ C := relBoundary_subset hend
    have hyp : dist y (intrinsicGeodesic (I := I) g hEnorm y u l) ≤ l := by
      have h := shift_dist_le_radius (I := I) g hEnorm y u hlpos.le
      rwa [hu, Real.sqrt_one, one_mul] at h
    have hpK : intrinsicGeodesic (I := I) g hEnorm y u l ∈ Metric.closedBall x (L + 1) := by
      rw [Metric.mem_closedBall, dist_comm]
      have h2 : dist x (intrinsicGeodesic (I := I) g hEnorm y u l)
          ≤ dist x y + dist y (intrinsicGeodesic (I := I) g hEnorm y u l) := dist_triangle _ _ _
      have h3 : dist x y < 1 := lt_of_lt_of_le hxy hmin4
      linarith
    have hvlen : Real.sqrt (g.inner (intrinsicGeodesic (I := I) g hEnorm y u l)
        (h • ξ l) (h • ξ l)) = h := by
      rw [sqrt_gInner_smul_self (I := I) g _ hh0, hξ.2.2.1 l hlIcc, Real.sqrt_one, mul_one]
    have hmem' : expMapIntrinsic (I := I) g hEnorm
        (intrinsicGeodesic (I := I) g hEnorm y u l) (h • ξ l) ∈ maxSliceLocus I C := by
      rwa [parallelShift_apply] at hmem
    have hstar := hcone _ hpK hpC (h • ξ l)
      (by rw [hvlen]; exact lt_of_lt_of_le hhρ hmin3) hmem'
    have hperp : 0 ≤ g.inner (intrinsicGeodesic (I := I) g hEnorm y u l) (ξ l)
        (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm y u) l) :=
      le_of_eq (hξ.2.2.2 l hlIcc).symm
    have hev := hsupp y hy u hu hend (ξ l) hperp
    have hIoo : Ioo (0 : ℝ) h ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hhpos
    have hcomb : ∀ᶠ z in 𝓝[>] (0 : ℝ),
        (expMapIntrinsic (I := I) g hEnorm
          (intrinsicGeodesic (I := I) g hEnorm y u l) (z • ξ l) ∉ C \ relBoundary I C)
          ∧ z ∈ Ioo (0 : ℝ) h := by
      filter_upwards [hev, hIoo] with z hz1 hz2 using ⟨hz1, hz2⟩
    obtain ⟨s, hs1, hs2⟩ := hcomb.exists
    have hsmall := hstar (s / h) ⟨div_pos hs2.1 hhpos,
      (div_le_one hhpos).2 hs2.2.le⟩
    rw [smul_smul, div_mul_cancel₀ s (ne_of_gt hhpos)] at hsmall
    rw [diff_relBoundary (I := I) C] at hs1
    exact hs1 hsmall
  have hAne : {t : ℝ | t ∈ Icc (0 : ℝ) l ∧
      parallelShift (I := I) g hEnorm y u ξ h t ∉ maxSliceLocus I C}.Nonempty :=
    ⟨l, ⟨hlpos.le, le_rfl⟩, hclN⟩
  have hAbdd : BddBelow {t : ℝ | t ∈ Icc (0 : ℝ) l ∧
      parallelShift (I := I) g hEnorm y u ξ h t ∉ maxSliceLocus I C} :=
    ⟨0, fun s hs => hs.1.1⟩
  set t₀ : ℝ := sInf {t : ℝ | t ∈ Icc (0 : ℝ) l ∧
    parallelShift (I := I) g hEnorm y u ξ h t ∉ maxSliceLocus I C} with ht₀def
  have ht₀cl : t₀ ∈ closure {t : ℝ | t ∈ Icc (0 : ℝ) l ∧
      parallelShift (I := I) g hEnorm y u ξ h t ∉ maxSliceLocus I C} :=
    csInf_mem_closure hAne hAbdd
  have ht₀Icc : t₀ ∈ Icc (0 : ℝ) l := by
    have h := closure_mono
      (show {t : ℝ | t ∈ Icc (0 : ℝ) l ∧
        parallelShift (I := I) g hEnorm y u ξ h t ∉ maxSliceLocus I C} ⊆ Icc (0 : ℝ) l
        from fun s hs => hs.1) ht₀cl
    rwa [isClosed_Icc.closure_eq] at h
  have ht₀L : t₀ ∈ Icc (0 : ℝ) L := ⟨ht₀Icc.1, le_trans ht₀Icc.2 hlL.le⟩
  have ht₀N : parallelShift (I := I) g hEnorm y u ξ h t₀ ∉ maxSliceLocus I C := by
    intro hmem
    obtain ⟨ε, hε, hballε⟩ := Metric.isOpen_iff.1 hNopen _ hmem
    obtain ⟨s, hsA, hsd⟩ := Metric.mem_closure_iff.1 ht₀cl ε hε
    refine hsA.2 (hballε ?_)
    rw [Metric.mem_ball, dist_comm]
    have hsL : s ∈ Icc (0 : ℝ) L := ⟨hsA.1.1, le_trans hsA.1.2 hlL.le⟩
    have hle := hdistc t₀ ht₀L s hsL
    rw [← Real.dist_eq] at hle
    linarith
  have ht₀pos : 0 < t₀ :=
    lt_of_le_of_ne ht₀Icc.1 (by intro h0; exact ht₀N (by rw [← h0]; exact hc0N))
  have hbefore : ∀ s : ℝ, 0 ≤ s → s < t₀ →
      parallelShift (I := I) g hEnorm y u ξ h s ∈ maxSliceLocus I C := by
    intro s hs0 hst
    by_contra hn
    exact absurd (csInf_le hAbdd
      (show s ∈ {t : ℝ | t ∈ Icc (0 : ℝ) l ∧
        parallelShift (I := I) g hEnorm y u ξ h t ∉ maxSliceLocus I C}
        from ⟨⟨hs0, le_trans hst.le ht₀Icc.2⟩, hn⟩)) (not_le.2 hst)
  have hct₀cl : parallelShift (I := I) g hEnorm y u ξ h t₀ ∈ closure (maxSliceLocus I C) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hs0 : (0 : ℝ) ≤ max (t₀ / 2) (t₀ - ε / 2) := le_trans (by linarith) (le_max_left _ _)
    have hslt : max (t₀ / 2) (t₀ - ε / 2) < t₀ := max_lt (by linarith) (by linarith)
    refine ⟨parallelShift (I := I) g hEnorm y u ξ h (max (t₀ / 2) (t₀ - ε / 2)),
      hbefore _ hs0 hslt, ?_⟩
    have hsL : max (t₀ / 2) (t₀ - ε / 2) ∈ Icc (0 : ℝ) L := ⟨hs0, by linarith [ht₀L.2]⟩
    have hle := hdistc t₀ ht₀L _ hsL
    have hge : t₀ - ε / 2 ≤ max (t₀ / 2) (t₀ - ε / 2) := le_max_right _ _
    rw [abs_of_nonneg (by linarith)] at hle
    linarith
  have hct₀C : parallelShift (I := I) g hEnorm y u ξ h t₀ ∈ C := by
    have h1 : closure (maxSliceLocus I C) ⊆ closure C := closure_mono maxSliceLocus_subset
    rw [hCclosed.closure_eq] at h1
    exact h1 hct₀cl
  have hct₀B : parallelShift (I := I) g hEnorm y u ξ h t₀ ∈ relBoundary I C :=
    mem_relBoundary.2 ⟨hct₀C, ht₀N⟩
  calc Metric.infDist (intrinsicGeodesic (I := I) g hEnorm y w h) (relBoundary I C)
      = Metric.infDist (parallelShift (I := I) g hEnorm y u ξ h 0) (relBoundary I C) := by
        rw [hc0]
    _ ≤ dist (parallelShift (I := I) g hEnorm y u ξ h 0)
        (parallelShift (I := I) g hEnorm y u ξ h t₀) :=
      Metric.infDist_le_dist_of_mem hct₀B
    _ ≤ |(0 : ℝ) - t₀| := hdistc 0 ⟨le_rfl, hL.le⟩ t₀ ht₀L
    _ = t₀ := by rw [zero_sub, abs_neg, abs_of_nonneg ht₀pos.le]
    _ ≤ l := ht₀Icc.2



theorem concaveOn_infDist_relBoundary
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    (hdim : maxSliceDim I C = Module.finrank ℝ E)
    (hBne : (relBoundary I C).Nonempty)
    (hsupp : HasSupportingHalfSpaces (I := I) g hEnorm C (relBoundary I C))
    (hrauch : HasParallelShiftBound (I := I) g hEnorm)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hgeo : Geodesic.IsGeodesicOn (I := I) g γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) (hmaps : MapsTo γ (Icc a b) C) :
    ConcaveOn ℝ (Icc a b) (fun s => Metric.infDist (γ s) (relBoundary I C)) :=
  concaveOn_infDist_boundary (I := I) g hEnorm hsec hC
    (isClosed_relBoundary (I := I) hEnorm hC hCclosed) hBne relBoundary_subset
    (hasOrthogonalBoundaryShift_relBoundary (I := I) g hEnorm hC hCclosed hdim hBne hsupp hrauch)
    (hasOpenCore_relBoundary (I := I) g hEnorm hC) hab hgeo hcont hmaps

theorem isTotallyConvex_superlevel_infDist_relBoundary
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    (hdim : maxSliceDim I C = Module.finrank ℝ E)
    (hBne : (relBoundary I C).Nonempty)
    (hsupp : HasSupportingHalfSpaces (I := I) g hEnorm C (relBoundary I C))
    (hrauch : HasParallelShiftBound (I := I) g hEnorm) (t : ℝ) :
    IsTotallyConvex (I := I) g
      {z ∈ C | t ≤ Metric.infDist z (relBoundary I C)} :=
  isTotallyConvex_superlevel_infDist (I := I) g hEnorm hsec hC
    (isClosed_relBoundary (I := I) hEnorm hC hCclosed) hBne relBoundary_subset
    (hasOrthogonalBoundaryShift_relBoundary (I := I) g hEnorm hC hCclosed hdim hBne hsupp hrauch)
    (hasOpenCore_relBoundary (I := I) g hEnorm hC) t

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Nonnegative/BoundaryShift.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Nonnegative/FocalJacobi.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Metric Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.Geometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace



private theorem sq_le_mul_of_quadratic_nonneg {a b c : ℝ}
    (h : ∀ s : ℝ, 0 ≤ a + 2 * s * b + s ^ 2 * c) : b ^ 2 ≤ a * c := by
  have hq : ∀ s : ℝ, 0 ≤ c * (s * s) + 2 * b * s + a := by
    intro s
    have hs := h s
    nlinarith [hs]
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith [hd]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M] in
theorem inner_self_nonneg (g : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) : 0 ≤ g.inner x v v := by
  rcases eq_or_ne v 0 with hv | hv
  · rw [hv]
    simp
  · exact (g.pos x v hv).le

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M] in
theorem inner_add_left (g : SmoothRiemannianMetric I M) (x : M)
    (a b w : TangentSpace I x) :
    g.inner x (a + b) w = g.inner x a w + g.inner x b w := by
  rw [ContinuousLinearMap.map_add (g.inner x) a b]
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M] in
theorem inner_smul_left (g : SmoothRiemannianMetric I M) (x : M) (c : ℝ)
    (a w : TangentSpace I x) :
    g.inner x (c • a) w = c * g.inner x a w := by
  rw [ContinuousLinearMap.map_smul (g.inner x) c a]
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M] in
theorem inner_add_right (g : SmoothRiemannianMetric I M) (x : M)
    (v a b : TangentSpace I x) :
    g.inner x v (a + b) = g.inner x v a + g.inner x v b :=
  ContinuousLinearMap.map_add (g.inner x v) a b

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M] in
theorem inner_smul_right (g : SmoothRiemannianMetric I M) (x : M) (c : ℝ)
    (v a : TangentSpace I x) :
    g.inner x v (c • a) = c * g.inner x v a := by
  rw [ContinuousLinearMap.map_smul (g.inner x v) c a]
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M] in
theorem inner_neg_left (g : SmoothRiemannianMetric I M) (x : M)
    (a w : TangentSpace I x) :
    g.inner x (-a) w = -g.inner x a w := by
  rw [ContinuousLinearMap.map_neg (g.inner x) a]
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M] in
theorem inner_neg_right (g : SmoothRiemannianMetric I M) (x : M)
    (v a : TangentSpace I x) :
    g.inner x v (-a) = -g.inner x v a :=
  ContinuousLinearMap.map_neg (g.inner x v) a

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M] in
theorem inner_add_smul_expand (g : SmoothRiemannianMetric I M) (x : M)
    (a b p q : TangentSpace I x) (s : ℝ) :
    g.inner x (a + s • b) (p + s • q)
      = g.inner x a p + s * (g.inner x a q + g.inner x b p)
        + s ^ 2 * g.inner x b q := by
  rw [inner_add_left (I := I) g x a (s • b) (p + s • q),
    inner_smul_left (I := I) g x s b (p + s • q),
    inner_add_right (I := I) g x a p (s • q),
    inner_add_right (I := I) g x b p (s • q),
    inner_smul_right (I := I) g x s a q,
    inner_smul_right (I := I) g x s b q]
  ring

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M] in
theorem two_inner_le_of_pos (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) {c : ℝ} (hc : 0 < c) :
    2 * g.inner x v w ≤ c * g.inner x v v + g.inner x w w / c := by
  have hexp := inner_add_smul_expand (I := I) g x v w v w (-(1 / c))
  have hnn : 0 ≤ g.inner x (v + (-(1 / c)) • w) (v + (-(1 / c)) • w) :=
    inner_self_nonneg (I := I) g x _
  rw [hexp, g.symm x w v] at hnn
  have hcne : c ≠ 0 := ne_of_gt hc
  have hkey : 0 ≤ c * (g.inner x v v + -(1 / c) * (g.inner x v w + g.inner x v w)
      + (-(1 / c)) ^ 2 * g.inner x w w) := mul_nonneg hc.le hnn
  have hrw : c * (g.inner x v v + -(1 / c) * (g.inner x v w + g.inner x v w)
      + (-(1 / c)) ^ 2 * g.inner x w w)
      = c * g.inner x v v + g.inner x w w / c - 2 * g.inner x v w := by
    field_simp
    ring
  rw [hrw] at hkey
  linarith



def jacobiCurvOp (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (t : ℝ)
    (v : TangentSpace I (γ t)) : TangentSpace I (γ t) :=
  riemannOp (LeviCivita (I := I) g) (γ t) v
    (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M] in
@[simp]
theorem jacobiCurvOp_apply (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (t : ℝ)
    (v : TangentSpace I (γ t)) :
    jacobiCurvOp (I := I) g γ t v =
      riemannOp (LeviCivita (I := I) g) (γ t) v
        (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t) := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M] in
theorem inner_jacobiCurvOp_symm (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (t : ℝ) (v w : TangentSpace I (γ t)) :
    g.inner (γ t) (jacobiCurvOp (I := I) g γ t v) w =
      g.inner (γ t) v (jacobiCurvOp (I := I) g γ t w) :=
  riemannOp_diag_symm (I := I) g (γ t) (curveVelocity (I := I) γ t) v w

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M] in
theorem jacobiCurvOp_add (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (t : ℝ)
    (v w : TangentSpace I (γ t)) :
    jacobiCurvOp (I := I) g γ t (v + w) =
      jacobiCurvOp (I := I) g γ t v + jacobiCurvOp (I := I) g γ t w := by
  simp only [jacobiCurvOp_apply]
  rw [ContinuousLinearMap.map_add (riemannOp (LeviCivita (I := I) g) (γ t)) v w]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M] in
theorem jacobiCurvOp_smul (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (t : ℝ)
    (c : ℝ) (v : TangentSpace I (γ t)) :
    jacobiCurvOp (I := I) g γ t (c • v) = c • jacobiCurvOp (I := I) g γ t v := by
  simp only [jacobiCurvOp_apply]
  rw [ContinuousLinearMap.map_smul (riemannOp (LeviCivita (I := I) g) (γ t)) c v]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M] in
theorem inner_jacobiCurvOp_self_le (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (t : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hpos : ∀ v : TangentSpace I (γ t), 0 ≤ g.inner (γ t) (jacobiCurvOp (I := I) g γ t v) v)
    (hub : ∀ v : TangentSpace I (γ t),
      g.inner (γ t) (jacobiCurvOp (I := I) g γ t v) v ≤ K * g.inner (γ t) v v)
    (v : TangentSpace I (γ t)) :
    g.inner (γ t) (jacobiCurvOp (I := I) g γ t v) (jacobiCurvOp (I := I) g γ t v)
      ≤ K * g.inner (γ t) (jacobiCurvOp (I := I) g γ t v) v := by
  classical
  set S : TangentSpace I (γ t) → TangentSpace I (γ t) := jacobiCurvOp (I := I) g γ t with hS
  have hSadd : ∀ a b, S (a + b) = S a + S b := jacobiCurvOp_add (I := I) g γ t
  have hSsmul : ∀ (c : ℝ) a, S (c • a) = c • S a := jacobiCurvOp_smul (I := I) g γ t
  have hSsymm : ∀ a b, g.inner (γ t) (S a) b = g.inner (γ t) a (S b) :=
    inner_jacobiCurvOp_symm (I := I) g γ t
  have hSSvv : g.inner (γ t) (S (S v)) v = g.inner (γ t) (S v) (S v) := by
    rw [hSsymm (S v) v, g.symm (γ t) (S v) (S v)]
  have hquad : ∀ s : ℝ, 0 ≤ g.inner (γ t) (S v) v
      + 2 * s * g.inner (γ t) (S v) (S v)
      + s ^ 2 * g.inner (γ t) (S (S v)) (S v) := by
    intro s
    have hexp := inner_add_smul_expand (I := I) g (γ t) (S v) (S (S v)) v (S v) s
    have hSv : S (v + s • S v) = S v + s • S (S v) := by
      rw [hSadd v (s • S v), hSsmul s (S v)]
    have hnn : 0 ≤ g.inner (γ t) (S (v + s • S v)) (v + s • S v) := hpos _
    rw [hSv, hexp, hSSvv] at hnn
    have heq : g.inner (γ t) (S v) v
          + s * (g.inner (γ t) (S v) (S v) + g.inner (γ t) (S v) (S v))
          + s ^ 2 * g.inner (γ t) (S (S v)) (S v)
        = g.inner (γ t) (S v) v + 2 * s * g.inner (γ t) (S v) (S v)
          + s ^ 2 * g.inner (γ t) (S (S v)) (S v) := by ring
    rw [heq] at hnn
    exact hnn
  have hCS : (g.inner (γ t) (S v) (S v)) ^ 2
      ≤ g.inner (γ t) (S v) v * g.inner (γ t) (S (S v)) (S v) :=
    sq_le_mul_of_quadratic_nonneg hquad
  have hBSvSv : g.inner (γ t) (S (S v)) (S v) ≤ K * g.inner (γ t) (S v) (S v) := hub (S v)
  have hnn : 0 ≤ g.inner (γ t) (S v) (S v) := inner_self_nonneg (I := I) g (γ t) _
  have hBvvnn : 0 ≤ g.inner (γ t) (S v) v := hpos v
  rcases eq_or_lt_of_le hnn with hzero | hposn
  · rw [← hzero]
    exact mul_nonneg hK hBvvnn
  · nlinarith [hCS, hBSvSv, hposn, hBvvnn]



omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M] in
theorem contMDiff_velocity_section (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t : ℝ => TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t)
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))) := by
  have hunit : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun t : ℝ => TotalSpace.mk' ℝ
        (E := (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)) t (1 : ℝ)) := by
    intro t
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_const (c := (1 : ℝ)))
  change ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
    (tangentMap 𝓘(ℝ, ℝ) I γ ∘ fun t : ℝ =>
      TotalSpace.mk' ℝ (E := (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)) t (1 : ℝ))
  exact (hγ.contMDiff_tangentMap (le_refl _)).comp hunit

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M] in
theorem contMDiff_jacobiCurvOp_section (g : SmoothRiemannianMetric I M)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (X : ∀ t : ℝ, TangentSpace I (γ t))
    (hX : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t : ℝ => TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t) (X t))) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t : ℝ => TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t)
        (jacobiCurvOp (I := I) g γ t (X t))) := by
  classical
  have hvel := contMDiff_velocity_section (I := I) γ hγ
  let _i1 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let _i2 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let _i3 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _i4 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let _i5 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _i6 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedSpace
  let _i7 : NormedAddCommGroup (E × (E →L[ℝ] E)) := Prod.normedAddCommGroup
  let _i8 : NormedSpace ℝ (E × (E →L[ℝ] E)) := Prod.normedSpace
  let _i9 : NormedAddCommGroup (E × (E →L[ℝ] E →L[ℝ] E)) := Prod.normedAddCommGroup
  let _i10 : NormedSpace ℝ (E × (E →L[ℝ] E →L[ℝ] E)) := Prod.normedSpace
  let _i11 : NormedAddCommGroup (E × (E →L[ℝ] E →L[ℝ] E →L[ℝ] E)) :=
    Prod.normedAddCommGroup
  let _i12 : NormedSpace ℝ (E × (E →L[ℝ] E →L[ℝ] E →L[ℝ] E)) := Prod.normedSpace
  have hR0 := (riemannOp_section_contMDiff (I := I) (M := M) g).comp hγ
  have hR1 :=
    ContMDiff.clm_bundle_apply
      (F₁ := E) (F₂ := E →L[ℝ] E →L[ℝ] E)
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M =>
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
      (b := γ)
      (ϕ := fun t => riemannOp (LeviCivita (I := I) g) (γ t))
      (v := fun t => X t) hR0 hX
  have hR2 :=
    ContMDiff.clm_bundle_apply
      (F₁ := E) (F₂ := E →L[ℝ] E)
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
      (b := γ)
      (ϕ := fun t => (riemannOp (LeviCivita (I := I) g) (γ t)) (X t))
      (v := fun t => mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
      hR1 hvel
  have hR3 :=
    ContMDiff.clm_bundle_apply
      (F₁ := E) (F₂ := E)
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => TangentSpace I x)
      (b := γ)
      (ϕ := fun t => (riemannOp (LeviCivita (I := I) g) (γ t)) (X t)
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)))
      (v := fun t => mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
      hR2 hvel
  exact hR3

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M] in
theorem differentiableAt_chartRepAt_covDerivAlong (g : SmoothRiemannianMetric I M)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (V : ∀ t : ℝ, TangentSpace I (γ t))
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t : ℝ => TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t) (V t)))
    (t : ℝ) :
    DifferentiableAt ℝ
      (chartRepAt (I := I) γ (fun s : ℝ => covDerivAlong (I := I) g γ V s) t) t := by
  classical
  have hVdiff : ∀ s : ℝ, DifferentiableAt ℝ (chartRepAt (I := I) γ V s) s :=
    fun s => differentiableAt_chartRepAt_of_contMDiff (I := I) γ V hV s
  have hY0_C2 : ContDiffAt ℝ 2 (chartRepAtBase (I := I) (γ t) γ V) t := by
    have hsplit := Bundle.contMDiffAt_totalSpace.mp (hV t)
    have hnbd : ∀ᶠ s in 𝓝 t,
        γ s ∈ (trivializationAt E (TangentSpace I) (γ t)).baseSet :=
      hsplit.1.continuousAt.preimage_mem_nhds
        ((Trivialization.open_baseSet _).mem_nhds
          (mem_baseSet_trivializationAt E (TangentSpace I) (γ t)))
    have heq : chartRepAtBase (I := I) (γ t) γ V =ᶠ[𝓝 t]
        (fun s : ℝ => (trivializationAt E (TangentSpace I) (γ t)
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ s) (V s))).2) := by
      filter_upwards [hnbd] with s hs
      rw [chartRepAtBase_apply]
      change (trivializationAt E (TangentSpace I) (γ t)).linearMapAt ℝ (γ s) (V s) = _
      rw [Trivialization.coe_linearMapAt_of_mem _ hs]
    exact ((contMDiffAt_iff_contDiffAt.mp hsplit.2).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).congr_of_eventuallyEq heq
  have hY0_diff : DifferentiableAt ℝ (chartRepAtBase (I := I) (γ t) γ V) t :=
    (hY0_C2.of_le one_le_two).differentiableAt (by norm_cast)
  have hderivY0_diff : DifferentiableAt ℝ (deriv (chartRepAtBase (I := I) (γ t) γ V)) t :=
    (hY0_C2.derivWithin (m := 1) (by norm_cast)).differentiableAt (by norm_cast)
  have huC_cdiff : ContDiffAt ℝ 2 (chartCurve (I := I) (γ t) γ) t :=
    (contDiffAt_chartCurve (I := I) hγ t).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have huC_diff : DifferentiableAt ℝ (chartCurve (I := I) (γ t) γ) t :=
    (huC_cdiff.of_le one_le_two).differentiableAt (by norm_cast)
  have hderivuC_diff : DifferentiableAt ℝ (deriv (chartCurve (I := I) (γ t) γ)) t :=
    (huC_cdiff.derivWithin (m := 1) (by norm_cast)).differentiableAt (by norm_cast)
  have huC0 : chartCurve (I := I) (γ t) γ t = extChartAt I (γ t) (γ t) := rfl
  have hΓ_diff : ∀ i j k : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g (γ t) i j k)
        (chartCurve (I := I) (γ t) γ t) := by
    intro i j k
    rw [huC0]
    exact ChristoffelRegularity.chartChristoffel_differentiableAt_self
      (I := I) g (γ t) i j k
  have hbridge : chartRepAt (I := I) γ (fun s : ℝ => covDerivAlong (I := I) g γ V s) t
      =ᶠ[𝓝 t] (fun s : ℝ => chartCovDerivAlong (I := I) g (γ t) γ
        (chartRepAtBase (I := I) (γ t) γ V) s) := by
    have hopen : IsOpen {s : ℝ | γ s ∈ (chartAt H (γ t)).source} :=
      hγ.continuous.isOpen_preimage _ (chartAt H (γ t)).open_source
    have hmemt : t ∈ {s : ℝ | γ s ∈ (chartAt H (γ t)).source} :=
      mem_chart_source H (γ t)
    filter_upwards [hopen.mem_nhds hmemt] with s hs
    rw [chartRepAt_apply]
    have hinv := covDerivAlong_chart_foot_invariance (I := I) (E := E) (n := ∞)
      (by simp) g γ V s (γ t) hγ hs (hVdiff s)
    rw [← hinv]
    have hmemb : γ s ∈ (trivializationAt E (TangentSpace I) (γ t)).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hs
    exact (trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt_symmL
      (R := ℝ) hmemb _
  have hccd_diff : DifferentiableAt ℝ
      (fun s : ℝ => chartCovDerivAlong (I := I) g (γ t) γ
        (chartRepAtBase (I := I) (γ t) γ V) s) t := by
    have hfun : (fun s : ℝ => chartCovDerivAlong (I := I) g (γ t) γ
          (chartRepAtBase (I := I) (γ t) γ V) s)
        = (fun s : ℝ => deriv (chartRepAtBase (I := I) (γ t) γ V) s
            + DifferentialGeometry.Geometry.Riemannian.Geodesic.chartChristoffelContraction (I := I) g (γ t)
              (deriv (chartCurve (I := I) (γ t) γ) s)
              (chartRepAtBase (I := I) (γ t) γ V s)
              (chartCurve (I := I) (γ t) γ s)) := by
      funext s
      rw [chartCovDerivAlong_def]
    rw [hfun]
    refine DifferentiableAt.fun_add hderivY0_diff ?_
    have hΓhd := hasDerivAt_chartChristoffelContraction (I := I) g (γ t)
      (P := deriv (chartCurve (I := I) (γ t) γ))
      (Q := chartRepAtBase (I := I) (γ t) γ V)
      (R := chartCurve (I := I) (γ t) γ)
      (P' := deriv (deriv (chartCurve (I := I) (γ t) γ)) t)
      (Q' := deriv (chartRepAtBase (I := I) (γ t) γ V) t)
      (R' := deriv (chartCurve (I := I) (γ t) γ) t)
      hderivuC_diff.hasDerivAt hY0_diff.hasDerivAt huC_diff.hasDerivAt hΓ_diff
    exact hΓhd.differentiableAt
  exact (hbridge.differentiableAt_iff).mpr hccd_diff



private theorem scalar_focal_comparison
    {f phi psi Phi psider : ℝ → ℝ} {K ρ : ℝ}
    (hK : 0 ≤ K) (hKρ : 4 * K * ρ ^ 2 ≤ 1)
    (hPhicont : ContinuousOn Phi (Icc 0 ρ))
    (hpsicont : ContinuousOn psi (Icc 0 ρ))
    (hphicont : ContinuousOn phi (Icc 0 ρ))
    (hpsidercont : ContinuousOn psider (Icc 0 ρ))
    (hPhinn : ∀ s ∈ Icc (0 : ℝ) ρ, 0 ≤ Phi s)
    (hpsinn : ∀ s ∈ Icc (0 : ℝ) ρ, 0 ≤ psi s)
    (hpsi0 : psi 0 = 0) (hphi0 : phi 0 = 0)
    (hfd : ∀ s ∈ Icc (0 : ℝ) ρ, HasDerivAt f (2 * phi s) s)
    (hphid : ∀ s ∈ Icc (0 : ℝ) ρ, HasDerivAt phi (psi s - Phi s) s)
    (hpsid : ∀ s ∈ Icc (0 : ℝ) ρ, HasDerivAt psi (psider s) s)
    (hpsibd : ∀ s ∈ Icc (0 : ℝ) ρ, ∀ c : ℝ, 0 < c →
      psider s ≤ c * K * Phi s + psi s / c)
    {h : ℝ} (hh0 : 0 ≤ h) (hhρ : h ≤ ρ) :
    f h ≤ f 0 := by
  have hρ0 : (0 : ℝ) ≤ ρ := le_trans hh0 hhρ
  have hsubset : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ ρ → uIcc a b ⊆ Icc (0 : ℝ) ρ := by
    intro a b ha hab hb
    rw [uIcc_of_le hab]
    exact Icc_subset_Icc ha hb
  have hint : ∀ (u : ℝ → ℝ), ContinuousOn u (Icc 0 ρ) → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ ρ →
      IntervalIntegrable u MeasureTheory.volume a b := by
    intro u hu a b ha hab hb
    exact (hu.mono (hsubset a b ha hab hb)).intervalIntegrable
  have hphile : ∀ s ∈ Icc (0 : ℝ) ρ, phi s ≤ 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with hs0 | hs0
    · rw [← hs0, hphi0]
    · have hsρ : s ≤ ρ := hs.2
      have hAnn : 0 ≤ ∫ u in (0 : ℝ)..s, Phi u :=
        intervalIntegral.integral_nonneg hs.1
          (fun u hu => hPhinn u ⟨hu.1, le_trans hu.2 hsρ⟩)
      have hBnn : 0 ≤ ∫ u in (0 : ℝ)..s, psi u :=
        intervalIntegral.integral_nonneg hs.1
          (fun u hu => hpsinn u ⟨hu.1, le_trans hu.2 hsρ⟩)
      set c : ℝ := 2 * s with hc_def
      have hc : 0 < c := by rw [hc_def]; linarith
      have hkey : ∀ r ∈ Icc (0 : ℝ) s,
          psi r ≤ c * K * (∫ u in (0 : ℝ)..s, Phi u)
            + (∫ u in (0 : ℝ)..s, psi u) / c := by
        intro r hr
        have hrρ : r ≤ ρ := le_trans hr.2 hsρ
        have hFTC : ∫ u in (0 : ℝ)..r, psider u = psi r - psi 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun u hu => hpsid u (hsubset 0 r le_rfl hr.1 hrρ hu))
            (hint psider hpsidercont 0 r le_rfl hr.1 hrρ)
        have hbdint : IntervalIntegrable (fun u => c * K * Phi u + psi u / c)
            MeasureTheory.volume 0 r :=
          hint (fun u => c * K * Phi u + psi u / c)
            (((continuousOn_const.mul hPhicont).add (hpsicont.div_const c))) 0 r le_rfl hr.1 hrρ
        have hmono : ∫ u in (0 : ℝ)..r, psider u
            ≤ ∫ u in (0 : ℝ)..r, (c * K * Phi u + psi u / c) :=
          intervalIntegral.integral_mono_on hr.1
            (hint psider hpsidercont 0 r le_rfl hr.1 hrρ) hbdint
            (fun u hu => hpsibd u ⟨hu.1, le_trans hu.2 hrρ⟩ c hc)
        have hsplit : ∫ u in (0 : ℝ)..r, (c * K * Phi u + psi u / c)
            = c * K * (∫ u in (0 : ℝ)..r, Phi u) + (∫ u in (0 : ℝ)..r, psi u) / c := by
          rw [intervalIntegral.integral_add
            (hint (fun u => c * K * Phi u) (continuousOn_const.mul hPhicont) 0 r le_rfl hr.1 hrρ)
            (hint (fun u => psi u / c) (hpsicont.div_const c) 0 r le_rfl hr.1 hrρ),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
        have hPhimono : (∫ u in (0 : ℝ)..r, Phi u) ≤ ∫ u in (0 : ℝ)..s, Phi u := by
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hint Phi hPhicont 0 r le_rfl hr.1 hrρ) (hint Phi hPhicont r s hr.1 hr.2 hsρ)
          have hnn : 0 ≤ ∫ u in r..s, Phi u :=
            intervalIntegral.integral_nonneg hr.2
              (fun u hu => hPhinn u ⟨le_trans hr.1 hu.1, le_trans hu.2 hsρ⟩)
          linarith [hadd]
        have hpsimono : (∫ u in (0 : ℝ)..r, psi u) ≤ ∫ u in (0 : ℝ)..s, psi u := by
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hint psi hpsicont 0 r le_rfl hr.1 hrρ) (hint psi hpsicont r s hr.1 hr.2 hsρ)
          have hnn : 0 ≤ ∫ u in r..s, psi u :=
            intervalIntegral.integral_nonneg hr.2
              (fun u hu => hpsinn u ⟨le_trans hr.1 hu.1, le_trans hu.2 hsρ⟩)
          linarith [hadd]
        rw [hsplit] at hmono
        rw [hFTC, hpsi0] at hmono
        have hcK : 0 ≤ c * K := mul_nonneg hc.le hK
        have h1 : c * K * (∫ u in (0 : ℝ)..r, Phi u) ≤ c * K * (∫ u in (0 : ℝ)..s, Phi u) :=
          mul_le_mul_of_nonneg_left hPhimono hcK
        have h2 : (∫ u in (0 : ℝ)..r, psi u) / c ≤ (∫ u in (0 : ℝ)..s, psi u) / c := by
          have hd : 0 ≤ ((∫ u in (0 : ℝ)..s, psi u) - ∫ u in (0 : ℝ)..r, psi u) / c :=
            div_nonneg (sub_nonneg.mpr hpsimono) hc.le
          rw [sub_div] at hd
          linarith
        linarith
      have hBbd : (∫ u in (0 : ℝ)..s, psi u)
          ≤ s * (c * K * (∫ u in (0 : ℝ)..s, Phi u)
            + (∫ u in (0 : ℝ)..s, psi u) / c) := by
        have hmono := intervalIntegral.integral_mono_on hs.1
          (hint psi hpsicont 0 s le_rfl hs.1 hsρ)
          (intervalIntegrable_const
            (c := c * K * (∫ u in (0 : ℝ)..s, Phi u) + (∫ u in (0 : ℝ)..s, psi u) / c))
          (fun u hu => hkey u hu)
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
        exact hmono
      have hB2 : (∫ u in (0 : ℝ)..s, psi u)
          ≤ 4 * K * s ^ 2 * (∫ u in (0 : ℝ)..s, Phi u) := by
        rw [hc_def] at hBbd
        have hsne : s ≠ 0 := ne_of_gt hs0
        have hrw : s * (2 * s * K * (∫ u in (0 : ℝ)..s, Phi u)
              + (∫ u in (0 : ℝ)..s, psi u) / (2 * s))
            = 2 * K * s ^ 2 * (∫ u in (0 : ℝ)..s, Phi u)
              + (∫ u in (0 : ℝ)..s, psi u) / 2 := by
          field_simp
        rw [hrw] at hBbd
        linarith
      have hphis : phi s = (∫ u in (0 : ℝ)..s, psi u) - ∫ u in (0 : ℝ)..s, Phi u := by
        have hFTC : ∫ u in (0 : ℝ)..s, (psi u - Phi u) = phi s - phi 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun u hu => hphid u (hsubset 0 s le_rfl hs.1 hsρ hu))
            (hint (fun u => psi u - Phi u) (hpsicont.sub hPhicont) 0 s le_rfl hs.1 hsρ)
        rw [intervalIntegral.integral_sub (hint psi hpsicont 0 s le_rfl hs.1 hsρ)
          (hint Phi hPhicont 0 s le_rfl hs.1 hsρ), hphi0, sub_zero] at hFTC
        exact hFTC.symm
      have hsq : 4 * K * s ^ 2 ≤ 1 := by
        have hss : s ^ 2 ≤ ρ ^ 2 := by nlinarith [hs.1, hsρ]
        nlinarith [hK, hss, hKρ]
      rw [hphis]
      nlinarith [hB2, hAnn, hsq]
  have hFTCf : ∫ u in (0 : ℝ)..h, 2 * phi u = f h - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hfd u (hsubset 0 h le_rfl hh0 hhρ hu))
      (hint (fun u => 2 * phi u) (continuousOn_const.mul hphicont) 0 h le_rfl hh0 hhρ)
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..h, -(2 * phi u) :=
    intervalIntegral.integral_nonneg hh0 (fun u hu => by
      have := hphile u ⟨hu.1, le_trans hu.2 hhρ⟩
      linarith)
  rw [intervalIntegral.integral_neg] at hnn
  linarith [hFTCf]



omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M] in
theorem inner_le_of_covDerivAlong_zero (g : SmoothRiemannianMetric I M)
    (σ : ℝ → M) (hσ : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ)
    (J : ∀ s : ℝ, TangentSpace I (σ s))
    (hJsm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun s : ℝ => TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (σ s) (J s)))
    (hjac : IsJacobiAlong (I := I) g σ J)
    (hD0 : covDerivAlong (I := I) g σ J 0 = 0)
    {K ρ : ℝ} (hK : 0 ≤ K) (hKρ : 4 * K * ρ ^ 2 ≤ 1)
    (hpos : ∀ s ∈ Icc (0 : ℝ) ρ, ∀ v : TangentSpace I (σ s),
      0 ≤ g.inner (σ s) (jacobiCurvOp (I := I) g σ s v) v)
    (hub : ∀ s ∈ Icc (0 : ℝ) ρ, ∀ v : TangentSpace I (σ s),
      g.inner (σ s) (jacobiCurvOp (I := I) g σ s v) v ≤ K * g.inner (σ s) v v)
    {h : ℝ} (hh0 : 0 ≤ h) (hhρ : h ≤ ρ) :
    g.inner (σ h) (J h) (J h) ≤ g.inner (σ 0) (J 0) (J 0) := by
  classical
  have hone : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)
  have hJdiff : ∀ s : ℝ, DifferentiableAt ℝ (chartRepAt (I := I) σ J s) s :=
    fun s => differentiableAt_chartRepAt_of_contMDiff (I := I) σ J hJsm s
  have hSJsm := contMDiff_jacobiCurvOp_section (I := I) g σ hσ J hJsm
  have hSJdiff : ∀ s : ℝ, DifferentiableAt ℝ
      (chartRepAt (I := I) σ (fun u : ℝ => jacobiCurvOp (I := I) g σ u (J u)) s) s :=
    fun s => differentiableAt_chartRepAt_of_contMDiff (I := I) σ
      (fun u : ℝ => jacobiCurvOp (I := I) g σ u (J u)) hSJsm s
  have hDJdiff : ∀ s : ℝ, DifferentiableAt ℝ
      (chartRepAt (I := I) σ (fun u : ℝ => covDerivAlong (I := I) g σ J u) s) s :=
    fun s => differentiableAt_chartRepAt_covDerivAlong (I := I) g σ hσ J hJsm s
  have hd2 : ∀ s : ℝ, covDerivAlong (I := I) g σ
      (fun u : ℝ => covDerivAlong (I := I) g σ J u) s
        = -(jacobiCurvOp (I := I) g σ s (J s)) :=
    fun s => jacobi_d2_eq (I := I) g σ J (hjac s)
  have hfd : ∀ s : ℝ, HasDerivAt (fun u : ℝ => g.inner (σ u) (J u) (J u))
      (2 * g.inner (σ s) (covDerivAlong (I := I) g σ J s) (J s)) s := by
    intro s
    have hderiv := inner_deriv_at (I := I) hone g σ J J s hσ.contMDiffAt
      (hJdiff s) (hJdiff s)
    have heq : g.inner (σ s) (covDerivAlong (I := I) g σ J s) (J s)
        + g.inner (σ s) (J s) (covDerivAlong (I := I) g σ J s)
        = 2 * g.inner (σ s) (covDerivAlong (I := I) g σ J s) (J s) := by
      rw [g.symm (σ s) (J s) (covDerivAlong (I := I) g σ J s)]
      ring
    rw [heq] at hderiv
    exact hderiv
  have hphid : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ => g.inner (σ u) (covDerivAlong (I := I) g σ J u) (J u))
        (g.inner (σ s) (covDerivAlong (I := I) g σ J s) (covDerivAlong (I := I) g σ J s)
          - g.inner (σ s) (jacobiCurvOp (I := I) g σ s (J s)) (J s)) s := by
    intro s
    have hderiv := inner_deriv_at (I := I) hone g σ
      (fun u : ℝ => covDerivAlong (I := I) g σ J u) J s hσ.contMDiffAt
      (hDJdiff s) (hJdiff s)
    rw [hd2 s, inner_neg_left (I := I) g (σ s)] at hderiv
    have heq : -g.inner (σ s) (jacobiCurvOp (I := I) g σ s (J s)) (J s)
        + g.inner (σ s) (covDerivAlong (I := I) g σ J s) (covDerivAlong (I := I) g σ J s)
        = g.inner (σ s) (covDerivAlong (I := I) g σ J s) (covDerivAlong (I := I) g σ J s)
          - g.inner (σ s) (jacobiCurvOp (I := I) g σ s (J s)) (J s) := by ring
    rw [heq] at hderiv
    exact hderiv
  have hpsid : ∀ s : ℝ, HasDerivAt
      (fun u : ℝ => g.inner (σ u) (covDerivAlong (I := I) g σ J u)
        (covDerivAlong (I := I) g σ J u))
      (-2 * g.inner (σ s) (jacobiCurvOp (I := I) g σ s (J s))
        (covDerivAlong (I := I) g σ J s)) s := by
    intro s
    have hderiv := inner_deriv_at (I := I) hone g σ
      (fun u : ℝ => covDerivAlong (I := I) g σ J u)
      (fun u : ℝ => covDerivAlong (I := I) g σ J u) s hσ.contMDiffAt
      (hDJdiff s) (hDJdiff s)
    rw [hd2 s, inner_neg_left (I := I) g (σ s), inner_neg_right (I := I) g (σ s)] at hderiv
    have heq : -g.inner (σ s) (jacobiCurvOp (I := I) g σ s (J s))
          (covDerivAlong (I := I) g σ J s)
        + -g.inner (σ s) (covDerivAlong (I := I) g σ J s)
          (jacobiCurvOp (I := I) g σ s (J s))
        = -2 * g.inner (σ s) (jacobiCurvOp (I := I) g σ s (J s))
          (covDerivAlong (I := I) g σ J s) := by
      rw [g.symm (σ s) (covDerivAlong (I := I) g σ J s)
        (jacobiCurvOp (I := I) g σ s (J s))]
      ring
    rw [heq] at hderiv
    exact hderiv
  have hPhid : ∀ s : ℝ,
      DifferentiableAt ℝ
        (fun u : ℝ => g.inner (σ u) (jacobiCurvOp (I := I) g σ u (J u)) (J u)) s :=
    fun s => (inner_deriv_at (I := I) hone g σ
      (fun u : ℝ => jacobiCurvOp (I := I) g σ u (J u)) J s hσ.contMDiffAt
      (hSJdiff s) (hJdiff s)).differentiableAt
  have hpsiderd : ∀ s : ℝ,
      DifferentiableAt ℝ
        (fun u : ℝ => g.inner (σ u) (jacobiCurvOp (I := I) g σ u (J u))
          (covDerivAlong (I := I) g σ J u)) s :=
    fun s => (inner_deriv_at (I := I) hone g σ
      (fun u : ℝ => jacobiCurvOp (I := I) g σ u (J u))
      (fun u : ℝ => covDerivAlong (I := I) g σ J u) s hσ.contMDiffAt
      (hSJdiff s) (hDJdiff s)).differentiableAt
  refine scalar_focal_comparison (f := fun s : ℝ => g.inner (σ s) (J s) (J s))
    (phi := fun s : ℝ => g.inner (σ s) (covDerivAlong (I := I) g σ J s) (J s))
    (psi := fun s : ℝ => g.inner (σ s) (covDerivAlong (I := I) g σ J s)
      (covDerivAlong (I := I) g σ J s))
    (Phi := fun s : ℝ => g.inner (σ s) (jacobiCurvOp (I := I) g σ s (J s)) (J s))
    (psider := fun s : ℝ => -2 * g.inner (σ s) (jacobiCurvOp (I := I) g σ s (J s))
      (covDerivAlong (I := I) g σ J s))
    hK hKρ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun s _ => hfd s) (fun s _ => hphid s)
    (fun s _ => hpsid s) ?_ hh0 hhρ
  · exact fun s _ => ((hPhid s).continuousAt).continuousWithinAt
  · exact fun s _ => (((hpsid s).differentiableAt).continuousAt).continuousWithinAt
  · exact fun s _ => (((hphid s).differentiableAt).continuousAt).continuousWithinAt
  · exact fun s _ =>
      ((continuousAt_const.mul ((hpsiderd s).continuousAt))).continuousWithinAt
  · exact fun s hs => hpos s hs (J s)
  · exact fun s _ => inner_self_nonneg (I := I) g (σ s) _
  · rw [hD0]
    simp
  · rw [hD0]
    simp
  · intro s hs c hc
    have hyoung := two_inner_le_of_pos (I := I) g (σ s)
      (-(jacobiCurvOp (I := I) g σ s (J s))) (covDerivAlong (I := I) g σ J s) hc
    have hnegneg : g.inner (σ s) (-(jacobiCurvOp (I := I) g σ s (J s)))
        (-(jacobiCurvOp (I := I) g σ s (J s)))
        = g.inner (σ s) (jacobiCurvOp (I := I) g σ s (J s))
          (jacobiCurvOp (I := I) g σ s (J s)) := by
      rw [inner_neg_left (I := I) g (σ s), inner_neg_right (I := I) g (σ s)]
      ring
    have hnegleft : g.inner (σ s) (-(jacobiCurvOp (I := I) g σ s (J s)))
        (covDerivAlong (I := I) g σ J s)
        = -g.inner (σ s) (jacobiCurvOp (I := I) g σ s (J s))
          (covDerivAlong (I := I) g σ J s) := inner_neg_left (I := I) g (σ s) _ _
    rw [hnegneg, hnegleft] at hyoung
    have hcs := inner_jacobiCurvOp_self_le (I := I) g σ s hK (hpos s hs) (hub s hs) (J s)
    have hcnn : 0 ≤ c := hc.le
    nlinarith [hyoung, hcs, hcnn]



omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [ConnectedSpace M] in
theorem abs_metricRm04StandardAt_diag_le (g : SmoothRiemannianMetric I M) (y : M)
    (v u : TangentSpace I y) :
    |metricRm04StandardAt (I := I) (M := M) g y v u u v|
      ≤ Real.sqrt (Tensor0SBundle.normSq0S (I := I) g y 4
          (metricRm04At (I := I) (M := M) g y))
        * (g.inner y v v * g.inner y u u) := by
  classical
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := I) g y
  have h := Tensor0SBundle.abs_apply_le_sqrt_normSq0S (I := I) g y 4 basis hON
    (metricRm04At (I := I) (M := M) g y) (vec4 (I := I) v u u v)
  have e0 : vec4 (I := I) v u u v 0 = v := rfl
  have e1 : vec4 (I := I) v u u v 1 = u := rfl
  have e2 : vec4 (I := I) v u u v 2 = u := rfl
  have e3 : vec4 (I := I) v u u v 3 = v := rfl
  have hprod : (∏ a : Fin 4, Real.sqrt (g.inner y (vec4 (I := I) v u u v a)
        (vec4 (I := I) v u u v a))) = g.inner y v v * g.inner y u u := by
    have hv : 0 ≤ g.inner y v v := inner_self_nonneg (I := I) g y v
    have hu : 0 ≤ g.inner y u u := inner_self_nonneg (I := I) g y u
    rw [Fin.prod_univ_four, e0, e1, e2, e3,
      show Real.sqrt (g.inner y v v) * Real.sqrt (g.inner y u u)
          * Real.sqrt (g.inner y u u) * Real.sqrt (g.inner y v v)
        = (Real.sqrt (g.inner y v v) * Real.sqrt (g.inner y v v))
          * (Real.sqrt (g.inner y u u) * Real.sqrt (g.inner y u u)) from by ring,
      Real.mul_self_sqrt hv, Real.mul_self_sqrt hu]
  rw [metricRm04StandardAt_apply]
  rw [hprod] at h
  exact h

omit [ConnectedSpace M] in
theorem exists_curvature_bound_closedBall (g : SmoothRiemannianMetric I M)
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
    [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (x : M) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : M, dist x y ≤ R → ∀ v u : TangentSpace I y,
      |metricRm04StandardAt (I := I) (M := M) g y v u u v|
        ≤ K * (g.inner y v v * g.inner y u u) := by
  classical
  by_cases hR : 0 ≤ R
  · have hcont : Continuous (fun y : M => Real.sqrt
        (Tensor0SBundle.normSq0S (I := I) g y 4
          (metricRm04 (I := I) (M := M) g y))) :=
      Real.continuous_sqrt.comp
        (Tensor0SBundle.normSq0S_cont (I := I) g (metricRm04 (I := I) (M := M) g))
    have hcpt : IsCompact (Metric.closedBall x R) :=
      soul_isCompact_closedBall (I := I) g hEnorm x R
    have hne : (Metric.closedBall x R).Nonempty := ⟨x, by simpa using hR⟩
    obtain ⟨y₀, _hy₀, hmax⟩ := hcpt.exists_isMaxOn hne hcont.continuousOn
    refine ⟨Real.sqrt (Tensor0SBundle.normSq0S (I := I) g y₀ 4
      (metricRm04 (I := I) (M := M) g y₀)), Real.sqrt_nonneg _, fun y hy v u => ?_⟩
    have hymem : y ∈ Metric.closedBall x R := by
      simpa [Metric.mem_closedBall, dist_comm] using hy
    have hle : Real.sqrt (Tensor0SBundle.normSq0S (I := I) g y 4
          (metricRm04 (I := I) (M := M) g y))
        ≤ Real.sqrt (Tensor0SBundle.normSq0S (I := I) g y₀ 4
          (metricRm04 (I := I) (M := M) g y₀)) := hmax hymem
    have hnn : 0 ≤ g.inner y v v * g.inner y u u :=
      mul_nonneg (inner_self_nonneg (I := I) g y v) (inner_self_nonneg (I := I) g y u)
    have hrw : ∀ z : M, Tensor0SBundle.normSq0S (I := I) g z 4
        (metricRm04 (I := I) (M := M) g z)
        = Tensor0SBundle.normSq0S (I := I) g z 4
          (metricRm04At (I := I) (M := M) g z) := by
      intro z
      rw [metricRm04_apply]
    rw [hrw y, hrw y₀] at hle
    exact le_trans (abs_metricRm04StandardAt_diag_le (I := I) g y v u)
      (mul_le_mul_of_nonneg_right hle hnn)
  · refine ⟨0, le_rfl, fun y hy _v _u => ?_⟩
    exact absurd (le_trans dist_nonneg hy) hR



variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [ConnectedSpace M] in
theorem hasFocalJacobiBound_of_sec_nonneg (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ z : M, metricRm04At (I := I) (M := M) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) :
    HasFocalJacobiBound (I := I) g hEnorm := by
  classical
  intro x r
  obtain ⟨K, hK0, hKbd⟩ := exists_curvature_bound_closedBall (I := I) g hEnorm x (r + 1)
  have hKpos : (0 : ℝ) < K + 1 := by linarith
  have hspos : (0 : ℝ) < Real.sqrt (K + 1) := Real.sqrt_pos.mpr hKpos
  have hρpos : (0 : ℝ) < min 1 (1 / (2 * Real.sqrt (K + 1))) :=
    lt_min one_pos (by positivity)
  refine ⟨min 1 (1 / (2 * Real.sqrt (K + 1))), hρpos, ?_⟩
  intro z w hz hw σ hσeq J hJsm hjac hD0 _hperp h hh0 hhρ
  subst hσeq
  have hρ1 : min 1 (1 / (2 * Real.sqrt (K + 1))) ≤ 1 := min_le_left _ _
  have hρK : 4 * K * min 1 (1 / (2 * Real.sqrt (K + 1))) ^ 2 ≤ 1 := by
    have hb : min 1 (1 / (2 * Real.sqrt (K + 1))) ≤ 1 / (2 * Real.sqrt (K + 1)) :=
      min_le_right _ _
    have hden : (0 : ℝ) < 2 * Real.sqrt (K + 1) := by positivity
    have hmul : min 1 (1 / (2 * Real.sqrt (K + 1))) * (2 * Real.sqrt (K + 1)) ≤ 1 := by
      rw [le_div_iff₀ hden] at hb
      exact hb
    have hnn : 0 ≤ min 1 (1 / (2 * Real.sqrt (K + 1))) * (2 * Real.sqrt (K + 1)) := by
      positivity
    have hsq : (min 1 (1 / (2 * Real.sqrt (K + 1))) * (2 * Real.sqrt (K + 1))) ^ 2 ≤ 1 := by
      nlinarith [hmul, hnn]
    have hS2 : Real.sqrt (K + 1) ^ 2 = K + 1 := Real.sq_sqrt hKpos.le
    have hexp : (min 1 (1 / (2 * Real.sqrt (K + 1))) * (2 * Real.sqrt (K + 1))) ^ 2
        = 4 * min 1 (1 / (2 * Real.sqrt (K + 1))) ^ 2 * (K + 1) := by
      rw [mul_pow, mul_pow, hS2]
      ring
    rw [hexp] at hsq
    nlinarith [hsq, sq_nonneg (min 1 (1 / (2 * Real.sqrt (K + 1)))), hK0]
  have hσsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (intrinsicGeodesic (I := I) g hEnorm z w) :=
    intrinsicGeodesic_contMDiff (I := I) g hEnorm z w
  have hunit : ∀ s : ℝ,
      g.inner (intrinsicGeodesic (I := I) g hEnorm z w s)
        (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm z w) s)
        (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm z w) s) = 1 :=
    fun s => inner_velocity_intrinsicGeodesic (I := I) g hEnorm z w hw s
  have hball : ∀ s ∈ Icc (0 : ℝ) (min 1 (1 / (2 * Real.sqrt (K + 1)))),
      dist x (intrinsicGeodesic (I := I) g hEnorm z w s) ≤ r + 1 := by
    intro s hs
    have h1 := dist_intrinsicGeodesic_le (I := I) g hEnorm z w hw hs.1
    have h2 := dist_triangle x z (intrinsicGeodesic (I := I) g hEnorm z w s)
    have h3 : s ≤ 1 := le_trans hs.2 hρ1
    linarith
  have hbridge : ∀ (s : ℝ) (v : TangentSpace I (intrinsicGeodesic (I := I) g hEnorm z w s)),
      g.inner (intrinsicGeodesic (I := I) g hEnorm z w s)
          (jacobiCurvOp (I := I) g (intrinsicGeodesic (I := I) g hEnorm z w) s v) v
        = metricRm04StandardAt (I := I) (M := M) g
          (intrinsicGeodesic (I := I) g hEnorm z w s) v
          (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm z w) s)
          (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm z w) s) v := by
    intro s v
    rw [rm04_eq_inner_riem (I := I) (M := M) g
      (intrinsicGeodesic (I := I) g hEnorm z w s) v
      (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm z w) s)
      (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm z w) s) v]
    rw [g.symm (intrinsicGeodesic (I := I) g hEnorm z w s)
      (jacobiCurvOp (I := I) g (intrinsicGeodesic (I := I) g hEnorm z w) s v) v]
    rfl
  have hpos : ∀ s ∈ Icc (0 : ℝ) (min 1 (1 / (2 * Real.sqrt (K + 1)))),
      ∀ v : TangentSpace I (intrinsicGeodesic (I := I) g hEnorm z w s),
        0 ≤ g.inner (intrinsicGeodesic (I := I) g hEnorm z w s)
          (jacobiCurvOp (I := I) g (intrinsicGeodesic (I := I) g hEnorm z w) s v) v := by
    intro s _ v
    rw [hbridge s v]
    exact (metricRm04At_mem_tensor04SectionalNonnegativeCone_iff (I := I) g
      (intrinsicGeodesic (I := I) g hEnorm z w s)).mp
      (hsec (intrinsicGeodesic (I := I) g hEnorm z w s)) v
      (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm z w) s)
  have hub : ∀ s ∈ Icc (0 : ℝ) (min 1 (1 / (2 * Real.sqrt (K + 1)))),
      ∀ v : TangentSpace I (intrinsicGeodesic (I := I) g hEnorm z w s),
        g.inner (intrinsicGeodesic (I := I) g hEnorm z w s)
            (jacobiCurvOp (I := I) g (intrinsicGeodesic (I := I) g hEnorm z w) s v) v
          ≤ K * g.inner (intrinsicGeodesic (I := I) g hEnorm z w s) v v := by
    intro s hs v
    rw [hbridge s v]
    have habs := hKbd (intrinsicGeodesic (I := I) g hEnorm z w s) (hball s hs) v
      (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm z w) s)
    rw [hunit s, mul_one] at habs
    exact le_trans (le_abs_self _) habs
  exact inner_le_of_covDerivAlong_zero (I := I) g
    (intrinsicGeodesic (I := I) g hEnorm z w) hσsm J hJsm hjac hD0 hK0 hρK hpos hub
    hh0 hhρ.le

omit [ConnectedSpace M] in
theorem hasParallelShiftBound_of_sec_nonneg (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ z : M, metricRm04At (I := I) (M := M) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) :
    HasParallelShiftBound (I := I) g hEnorm :=
  hasParallelShiftBound_of_focalJacobiBound (I := I) g hEnorm
    (hasFocalJacobiBound_of_sec_nonneg (I := I) g hEnorm hsec)



theorem hasOrthogonalBoundaryShift_relBoundary_of_sec_nonneg
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) (M := M) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    (hdim : maxSliceDim I C = Module.finrank ℝ E)
    (hBne : (relBoundary I C).Nonempty)
    (hsupp : HasSupportingHalfSpaces (I := I) g hEnorm C (relBoundary I C)) :
    HasOrthogonalBoundaryShift (I := I) g hEnorm C (relBoundary I C) :=
  hasOrthogonalBoundaryShift_relBoundary (I := I) g hEnorm hC hCclosed hdim hBne hsupp
    (hasParallelShiftBound_of_sec_nonneg (I := I) g hEnorm hsec)

theorem concaveOn_infDist_relBoundary_of_sec_nonneg
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) (M := M) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    (hdim : maxSliceDim I C = Module.finrank ℝ E)
    (hBne : (relBoundary I C).Nonempty)
    (hsupp : HasSupportingHalfSpaces (I := I) g hEnorm C (relBoundary I C))
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hgeo : Geodesic.IsGeodesicOn (I := I) g γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) (hmaps : MapsTo γ (Icc a b) C) :
    ConcaveOn ℝ (Icc a b) (fun s => Metric.infDist (γ s) (relBoundary I C)) :=
  concaveOn_infDist_relBoundary (I := I) g hEnorm hsec hC hCclosed hdim hBne hsupp
    (hasParallelShiftBound_of_sec_nonneg (I := I) g hEnorm hsec) hab hgeo hcont hmaps

theorem isTotallyConvex_superlevel_infDist_relBoundary_of_sec_nonneg
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) (M := M) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    (hdim : maxSliceDim I C = Module.finrank ℝ E)
    (hBne : (relBoundary I C).Nonempty)
    (hsupp : HasSupportingHalfSpaces (I := I) g hEnorm C (relBoundary I C)) (t : ℝ) :
    IsTotallyConvex (I := I) g
      {z ∈ C | t ≤ Metric.infDist z (relBoundary I C)} :=
  isTotallyConvex_superlevel_infDist_relBoundary (I := I) g hEnorm hsec hC hCclosed
    hdim hBne hsupp (hasParallelShiftBound_of_sec_nonneg (I := I) g hEnorm hsec) t

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Nonnegative/FocalJacobi.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/SoulShaving.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow

namespace DifferentialGeometry.Geometry.Topology

section Deepest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]

def boundaryDistanceMax (I : ModelWithCorners ℝ E H) (C : Set M) : ℝ :=
  sSup ((fun x => Metric.infDist x (relBoundary I C)) '' C)

def deepest (I : ModelWithCorners ℝ E H) (C : Set M) : Set M :=
  {z ∈ C | boundaryDistanceMax I C ≤ Metric.infDist z (relBoundary I C)}

theorem mem_deepest_iff {C : Set M} {z : M} :
    z ∈ deepest I C ↔
      z ∈ C ∧ boundaryDistanceMax I C ≤ Metric.infDist z (relBoundary I C) := Iff.rfl

theorem deepest_eq_superlevel (I : ModelWithCorners ℝ E H) (C : Set M) :
    deepest I C =
      {z ∈ C | boundaryDistanceMax I C ≤ Metric.infDist z (relBoundary I C)} := rfl

theorem deepest_subset {C : Set M} : deepest I C ⊆ C := fun _ hz => hz.1


theorem continuous_infDist_relBoundary (I : ModelWithCorners ℝ E H) (C : Set M) :
    Continuous fun x : M => Metric.infDist x (relBoundary I C) :=
  Metric.continuous_infDist_pt _

theorem bddAbove_infDist_relBoundary_image {C : Set M} (hC : IsCompact C) :
    BddAbove ((fun x => Metric.infDist x (relBoundary I C)) '' C) :=
  (hC.image (continuous_infDist_relBoundary I C)).bddAbove

theorem infDist_le_boundaryDistanceMax {C : Set M} (hC : IsCompact C) {x : M}
    (hx : x ∈ C) : Metric.infDist x (relBoundary I C) ≤ boundaryDistanceMax I C :=
  le_csSup (bddAbove_infDist_relBoundary_image hC) ⟨x, hx, rfl⟩


theorem infDist_eq_boundaryDistanceMax_of_mem_deepest {C : Set M} (hC : IsCompact C)
    {x : M} (hx : x ∈ deepest I C) :
    Metric.infDist x (relBoundary I C) = boundaryDistanceMax I C :=
  le_antisymm (infDist_le_boundaryDistanceMax hC hx.1) hx.2

theorem deepest_eq_setOf_eq {C : Set M} (hC : IsCompact C) :
    deepest I C =
      {z ∈ C | Metric.infDist z (relBoundary I C) = boundaryDistanceMax I C} := by
  refine Subset.antisymm (fun z hz => ⟨hz.1, infDist_eq_boundaryDistanceMax_of_mem_deepest hC hz⟩)
    (fun z hz => ⟨hz.1, hz.2.ge⟩)

theorem deepest_nonempty {C : Set M} (hC : IsCompact C) (hne : C.Nonempty) :
    (deepest I C).Nonempty := by
  obtain ⟨x, hxC, hmax⟩ :=
    hC.exists_isMaxOn hne (continuous_infDist_relBoundary I C).continuousOn
  refine ⟨x, hxC, csSup_le (hne.image _) ?_⟩
  rintro r ⟨y, hy, rfl⟩
  exact hmax hy

theorem isClosed_deepest {C : Set M} (hC : IsCompact C) : IsClosed (deepest I C) :=
  hC.isClosed.inter (isClosed_le continuous_const (continuous_infDist_relBoundary I C))

theorem isCompact_deepest {C : Set M} (hC : IsCompact C) : IsCompact (deepest I C) :=
  hC.of_isClosed_subset (isClosed_deepest hC) deepest_subset

end Deepest

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
private theorem shave_toReal_eq_dist (p q : M) :
    (riemannianEDist I p q).toReal = dist p q := by
  rw [← IsRiemannianManifold.out (I := I), edist_dist, ENNReal.toReal_ofReal dist_nonneg]

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
private theorem shave_dist_intrinsicGeodesic_le (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) (p : M) (v : TangentSpace I p) {s t : ℝ}
    (hst : s ≤ t) :
    dist (intrinsicGeodesic (I := I) g hEnorm p v s)
        (intrinsicGeodesic (I := I) g hEnorm p v t)
      ≤ Real.sqrt (g.inner p v v) * (t - s) := by
  have h := intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p v hst
  rw [← shave_toReal_eq_dist (I := I)]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (by linarith))]



theorem boundaryDistanceMax_pos (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) {C : Set M}
    (hconv : IsTotallyConvex (I := I) g C) (hCcomp : IsCompact C) (hCne : C.Nonempty)
    (hBne : (relBoundary I C).Nonempty) : 0 < boundaryDistanceMax I C := by
  obtain ⟨q, hq⟩ := maxSliceLocus_nonempty (I := I) hCne
  exact lt_of_lt_of_le (infDist_relBoundary_pos hEnorm hconv hCcomp.isClosed hBne hq)
    (infDist_le_boundaryDistanceMax hCcomp (maxSliceLocus_subset hq))

theorem exists_mem_isOpen_infDist_lt (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) {C : Set M}
    (hconv : IsTotallyConvex (I := I) g C) (hCcomp : IsCompact C)
    (hBne : (relBoundary I C).Nonempty) {x : M} (hxC : x ∈ C)
    (hpos : 0 < Metric.infDist x (relBoundary I C))
    {U : Set M} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ y ∈ U ∩ C,
      Metric.infDist y (relBoundary I C) < Metric.infDist x (relBoundary I C) := by
  obtain ⟨z, hzB, hzdist⟩ := exists_nearest_relBoundary (I := I) hEnorm hconv hCcomp hBne x
  have hzC : z ∈ C := relBoundary_subset hzB
  have hfin : riemannianEDist I x z ≠ ⊤ := by
    rw [← IsRiemannianManifold.out (I := I)]
    exact edist_ne_top x z
  obtain ⟨v, hv, hvlen⟩ := minExp_of_ne_top (I := I) g hEnorm x z hfin
  have hτ0 : intrinsicGeodesic (I := I) g hEnorm x v 0 = x :=
    intrinsicGeodesic_zero (I := I) g hEnorm x v
  have hτ1 : intrinsicGeodesic (I := I) g hEnorm x v 1 = z := by
    rw [← expMapIntrinsic_smul_eq_intrinsicGeodesic g hEnorm x v 1, one_smul, hv]
  have hspeed : Real.sqrt (g.inner x v v) = Metric.infDist x (relBoundary I C) := by
    rw [hvlen, shave_toReal_eq_dist (I := I) x z, hzdist]
  have hmaps : MapsTo (intrinsicGeodesic (I := I) g hEnorm x v) (Icc (0 : ℝ) 1) C :=
    hconv zero_le_one
      ((intrinsicGeodesic_isGeodesic (I := I) g hEnorm x v).isGeodesicOn _)
      (intrinsicGeodesic_continuous g hEnorm x v).continuousOn
      (by rw [hτ0]; exact hxC) (by rw [hτ1]; exact hzC)
  have hopen : IsOpen (intrinsicGeodesic (I := I) g hEnorm x v ⁻¹' U) :=
    hU.preimage (intrinsicGeodesic_continuous g hEnorm x v)
  have hmem : (0 : ℝ) ∈ intrinsicGeodesic (I := I) g hEnorm x v ⁻¹' U := by
    rw [mem_preimage, hτ0]
    exact hxU
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 hmem
  have hs0 : 0 < min (δ / 2) 1 := lt_min (by linarith) zero_lt_one
  have hs1 : min (δ / 2) 1 ≤ 1 := min_le_right _ _
  have hsδ : min (δ / 2) 1 < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsU : intrinsicGeodesic (I := I) g hEnorm x v (min (δ / 2) 1) ∈ U := by
    have hmemball : min (δ / 2) 1 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]
      exact hsδ
    exact hball hmemball
  refine ⟨intrinsicGeodesic (I := I) g hEnorm x v (min (δ / 2) 1),
    ⟨hsU, hmaps ⟨hs0.le, hs1⟩⟩, ?_⟩
  have hd := shave_dist_intrinsicGeodesic_le g hEnorm x v hs1
  rw [hτ1, hspeed] at hd
  have h1 : Metric.infDist (intrinsicGeodesic (I := I) g hEnorm x v (min (δ / 2) 1))
      (relBoundary I C)
      ≤ dist (intrinsicGeodesic (I := I) g hEnorm x v (min (δ / 2) 1)) z :=
    Metric.infDist_le_dist_of_mem hzB
  have hexp : Metric.infDist x (relBoundary I C) * (1 - min (δ / 2) 1)
      = Metric.infDist x (relBoundary I C)
        - Metric.infDist x (relBoundary I C) * min (δ / 2) 1 := by ring
  have hprod : 0 < Metric.infDist x (relBoundary I C) * min (δ / 2) 1 := mul_pos hpos hs0
  linarith

theorem maxSliceDim_deepest_lt (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) {C : Set M}
    (hconv : IsTotallyConvex (I := I) g C) (hCcomp : IsCompact C) (hCne : C.Nonempty)
    (hBne : (relBoundary I C).Nonempty) :
    maxSliceDim I (deepest I C) < maxSliceDim I C := by
  have hle : maxSliceDim I (deepest I C) ≤ maxSliceDim I C :=
    maxSliceDim_mono (I := I) (C := deepest I C) (D := C) deepest_subset
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  obtain ⟨S, ⟨x, hxS⟩, hSD, hS⟩ :=
    exists_maxSlice (I := I) (deepest_nonempty (I := I) hCcomp hCne)
  rw [heq] at hS
  obtain ⟨U, hU, hxU, hUeq⟩ :=
    maxSlice_eq_near (I := I) hEnorm hconv hS (hSD.trans deepest_subset) hxS
  have hxD : x ∈ deepest I C := hSD hxS
  have hxdist : Metric.infDist x (relBoundary I C) = boundaryDistanceMax I C :=
    infDist_eq_boundaryDistanceMax_of_mem_deepest hCcomp hxD
  have hpos : 0 < Metric.infDist x (relBoundary I C) := by
    rw [hxdist]
    exact boundaryDistanceMax_pos g hEnorm hconv hCcomp hCne hBne
  obtain ⟨y, ⟨hyU, hyC⟩, hylt⟩ :=
    exists_mem_isOpen_infDist_lt g hEnorm hconv hCcomp hBne hxD.1 hpos hU hxU
  have hyS : y ∈ S := by
    have : y ∈ U ∩ S := by rw [← hUeq]; exact ⟨hyU, hyC⟩
    exact this.2
  have hydist : Metric.infDist y (relBoundary I C) = boundaryDistanceMax I C :=
    infDist_eq_boundaryDistanceMax_of_mem_deepest hCcomp (hSD hyS)
  rw [hydist, hxdist] at hylt
  exact lt_irrefl _ hylt



def ShavingConcavity (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ C : Set M, IsCompact C → C.Nonempty → IsTotallyConvex (I := I) g C →
    (relBoundary I C).Nonempty → ∀ t : ℝ,
      IsTotallyConvex (I := I) g {z ∈ C | t ≤ Metric.infDist z (relBoundary I C)}

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [ConnectedSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
theorem ShavingConcavity.isTotallyConvex_deepest {g : SmoothRiemannianMetric I M}
    (hconc : ShavingConcavity (I := I) g)
    {C : Set M} (hCcomp : IsCompact C) (hCne : C.Nonempty)
    (hconv : IsTotallyConvex (I := I) g C) (hBne : (relBoundary I C).Nonempty) :
    IsTotallyConvex (I := I) g (deepest I C) :=
  hconc C hCcomp hCne hconv hBne (boundaryDistanceMax I C)

theorem exists_deepest_of_shavingConcavity (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) (hconc : ShavingConcavity (I := I) g)
    {C : Set M} (hCcomp : IsCompact C) (hCne : C.Nonempty)
    (hconv : IsTotallyConvex (I := I) g C) (hBne : (relBoundary I C).Nonempty) :
    deepest I C ⊆ C ∧ (deepest I C).Nonempty ∧ IsCompact (deepest I C) ∧
      IsTotallyConvex (I := I) g (deepest I C) ∧
      maxSliceDim I (deepest I C) < maxSliceDim I C :=
  ⟨deepest_subset, deepest_nonempty hCcomp hCne, isCompact_deepest hCcomp,
    hconc.isTotallyConvex_deepest hCcomp hCne hconv hBne,
    maxSliceDim_deepest_lt g hEnorm hconv hCcomp hCne hBne⟩

theorem exists_soul_set_of_shavingConcavity (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) (hconc : ShavingConcavity (I := I) g)
    {C : Set M} (hCcomp : IsCompact C) (hCne : C.Nonempty)
    (hconv : IsTotallyConvex (I := I) g C) :
    ∃ S ⊆ C, S.Nonempty ∧ IsCompact S ∧ IsTotallyConvex (I := I) g S ∧
      relBoundary I S = ∅ ∧
      ((relBoundary I C).Nonempty → maxSliceDim I S < maxSliceDim I C) := by
  suffices H : ∀ n : ℕ, ∀ D : Set M, maxSliceDim I D = n → IsCompact D → D.Nonempty →
      IsTotallyConvex (I := I) g D →
      ∃ S ⊆ D, S.Nonempty ∧ IsCompact S ∧ IsTotallyConvex (I := I) g S ∧
        relBoundary I S = ∅ ∧
        ((relBoundary I D).Nonempty → maxSliceDim I S < maxSliceDim I D) by
    exact H (maxSliceDim I C) C rfl hCcomp hCne hconv
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D hDdim hDcomp hDne hDconv
    rcases eq_empty_or_nonempty (relBoundary I D) with hB | hB
    · exact ⟨D, Subset.rfl, hDne, hDcomp, hDconv, hB, fun h => absurd hB h.ne_empty⟩
    obtain ⟨hsub, hne, hcomp, hconv', hlt⟩ :=
      exists_deepest_of_shavingConcavity g hEnorm hconc hDcomp hDne hDconv hB
    obtain ⟨S, hSsub, hSne, hScomp, hSconv, hSB, -⟩ :=
      ih (maxSliceDim I (deepest I D)) (by rw [← hDdim]; exact hlt) (deepest I D) rfl
        hcomp hne hconv'
    exact ⟨S, hSsub.trans hsub, hSne, hScomp, hSconv, hSB,
      fun _ => lt_of_le_of_lt
        (maxSliceDim_mono (I := I) (C := S) (D := deepest I D) hSsub) hlt⟩



omit [T2Space (TangentBundle I M)] in
theorem isTotallyConvex_deepest_of_sec_nonneg (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) (M := M) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {C : Set M} (hconv : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    (hdim : maxSliceDim I C = Module.finrank ℝ E)
    (hBne : (relBoundary I C).Nonempty)
    (hsupp : HasSupportingHalfSpaces (I := I) g hEnorm C (relBoundary I C)) :
    IsTotallyConvex (I := I) g (deepest I C) :=
  isTotallyConvex_superlevel_infDist_relBoundary_of_sec_nonneg (I := I) g hEnorm hsec
    hconv hCclosed hdim hBne hsupp (boundaryDistanceMax I C)

theorem exists_deepest_lower_dim_of_sec_nonneg (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) (M := M) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {C : Set M} (hconv : IsTotallyConvex (I := I) g C) (hCcomp : IsCompact C)
    (hCne : C.Nonempty) (hdim : maxSliceDim I C = Module.finrank ℝ E)
    (hBne : (relBoundary I C).Nonempty)
    (hsupp : HasSupportingHalfSpaces (I := I) g hEnorm C (relBoundary I C)) :
    deepest I C ⊆ C ∧ (deepest I C).Nonempty ∧ IsCompact (deepest I C) ∧
      IsTotallyConvex (I := I) g (deepest I C) ∧
      maxSliceDim I (deepest I C) < maxSliceDim I C :=
  ⟨deepest_subset, deepest_nonempty hCcomp hCne, isCompact_deepest hCcomp,
    isTotallyConvex_deepest_of_sec_nonneg g hEnorm hsec hconv hCcomp.isClosed hdim hBne hsupp,
    maxSliceDim_deepest_lt g hEnorm hconv hCcomp hCne hBne⟩



omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
theorem maxSliceDim_rayBusemannSublevel (p : M) {t : ℝ} (ht : 0 < t) :
    maxSliceDim I (rayBusemannSublevel p t) = Module.finrank ℝ E :=
  maxSliceDim_eq_finrank_of_interior_nonempty (I := I)
    ⟨p, rayBusemannSublevel_subset_interior p ht (self_mem_rayBusemannSublevel p le_rfl)⟩

theorem relBoundary_rayBusemannSublevel_nonempty [NoncompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) (M := M) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (p : M) {t : ℝ} (ht : 0 < t) :
    (relBoundary I (rayBusemannSublevel p t)).Nonempty := by
  rcases eq_empty_or_nonempty (relBoundary I (rayBusemannSublevel p t)) with hB | hB
  · exfalso
    have hloc : maxSliceLocus I (rayBusemannSublevel p t) = rayBusemannSublevel p t :=
      relBoundary_eq_empty_iff.mp hB
    have hopen : IsOpen (rayBusemannSublevel p t) := by
      rw [← hloc]
      exact isOpen_maxSliceLocus_of_maxSliceDim (I := I) hEnorm
        (isTotallyConvex_rayBusemannSublevel g hEnorm hsec p t)
        (maxSliceDim_rayBusemannSublevel p ht)
    have hclopen : IsClopen (rayBusemannSublevel p t) :=
      ⟨isClosed_rayBusemannSublevel p t, hopen⟩
    have huniv : rayBusemannSublevel p t = univ :=
      hclopen.eq_univ ⟨p, self_mem_rayBusemannSublevel p ht.le⟩
    have hcomp := isCompact_rayBusemannSublevel g hEnorm hsec p t
    rw [huniv] at hcomp
    exact absurd hcomp (noncompact_univ M)
  · exact hB



theorem exists_soul_set [NoncompactSpace M] (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) (M := M) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (hconc : ShavingConcavity (I := I) g) (p : M) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ IsTotallyConvex (I := I) g S ∧
      relBoundary I S = ∅ ∧ maxSliceDim I S < Module.finrank ℝ E := by
  obtain ⟨S, -, hSne, hScomp, hSconv, hSB, hSdim⟩ :=
    exists_soul_set_of_shavingConcavity g hEnorm hconc
      (isCompact_rayBusemannSublevel g hEnorm hsec p 1)
      ⟨p, self_mem_rayBusemannSublevel p zero_le_one⟩
      (isTotallyConvex_rayBusemannSublevel g hEnorm hsec p 1)
  refine ⟨S, hSne, hScomp, hSconv, hSB, ?_⟩
  have hlt := hSdim (relBoundary_rayBusemannSublevel_nonempty g hEnorm hsec p one_pos)
  rwa [maxSliceDim_rayBusemannSublevel (I := I) p one_pos] at hlt



theorem isEmbeddedSlice_of_relBoundary_eq_empty {g : SmoothRiemannianMetric I M}
    (hEnorm : IsMetricNorm (I := I) g) {S : Set M}
    (hSconv : IsTotallyConvex (I := I) g S) (hB : relBoundary I S = ∅) :
    IsEmbeddedSlice I (maxSliceDim I S) S := by
  have h := isEmbeddedSlice_maxSliceLocus (I := I) hEnorm hSconv
  rwa [relBoundary_eq_empty_iff.mp hB] at h

theorem isInnerDirection_iff_mem_sliceTangent_of_relBoundary_eq_empty
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g) {S : Set M}
    (hSconv : IsTotallyConvex (I := I) g S) (hB : relBoundary I S = ∅) {x : M}
    (hx : x ∈ S) {v : TangentSpace I x} :
    IsInnerDirection (I := I) g hEnorm S x v ↔ v ∈ sliceTangent I S x := by
  have hloc : maxSliceLocus I S = S := relBoundary_eq_empty_iff.mp hB
  have hxloc : x ∈ maxSliceLocus I S := by rw [hloc]; exact hx
  have h := isInnerDirection_iff_mem_sliceTangent (I := I) hEnorm hSconv hxloc (v := v)
  rwa [hloc] at h

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
theorem relBoundary_singleton (x : M) : relBoundary I ({x} : Set M) = ∅ := by
  rw [relBoundary_eq_empty_iff]
  obtain ⟨S, ⟨y, hyS⟩, hSsub, hS⟩ := exists_maxSlice (I := I) (singleton_nonempty x)
  have hyx : y = x := hSsub hyS
  refine Subset.antisymm maxSliceLocus_subset (fun z hz => ?_)
  rw [mem_singleton_iff] at hz
  refine ⟨S, ?_, hSsub, hS⟩
  rw [hz, ← hyx]
  exact hyS

theorem eq_singleton_of_maxSliceDim_eq_zero (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) {S : Set M}
    (hSconv : IsTotallyConvex (I := I) g S) (hSne : S.Nonempty)
    (hB : relBoundary I S = ∅) (hdim : maxSliceDim I S = 0) :
    ∃ x : M, S = {x} := by
  obtain ⟨x, hx⟩ := hSne
  have hslice : IsEmbeddedSlice I 0 S := by
    have h := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hSconv hB
    rwa [hdim] at h
  obtain ⟨c, A, hA, hxc, hAdim, himg⟩ := hslice x hx
  have hdirbot : A.direction = ⊥ := Submodule.finrank_eq_zero.mp hAdim
  have hxA : c x ∈ (A : Set E) := (himg hxc).2 hx
  have hkey : ∀ y ∈ S, y ∈ c.source → y = x := by
    intro y hyS hyc
    have hyA : c y ∈ (A : Set E) := (himg hyc).2 hyS
    have hvsub : c y -ᵥ c x ∈ A.direction := AffineSubspace.vsub_mem_direction hyA hxA
    rw [hdirbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hvsub
    exact c.toPartialEquiv.injOn hyc hxc hvsub
  refine ⟨x, Subset.antisymm (fun y hyS => ?_) (singleton_subset_iff.2 hx)⟩
  rw [mem_singleton_iff]
  by_contra hyx
  have hpre : IsPreconnected S :=
    (hSconv.isPathConnected g hEnorm ⟨x, hx⟩).isConnected.isPreconnected
  have hcover : S ⊆ c.source ∪ ({x} : Set M)ᶜ := by
    intro w hwS
    by_cases hwx : w = x
    · exact Or.inl (hwx ▸ hxc)
    · exact Or.inr hwx
  obtain ⟨w, hwS, hwc, hwx⟩ :=
    hpre c.source ({x} : Set M)ᶜ c.open_source isOpen_compl_singleton hcover
      ⟨x, hx, hxc⟩ ⟨y, hyS, hyx⟩
  exact hwx (hkey w hwS hwc)

theorem exists_soul_set_isEmbeddedSlice [NoncompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) (M := M) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (hconc : ShavingConcavity (I := I) g) (p : M) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ IsTotallyConvex (I := I) g S ∧
      relBoundary I S = ∅ ∧ maxSliceDim I S < Module.finrank ℝ E ∧
      IsEmbeddedSlice I (maxSliceDim I S) S := by
  obtain ⟨S, hSne, hScomp, hSconv, hSB, hSdim⟩ := exists_soul_set g hEnorm hsec hconc p
  exact ⟨S, hSne, hScomp, hSconv, hSB, hSdim,
    isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hSconv hSB⟩

end Geometry

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/SoulShaving.lean ======
