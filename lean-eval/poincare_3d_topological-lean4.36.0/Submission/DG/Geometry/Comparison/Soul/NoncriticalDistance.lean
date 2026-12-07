-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Soul/BoundarySupport.lean, DifferentialGeometry/Geometry/Comparison/Soul/BusemannLevels.lean, DifferentialGeometry/Geometry/Comparison/Soul/GeodesicInterior.lean, DifferentialGeometry/Geometry/Comparison/Soul/ShavingChain.lean, DifferentialGeometry/Geometry/Comparison/Soul/Separators.lean, DifferentialGeometry/Geometry/Comparison/Soul/NoncriticalDistance.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.ConvexAcuteCone
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Tangent
import Submission.DG.Geometry.Metric.TensorInner.Fiber.MetricData
import Mathlib.Analysis.Convex.Slope
import Submission.DG.Geometry.Comparison.Soul.SoulShaving
import Submission.DG.Geometry.Comparison.ConvexTangentCone
import Submission.DG.Geometry.Comparison.Soul.SoulExists
import Submission.DG.Geometry.Comparison.Soul.DistanceField

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/BoundarySupport.lean ======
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

theorem relBoundary_subset_closure_supportingDirections
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C) :
    relBoundary I C ⊆ closure {x | x ∈ relBoundary I C ∧
      ∃ u : TangentSpace I x, IsSupportingDirection (I := I) g hEnorm C x u} := by
  intro p hp
  have hconn : IsPreconnected C :=
    (IsTotallyConvex.isPathConnected g hEnorm hC ⟨p, hp.1⟩).isConnected.isPreconnected
  rw [Metric.mem_closure_iff]
  intro ε hε
  let : ProperSpace M := ⟨soul_isCompact_closedBall (I := I) g hEnorm⟩
  have hpclos := subset_closure_maxSliceLocus hEnorm hC hconn hp.1
  obtain ⟨q, hqN, hqp⟩ := Metric.mem_closure_iff.1 hpclos (ε / 3) (by positivity)
  obtain ⟨z, hz, hdz⟩ := (isClosed_relBoundary hEnorm hC hCclosed).exists_infDist_eq_dist
    ⟨p, hp⟩ q
  have hzd : dist q z = Metric.infDist q (relBoundary I C) := hdz.symm
  have hdpos : 0 < dist z q := by
    rw [dist_comm, hzd]
    exact infDist_relBoundary_pos hEnorm hC hCclosed ⟨p, hp⟩ hqN
  obtain ⟨u, hu, huq⟩ := soul_unit_minimizing_initial (I := I) g hEnorm z q hdpos
  refine ⟨z, ⟨hz, u, hu, dist z q, hdpos, ?_, ?_⟩, ?_⟩
  · rwa [huq]
  · rw [huq, dist_comm]
    exact hzd.symm
  · have hdle : dist q z ≤ dist q p := by
      rw [hzd]
      exact Metric.infDist_le_dist_of_mem hp
    have htri := dist_triangle p q z
    rw [dist_comm q p] at hdle
    have hε3 : (ε / 3) + (ε / 3) < ε := by linarith
    exact lt_of_le_of_lt htri (lt_of_le_of_lt (add_le_add le_rfl hdle)
      ((add_lt_add hqp hqp).trans hε3))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
private theorem riemannian_toReal_eq_dist (p q : M) :
    (riemannianEDist I p q).toReal = dist p q := by
  rw [← IsRiemannianManifold.out (I := I), edist_dist, ENNReal.toReal_ofReal dist_nonneg]

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
private theorem branch_source_tube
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
  obtain ⟨C, hC, hbound⟩ := eventually_norm_trivializationAt_lt E (fun x : M => TangentSpace I x) p
  change ∀ᶠ y in 𝓝 p, ‖e.continuousLinearMapAt ℝ y‖ < C at hbound
  let A := (U ∩ {y | ‖e.continuousLinearMapAt ℝ y‖ < C}) ∩ e.baseSet
  have hA : A ∈ 𝓝 p := inter_mem (inter_mem hU hbound) (e.open_baseSet.mem_nhds hpbase)
  refine ⟨A, hA, r / C, div_pos hr hC, ?_⟩
  intro y hy v hv
  have hnorm : ‖v‖ = Real.sqrt (g.inner y v v) := by
    have h := hEnorm y v
    rw [← ofReal_norm] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg v) (Real.sqrt_nonneg _)).1 h
  let w := e.continuousLinearMapAt ℝ y v
  have hw : ‖w‖ < r := by
    calc
      ‖w‖ ≤ ‖e.continuousLinearMapAt ℝ y‖ * ‖v‖ := (e.continuousLinearMapAt ℝ y).le_opNorm v
      _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right hy.1.2.le (norm_nonneg v)
      _ < C * (r / C) := mul_lt_mul_of_pos_left (by rwa [hnorm]) hC
      _ = r := mul_div_cancel₀ r hC.ne'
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

private theorem branch_minimizing_pair
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm (I := I) g}
    {p : M} (B : DiagonalInverseBranch (I := I) g hEnorm p) :
    ∀ᶠ yz : M × M in 𝓝 (p, p),
      yz.2 ∈ (B.fixed yz.1).hom.target ∧
      (B.fixed yz.1).hom.symm yz.2 = (minimizingVec (I := I) g hEnorm yz.1 yz.2 : E) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t • (B.fixed yz.1).hom.symm yz.2 ∈ (B.fixed yz.1).hom.source) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        (B.fixed yz.1).hom (t • (B.fixed yz.1).hom.symm yz.2) =
          minJoin (I := I) g hEnorm yz.1 yz.2 t := by
  obtain ⟨A, hA, r, hr, hsource⟩ := branch_source_tube B
  have hdist : {yz : M × M | dist yz.1 yz.2 < r} ∈ 𝓝 (p, p) :=
    (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).mem_nhds (by simpa using hr)
  filter_upwards [continuous_fst.continuousAt hA, hdist] with yz hyA hyd
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (⟨yz.1, t • minimizingVec (I := I) g hEnorm yz.1 yz.2⟩ : TangentBundle I M)
        ∈ B.hom.source := by
    apply hsource yz.1 hyA
    rw [sqrt_gInner_smul_self (I := I) g yz.1 ht.1, minimizingVec_len,
      riemannian_toReal_eq_dist (I := I)]
    exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt hyd
  have hvsource : (⟨yz.1, minimizingVec (I := I) g hEnorm yz.1 yz.2⟩ : TangentBundle I M)
      ∈ B.hom.source := by
    simpa only [one_smul] using hseg 1 ⟨zero_le_one, le_rfl⟩
  have hEq := B.inv_eq_of_exp hvsource (minimizingVec_exp (I := I) g hEnorm yz.1 yz.2)
  have hinv : (B.fixed yz.1).hom.symm yz.2 = (minimizingVec (I := I) g hEnorm yz.1 yz.2 : E) :=
    congrArg (fun z : TangentBundle I M => (z.snd : E)) hEq
  have htarget : yz.2 ∈ (B.fixed yz.1).hom.target := by
    have hh := B.hom.map_source hvsource
    have heq : B.hom (⟨yz.1, minimizingVec (I := I) g hEnorm yz.1 yz.2⟩ : TangentBundle I M) =
        diagExp (I := I) g hEnorm ⟨yz.1, minimizingVec (I := I) g hEnorm yz.1 yz.2⟩ :=
      B.hom_eq hvsource
    rw [heq] at hh
    have hpairmem : (yz.1, yz.2) ∈ B.hom.target := by
      simpa only [diagExp, minimizingVec_exp] using hh
    exact (DiagonalInverseBranch.fixed_target (p := yz.1) B yz.2).2 hpairmem
  refine ⟨htarget, hinv, ?_, ?_⟩
  · intro t ht
    rw [hinv]
    exact hseg t ht
  · intro t ht
    rw [hinv]
    change expMapIntrinsic (I := I) g hEnorm yz.1
      (t • minimizingVec (I := I) g hEnorm yz.1 yz.2) = minJoin (I := I) g hEnorm yz.1 yz.2 t
    exact intrinsicGeodesic_smul (I := I) g hEnorm yz.1
      (minimizingVec (I := I) g hEnorm yz.1 yz.2) t

private theorem exists_support_chart
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hconn : IsPreconnected C)
    {p : M} (hp : p ∈ relBoundary I C) :
    ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (K : Submodule ℝ E) (W : Set M),
      IsOpen W ∧ p ∈ W ∧ W ⊆ Φ.source ∧ Module.finrank ℝ K = maxSliceDim I C ∧
      (∀ x ∈ W ∩ C, Φ x ∈ K) ∧
      ∀ x ∈ W ∩ C, ∀ v : TangentSpace I x,
        IsInnerDirection (I := I) g hEnorm C x v → mfderiv I 𝓘(ℝ, E) Φ x v ∈ K := by
  let B := standardDiagonalInverseBranch (I := I) g hEnorm p
  have hswap : Tendsto (fun qy : M × M => (qy.2, qy.1)) (𝓝 (p, p)) (𝓝 (p, p)) :=
    (continuous_snd.prodMk continuous_fst).continuousAt
  have hjoin := hswap.eventually (maxSliceLocus_minJoin (C := C) hEnorm hC B)
  have hcomb : ∀ᶠ qy : M × M in 𝓝 (p, p),
      (qy.2 ∈ (B.fixed qy.1).hom.target ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          t • (B.fixed qy.1).hom.symm qy.2 ∈ (B.fixed qy.1).hom.source) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, (B.fixed qy.1).hom (t • (B.fixed qy.1).hom.symm qy.2) =
          minJoin (I := I) g hEnorm qy.1 qy.2 t) ∧
      (qy.2 ∈ maxSliceLocus I C → qy.1 ∈ maxSliceLocus I C →
        ∀ t ∈ Icc (0 : ℝ) 1,
          minJoin (I := I) g hEnorm qy.1 qy.2 t ∈ maxSliceLocus I C) := by
    filter_upwards [branch_minimizing_pair (I := I) B, hjoin] with qy h1 h2
    exact ⟨⟨h1.1, h1.2.2.1, h1.2.2.2⟩, h2⟩
  obtain ⟨P, Q, hPopen, hpP, hQopen, hpQ, hPQ⟩ := mem_nhds_prod_iff'.1 hcomb
  have hpclos := subset_closure_maxSliceLocus hEnorm hC hconn hp.1
  obtain ⟨q, hqPQ, hqN⟩ :=
    mem_closure_iff.1 hpclos (P ∩ Q) (hPopen.inter hQopen) ⟨hpP, hpQ⟩
  let Φ := (B.fixed q).hom.symm
  let Ψ := tangentSpaceModelContinuousLinearEquiv (I := I) (M := M) q
  let K : Submodule ℝ E :=
    Submodule.map Ψ.toLinearEquiv.toLinearMap (sliceTangent I (maxSliceLocus I C) q)
  have hmemK (u : E) : u ∈ K ↔ Ψ.symm u ∈ sliceTangent I (maxSliceLocus I C) q := by
    simp [K, Submodule.mem_map_equiv]
  have hKdim : Module.finrank ℝ K = maxSliceDim I C := by
    dsimp only [K]
    rw [LinearEquiv.finrank_map_eq]
    exact finrank_sliceTangent_maxSliceLocus hEnorm hC hqN
  have hKmem : ∀ y ∈ maxSliceLocus I C ∩ Q, Φ y ∈ K := by
    rintro y ⟨hyN, hyQ⟩
    obtain ⟨⟨-, hsrc, hchord⟩, hjoinN⟩ := hPQ (Set.mk_mem_prod hqPQ.1 hyQ)
    refine (hmemK _).2 (mem_sliceTangent_of_isInnerDirection
      (g := g) (hEnorm := hEnorm) (C := C) ?_)
    rw [isInnerDirection_iff]
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have happ : (B.fixed q).hom (t • Φ y) =
        expMapIntrinsic (I := I) g hEnorm q (Ψ.symm (t • Φ y)) :=
      ((B.fixed q).hom_eq (hsrc t htIcc)).symm
    have hgeo : intrinsicGeodesic (I := I) g hEnorm q (Ψ.symm (Φ y)) t =
        expMapIntrinsic (I := I) g hEnorm q (t • Ψ.symm (Φ y)) :=
      (intrinsicGeodesic_smul (I := I) g hEnorm q _ t).symm
    rw [hgeo, ← ContinuousLinearEquiv.map_smul, ← happ, hchord t htIcc]
    exact hjoinN hyN hqN t htIcc
  let W := Q ∩ Φ.source
  have hWopen : IsOpen W := hQopen.inter Φ.open_source
  have hpW : p ∈ W := ⟨hpQ, (hPQ (Set.mk_mem_prod hqPQ.1 hpQ)).1.1⟩
  have hclosed : IsClosed (K : Set E) := K.closed_of_finiteDimensional
  have hxK : ∀ x ∈ W ∩ C, Φ x ∈ K := by
    rintro x ⟨hxW, hxC⟩
    have hxclos := subset_closure_maxSliceLocus hEnorm hC hconn hxC
    have hxclos' : x ∈ closure (maxSliceLocus I C ∩ W) := by
      rw [mem_closure_iff]
      intro O hO hxO
      obtain ⟨z, hz, hzN⟩ :=
        mem_closure_iff.1 hxclos (O ∩ W) (hO.inter hWopen) ⟨hxO, hxW⟩
      exact ⟨z, hz.1, hzN, hz.2⟩
    have : (𝓝[maxSliceLocus I C ∩ W] x).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 hxclos'
    have htend := (Φ.contMDiffOn_toFun.continuousOn.continuousAt
      (Φ.open_source.mem_nhds hxW.2)).mono_left
      (show 𝓝[maxSliceLocus I C ∩ W] x ≤ 𝓝 x from nhdsWithin_le_nhds)
    refine hclosed.mem_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hKmem y ⟨hy.1, hy.2.1⟩
  refine ⟨Φ, K, W, hWopen, hpW, fun _ hy => hy.2, hKdim, hxK, ?_⟩
  intro x hx v hv
  refine mfderiv_mem_of_eventually_mem hx.1.2 hclosed ?_ (hxK x hx)
    (mem_sliceTangent_of_isInnerDirection hv)
  filter_upwards [hWopen.mem_nhds hx.1] with y hy hyN
  exact hKmem y ⟨hyN, hy.1⟩

private theorem exists_inner_slice
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hconn : IsPreconnected C)
    {p : M} (hp : p ∈ C) :
    ∃ V : Set E, V.Nonempty ∧ IsEmbeddedSlice 𝓘(ℝ, E) (maxSliceDim I C) V ∧
      ∀ z ∈ V, IsInnerDirection (I := I) g hEnorm C p
        ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm z) := by
  let B := standardDiagonalInverseBranch (I := I) g hEnorm p
  let Ψ := tangentSpaceModelContinuousLinearEquiv (I := I) (M := M) p
  have hmap1 : Tendsto (fun y : M => (p, y)) (𝓝 p) (𝓝 (p, p)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hmap2 : Tendsto (fun y : M => (y, p)) (𝓝 p) (𝓝 (p, p)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hgood : ∀ᶠ y in 𝓝 p,
      y ∈ (B.fixed p).hom.target ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t • (B.fixed p).hom.symm y ∈ (B.fixed p).hom.source) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (B.fixed p).hom (t • (B.fixed p).hom.symm y) =
        minJoin (I := I) g hEnorm p y t) ∧
      (y ∈ maxSliceLocus I C →
        ∀ t ∈ Ioc (0 : ℝ) 1, minJoin (I := I) g hEnorm p y t ∈ maxSliceLocus I C) := by
    filter_upwards [hmap1.eventually (branch_minimizing_pair B),
      hmap2.eventually (maxSliceLocus_pair (C := C) hEnorm hC B)] with y h1 h2
    exact ⟨h1.1, h1.2.2.1, h1.2.2.2, fun hy => h2 hy hp⟩
  obtain ⟨W, hWsub, hWopen, hpW⟩ := mem_nhds_iff.1 hgood
  let V := (B.fixed p).hom.symm '' (maxSliceLocus I C ∩ W)
  obtain ⟨q, hqW, hqN⟩ :=
    mem_closure_iff.1 (subset_closure_maxSliceLocus hEnorm hC hconn hp) W hWopen hpW
  refine ⟨V, ⟨_, ⟨q, ⟨hqN, hqW⟩, rfl⟩⟩,
    ((isEmbeddedSlice_maxSliceLocus hEnorm hC).inter_open hWopen).image
      (B.fixed p).hom.symm (fun y hy => (hWsub hy.2).1), ?_⟩
  rintro z ⟨y, ⟨hyN, hyW⟩, rfl⟩
  obtain ⟨-, hsrc, hchord, hjoin⟩ := hWsub hyW
  rw [isInnerDirection_iff]
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
  have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have happ : (B.fixed p).hom (t • (B.fixed p).hom.symm y) =
      expMapIntrinsic (I := I) g hEnorm p
        (Ψ.symm (t • (B.fixed p).hom.symm y)) :=
    ((B.fixed p).hom_eq (hsrc t htIcc)).symm
  have hgeo : intrinsicGeodesic (I := I) g hEnorm p
      (Ψ.symm ((B.fixed p).hom.symm y)) t =
      expMapIntrinsic (I := I) g hEnorm p (t • Ψ.symm ((B.fixed p).hom.symm y)) :=
    (intrinsicGeodesic_smul (I := I) g hEnorm p _ t).symm
  rw [hgeo, ← ContinuousLinearEquiv.map_smul, ← happ, hchord t htIcc]
  exact hjoin hyN t ⟨ht.1, ht.2.le⟩

private theorem exists_inner_covector_pos
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hconn : IsPreconnected C)
    {p : M} (hp : p ∈ C) (D : TangentSpace I p ≃L[ℝ] E)
    (K : Submodule ℝ E) (hKdim : Module.finrank ℝ K = maxSliceDim I C)
    (hKcone : ∀ v, IsInnerDirection (I := I) g hEnorm C p v → D v ∈ K)
    (F : K →L[ℝ] ℝ) (hFne : F ≠ 0)
    (hFnonneg : ∀ v (hv : IsInnerDirection (I := I) g hEnorm C p v),
      0 ≤ F ⟨D v, hKcone v hv⟩) :
    ∃ v, ∃ hv : IsInnerDirection (I := I) g hEnorm C p v,
      0 < F ⟨D v, hKcone v hv⟩ := by
  obtain ⟨V, hVne, hVslice, hVcone⟩ := exists_inner_slice hEnorm hC hconn hp
  let Ψ := tangentSpaceModelContinuousLinearEquiv (I := I) (M := M) p
  let e : E ≃L[ℝ] E := Ψ.symm.trans D
  let Z : Set E := e '' V
  have hZslice : IsEmbeddedSlice 𝓘(ℝ, E) (maxSliceDim I C) Z :=
    hVslice.image e.toDiffeomorph.toPartialDiffeomorph (fun _ _ => mem_univ _)
  have hZK : Z ⊆ (K : Set E) := by
    rintro _ ⟨z, hz, rfl⟩
    exact hKcone _ (hVcone z hz)
  obtain ⟨z, hzV⟩ := hVne
  have hzZ : e z ∈ Z := ⟨z, hzV, rfl⟩
  have hnhds := hZslice.preimage_val_mem_nhds hZK hKdim hzZ
  by_contra h
  have hzero : ∀ v (hv : IsInnerDirection (I := I) g hEnorm C p v),
      F ⟨D v, hKcone v hv⟩ = 0 := by
    intro v hv
    apply le_antisymm _ (hFnonneg v hv)
    exact le_of_not_gt (fun hvpos => h ⟨v, hv, hvpos⟩)
  have hker : (F.ker : Set K) ∈ 𝓝 (⟨e z, hZK hzZ⟩ : K) := by
    refine Filter.mem_of_superset hnhds ?_
    rintro ⟨x, hxK⟩ ⟨v, hv, rfl⟩
    exact hzero _ (hVcone v hv)
  have htop : F.ker = ⊤ := F.ker.eq_top_of_nonempty_interior'
    ⟨_, mem_interior_iff_mem_nhds.2 hker⟩
  apply hFne
  ext x
  exact (show x ∈ F.ker from htop.symm ▸ Submodule.mem_top)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M] [CompleteSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
private theorem continuousAt_coord_deriv
    (Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    {A : Type*} [TopologicalSpace A] {b : A → M}
    {v : (a : A) → TangentSpace I (b a)} {a : A}
    (hv : ContinuousAt (fun a => (⟨b a, v a⟩ : TangentBundle I M)) a)
    (ha : b a ∈ Φ.source) :
    ContinuousAt (fun a => (mfderiv I 𝓘(ℝ, E) Φ (b a) (v a) : E)) a := by
  let T := DifferentialGeometry.PartialDiffeomorph.tangentHome Φ (by simp)
  have hT : ContinuousAt T (⟨b a, v a⟩ : TangentBundle I M) :=
    T.continuousOn.continuousAt (T.open_source.mem_nhds ha)
  have hcoord : Continuous (fun z : TangentBundle 𝓘(ℝ, E) E => (z.snd : E)) :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous
  let q : A → TangentBundle I M := fun x => ⟨b x, v x⟩
  have hq : ContinuousAt q a := hv
  have hTq : ContinuousAt (T ∘ q) a := hT.comp (f := q) hq
  have hval : ContinuousAt (fun x : A => ((T (q x)).snd : E)) a :=
    hcoord.continuousAt.comp hTq
  refine hval.congr_of_eventuallyEq ?_
  have hb : ContinuousAt b a :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp (f := q) hq
  filter_upwards [hb.preimage_mem_nhds (Φ.open_source.mem_nhds ha)] with x hx
  change mfderiv I 𝓘(ℝ, E) Φ (b x) (v x) =
    mfderivWithin I 𝓘(ℝ, E) Φ Φ.source (b x) (v x)
  rw [mfderivWithin_of_isOpen Φ.open_source hx]

private theorem exists_inner_approximation
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C)
    {p : M} {v : TangentSpace I p}
    (hv : IsInnerDirection (I := I) g hEnorm C p v) :
    ∃ (t : ℝ) (V : (x : M) → TangentSpace I x), 0 < t ∧ V p = t • v ∧
      ContinuousAt (fun x => (⟨x, V x⟩ : TangentBundle I M)) p ∧
      ∀ᶠ x in 𝓝 p, x ∈ C → IsInnerDirection (I := I) g hEnorm C x (V x) := by
  let B := standardDiagonalInverseBranch (I := I) g hEnorm p
  have hswap : Tendsto (fun xy : M × M => (xy.2, xy.1)) (𝓝 (p, p)) (𝓝 (p, p)) :=
    (continuous_snd.prodMk continuous_fst).continuousAt
  have hgood : ∀ᶠ xy : M × M in 𝓝 (p, p),
      xy.2 ∈ (B.fixed xy.1).hom.target ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        s • (B.fixed xy.1).hom.symm xy.2 ∈ (B.fixed xy.1).hom.source) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (B.fixed xy.1).hom (s • (B.fixed xy.1).hom.symm xy.2) =
        minJoin (I := I) g hEnorm xy.1 xy.2 s) ∧
      (xy.2 ∈ maxSliceLocus I C → xy.1 ∈ C →
        ∀ s ∈ Ioc (0 : ℝ) 1, minJoin (I := I) g hEnorm xy.1 xy.2 s ∈ maxSliceLocus I C) := by
    filter_upwards [branch_minimizing_pair B,
      hswap.eventually (maxSliceLocus_pair (C := C) hEnorm hC B)] with xy h1 h2
    exact ⟨h1.1, h1.2.2.1, h1.2.2.2, h2⟩
  obtain ⟨P, Q, hPopen, hpP, hQopen, hpQ, hPQ⟩ := mem_nhds_prod_iff'.1 hgood
  have hgeoQ : ∀ᶠ t in 𝓝 (0 : ℝ), intrinsicGeodesic (I := I) g hEnorm p v t ∈ Q := by
    apply (intrinsicGeodesic_continuous (I := I) g hEnorm p v).continuousAt.preimage_mem_nhds
    rw [intrinsicGeodesic_zero]
    exact hQopen.mem_nhds hpQ
  obtain ⟨A, hA, r, hr, htube⟩ := branch_source_tube B
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), t * Real.sqrt (g.inner p v v) < r :=
    (isOpen_lt (continuous_id.mul continuous_const) continuous_const).mem_nhds
      (by simpa using hr)
  have hsrc : ∀ᶠ t in 𝓝[>] (0 : ℝ), (⟨p, t • v⟩ : TangentBundle I M) ∈ B.hom.source := by
    filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htpos
    apply htube p (mem_of_mem_nhds hA)
    rw [sqrt_gInner_smul_self (I := I) g p htpos.le]
    exact ht
  obtain ⟨t, ⟨⟨htN, htQ⟩, htS⟩, htpos⟩ :=
    ((isInnerDirection_iff.1 hv).and (hgeoQ.filter_mono nhdsWithin_le_nhds) |>.and
      hsrc |>.and self_mem_nhdsWithin).exists
  let y := intrinsicGeodesic (I := I) g hEnorm p v t
  let V : (x : M) → TangentSpace I x := fun x => (B.inv (x, y)).snd
  have hdom : ∀ x ∈ P, (x, y) ∈ B.dom := by
    intro x hx
    exact (DiagonalInverseBranch.fixed_target B y).1 (hPQ (Set.mk_mem_prod hx htQ)).1
  have hVp : V p = t • v := by
    have hinv := B.inv_eq_of_exp (show (⟨p, t • v⟩ : TangentBundle I M) ∈ B.hom.source from htS)
      (intrinsicGeodesic_smul (I := I) g hEnorm p v t)
    exact congrArg (fun z : TangentBundle I M => (z.snd : E)) hinv
  refine ⟨t, V, htpos, hVp, (B.inv_vector_contMDiffOn_at_fixed_target hdom).continuousOn.continuousAt
    (hPopen.mem_nhds hpP), ?_⟩
  filter_upwards [hPopen.mem_nhds hpP] with x hx hxC
  obtain ⟨-, hsrc', hchord, hjoin⟩ := hPQ (Set.mk_mem_prod hx htQ)
  rw [isInnerDirection_iff]
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
  have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have happ : (B.fixed x).hom (s • (B.fixed x).hom.symm y) =
      expMapIntrinsic (I := I) g hEnorm x (s • V x) :=
    ((B.fixed x).hom_eq (hsrc' s hsIcc)).symm
  have hgeo : intrinsicGeodesic (I := I) g hEnorm x (V x) s =
      expMapIntrinsic (I := I) g hEnorm x (s • V x) :=
    (intrinsicGeodesic_smul (I := I) g hEnorm x (V x) s).symm
  rw [hgeo, ← happ, hchord s hsIcc]
  exact hjoin htN hxC s ⟨hs.1, hs.2.le⟩

private theorem exists_strict_support_covector
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    (hconn : IsPreconnected C) {p : M} (hp : p ∈ relBoundary I C) :
    ∃ F : TangentSpace I p →L[ℝ] ℝ, F ≠ 0 ∧
      ∀ v, IsInnerDirection (I := I) g hEnorm C p v → 0 < F v := by
  obtain ⟨Φ, K, W, hWopen, hpW, hWsrc, hKdim, -, hKcone⟩ :=
    exists_support_chart hEnorm hC hconn hp
  let D (x : M) (hx : x ∈ W) : TangentSpace I x ≃L[ℝ] E :=
    (Φ.isLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ (hWsrc hx)).mfderivToContinuousLinearEquiv
      (by simp)
  have hpC : p ∈ C := hp.1
  have hDp (v : TangentSpace I p) (hv : IsInnerDirection (I := I) g hEnorm C p v) :
      D p hpW v ∈ K := hKcone p ⟨hpW, hpC⟩ v hv
  obtain ⟨K', hcompl⟩ := K.exists_isCompl
  let Pj : E →L[ℝ] K := ⟨K.projectionOnto K' hcompl,
    (K.projectionOnto K' hcompl).continuous_of_finiteDimensional⟩
  have hπ (z : E) (hz : z ∈ K) : Pj z = ⟨z, hz⟩ :=
    Submodule.projectionOnto_apply_of_mem_left hcompl hz
  have hopen := hasOpenTangentCone_of_totallyConvex hEnorm hC hconn
  have hacute := hasAcuteTangentCone_of_totallyConvex g hEnorm hsec hC hCclosed
  let A := {x | x ∈ relBoundary I C ∧
    ∃ u : TangentSpace I x, IsSupportingDirection (I := I) g hEnorm C x u}
  have hpA : p ∈ closure (W ∩ A) := by
    have hcl := relBoundary_subset_closure_supportingDirections hEnorm hC hCclosed hp
    rw [mem_closure_iff]
    intro O hO hpO
    obtain ⟨x, hx, hxA⟩ := mem_closure_iff.1 hcl (O ∩ W) (hO.inter hWopen) ⟨hpO, hpW⟩
    exact ⟨x, hx.1, hx.2, hxA⟩
  obtain ⟨x, hx, hxlim⟩ := mem_closure_iff_seq_limit.1 hpA
  have hxW (n : ℕ) : x n ∈ W := (hx n).1
  have hxB (n : ℕ) : x n ∈ relBoundary I C := (hx n).2.1
  have hxC (n : ℕ) : x n ∈ C := (hxB n).1
  choose u hu using fun n => (hx n).2.2
  have hxin (n : ℕ) : IsInnerDirection (I := I) g hEnorm C (x n) (u n) :=
    isInnerDirection_of_isSupportingDirection hC (hx n).2.1.1 (hu n)
  have hDu (n : ℕ) : D (x n) (hxW n) (u n) ∈ K :=
    hKcone (x n) ⟨(hx n).1, (hx n).2.1.1⟩ (u n) (hxin n)
  let G (n : ℕ) : K →L[ℝ] ℝ :=
    ((g.inner (x n) (u n)).comp (D (x n) (hxW n)).symm.toContinuousLinearMap).comp K.subtypeL
  have hGone (n : ℕ) : G n ⟨D (x n) (hxW n) (u n), hDu n⟩ = 1 := by
    change g.inner (x n) (u n) ((D (x n) (hxW n)).symm (D (x n) (hxW n) (u n))) = 1
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (hu n).1
  have hGne (n : ℕ) : G n ≠ 0 := by
    intro h
    have heq := hGone n
    rw [h] at heq
    norm_num at heq
  let Fseq (n : ℕ) : K →L[ℝ] ℝ := ‖G n‖⁻¹ • G n
  have hFseq (n : ℕ) : Fseq n ∈ Metric.sphere (0 : K →L[ℝ] ℝ) 1 := by
    rw [Metric.mem_sphere]
    calc
      dist (Fseq n) 0 = ‖Fseq n‖ := dist_zero_right (Fseq n)
      _ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (E := K →L[ℝ] ℝ) (x := G n) (hGne n)
  let : FiniteDimensional ℝ (K →L[ℝ] ℝ) := ContinuousLinearMap.finiteDimensional
  let : ProperSpace (K →L[ℝ] ℝ) := FiniteDimensional.proper ℝ (K →L[ℝ] ℝ)
  obtain ⟨F, hF, σ, hσ, hFlim⟩ := (isCompact_sphere (0 : K →L[ℝ] ℝ) 1).tendsto_subseq hFseq
  have hFne : F ≠ 0 := by
    intro h
    simp [h] at hF
  have hFnonneg : ∀ v (hv : IsInnerDirection (I := I) g hEnorm C p v),
      0 ≤ F ⟨D p hpW v, hDp v hv⟩ := by
    intro v hv
    obtain ⟨t, V, ht, hVp, hVcont, hVinner⟩ := exists_inner_approximation hEnorm hC hv
    let z (n : ℕ) : K := Pj (D (x (σ n)) (hxW (σ n)) (V (x (σ n))))
    have hzlim : Tendsto z atTop (𝓝 (Pj (D p hpW (t • v)))) := by
      have hh := (continuousAt_coord_deriv Φ hVcont (hWsrc hpW)).tendsto
      have hval : mfderiv I 𝓘(ℝ, E) Φ p (V p) = D p hpW (t • v) := by
        rw [hVp]
        rfl
      rw [hval] at hh
      exact Pj.continuous.continuousAt.tendsto.comp (hh.comp (hxlim.comp hσ.tendsto_atTop))
    have hnonneg : ∀ᶠ n in atTop, 0 ≤ (Fseq (σ n)) (z n) := by
      filter_upwards [(hxlim.comp hσ.tendsto_atTop).eventually hVinner] with n hn
      have hinner : IsInnerDirection (I := I) g hEnorm C (x (σ n)) (V (x (σ n))) :=
        hn (hxC (σ n))
      have hmem : D (x (σ n)) (hxW (σ n)) (V (x (σ n))) ∈ K :=
        hKcone (x (σ n)) ⟨hxW (σ n), hxC (σ n)⟩ _ hinner
      dsimp only [z]
      rw [hπ _ hmem]
      have hpos : 0 < g.inner (x (σ n)) (u (σ n)) (V (x (σ n))) := by
        rw [g.symm]
        exact lt_of_not_ge (fun hle =>
          not_isInnerDirection_of_inner_nonpos g hEnorm hsec hC hopen hacute
            (hx (σ n)).2.1 (hu (σ n)) hle hinner)
      have heval : (Fseq (σ n))
          ⟨D (x (σ n)) (hxW (σ n)) (V (x (σ n))), hmem⟩ =
          ‖G (σ n)‖⁻¹ * g.inner (x (σ n)) (u (σ n)) (V (x (σ n))) := by
        change ‖G (σ n)‖⁻¹ *
          g.inner (x (σ n)) (u (σ n))
            ((D (x (σ n)) (hxW (σ n))).symm
              (D (x (σ n)) (hxW (σ n)) (V (x (σ n))))) = _
        rw [ContinuousLinearEquiv.symm_apply_apply]
      rw [heval]
      exact mul_nonneg (inv_nonneg.2 (G (σ n)).opNorm_nonneg) hpos.le
    have hevalcont : Continuous (fun z : (K →L[ℝ] ℝ) × K => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    have hle : 0 ≤ F (Pj (D p hpW (t • v))) :=
      ge_of_tendsto (hevalcont.continuousAt.tendsto.comp
        (hFlim.prodMk_nhds hzlim)) hnonneg
    rw [map_smul, map_smul, map_smul, smul_eq_mul] at hle
    rw [hπ _ (hDp v hv)] at hle
    exact nonneg_of_mul_nonneg_right hle ht
  let Fp : TangentSpace I p →L[ℝ] ℝ := F.comp (Pj.comp (D p hpW).toContinuousLinearMap)
  have hFp (v : TangentSpace I p) (hv : IsInnerDirection (I := I) g hEnorm C p v) :
      Fp v = F ⟨D p hpW v, hDp v hv⟩ := by
    change F (Pj (D p hpW v)) = _
    rw [hπ _ (hDp v hv)]
  have hFpnonneg (v : TangentSpace I p) (hv : IsInnerDirection (I := I) g hEnorm C p v) :
      0 ≤ Fp v := by rw [hFp v hv]; exact hFnonneg v hv
  obtain ⟨w, hw, hwpos⟩ := exists_inner_covector_pos hEnorm hC hconn hpC (D p hpW) K hKdim
    hDp F hFne hFnonneg
  rw [← hFp w hw] at hwpos
  refine ⟨Fp, ?_, ?_⟩
  · intro h
    simp [h] at hwpos
  · intro v hv
    by_contra hvpos
    have hvzero : Fp v = 0 := le_antisymm (le_of_not_gt hvpos) (hFpnonneg v hv)
    obtain ⟨ε, hεin, hεpos⟩ :=
      ((hopen p hp v w hv hw).and_eventually self_mem_nhdsWithin).exists
    have hbad := hFpnonneg (v - ε • w) hεin
    rw [map_sub, map_smul, smul_eq_mul, hvzero, zero_sub] at hbad
    exact (not_le_of_gt (mul_pos hεpos hwpos)) (neg_nonneg.1 hbad)

theorem exists_unit_strict_support_relBoundary
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    {p : M} (hp : p ∈ relBoundary I C) :
    ∃ u : TangentSpace I p, g.inner p u u = 1 ∧
      ∀ v, IsInnerDirection (I := I) g hEnorm C p v → 0 < g.inner p v u := by
  have hconn : IsPreconnected C :=
    (IsTotallyConvex.isPathConnected g hEnorm hC ⟨p, hp.1⟩).isConnected.isPreconnected
  obtain ⟨F, hFne, hFpos⟩ := exists_strict_support_covector hEnorm hsec hC hCclosed hconn hp
  let e := Tensor0SBundle.tangentFlatEquiv (I := I) g p
  let u := e.symm F.toLinearMap
  have heval (v : TangentSpace I p) : g.inner p u v = F v :=
    congrArg (fun f : Module.Dual ℝ (TangentSpace I p) => f v) (e.apply_symm_apply F.toLinearMap)
  have hune : u ≠ 0 := by
    intro h
    apply hFne
    ext v
    rw [← heval, h, map_zero]
  let r := Real.sqrt (g.inner p u u)
  have hr : 0 < r := Real.sqrt_pos.2 (g.pos p u hune)
  refine ⟨r⁻¹ • u, ?_, ?_⟩
  · rw [gInner_smul_self (I := I) g p r⁻¹ u,
      ← Real.sq_sqrt (gInner_self_nonneg (I := I) g p u), inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')]
  · intro v hv
    rw [(g.inner p v).map_smul, smul_eq_mul, g.symm, heval]
    exact mul_pos (inv_pos.2 hr) (hFpos v hv)

end DifferentialGeometry.Geometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/BoundarySupport.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/BusemannLevels.lean ======
section


set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Comparison.Toponogov

namespace DifferentialGeometry.Geometry.Topology

section Metric

variable {X : Type*} [MetricSpace X]

private def rayValues (p x : X) : Set ℝ :=
  {a | a = 0 ∨ ∃ c : ℝ≥0 → X, Isometry c ∧ c 0 = p ∧ busemann c x = a}

private theorem rayValues_nonempty (p x : X) : (rayValues p x).Nonempty := ⟨0, Or.inl rfl⟩

private theorem rayValues_le_dist (p x : X) : ∀ a ∈ rayValues p x, a ≤ dist x p := by
  rintro a (rfl | ⟨c, hc, hc0, rfl⟩)
  · exact dist_nonneg
  · simpa only [hc0] using (le_abs_self (busemann c x)).trans (abs_busemann_le hc x)

private theorem rayValues_bddAbove (p x : X) : BddAbove (rayValues p x) :=
  ⟨dist x p, rayValues_le_dist p x⟩

def rayExhaustion (p x : X) : ℝ := sSup (rayValues p x)


theorem rayExhaustion_nonneg (p x : X) : 0 ≤ rayExhaustion p x :=
  le_csSup (rayValues_bddAbove p x) (Or.inl rfl)


theorem rayExhaustion_le_dist (p x : X) : rayExhaustion p x ≤ dist x p :=
  csSup_le (rayValues_nonempty p x) (rayValues_le_dist p x)


theorem busemann_le_rayExhaustion {c : ℝ≥0 → X} (hc : Isometry c) {p : X} (hc0 : c 0 = p)
    (x : X) : busemann c x ≤ rayExhaustion p x :=
  le_csSup (rayValues_bddAbove p x) (Or.inr ⟨c, hc, hc0, rfl⟩)


@[simp] theorem rayExhaustion_self (p : X) : rayExhaustion p p = 0 :=
  le_antisymm (by simpa only [dist_self] using rayExhaustion_le_dist p p) (rayExhaustion_nonneg p p)


theorem rayExhaustion_le_iff {p x : X} {t : ℝ} (ht : 0 ≤ t) :
    rayExhaustion p x ≤ t ↔ x ∈ rayBusemannSublevel p t := by
  constructor
  · intro hx c hc hc0
    exact (busemann_le_rayExhaustion hc hc0 x).trans hx
  · intro hx
    apply csSup_le (rayValues_nonempty p x)
    rintro a (rfl | ⟨c, hc, hc0, rfl⟩)
    · exact ht
    · exact hx c hc hc0

private theorem rayExhaustion_le_add_dist (p x y : X) :
    rayExhaustion p x ≤ rayExhaustion p y + dist x y := by
  apply csSup_le (rayValues_nonempty p x)
  rintro a (rfl | ⟨c, hc, hc0, rfl⟩)
  · exact add_nonneg (rayExhaustion_nonneg p y) dist_nonneg
  · have hdist := (lipschitzWith_busemann hc).dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at hdist
    have hsub := (le_abs_self (busemann c x - busemann c y)).trans hdist
    have hbound := busemann_le_rayExhaustion hc hc0 y
    linarith only [hsub, hbound]

theorem lipschitzWith_rayExhaustion (p : X) : LipschitzWith 1 (rayExhaustion p) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  constructor
  · have h := rayExhaustion_le_add_dist p y x
    rw [dist_comm y x] at h
    linarith
  · exact sub_le_iff_le_add.2 (by simpa only [add_comm] using rayExhaustion_le_add_dist p x y)

end Metric

private theorem convex_strictly_above_of_one_lt {f : ℝ → ℝ}
    (hf : ConvexOn ℝ univ f) (hzero : f 0 = 0) (hone : 0 < f 1)
    {t : ℝ} (ht : 1 < t) : f 1 < f t := by
  have htpos : 0 < t := zero_lt_one.trans ht
  have hs := hf.secant_mono (mem_univ 0) (mem_univ 1) (mem_univ t)
    one_ne_zero htpos.ne' ht.le
  simp only [hzero, sub_zero, div_one] at hs
  have hmul : f 1 * t ≤ f t := (le_div_iff₀ htpos).1 hs
  exact (lt_mul_of_one_lt_right hone ht).trans_le hmul

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem convexOn_rayExhaustion_intrinsicGeodesic
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (p q : M) (v : TangentSpace I q) {D : Set ℝ} (hD : Convex ℝ D) :
    ConvexOn ℝ D (fun t => rayExhaustion p (intrinsicGeodesic (I := I) g hEnorm q v t)) := by
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb hab
  apply csSup_le (rayValues_nonempty p _)
  rintro z (rfl | ⟨c, hc, hc0, rfl⟩)
  · exact add_nonneg (smul_nonneg ha (rayExhaustion_nonneg p _))
      (smul_nonneg hb (rayExhaustion_nonneg p _))
  · exact ((convexOn_busemann_intrinsicGeodesic g hEnorm hsec hc q v hD).2 hx hy ha hb hab).trans
      (add_le_add (smul_le_smul_of_nonneg_left (busemann_le_rayExhaustion hc hc0 _) ha)
        (smul_le_smul_of_nonneg_left (busemann_le_rayExhaustion hc hc0 _) hb))

variable [T2Space (TangentBundle I M)]

theorem mem_relBoundary_rayExhaustion_level
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (p r : M) (hr : 0 < rayExhaustion p r) :
    r ∈ relBoundary I (rayBusemannSublevel p (rayExhaustion p r)) := by
  let C := rayBusemannSublevel p (rayExhaustion p r)
  have hconv : IsTotallyConvex (I := I) g C := isTotallyConvex_rayBusemannSublevel g hEnorm hsec p _
  refine ⟨(rayExhaustion_le_iff hr.le).1 le_rfl, ?_⟩
  intro hrN
  have hslice : IsEmbeddedSlice I (Module.finrank ℝ E) (maxSliceLocus I C) := by
    have h := isEmbeddedSlice_maxSliceLocus hEnorm hconv
    rwa [maxSliceDim_rayBusemannSublevel (I := I) p hr] at h
  have hopen : IsOpen (maxSliceLocus I C) := hslice.isOpen
  let γ := minJoin (I := I) g hEnorm p r
  have hcont : Continuous γ := minJoin_cont g hEnorm p r
  have hγone : γ 1 = r := minJoin_one g hEnorm p r
  have hnear : ∀ᶠ t in 𝓝 (1 : ℝ), γ t ∈ maxSliceLocus I C := by
    apply hcont.continuousAt
    rw [hγone]
    exact hopen.mem_nhds hrN
  have hnear' : ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ), γ t ∈ maxSliceLocus I C :=
    hnear.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, htN, ht⟩ := (hnear'.and self_mem_nhdsWithin).exists
  have hgrowth : rayExhaustion p (γ 1) < rayExhaustion p (γ t) :=
    convex_strictly_above_of_one_lt
      (convexOn_rayExhaustion_intrinsicGeodesic g hEnorm hsec p p
        (minimizingVec g hEnorm p r) convex_univ)
      (by simp) (show 0 < rayExhaustion p (γ 1) by rwa [hγone]) ht
  rw [hγone] at hgrowth
  exact (not_le_of_gt hgrowth) ((rayExhaustion_le_iff hr.le).2 (maxSliceLocus_subset htN))

theorem rayExhaustion_separator
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (p r : M) (hr : r ∉ rayBusemannSublevel p 1) :
    let C := rayBusemannSublevel p (rayExhaustion p r)
    IsCompact C ∧ IsTotallyConvex (I := I) g C ∧ r ∈ relBoundary I C ∧
      rayBusemannSublevel p 1 ⊆ maxSliceLocus I C := by
  have hlevel : 1 < rayExhaustion p r := lt_of_not_ge fun h => hr ((rayExhaustion_le_iff zero_le_one).1 h)
  have hpos := zero_lt_one.trans hlevel
  refine ⟨isCompact_rayBusemannSublevel g hEnorm hsec p _,
    isTotallyConvex_rayBusemannSublevel g hEnorm hsec p _,
    mem_relBoundary_rayExhaustion_level g hEnorm hsec p r hpos, ?_⟩
  intro x hx
  refine ⟨interior (rayBusemannSublevel p (rayExhaustion p r)),
    rayBusemannSublevel_subset_interior p hlevel hx, interior_subset, ?_⟩
  rw [maxSliceDim_rayBusemannSublevel (I := I) p hpos]
  exact IsEmbeddedSlice.of_isOpen isOpen_interior

end Geometry

end DifferentialGeometry.Geometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/BusemannLevels.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/GeodesicInterior.lean ======
section


set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow

namespace DifferentialGeometry.Geometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem intrinsicGeodesic_mem_maxSliceLocus_Ioc
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C)
    {p : M} (v : TangentSpace I p) {a b : ℝ} (hab : a ≤ b)
    (hmap : MapsTo (intrinsicGeodesic (I := I) g hEnorm p v) (Icc a b) C)
    (hb : intrinsicGeodesic (I := I) g hEnorm p v b ∈ maxSliceLocus I C) :
    MapsTo (intrinsicGeodesic (I := I) g hEnorm p v) (Ioc a b) (maxSliceLocus I C) := by
  rcases hab.eq_or_lt with rfl | hab
  · intro t ht
    exact (not_lt_of_ge ht.2 ht.1).elim
  let γ := intrinsicGeodesic (I := I) g hEnorm p v
  have hγ : Continuous γ := intrinsicGeodesic_continuous (I := I) g hEnorm p v
  let A : Set (Ioc a b) := {t | γ t ∈ maxSliceLocus I C}
  let γC : Ioc a b → C := fun t => ⟨γ t, hmap ⟨t.property.1.le, t.property.2⟩⟩
  have hγC : Continuous γC := (hγ.comp continuous_subtype_val).subtype_mk _
  have hAopen : IsOpen A := (isOpen_maxSliceLocus hEnorm hC).preimage hγC
  have hAcomp : IsOpen Aᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    change γ (s : ℝ) ∉ maxSliceLocus I C at hs
    have hsne : (s : ℝ) ≠ b := by
      intro hsb
      apply hs
      rw [hsb]
      exact hb
    have hsIoo : (s : ℝ) ∈ Ioo a b := ⟨s.property.1, lt_of_le_of_ne s.property.2 hsne⟩
    let r : Ioc a b → ℝ := fun u => 2 * (s : ℝ) - (u : ℝ)
    have hr : Continuous r := continuous_const.sub continuous_subtype_val
    have hrs : r s = (s : ℝ) := by dsimp only [r]; ring
    have hrmem : ∀ᶠ u in 𝓝 s, r u ∈ Ioo a b :=
      hr.continuousAt (isOpen_Ioo.mem_nhds (by rwa [hrs]))
    let B := standardDiagonalInverseBranch (I := I) g hEnorm (γ s)
    let pair : Ioc a b → M × M := fun u => (γ u, γ (r u))
    have hpairlim : Tendsto pair (𝓝 s) (𝓝 (γ s, γ s)) := by
      have hc : Continuous pair := (hγ.comp continuous_subtype_val).prodMk (hγ.comp hr)
      simpa only [ContinuousAt, pair, hrs] using (hc.continuousAt (x := s))
    have hpair := hpairlim.eventually (maxSliceLocus_pair hEnorm hC B)
    let times : Ioc a b → ℝ × ℝ := fun u => ((u : ℝ), r u)
    have htimes : Tendsto times (𝓝 s) (𝓝 ((s : ℝ), (s : ℝ))) := by
      have hc : Continuous times := continuous_subtype_val.prodMk hr
      simpa only [ContinuousAt, times, hrs] using (hc.continuousAt (x := s))
    have hchord := htimes.eventually (minJoin_intrinsicGeodesic_near v (s : ℝ) B)
    filter_upwards [hrmem, hpair, hchord] with u hru hpair hchord
    intro hu
    change γ (u : ℝ) ∈ maxSliceLocus I C at hu
    have hmid := hpair hu (hmap ⟨hru.1.le, hru.2.le⟩) (1 / 2 : ℝ)
      (by constructor <;> norm_num)
    rw [hchord (1 / 2 : ℝ)] at hmid
    have htime : (1 / 2 : ℝ) * ((u : ℝ) - r u) + r u = (s : ℝ) := by
      dsimp only [r]
      ring
    rw [htime] at hmid
    exact hs hmid
  have hAclosed : IsClosed A := isOpen_compl_iff.1 hAcomp
  let : PreconnectedSpace (Ioc a b) := Subtype.preconnectedSpace isPreconnected_Ioc
  have hAne : A.Nonempty := ⟨⟨b, ⟨hab, le_rfl⟩⟩, hb⟩
  have hAuniv : A = univ := IsClopen.eq_univ ⟨hAclosed, hAopen⟩ hAne
  intro t ht
  have hmem : (⟨t, ht⟩ : Ioc a b) ∈ A := by rw [hAuniv]; exact mem_univ _
  exact hmem

theorem isInnerDirection_of_intrinsicGeodesic_endpoint
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : IsTotallyConvex (I := I) g C) {p : M} (hp : p ∈ C)
    {v : TangentSpace I p} {l : ℝ} (hl : 0 < l)
    (hend : intrinsicGeodesic (I := I) g hEnorm p v l ∈ maxSliceLocus I C) :
    IsInnerDirection (I := I) g hEnorm C p v := by
  have hmap : MapsTo (intrinsicGeodesic (I := I) g hEnorm p v) (Icc 0 l) C :=
    hC hl.le ((intrinsicGeodesic_isGeodesic (I := I) g hEnorm p v).isGeodesicOn _)
      (intrinsicGeodesic_continuous (I := I) g hEnorm p v).continuousOn
      (by simpa only [intrinsicGeodesic_zero] using hp) (maxSliceLocus_subset hend)
  have hprop := intrinsicGeodesic_mem_maxSliceLocus_Ioc hEnorm hC v hl.le hmap hend
  rw [isInnerDirection_iff]
  filter_upwards [Ioo_mem_nhdsGT hl] with t ht
  exact hprop ⟨ht.1, ht.2.le⟩

end DifferentialGeometry.Geometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/GeodesicInterior.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/ShavingChain.lean ======
section


set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Topology

section Sequence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M]


def shavingSequence (C : Set M) : ℕ → Set M
  | 0 => C
  | n + 1 => deepest I (shavingSequence C n)


@[simp] theorem shavingSequence_zero (C : Set M) : shavingSequence I C 0 = C := rfl


@[simp] theorem shavingSequence_succ (C : Set M) (n : ℕ) :
    shavingSequence I C (n + 1) = deepest I (shavingSequence I C n) := rfl


theorem shavingSequence_deepest (C : Set M) (n : ℕ) :
    shavingSequence I (deepest I C) n = shavingSequence I C (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [shavingSequence_succ, ih]


theorem shavingSequence_succ_subset (C : Set M) (n : ℕ) :
    shavingSequence I C (n + 1) ⊆ shavingSequence I C n := deepest_subset


theorem shavingSequence_antitone (C : Set M) : Antitone (shavingSequence I C) :=
  antitone_nat_of_succ_le (shavingSequence_succ_subset I C)


theorem shavingSequence_subset (C : Set M) (n : ℕ) : shavingSequence I C n ⊆ C :=
  shavingSequence_antitone I C (Nat.zero_le n)

variable {I}


theorem deepest_eq_self_of_relBoundary_eq_empty {C : Set M}
    (hne : C.Nonempty) (hB : relBoundary I C = ∅) : deepest I C = C := by
  have hmax : boundaryDistanceMax I C = 0 := by
    unfold boundaryDistanceMax
    simp only [hB, Metric.infDist_empty]
    have himage : (fun _ : M => (0 : ℝ)) '' C = {0} := by
      ext a
      constructor
      · rintro ⟨x, hx, rfl⟩
        rfl
      · intro ha
        obtain ⟨x, hx⟩ := hne
        exact ⟨x, hx, ha.symm⟩
    rw [himage, csSup_singleton]
  ext x
  simp only [mem_deepest_iff, hmax, hB, Metric.infDist_empty, le_refl, and_true]


theorem exists_shavingSequence_exit {C : Set M} {r : M} (hr : r ∈ C)
    {n : ℕ} (hn : r ∉ shavingSequence I C n) :
    ∃ k < n, r ∈ shavingSequence I C k ∧ r ∉ deepest I (shavingSequence I C k) := by
  induction n with
  | zero => exact (hn hr).elim
  | succ n ih =>
    by_cases hmem : r ∈ shavingSequence I C n
    · exact ⟨n, Nat.lt_succ_self n, hmem, hn⟩
    · obtain ⟨k, hk, hkin, hkout⟩ := ih hmem
      exact ⟨k, hk.trans (Nat.lt_succ_self n), hkin, hkout⟩


def shavingSuperlevel (C : Set M) (t : ℝ) : Set M :=
  {z ∈ C | t ≤ Metric.infDist z (relBoundary I C)}

end Sequence

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [ConnectedSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
theorem shavingSequence_spec {g : SmoothRiemannianMetric I M}
    (hconc : ShavingConcavity (I := I) g) {C : Set M}
    (hCcomp : IsCompact C) (hCne : C.Nonempty) (hCconv : IsTotallyConvex (I := I) g C)
    (n : ℕ) : IsCompact (shavingSequence I C n) ∧ (shavingSequence I C n).Nonempty ∧
      IsTotallyConvex (I := I) g (shavingSequence I C n) := by
  induction n with
  | zero => exact ⟨hCcomp, hCne, hCconv⟩
  | succ n ih =>
    rw [shavingSequence_succ]
    refine ⟨isCompact_deepest ih.1, deepest_nonempty ih.1 ih.2.1, ?_⟩
    rcases eq_empty_or_nonempty (relBoundary I (shavingSequence I C n)) with hB | hB
    · rw [deepest_eq_self_of_relBoundary_eq_empty ih.2.1 hB]
      exact ih.2.2
    · exact hconc.isTotallyConvex_deepest ih.1 ih.2.1 ih.2.2 hB

theorem exists_shavingSequence_terminal (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) (hconc : ShavingConcavity (I := I) g)
    {C : Set M} (hCcomp : IsCompact C) (hCne : C.Nonempty)
    (hCconv : IsTotallyConvex (I := I) g C) :
    ∃ n ≤ maxSliceDim I C, relBoundary I (shavingSequence I C n) = ∅ := by
  suffices H : ∀ d : ℕ, ∀ D : Set M, maxSliceDim I D = d → IsCompact D → D.Nonempty →
      IsTotallyConvex (I := I) g D →
      ∃ n ≤ d, relBoundary I (shavingSequence I D n) = ∅ by
    exact H _ C rfl hCcomp hCne hCconv
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro D hdim hcomp hne hconv
    rcases eq_empty_or_nonempty (relBoundary I D) with hB | hB
    · exact ⟨0, Nat.zero_le d, hB⟩
    obtain ⟨_, hDne, hDcomp, hDconv, hlt⟩ :=
      exists_deepest_of_shavingConcavity g hEnorm hconc hcomp hne hconv hB
    obtain ⟨n, hn, hterm⟩ := ih (maxSliceDim I (deepest I D)) (by rwa [hdim] at hlt)
      (deepest I D) rfl hDcomp hDne hDconv
    refine ⟨n + 1, Nat.succ_le_of_lt (hn.trans_lt (by rwa [hdim] at hlt)), ?_⟩
    rwa [shavingSequence_deepest] at hterm

theorem deepest_subset_maxSliceLocus (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) {C : Set M}
    (hCconv : IsTotallyConvex (I := I) g C) (hCcomp : IsCompact C)
    (hCne : C.Nonempty) (hBne : (relBoundary I C).Nonempty) :
    deepest I C ⊆ maxSliceLocus I C := by
  intro x hx
  by_contra hxN
  have hzero := Metric.infDist_zero_of_mem (show x ∈ relBoundary I C from ⟨hx.1, hxN⟩)
  have hpos := boundaryDistanceMax_pos g hEnorm hCconv hCcomp hCne hBne
  exact (not_le_of_gt hpos) (by simpa only [hzero] using hx.2)

theorem shavingSuperlevel_dim_and_deepest (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) {C : Set M}
    (hCconv : IsTotallyConvex (I := I) g C) (hCcomp : IsCompact C)
    (hCne : C.Nonempty) (hBne : (relBoundary I C).Nonempty)
    {t : ℝ} (ht : t < boundaryDistanceMax I C) :
    maxSliceDim I (shavingSuperlevel (I := I) C t) = maxSliceDim I C ∧
      deepest I C ⊆ maxSliceLocus I (shavingSuperlevel (I := I) C t) := by
  let O : Set M := {x | t < Metric.infDist x (relBoundary I C)}
  have hO : IsOpen O := isOpen_lt continuous_const (Metric.continuous_infDist_pt _)
  let N := maxSliceLocus I C ∩ O
  have hN : IsEmbeddedSlice I (maxSliceDim I C) N :=
    (isEmbeddedSlice_maxSliceLocus hEnorm hCconv).inter_open hO
  have hdeepN : deepest I C ⊆ N := by
    intro x hx
    refine ⟨deepest_subset_maxSliceLocus g hEnorm hCconv hCcomp hCne hBne hx, ?_⟩
    exact ht.trans_le hx.2
  have hNsub : N ⊆ shavingSuperlevel (I := I) C t := by
    rintro x ⟨hxN, hxO⟩
    exact ⟨maxSliceLocus_subset hxN, hxO.le⟩
  have hdim : maxSliceDim I (shavingSuperlevel (I := I) C t) = maxSliceDim I C := by
    apply le_antisymm (maxSliceDim_mono (I := I) (C := shavingSuperlevel (I := I) C t) (D := C)
      (fun _ hx => hx.1))
    exact le_maxSliceDim (I := I)
      ⟨N, (deepest_nonempty hCcomp hCne).mono hdeepN, hNsub, hN⟩
  refine ⟨hdim, ?_⟩
  intro x hx
  exact ⟨N, hdeepN hx, hNsub, by rwa [hdim]⟩

theorem mem_relBoundary_shavingSuperlevel (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) {C : Set M}
    (hCconv : IsTotallyConvex (I := I) g C) (hCcomp : IsCompact C)
    (hCne : C.Nonempty) (hBne : (relBoundary I C).Nonempty)
    {r : M} (hr : r ∈ C) (hrout : r ∉ deepest I C) :
    r ∈ relBoundary I (shavingSuperlevel (I := I) C (Metric.infDist r (relBoundary I C))) := by
  let t := Metric.infDist r (relBoundary I C)
  have htmax : t < boundaryDistanceMax I C := by
    by_contra h
    exact hrout ⟨hr, le_of_not_gt h⟩
  have hdim := (shavingSuperlevel_dim_and_deepest g hEnorm hCconv hCcomp hCne hBne htmax).1
  rcases eq_or_lt_of_le (Metric.infDist_nonneg : 0 ≤ t) with ht0 | htpos
  · have hzero : t = 0 := ht0.symm
    have heq : shavingSuperlevel (I := I) C t = C := by
      ext x
      simp only [shavingSuperlevel, hzero, mem_ofPred_eq, Metric.infDist_nonneg, and_true]
    rw [heq]
    exact ((isClosed_relBoundary hEnorm hCconv hCcomp.isClosed).mem_iff_infDist_zero hBne).2 hzero
  · refine ⟨⟨hr, le_rfl⟩, ?_⟩
    rintro ⟨N, hrN, hNsub, hN⟩
    have hNC : N ⊆ C := fun x hx => (hNsub hx).1
    have hNmax : IsEmbeddedSlice I (maxSliceDim I C) N := by rwa [hdim] at hN
    obtain ⟨U, hU, hrU, hUCN⟩ := maxSlice_eq_near hEnorm hCconv hNmax hNC hrN
    obtain ⟨y, hyU, hylt⟩ := exists_mem_isOpen_infDist_lt g hEnorm hCconv hCcomp hBne hr htpos hU hrU
    have hyN : y ∈ U ∩ N := by rwa [← hUCN]
    exact (not_le_of_gt hylt) (hNsub hyN.2).2

theorem shavingSuperlevel_separator (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) (hconc : ShavingConcavity (I := I) g)
    {C : Set M} (hCcomp : IsCompact C) (hCne : C.Nonempty)
    (hCconv : IsTotallyConvex (I := I) g C) {r : M} (hr : r ∈ C)
    (hrout : r ∉ deepest I C) :
    let D := shavingSuperlevel (I := I) C (Metric.infDist r (relBoundary I C))
    IsCompact D ∧ IsTotallyConvex (I := I) g D ∧ r ∈ relBoundary I D ∧
      deepest I C ⊆ maxSliceLocus I D := by
  have hBne : (relBoundary I C).Nonempty := by
    rcases eq_empty_or_nonempty (relBoundary I C) with hB | hB
    · exact (hrout (by rwa [deepest_eq_self_of_relBoundary_eq_empty hCne hB])).elim
    · exact hB
  have htmax : Metric.infDist r (relBoundary I C) < boundaryDistanceMax I C := by
    by_contra h
    exact hrout ⟨hr, le_of_not_gt h⟩
  refine ⟨?_, hconc C hCcomp hCne hCconv hBne _,
    mem_relBoundary_shavingSuperlevel g hEnorm hCconv hCcomp hCne hBne hr hrout,
    (shavingSuperlevel_dim_and_deepest g hEnorm hCconv hCcomp hCne hBne htmax).2⟩
  exact hCcomp.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt _))

theorem shavingSequence_separator (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) (hconc : ShavingConcavity (I := I) g)
    {C : Set M} (hCcomp : IsCompact C) (hCne : C.Nonempty)
    (hCconv : IsTotallyConvex (I := I) g C) {r : M} (hr : r ∈ C)
    {n : ℕ} (hrout : r ∉ shavingSequence I C n) :
    ∃ k < n,
      let D := shavingSuperlevel (I := I) (shavingSequence I C k)
        (Metric.infDist r (relBoundary I (shavingSequence I C k)))
      IsCompact D ∧ IsTotallyConvex (I := I) g D ∧ r ∈ relBoundary I D ∧
        shavingSequence I C n ⊆ maxSliceLocus I D := by
  obtain ⟨k, hkn, hrk, hrkout⟩ := exists_shavingSequence_exit hr hrout
  have hk := shavingSequence_spec hconc hCcomp hCne hCconv k
  obtain ⟨hcomp, hconv, hrB, hdeep⟩ :=
    shavingSuperlevel_separator g hEnorm hconc hk.1 hk.2.1 hk.2.2 hrk hrkout
  exact ⟨k, hkn, hcomp, hconv, hrB,
    (shavingSequence_antitone I C (Nat.succ_le_of_lt hkn)).trans hdeep⟩

theorem exists_soul_shavingSequence [NoncompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (p : M) :
    ∃ n ≤ Module.finrank ℝ E,
      let S := shavingSequence I (rayBusemannSublevel p 1) n
      S.Nonempty ∧ IsCompact S ∧ IsTotallyConvex (I := I) g S ∧
        relBoundary I S = ∅ ∧ maxSliceDim I S < Module.finrank ℝ E := by
  let C := rayBusemannSublevel p 1
  have hcomp : IsCompact C := isCompact_rayBusemannSublevel g hEnorm hsec p 1
  have hne : C.Nonempty := ⟨p, self_mem_rayBusemannSublevel p zero_le_one⟩
  have hconv : IsTotallyConvex (I := I) g C := isTotallyConvex_rayBusemannSublevel g hEnorm hsec p 1
  have hconc := shavingConcavity_of_sec_nonneg' g hEnorm hsec
  obtain ⟨n, hn, hterm⟩ := exists_shavingSequence_terminal g hEnorm hconc hcomp hne hconv
  have hBne : (relBoundary I C).Nonempty := relBoundary_rayBusemannSublevel_nonempty g hEnorm hsec p one_pos
  have hnpos : 1 ≤ n := by
    apply Nat.one_le_iff_ne_zero.2
    intro hnzero
    subst n
    exact hBne.ne_empty hterm
  have hspec := shavingSequence_spec hconc hcomp hne hconv n
  have hdim : maxSliceDim I C = Module.finrank ℝ E := maxSliceDim_rayBusemannSublevel p one_pos
  refine ⟨n, by rwa [hdim] at hn, hspec.2.1, hspec.1, hspec.2.2, hterm, ?_⟩
  have hlt := (maxSliceDim_mono (I := I) (shavingSequence_antitone I C hnpos)).trans_lt
    (maxSliceDim_deepest_lt g hEnorm hconv hcomp hne hBne)
  simpa only [shavingSequence_zero, hdim] using hlt

end Geometry

end DifferentialGeometry.Geometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/ShavingChain.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/Separators.lean ======
section


set_option autoImplicit false
noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem exists_soul_set_with_convex_separators [NoncompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (p : M) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ IsTotallyConvex (I := I) g S ∧
      relBoundary I S = ∅ ∧ maxSliceDim I S < Module.finrank ℝ E ∧
      ∀ r ∉ S, ∃ C : Set M, IsCompact C ∧ IsPreconnected C ∧
        IsTotallyConvex (I := I) g C ∧ r ∈ relBoundary I C ∧ S ⊆ maxSliceLocus I C := by
  obtain ⟨n, _, hSne, hScomp, hSconv, hSB, hSdim⟩ := exists_soul_shavingSequence g hEnorm hsec p
  let S := shavingSequence I (rayBusemannSublevel p 1) n
  refine ⟨S, hSne, hScomp, hSconv, hSB, hSdim, ?_⟩
  intro r hr
  have hsep : ∃ C : Set M, IsCompact C ∧ IsTotallyConvex (I := I) g C ∧
      r ∈ relBoundary I C ∧ S ⊆ maxSliceLocus I C := by
    by_cases hrC : r ∈ rayBusemannSublevel p 1
    · obtain ⟨k, _, hcomp, hconv, hrB, hSN⟩ := shavingSequence_separator g hEnorm
        (shavingConcavity_of_sec_nonneg' g hEnorm hsec)
        (isCompact_rayBusemannSublevel g hEnorm hsec p 1)
        ⟨p, self_mem_rayBusemannSublevel p zero_le_one⟩
        (isTotallyConvex_rayBusemannSublevel g hEnorm hsec p 1) hrC hr
      exact ⟨_, hcomp, hconv, hrB, hSN⟩
    · obtain ⟨hcomp, hconv, hrB, hcore⟩ := rayExhaustion_separator g hEnorm hsec p r hrC
      exact ⟨_, hcomp, hconv, hrB, (shavingSequence_subset I _ n).trans hcore⟩
  obtain ⟨C, hcomp, hconv, hrB, hSN⟩ := hsep
  exact ⟨C, hcomp,
    (IsTotallyConvex.isPathConnected g hEnorm hconv ⟨r, relBoundary_subset hrB⟩).isConnected.isPreconnected,
    hconv, hrB, hSN⟩

end DifferentialGeometry.Geometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/Separators.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/NoncriticalDistance.lean ======
section


set_option autoImplicit false
noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

def minimizingDirectionsTo (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (S : Set M) (q : M) : Set (TangentSpace I q) :=
  {u | g.inner q u u = 1 ∧ intrinsicGeodesic g hEnorm q u (Metric.infDist q S) ∈ S}

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
theorem minimizingDirectionsTo_nonempty
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {S : Set M} (hSne : S.Nonempty) (hS : IsCompact S) {q : M} (hq : q ∉ S) :
    (minimizingDirectionsTo g hEnorm S q).Nonempty := by
  have hd : 0 < Metric.infDist q S := (hS.isClosed.notMem_iff_infDist_pos hSne).1 hq
  obtain ⟨s, hs, hdist⟩ := hS.exists_infDist_eq_dist hSne q
  obtain ⟨u, hu, hend⟩ := soul_unit_minimizing_initial g hEnorm q s (hdist ▸ hd)
  refine ⟨u, hu, ?_⟩
  rw [hdist, hend]
  exact hs

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
theorem isCompact_minimizingDirectionsTo
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {S : Set M} (hS : IsClosed S) (q : M) :
    IsCompact (minimizingDirectionsTo g hEnorm S q) := by
  have hc : Continuous (fun u : TangentSpace I q =>
      intrinsicGeodesic g hEnorm q u (Metric.infDist q S)) := by
    have hexp : Continuous (fun u : TangentSpace I q =>
        expMapIntrinsic g hEnorm q (Metric.infDist q S • u)) :=
      (expMapIntrinsic_continuous g hEnorm q).comp
        (continuous_const.smul continuous_id :
          Continuous (fun u : TangentSpace I q => Metric.infDist q S • u))
    simpa only [expMapIntrinsic_def, intrinsicGeodesic_smul] using hexp
  exact (gUnitSphere_isCompact g q).inter_right (hS.preimage hc)

theorem exists_unit_outward_infDist_of_separator
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {S : Set M} (hSne : S.Nonempty) (hS : IsClosed S) {q : M} (hq : q ∉ S)
    {C : Set M} (hCclosed : IsClosed C)
    (hC : IsTotallyConvex g C) (hqB : q ∈ relBoundary I C)
    (hSN : S ⊆ maxSliceLocus I C) :
    ∃ v : TangentSpace I q, g.inner q v v = 1 ∧
      ∀ u ∈ minimizingDirectionsTo g hEnorm S q, g.inner q v u < 0 := by
  have hd : 0 < Metric.infDist q S := (hS.notMem_iff_infDist_pos hSne).1 hq
  obtain ⟨w, hw, hwu⟩ := exists_unit_strict_support_relBoundary hEnorm hsec hC hCclosed hqB
  refine ⟨-w, ?_, ?_⟩
  · simpa only [map_neg, neg_apply, neg_neg] using hw
  · intro u hu
    have hinner := isInnerDirection_of_intrinsicGeodesic_endpoint hEnorm hC
      (relBoundary_subset hqB) hd (hSN hu.2)
    have hpos := hwu u hinner
    rw [map_neg, neg_apply, g.symm]
    exact neg_neg_of_pos hpos

theorem exists_soul_set_with_outward_directions [NoncompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (p : M) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ IsTotallyConvex g S ∧
      relBoundary I S = ∅ ∧ maxSliceDim I S < Module.finrank ℝ E ∧
      ∀ q ∉ S, ∃ v : TangentSpace I q, g.inner q v v = 1 ∧
        ∀ u ∈ minimizingDirectionsTo g hEnorm S q, g.inner q v u < 0 := by
  obtain ⟨S, hSne, hScomp, hSconv, hSB, hSdim, hsep⟩ :=
    exists_soul_set_with_convex_separators g hEnorm hsec p
  refine ⟨S, hSne, hScomp, hSconv, hSB, hSdim, ?_⟩
  intro q hq
  obtain ⟨C, hCcomp, _, hC, hqB, hSN⟩ := hsep q hq
  exact exists_unit_outward_infDist_of_separator hEnorm hsec hSne hScomp.isClosed hq
    hCcomp.isClosed hC hqB hSN

theorem exists_soul_set_with_smooth_outward_fields [NoncompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (p : M) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ IsTotallyConvex g S ∧
      relBoundary I S = ∅ ∧ maxSliceDim I S < Module.finrank ℝ E ∧
      ∀ a b : ℝ, 0 < a → a < b → ∃ X : Cₛ^∞⟮I; E, TangentSpace I⟯,
        (∀ q, g.inner q (X q) (X q) < 4) ∧
        (∀ q, Metric.infDist q S ≤ a → X q = 0) ∧
        ∀ q, b ≤ Metric.infDist q S → ∀ u ∈ minimizingDirectionsTo g hEnorm S q,
          g.inner q (X q) u < 0 := by
  obtain ⟨S, hSne, hScomp, hSconv, hSB, hSdim, hout⟩ :=
    exists_soul_set_with_outward_directions g hEnorm hsec p
  refine ⟨S, hSne, hScomp, hSconv, hSB, hSdim, ?_⟩
  intro a b ha hab
  obtain ⟨X, hbound, hzero, hneg⟩ := exists_smooth_outward_field_infDist g hEnorm hScomp.isClosed hab
    (by
      intro q hq
      have hqS : q ∉ S := (hScomp.isClosed.notMem_iff_infDist_pos hSne).2
        (ha.trans (hab.trans_le hq))
      obtain ⟨v, hv, hvu⟩ := hout q hqS
      exact ⟨v, hv, fun u hu hend => hvu u ⟨hu, hend⟩⟩)
  exact ⟨X, hbound, hzero, fun q hq u hu => hneg q hq u hu.1 hu.2⟩

end DifferentialGeometry.Geometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/NoncriticalDistance.lean ======
