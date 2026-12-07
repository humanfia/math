-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Distance/LocalSmoothness.lean, DifferentialGeometry/Geometry/Comparison/Distance/Eikonal.lean, DifferentialGeometry/Geometry/Comparison/Distance/LocalSegmentSmoothness.lean, DifferentialGeometry/Geometry/Metric/Distance/Differential.lean, DifferentialGeometry/Geometry/Metric/ConeRadius.lean, DifferentialGeometry/Geometry/Metric/ConeRadialCurve.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.VectorBundle.Riemannian
import Submission.DG.Geometry.Exponential.BranchEnergyBounds
import Submission.DG.Geometry.Exponential.DiagonalExponential.LocalInverse
import Submission.DG.Geometry.Comparison.DistanceHessianLocal
import Submission.DG.Topology.Manifold.ZeroDimensional
import Submission.DG.Bundle.FiberBundleHausdorff
import Submission.DG.Geometry.Comparison.Busemann.Ray.BusemannDifferentiability
import Submission.DG.Geometry.Comparison.Distance.SegmentSmoothness
import Submission.DG.Geometry.Geodesic.Minimizing.TriangleEquality
import Submission.DG.Geometry.Metric.Distance.LocalCompletion
import Submission.DG.Geometry.Metric.Distance.Finiteness
import Submission.DG.Geometry.Comparison.Distance.EndpointRate
import Submission.DG.Topology.Manifold.CurveExtension
import Submission.DG.Analysis.Calculus.Derivative.Curve
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Order.Real
import Submission.DG.Geometry.Metric.ConeDistance
import Submission.DG.Geometry.Operator.Scalar.Calculus
import Submission.DG.Geometry.Geodesic.Minimizing.MetricSegmentRegularity
import Submission.DG.Geometry.Comparison.HopfRinow.GeodesicSpeedBound

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Distance/LocalSmoothness.lean ======
section


noncomputable section
open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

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

private theorem diagonalInverseBranch_eventually_branchEnergy_eq_half_dist_sq
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm (I := I) g}
    {p : M} (B : DiagonalInverseBranch (I := I) g hEnorm p) :
    ∀ᶠ yz : M × M in 𝓝 (p, p), (yz ∈ B.dom) ∧
      branchEnergy g (B.fixed yz.1) yz.2 = (1 / 2 : ℝ) * (riemannianEDist I yz.1 yz.2).toReal ^ 2 := by
  obtain ⟨A, hA, r, hr, hsource⟩ := branch_source_tube B
  have hdist : {yz : M × M | edist yz.1 yz.2 < ENNReal.ofReal r} ∈ 𝓝 (p, p) :=
    (isOpen_lt (continuous_fst.edist continuous_snd) continuous_const).mem_nhds
      (by simpa using ENNReal.ofReal_pos.mpr hr)
  filter_upwards [continuous_fst.continuousAt hA, hdist] with yz hyA hyd
  have hyd' : riemannianEDist I yz.1 yz.2 < ENNReal.ofReal r := by
    rwa [← IsRiemannianManifold.out (I := I)]
  have hfin : riemannianEDist I yz.1 yz.2 ≠ ⊤ := ne_top_of_lt hyd'
  have hydreal : (riemannianEDist I yz.1 yz.2).toReal < r := by
    simpa only [ENNReal.toReal_ofReal hr.le] using
      (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hyd'
  obtain ⟨v, hvexp, hvlen⟩ := minExp_of_ne_top (I := I) g hEnorm yz.1 yz.2 hfin
  have hvdist : Real.sqrt (g.inner yz.1 v v) = (riemannianEDist I yz.1 yz.2).toReal := by
    exact hvlen
  have hvsource : (⟨yz.1, v⟩ : TangentBundle I M) ∈ B.hom.source :=
    hsource yz.1 hyA v (hvdist.trans_lt hydreal)
  have hvfixed : tangentSpaceModelContinuousLinearEquiv (I := I) yz.1 v ∈
      (B.fixed yz.1).hom.source := by
    change (⟨yz.1, v⟩ : TangentBundle I M) ∈ B.hom.source
    exact hvsource
  have henergy : branchEnergy g (B.fixed yz.1) yz.2 =
      (1 / 2 : ℝ) * g.inner yz.1 v v := by
    rw [← hvexp]
    exact branchEnergy_exp (B.fixed yz.1) hvfixed
  have htarget : yz ∈ B.dom := by
    have hh := B.hom.map_source hvsource
    have heq : B.hom (⟨yz.1, v⟩ : TangentBundle I M) = yz := by
      exact (B.hom_eq hvsource).trans (by simp only [diagExp, hvexp, Prod.mk.eta])
    exact heq ▸ hh
  have hsq : (riemannianEDist I yz.1 yz.2).toReal ^ 2 = g.inner yz.1 v v := by
    rw [← hvdist]
    exact Real.sq_sqrt (metric_inner_self_nonneg g yz.1 v)
  exact ⟨htarget, henergy.trans (congrArg (fun a : ℝ => (1 / 2 : ℝ) * a) hsq.symm)⟩

private theorem exists_open_contMDiff_riemannianEDist_sq_of_complete
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (x : M) :
    ∃ U : Set (M × M), IsOpen U ∧ (x, x) ∈ U ∧
      ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun yz : M × M => (riemannianEDist I yz.1 yz.2).toReal ^ 2) U := by
  let B := standardDiagonalInverseBranch (I := I) g hEnorm x
  have hnear := diagonalInverseBranch_eventually_branchEnergy_eq_half_dist_sq B
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp hnear
  have hUB : U ⊆ B.dom := fun yz hyz => (hUsub hyz).1
  have he : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun yz : M × M => 2 * branchEnergy g (B.fixed yz.1) yz.2) U :=
    contMDiffOn_const.mul (B.contMDiffOn_branchEnergy_fixed.mono hUB)
  refine ⟨U, hU, hxU, he.congr ?_⟩
  intro yz hyz
  rw [(hUsub hyz).2]
  ring

end DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_riemannianMetricComplete_local_distance_eq
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ (g' : SmoothRiemannianMetric I M) (U : Set M),
      RiemannianMetricComplete g' ∧ IsOpen U ∧ p ∈ U ∧
      (∀ x ∈ U, g'.inner x = g.inner x) ∧
      ∀ x ∈ U, ∀ y ∈ U, riemannianEDistOf g' x y = riemannianEDistOf g x y ∧
        riemannianEDistOf g x y ≠ ⊤ := by
  obtain ⟨g', W, hcomplete, hW, hpW, heq, hle⟩ :=
    exists_riemannianMetricComplete_eqOn_of_isCompact g (isCompact_singleton (x := p))
  have hpW' : p ∈ W := hpW (mem_singleton p)
  let : IsManifold I 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  have hlocal : ∃ V : Set M, IsOpen V ∧ p ∈ V ∧
      ∀ x ∈ V, ∀ y ∈ V, g'.inner x = g.inner x ∧
        riemannianEDistOf g' x y = riemannianEDistOf g x y ∧
        riemannianEDistOf g x y ≠ ⊤ := by
    let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    obtain ⟨ε, hε, hεW⟩ := EMetric.mem_nhds_iff.mp (hW.mem_nhds hpW')
    obtain ⟨R, hR, hR0, hRε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    have hRpos : 0 < R := ENNReal.ofReal_pos.mp hR0
    refine ⟨Metric.eball p (ENNReal.ofReal (R / 4)), Metric.isOpen_eball,
      Metric.mem_eball_self (ENNReal.ofReal_pos.mpr (by positivity)), ?_⟩
    intro x hx y hy
    have hxp : edist x p < ENNReal.ofReal (R / 4) := hx
    have hyp : edist y p < ENNReal.ofReal (R / 4) := hy
    have hxy : edist x y < ENNReal.ofReal (R / 2) := by
      calc
        edist x y ≤ edist x p + edist p y := edist_triangle _ _ _
        _ < ENNReal.ofReal (R / 4) + ENNReal.ofReal (R / 4) :=
          ENNReal.add_lt_add hxp (by simpa only [edist_comm p y] using hyp)
        _ = ENNReal.ofReal (R / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
    have hball : {z : M | riemannianEDistOf g x z ≤ ENNReal.ofReal (R / 2)} ⊆ W := by
      intro z hz
      apply hεW
      change edist z p < ε
      have hxz : edist x z ≤ ENNReal.ofReal (R / 2) := hz
      calc
        edist z p ≤ edist z x + edist x p := edist_triangle _ _ _
        _ ≤ ENNReal.ofReal (R / 2) + ENNReal.ofReal (R / 4) :=
          add_le_add (by simpa only [edist_comm z x] using hxz) hxp.le
        _ ≤ ENNReal.ofReal R := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        _ < ε := hRε
    have hxW : x ∈ W := hball (by
      change riemannianEDistOf g x x ≤ _
      rw [riemannianEDistOf_self]
      exact bot_le)
    exact ⟨heq x hxW, riemannianEDistOf_eq_of_eqOn_ball g g' hball heq hle hxy,
      ne_top_of_lt hxy⟩
  obtain ⟨V, hV, hpV, hdV⟩ := hlocal
  exact ⟨g', V, hcomplete, hV, hpV, fun x hx => (hdV x hx x hx).1,
    fun x hx y hy => (hdV x hx y hy).2⟩

private theorem exists_open_contMDiff_riemannianEDistOf_sq_of_nonzero_finrank
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun yz : M × M => (riemannianEDistOf g yz.1 yz.2).toReal ^ 2) (U ×ˢ U) := by
  obtain ⟨g', V, hcomplete, hV, hpV, _heq, hdV⟩ :=
    exists_riemannianMetricComplete_local_distance_eq g p
  let : IsManifold I 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g'.inner, g'.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) g' :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g' x v
  obtain ⟨Z, hZ, hpZ, hdZ⟩ := exists_open_contMDiff_riemannianEDist_sq_of_complete g' hEnorm p
  obtain ⟨A, B, hA, hpA, hB, hpB, hAB⟩ := mem_nhds_prod_iff'.mp (hZ.mem_nhds hpZ)
  let U : Set M := (A ∩ B) ∩ V
  have hUZ : U ×ˢ U ⊆ Z := fun yz hyz => hAB ⟨hyz.1.1.1, hyz.2.1.2⟩
  refine ⟨U, (hA.inter hB).inter hV, ⟨⟨hpA, hpB⟩, hpV⟩, (hdZ.mono hUZ).congr ?_⟩
  intro yz hyz
  rw [← riemannianEDistOf_eq_riemannianEDist g' hEnorm, (hdV yz.1 hyz.1.2 yz.2 hyz.2.2).1]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_open_contMDiff_riemannianEDistOf_sq
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun yz : M × M => (riemannianEDistOf g yz.1 yz.2).toReal ^ 2) (U ×ˢ U) := by
  by_cases hdim : Module.finrank ℝ E = 0
  · let : DiscreteTopology M := DifferentialGeometry.discrete_topology_of_finrank_eq_zero I hdim
    exact ⟨univ, isOpen_univ, mem_univ p, contMDiff_of_discreteTopology.contMDiffOn⟩
  · let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    exact exists_open_contMDiff_riemannianEDistOf_sq_of_nonzero_finrank g p

end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Distance/LocalSmoothness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Distance/Eikonal.lean ======
section



noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation (curveVelocity)
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Comparison.Toponogov

namespace DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private theorem gradient_dist_of_minimizing_exp
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (q : M) (v : TangentSpace I q) (hv : 0 < g.inner q v v)
    (hmin : Real.sqrt (g.inner q v v) =
      (riemannianEDist I q (intrinsicGeodesic (I := I) g hEnorm q v 1)).toReal)
    (hd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => (riemannianEDist I q y).toReal)
      (intrinsicGeodesic (I := I) g hEnorm q v 1)) :
    gradientFun (I := I) g (fun y => (riemannianEDist I q y).toReal)
        (intrinsicGeodesic (I := I) g hEnorm q v 1) =
      (Real.sqrt (g.inner q v v))⁻¹ •
        curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm q v) 1 := by
  obtain ⟨rho, hrho, hcontact, hbound, hgrad⟩ :=
    smooth_distance_upper_support_of_minimizing_exp (I := I) g hEnorm q v hv
      hmin
  have heq := DifferentialGeometry.Geometry.Topology.gradientFun_eq_of_differentiable_lower_support (I := I) g
    (hrho.mdifferentiableAt (by simp)) hd
    (hmin.symm.trans hcontact.symm)
    hbound
  exact heq.symm.trans hgrad

private theorem gradient_riemannianEDist_normSq_eq_one_of_complete
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (q x : M) (hqx : q ≠ x) (hfin : riemannianEDist I q x ≠ ⊤)
    (hd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => (riemannianEDist I q y).toReal) x) :
    g.inner x (gradientFun (I := I) g (fun y => (riemannianEDist I q y).toReal) x)
      (gradientFun (I := I) g (fun y => (riemannianEDist I q y).toReal) x) = 1 := by
  obtain ⟨v, hexp, hlen⟩ :=
    hopf_rinow_expMapIntrinsic_surjective_minimizing_of_ne_top (I := I) g hEnorm q x hfin
  have hpos : 0 < (riemannianEDist I q x).toReal := ENNReal.toReal_pos (by
    rw [← IsRiemannianManifold.out (I := I)]
    exact fun hz => hqx (edist_eq_zero.mp hz)) hfin
  have hv : 0 < g.inner q v v := Real.sqrt_pos.mp (hlen.symm ▸ hpos)
  have hend : intrinsicGeodesic (I := I) g hEnorm q v 1 = x := hexp
  have hmin : Real.sqrt (g.inner q v v) =
      (riemannianEDist I q (intrinsicGeodesic (I := I) g hEnorm q v 1)).toReal := by
    rw [hend]
    exact hlen
  rw [← hend] at hd ⊢
  rw [gradient_dist_of_minimizing_exp (I := I) g hEnorm q v hv hmin hd,
    gInner_smul_self (I := I) g]
  have hspeed : g.inner (intrinsicGeodesic (I := I) g hEnorm q v 1)
      (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm q v) 1)
      (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm q v) 1) =
        g.inner q v v := intrinsicGeodesic_speedSq_eq (I := I) g hEnorm q v 1
  rw [hspeed]
  simp only [inv_pow, Real.sq_sqrt hv.le]
  exact inv_mul_cancel₀ hv.ne'

end DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private theorem exists_open_gradient_riemannianEDistOf_normSq_eq_one_of_nonzero_finrank
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, ∀ x ∈ U, q ≠ x →
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => (riemannianEDistOf g q y).toReal) x →
      g.inner x (gradientFun g (fun y => (riemannianEDistOf g q y).toReal) x)
        (gradientFun g (fun y => (riemannianEDistOf g q y).toReal) x) = 1 := by
  obtain ⟨g', U, hcomplete, hU, hpU, heq, hdU⟩ :=
    exists_riemannianMetricComplete_local_distance_eq g p
  refine ⟨U, hU, hpU, ?_⟩
  intro q hq x hx hqx hd
  let : IsManifold I 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g'.inner, g'.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) g' :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g' x v
  have hfun : (fun y => (riemannianEDist I q y).toReal) =ᶠ[𝓝 x]
      (fun y => (riemannianEDistOf g q y).toReal) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [← riemannianEDistOf_eq_riemannianEDist g' hEnorm, (hdU q hq y hy).1]
  have hfin : riemannianEDist I q x ≠ ⊤ := by
    rw [← riemannianEDistOf_eq_riemannianEDist g' hEnorm, (hdU q hq x hx).1]
    exact (hdU q hq x hx).2
  have hd' : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => (riemannianEDist I q y).toReal) x :=
    hd.congr_of_eventuallyEq hfun
  have hgrad : gradientFun g' (fun y => (riemannianEDist I q y).toReal) x =
      gradientFun g (fun y => (riemannianEDistOf g q y).toReal) x := by
    rw [gradientFun_congr_metric g g' _ (heq x hx)]
    apply SmoothRiemannianMetric.eq_of_inner_eq_gen g
    intro w
    rw [inner_gradientFun, inner_gradientFun, mvfderiv_real_eq_mfderiv,
      mvfderiv_real_eq_mfderiv, hfun.mfderiv_eq]
    rfl
  have h := gradient_riemannianEDist_normSq_eq_one_of_complete g' hEnorm q x hqx hfin hd'
  rw [hgrad, heq x hx] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_open_gradient_riemannianEDistOf_normSq_eq_one
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, ∀ x ∈ U, q ≠ x →
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => (riemannianEDistOf g q y).toReal) x →
      g.inner x (gradientFun g (fun y => (riemannianEDistOf g q y).toReal) x)
        (gradientFun g (fun y => (riemannianEDistOf g q y).toReal) x) = 1 := by
  by_cases hdim : Module.finrank ℝ E = 0
  · let : DiscreteTopology M := DifferentialGeometry.discrete_topology_of_finrank_eq_zero I hdim
    refine ⟨{p}, isOpen_discrete _, mem_singleton p, ?_⟩
    intro q hq x hx hqx _
    exact (hqx ((mem_singleton_iff.mp hq).trans (mem_singleton_iff.mp hx).symm)).elim
  · let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    exact exists_open_gradient_riemannianEDistOf_normSq_eq_one_of_nonzero_finrank g p

end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Distance/Eikonal.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Distance/LocalSegmentSmoothness.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem exists_contMDiffAt_dist_of_metric_segment
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (f : ℝ → M) {R : ℝ} (hR : 0 < R)
    (hdist : ∀ s ∈ Icc 0 R, ∀ v ∈ Icc 0 R, dist (f s) (f v) = |s - v|) :
    ∃ δ : ℝ, 0 < δ ∧ δ < R ∧ ∀ s ∈ Ioo 0 δ,
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => dist x (f s)) (f 0) := by
  classical
  let d : M → M → ℝ := dist
  have hd_nonneg (x y : M) : 0 ≤ d x y := dist_nonneg
  let : PathConnectedSpace M := by
    refine ⟨⟨f 0⟩, fun x y => ?_⟩
    by_contra h
    have hp : IsEmpty (Path x y) := not_nonempty_iff.mp h
    have hinf : riemannianEDistOf g x y = ⊤ := by
      rw [edistOf_iInf]
      exact le_antisymm le_top (le_iInf fun γ => (hp.false γ).elim)
    rw [← hmetric] at hinf
    exact edist_ne_top x y hinf
  obtain ⟨g', r, U, hr, hcomplete, _, _, _, _, hlocal⟩ :=
    exists_riemannianMetricComplete_eqOn_ball g hmetric (f 0)
  let B : Set M := Metric.ball (f 0) r
  have hB : B ∈ 𝓝 (f 0) := Metric.ball_mem_nhds _ hr
  have hball (s : ℝ) (hs : s ∈ Icc 0 R) (hsr : s < r) : f s ∈ B := by
    change dist (f s) (f 0) < r
    rw [hdist s hs 0 ⟨le_rfl, hR.le⟩, sub_zero, abs_of_nonneg hs.1]
    exact hsr
  let : IsManifold I 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g'.inner, g'.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let em : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : MetricSpace M := @EMetricSpace.toMetricSpace M em
    (fun x y => (Manifold.riemannianEDist_lt_top (I := I) x y).ne)
  let : CompleteSpace M := hcomplete.complete
  let : IsRiemannianManifold I M := ⟨fun x y => rfl⟩
  have hEnorm : IsMetricNorm (I := I) g' :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g' x v
  have hd (x y : M) (hx : x ∈ B) (hy : y ∈ B) : dist x y = d x y := by
    change (riemannianEDistOf g' x y).toReal = d x y
    rw [hlocal x hx y hy, ENNReal.toReal_ofReal (hd_nonneg x y)]
  let L := min (min R r) (expDiffeoRadius g' hEnorm (f 0)) / 2
  have hL : 0 < L := half_pos (lt_min (lt_min hR hr) (expDiffeoRadius_pos g' hEnorm (f 0)))
  have hLR : L < R := (half_lt_self
    (lt_min (lt_min hR hr) (expDiffeoRadius_pos g' hEnorm (f 0)))).trans_le
      ((min_le_left _ _).trans (min_le_left _ _))
  have hLr : L < r := (half_lt_self
    (lt_min (lt_min hR hr) (expDiffeoRadius_pos g' hEnorm (f 0)))).trans_le
      ((min_le_left _ _).trans (min_le_right _ _))
  have hLe : L < expDiffeoRadius g' hEnorm (f 0) := (half_lt_self
    (lt_min (lt_min hR hr) (expDiffeoRadius_pos g' hEnorm (f 0)))).trans_le (min_le_right _ _)
  have hparam (s : Icc (0 : ℝ) L) : (s : ℝ) ∈ Icc 0 R :=
    ⟨s.property.1, s.property.2.trans hLR.le⟩
  have hfb (s : Icc (0 : ℝ) L) : f s ∈ B :=
    hball s (hparam s) (s.property.2.trans_lt hLr)
  obtain ⟨v, hv, hsegment⟩ := exists_intrinsicGeodesic_eq_short_metric_segment g' hEnorm hL
    (fun s => f s) hLe (by
      intro s t
      rw [← IsRiemannianManifold.out (I := I), edist_dist, hd _ _ (hfb s) (hfb t)]
      rw [show d (f s) (f t) = |(s : ℝ) - t| from hdist s (hparam s) t (hparam t)])
  refine ⟨L / 2, half_pos hL, (half_lt_self hL).trans hLR, ?_⟩
  intro s hs
  have hsp : 0 < s := hs.1
  have hsL : s ≤ L := by linarith [hs.2]
  have h2sL : 2 * s ≤ L := by linarith [hs.2]
  have hsB := hfb ⟨s, hs.1.le, hsL⟩
  have hsEq := hsegment ⟨s, hs.1.le, hsL⟩
  have h2sEq := hsegment ⟨2 * s, by positivity, h2sL⟩
  obtain ⟨V, hV, hpV, hVsm⟩ := exists_open_smooth_dist_of_minimizing_intrinsic_segment
    g' hEnorm (f 0) v hv s hs.1 (by
      rw [← h2sEq, hd _ _ (hfb ⟨0, le_rfl, hL.le⟩) (hfb ⟨2 * s, by positivity, h2sL⟩)]
      change d (f 0) (f (2 * s)) = 2 * s
      rw [show d (f 0) (f (2 * s)) = |0 - 2 * s| from
        hdist 0 ⟨le_rfl, hR.le⟩ (2 * s) ⟨by positivity, h2sL.trans hLR.le⟩]
      simp only [zero_sub, abs_neg, abs_of_pos (by positivity : 0 < 2 * s)])
  have hat := hVsm.contMDiffAt (hV.mem_nhds hpV)
  rw [← hsEq] at hat
  apply hat.congr_of_eventuallyEq
  filter_upwards [hB] with x hx
  exact (hd x (f s) hx hsB).symm

end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Distance/LocalSegmentSmoothness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Distance/Differential.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space (TangentBundle I M)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem abs_mvfderiv_le_of_eventually_riemannian_distance_bound
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (p : M) (C : ℝ)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p)
    (hbound : ∀ᶠ x in 𝓝 p, |f x - f p| ≤ C * (riemannianEDistOf g x p).toReal)
    (v : TangentSpace I p) :
    |mvfderiv (I := I) f p v| ≤ C * Real.sqrt (g.inner p v v) := by
  obtain ⟨γ, hγ, _, hvel⟩ := exists_contMDiff_curve_with_velocity_range_subset
    (I := I) (x := p) BoundarylessManifold.isInteriorPoint v (U := univ) univ_mem
  have hγ0 : γ 0 = p := congrArg (fun z : TangentBundle I M => z.proj) hvel
  have hnorm : g.inner (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 1)
      (mfderiv 𝓘(ℝ, ℝ) I γ 0 1) = g.inner p v v :=
    congrArg (fun z : TangentBundle I M => g.inner z.proj z.snd z.snd) hvel
  have hv : (mfderiv 𝓘(ℝ, ℝ) I γ 0 1 : E) = (v : E) :=
    congrArg (fun z : TangentBundle I M => (z.snd : E)) hvel
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 := hγ.contMDiffAt.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0)
  have hcomp := hasDerivAt_comp_mfderiv_along I f γ 0 (by rwa [hγ0]) hγd
  change HasDerivAt (fun t => f (γ t)) (mvfderiv (I := I) f (γ 0)
    (mfderiv 𝓘(ℝ, ℝ) I γ 0 1)) 0 at hcomp
  rw [hv, hγ0] at hcomp
  have hleft : Tendsto (fun t : ℝ => |(f (γ t) - f p) / t|)
      (𝓝[>] 0) (𝓝 |mvfderiv (I := I) f p v|) := by
    have h := hcomp.tendsto_slope_zero_right.abs
    simpa only [zero_add, hγ0, smul_eq_mul, div_eq_inv_mul] using h
  have hright : Tendsto (fun t : ℝ => C * ((riemannianEDistOf g (γ t) p).toReal / t))
      (𝓝[>] 0) (𝓝 (C * Real.sqrt (g.inner p v v))) := by
    have h := (riemannianEDistOf_div_tendsto_speed g γ 0 hγd).const_mul C
    erw [hnorm] at h
    simpa only [zero_add, hγ0] using h
  apply le_of_tendsto_of_tendsto hleft hright
  have hγt : Tendsto γ (𝓝 0) (𝓝 p) := by
    simpa only [hγ0] using hγ.continuous.tendsto 0
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |f (γ t) - f p| ≤ C * (riemannianEDistOf g (γ t) p).toReal :=
    nhdsWithin_le_nhds (hγt.eventually hbound)
  filter_upwards [hb, self_mem_nhdsWithin] with t ht htpos
  rw [abs_div, abs_of_pos (show 0 < t from htpos)]
  calc
    _ ≤ (C * (riemannianEDistOf g (γ t) p).toReal) / t :=
      div_le_div_of_nonneg_right ht htpos.le
    _ = _ := mul_div_assoc _ _ _

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [NeZero (Module.finrank ℝ F)]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
  [IsManifold J ∞ N] [T2Space (TangentBundle J N)]

theorem inner_mfderiv_eq_mul_of_eventually_riemannian_distance_eq
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (p : M) (c : ℝ) (hf : MDifferentiableAt I J f p)
    (hdist : ∀ᶠ x in 𝓝 p, (riemannianEDistOf h (f x) (f p)).toReal =
      c * (riemannianEDistOf g x p).toReal)
    (v w : TangentSpace I p) :
    h.inner (f p) (mfderiv I J f p v) (mfderiv I J f p w) = c ^ 2 * g.inner p v w := by
  have hnorm (u : TangentSpace I p) :
      h.inner (f p) (mfderiv I J f p u) (mfderiv I J f p u) = c ^ 2 * g.inner p u u := by
    obtain ⟨γ, hγ, _, hvel⟩ := exists_contMDiff_curve_with_velocity_range_subset
      (I := I) (x := p) BoundarylessManifold.isInteriorPoint u (U := univ) univ_mem
    have hγ0 : γ 0 = p := congrArg (fun z : TangentBundle I M => z.proj) hvel
    have hu : (mfderiv 𝓘(ℝ, ℝ) I γ 0 1 : E) = (u : E) :=
      congrArg (fun z : TangentBundle I M => (z.snd : E)) hvel
    have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 :=
      hγ.contMDiffAt.mdifferentiableAt (by decide)
    have hfd : MDifferentiableAt I J f (γ 0) := by rwa [hγ0]
    have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ) J (f ∘ γ) 0 := hfd.comp 0 hγd
    have hsource := riemannianEDistOf_div_tendsto_speed g γ 0 hγd
    have htarget := riemannianEDistOf_div_tendsto_speed h (f ∘ γ) 0 hcomp
    have hs : g.inner (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ 0 1) = g.inner p u u :=
      congrArg (fun z : TangentBundle I M => g.inner z.proj z.snd z.snd) hvel
    have ht : h.inner ((f ∘ γ) 0) (mfderiv 𝓘(ℝ, ℝ) J (f ∘ γ) 0 1)
        (mfderiv 𝓘(ℝ, ℝ) J (f ∘ γ) 0 1) =
        h.inner (f p) (mfderiv I J f p u) (mfderiv I J f p u) := by
      rw [mfderiv_comp 0 hfd hγd]
      simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
      rw [hu, hγ0]
      rfl
    erw [hs] at hsource
    erw [ht] at htarget
    have heq : (fun t : ℝ => (riemannianEDistOf h ((f ∘ γ) (0 + t)) ((f ∘ γ) 0)).toReal / t)
        =ᶠ[𝓝[>] 0] (fun t => c * ((riemannianEDistOf g (γ (0 + t)) (γ 0)).toReal / t)) := by
      have hγt : Tendsto γ (𝓝 0) (𝓝 p) := by simpa only [hγ0] using hγ.continuous.tendsto 0
      filter_upwards [nhdsWithin_le_nhds (hγt.eventually hdist)] with t ht
      simpa only [Function.comp_apply, zero_add, hγ0, mul_div_assoc] using
        congrArg (fun a : ℝ => a / t) ht
    have hsqrt := tendsto_nhds_unique htarget ((hsource.const_mul c).congr' heq.symm)
    have hsquares := congrArg (fun a : ℝ => a ^ 2) hsqrt
    rw [mul_pow, Real.sq_sqrt (metric_inner_self_nonneg g p u),
      Real.sq_sqrt (metric_inner_self_nonneg h (f p) (mfderiv I J f p u))] at hsquares
    exact hsquares
  have hv := hnorm v
  have hw := hnorm w
  have hadd := hnorm (v + w)
  simp only [map_add, add_apply] at hadd
  rw [g.symm p w v, h.symm (f p) (mfderiv I J f p w) (mfderiv I J f p v)] at hadd
  nlinarith only [hv, hw, hadd]

end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Distance/Differential.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ConeRadius.lean ======
section


section

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian

private theorem exists_radial_anchor
    {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph M (ℝ × Y)) {x : M} (hx : x ∈ e.source)
    {V : Set M} (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ b : ℝ, (e x).1 < b ∧
      ∃ p : M, p ∈ V ∩ e.source ∧ e p = (b, (e x).2) := by
  have hmem : e '' (V ∩ e.source) ∈ 𝓝 (e x) :=
    e.image_mem_nhds hx ((hV.inter e.open_source).mem_nhds ⟨hxV, hx⟩)
  have hline : ContinuousAt (fun b : ℝ => (b, (e x).2)) (e x).1 :=
    continuousAt_id.prodMk continuousAt_const
  have hpre : (fun b : ℝ => (b, (e x).2)) ⁻¹' (e '' (V ∩ e.source)) ∈
      𝓝 (e x).1 := hline.preimage_mem_nhds hmem
  obtain ⟨c, hrc, hc⟩ := exists_Ico_subset_of_mem_nhds hpre (exists_gt (e x).1)
  obtain ⟨b, hrb, hbc⟩ := exists_between hrc
  obtain ⟨p, hp, hep⟩ := hc ⟨hrb.le, hbc⟩
  exact ⟨b, hrb, p, hp, hep⟩

variable {E H M Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PseudoMetricSpace Y]

theorem contMDiffOn_radius_of_riemannianEDistOf_cone
    (g : SmoothRiemannianMetric I M) (e : OpenPartialHomeomorph M (ℝ × Y))
    (hpos : ∀ x ∈ e.source, 0 < (e x).1)
    (hdist : ∀ x ∈ e.source, ∀ y ∈ e.source,
      (riemannianEDistOf g x y).toReal = Metric.coneDistance (e x) (e y)) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => (e x).1) e.source := by
  intro p hp
  obtain ⟨U, hU, hpU, hsmooth⟩ :=
    exists_open_contMDiff_riemannianEDistOf_sq g p
  obtain ⟨b, hab, p1, hp1, hep1⟩ := exists_radial_anchor e hp hU hpU
  have hsq (z : M) (hz : z ∈ U) :
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => (riemannianEDistOf g y z).toReal ^ 2) p := by
    exact (hsmooth.contMDiffAt ((hU.prod hU).mem_nhds ⟨hpU, hz⟩)).comp p
      (contMDiffAt_id.prodMk contMDiffAt_const)
  have hrad : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => (e y).1 ^ 2) p := by
    have hc : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y => (b * (riemannianEDistOf g y p).toReal ^ 2 -
          (e p).1 * (riemannianEDistOf g y p1).toReal ^ 2) / (b - (e p).1) + (e p).1 * b) p :=
      ((contMDiffAt_const.mul (hsq p hpU)).sub
        (contMDiffAt_const.mul (hsq p1 hp1.1))).div_const (b - (e p).1)
          |>.add contMDiffAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hp] with y hy
    rw [riemannianEDistOf_comm g y p, hdist p hp y hy,
      hdist y hy p1 hp1.2, hep1]
    rw [Metric.coneDistance_comm (e y) (b, (e p).2)]
    simpa only [add_comm] using
      (Metric.coneDistance_recover_radius_sq (hpos p hp).le
        ((hpos p hp).trans hab).le hab.ne (e p).2 (hpos y hy).le)
  have hroot := (Real.contDiffAt_sqrt (sq_pos_of_pos (hpos p hp)).ne').contMDiffAt.comp p hrad
  apply (hroot.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [e.open_source.mem_nhds hp] with y hy
  exact (Real.sqrt_sq (hpos y hy).le).symm


theorem gradient_radius_normSq_eq_one_of_riemannianEDistOf_cone
    (g : SmoothRiemannianMetric I M) (e : OpenPartialHomeomorph M (ℝ × Y))
    (hpos : ∀ x ∈ e.source, 0 < (e x).1)
    (hdist : ∀ x ∈ e.source, ∀ y ∈ e.source,
      (riemannianEDistOf g x y).toReal = Metric.coneDistance (e x) (e y))
    {p : M} (hp : p ∈ e.source) :
    g.inner p (Geometry.Operator.gradientFun g (fun y => (e y).1) p)
      (Geometry.Operator.gradientFun g (fun y => (e y).1) p) = 1 := by
  let r : M → ℝ := fun y => (e y).1
  have hr : MDifferentiableAt I 𝓘(ℝ, ℝ) r p :=
    ((contMDiffOn_radius_of_riemannianEDistOf_cone g e hpos hdist p hp).contMDiffAt
      (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  obtain ⟨U, hU, hpU, hsquared⟩ :=
    exists_open_contMDiff_riemannianEDistOf_sq g p
  obtain ⟨V, hV, hpV, heikonal⟩ :=
    exists_open_gradient_riemannianEDistOf_normSq_eq_one g p
  obtain ⟨b, hab, p1, hp1, hep1⟩ := exists_radial_anchor e hp (hU.inter hV) ⟨hpU, hpV⟩
  have hb : 0 < b := (hpos p hp).trans hab
  have hne : p ≠ p1 := by
    intro heq
    have hf := congrArg Prod.fst hep1
    rw [← heq] at hf
    exact hab.ne hf
  have hbase : (riemannianEDistOf g p p1).toReal = b - (e p).1 := by
    rw [hdist p hp p1 hp1.2, hep1, Metric.coneDistance]
    simp only [dist_self, min_eq_right Real.pi_pos.le, Real.cos_zero, mul_one]
    rw [show (e p).1 ^ 2 + b ^ 2 - 2 * (e p).1 * b = (b - (e p).1) ^ 2 by ring,
      Real.sqrt_sq (sub_pos.mpr hab).le]
  have hdSq : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y => (riemannianEDistOf g y p1).toReal ^ 2) p :=
    (hsquared.contMDiffAt ((hU.prod hU).mem_nhds ⟨hpU, hp1.1.1⟩)).comp p
      (contMDiffAt_id.prodMk contMDiffAt_const)
  have hd : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => (riemannianEDistOf g y p1).toReal) p := by
    have hpositive : 0 < (riemannianEDistOf g p p1).toReal := hbase ▸ sub_pos.mpr hab
    have h := (Real.contDiffAt_sqrt (sq_pos_of_pos hpositive).ne').contMDiffAt.comp p hdSq
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y =>
      (Real.sqrt_sq ENNReal.toReal_nonneg).symm)).mdifferentiableAt (by simp)
  have hsupport : ∀ᶠ y in 𝓝 p, b - (riemannianEDistOf g y p1).toReal ≤ r y := by
    filter_upwards [e.open_source.mem_nhds hp] with y hy
    have h : b - (e y).1 ≤ Metric.coneDistance (e y) (b, (e p).2) :=
      (le_abs_self (b - (e y).1)).trans (by
        simpa only [abs_sub_comm] using
          (Metric.abs_radius_sub_le_coneDistance (hpos y hy).le hb.le
            (x := e y) (y := (b, (e p).2))))
    rw [← hep1, ← hdist y hy p1 hp1.2] at h
    change b - (riemannianEDistOf g y p1).toReal ≤ (e y).1
    linarith
  have hgrad := Geometry.Topology.gradientFun_eq_of_differentiable_lower_support
    g hr (mdifferentiableAt_const.sub hd)
    (show b - (riemannianEDistOf g p p1).toReal = r p by rw [hbase]; dsimp [r]; ring) hsupport
  rw [hgrad]
  change g.inner p (Geometry.Operator.gradientFun g
    (fun y => b - (riemannianEDistOf g y p1).toReal) p)
    (Geometry.Operator.gradientFun g (fun y => b - (riemannianEDistOf g y p1).toReal) p) = 1
  rw [Geometry.Operator.gradientFun_sub g (f := fun _ => b) mdifferentiableAt_const hd,
    Geometry.Operator.gradientFun_const, zero_sub]
  simp only [map_neg, neg_apply, neg_neg]
  have h := heikonal p1 hp1.1.2 p hpV hne.symm
    (by simpa only [riemannianEDistOf_comm g p1] using hd)
  simpa only [riemannianEDistOf_comm g p1] using h

end DifferentialGeometry.Geometry.Riemannian

end

end

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  {Y : Type*} [PseudoMetricSpace Y]

omit [SigmaCompactSpace M] in
private theorem exists_radial_interval (e : OpenPartialHomeomorph M (ℝ × Y))
    {p : M} (hp : p ∈ e.source) :
    ∃ R : ℝ, 0 < R ∧ ∀ s ∈ Icc (-R) R, ((e p).1 + s, (e p).2) ∈ e.target := by
  have htarget : ∀ᶠ t : ℝ in 𝓝 0, ((e p).1 + t, (e p).2) ∈ e.target := by
    have hcont : Continuous (fun t : ℝ => ((e p).1 + t, (e p).2)) := by fun_prop
    have h0 : ((e p).1 + 0, (e p).2) ∈ e.target := by
      simpa only [add_zero] using e.map_source hp
    exact hcont.continuousAt (e.open_target.mem_nhds h0)
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp htarget
  refine ⟨R / 2, half_pos hR, fun s hs => ?_⟩
  apply hball
  change dist s 0 < R
  rw [Real.dist_eq, sub_zero]
  exact (abs_le.mpr hs).trans_lt (half_lt_self hR)

omit [NeZero (Module.finrank ℝ E)] in
theorem contMDiffOn_radius_of_coneDistance
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (e : OpenPartialHomeomorph M (ℝ × Y))
    (hpositive : ∀ z ∈ e.target, 0 < z.1)
    (hdist : ∀ x ∈ e.source, ∀ y ∈ e.source,
      dist x y = Metric.coneDistance (e x) (e y)) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => (e x).1) e.source := by
  apply contMDiffOn_radius_of_riemannianEDistOf_cone g e
    (fun x hx => hpositive (e x) (e.map_source hx))
  intro x hx y hy
  simpa only [← hmetric, edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hdist x hx y hy


private theorem radial_curve_calibration
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (e : OpenPartialHomeomorph M (ℝ × Y))
    (hpositive : ∀ z ∈ e.target, 0 < z.1)
    (hdist : ∀ x ∈ e.source, ∀ y ∈ e.source,
      dist x y = Metric.coneDistance (e x) (e y))
    {p : M} (hp : p ∈ e.source) :
    let f : ℝ → M := fun s => e.symm ((e p).1 + s, (e p).2)
    let v : E := mfderiv 𝓘(ℝ, ℝ) I f 0 1
    ContMDiffAt 𝓘(ℝ, ℝ) I ∞ f 0 ∧ Geodesic.HasGeodesicEquationAt g f 0 ∧
      g.inner p v v = 1 ∧ mvfderiv (I := I) (fun x => (e x).1) p v = 1 := by
  let r := (e p).1
  let u := (e p).2
  let f : ℝ → M := fun s => e.symm (r + s, u)
  let ρ : M → ℝ := fun x => (e x).1
  obtain ⟨R, hR, hradial⟩ := exists_radial_interval e hp
  have hfmem (s : ℝ) (hs : s ∈ Icc (-R) R) : f s ∈ e.source :=
    e.map_target (hradial s hs)
  have hfeq (s : ℝ) (hs : s ∈ Icc (-R) R) : e (f s) = (r + s, u) :=
    e.right_inv (hradial s hs)
  have hf0 : f 0 = p := by
    dsimp only [f]
    rw [add_zero]
    exact e.left_inv hp
  have hfdist : ∀ s ∈ Icc (-R) R, ∀ v ∈ Icc (-R) R,
      dist (f s) (f v) = |s - v| := by
    intro s hs v hv
    rw [hdist _ (hfmem s hs) _ (hfmem v hv), hfeq s hs, hfeq v hv,
      Metric.coneDistance_same_direction]
    congr 1
    ring
  have hreg := contMDiffAt_and_geodesicEquationAt_of_metric_segment g hmetric f 0
    hR (by simpa only [zero_add] using hfdist)
  have hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ p :=
    ((contMDiffOn_radius_of_coneDistance g hmetric e hpositive hdist).contMDiffAt
      (e.open_source.mem_nhds hp)).mdifferentiableAt (by decide)
  let v : TangentSpace I p := (mfderiv 𝓘(ℝ, ℝ) I f 0 1 : E)
  have hv : g.inner p v v = 1 := by
    have hh := hreg.2.2
    change g.inner (f 0) (v : E) (v : E) = 1 at hh
    rwa [hf0] at hh
  have heq : (fun s => ρ (f s)) =ᶠ[𝓝 0] fun s => r + s := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hR] with s hs
    have hm : s ∈ Icc (-R) R := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      exact ⟨(abs_lt.mp hs).1.le, (abs_lt.mp hs).2.le⟩
    exact congrArg Prod.fst (hfeq s hm)
  have hcomp := hasDerivAt_comp_mfderiv_along I ρ f 0
    (by simpa only [hf0] using hρ) (hreg.1.mdifferentiableAt (by decide))
  change HasDerivAt (fun s => ρ (f s)) (mvfderiv (I := I) ρ (f 0) (v : E)) 0 at hcomp
  rw [hf0] at hcomp
  have hrate : mvfderiv (I := I) ρ p v = 1 :=
    hcomp.unique (((hasDerivAt_id (0 : ℝ)).const_add r).congr_of_eventuallyEq heq)
  exact ⟨hreg.1, hreg.2.1, hv, hrate⟩

theorem gradient_radius_eq_radial_velocity_of_coneDistance
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (e : OpenPartialHomeomorph M (ℝ × Y))
    (hpositive : ∀ z ∈ e.target, 0 < z.1)
    (hdist : ∀ x ∈ e.source, ∀ y ∈ e.source,
      dist x y = Metric.coneDistance (e x) (e y))
    {p : M} (hp : p ∈ e.source) :
    (gradientFun g (fun x => (e x).1) p : E) =
      (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => e.symm ((e p).1 + s, (e p).2)) 0 1 : E) := by
  let ρ : M → ℝ := fun x => (e x).1
  let v : TangentSpace I p :=
    (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => e.symm ((e p).1 + s, (e p).2)) 0 1 : E)
  have hcal := radial_curve_calibration g hmetric e hpositive hdist hp
  have hv : g.inner p v v = 1 := hcal.2.2.1
  have hrate : mvfderiv (I := I) ρ p v = 1 := hcal.2.2.2
  have hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ p :=
    ((contMDiffOn_radius_of_coneDistance g hmetric e hpositive hdist).contMDiffAt
      (e.open_source.mem_nhds hp)).mdifferentiableAt (by decide)
  have hlip : ∀ᶠ x in 𝓝 p, |ρ x - ρ p| ≤
      1 * (riemannianEDistOf g x p).toReal := by
    filter_upwards [e.open_source.mem_nhds hp] with x hx
    have h := Metric.abs_radius_sub_le_coneDistance
      (hpositive (e x) (e.map_source hx)).le (hpositive (e p) (e.map_source hp)).le
    rw [← hdist x hx p hp] at h
    simpa only [one_mul, ← hmetric, edist_dist, ENNReal.toReal_ofReal dist_nonneg] using h
  let G : TangentSpace I p := gradientFun g ρ p
  have hGv : g.inner p G v = 1 := (inner_gradientFun g ρ p v).trans hrate
  have hvG : g.inner p v G = 1 := (g.symm p v G).trans hGv
  have hGGnn : 0 ≤ g.inner p G G := metric_inner_self_nonneg g p G
  have hGG : g.inner p G G ≤ 1 := by
    have h := abs_mvfderiv_le_of_eventually_riemannian_distance_bound g ρ p 1 hρ hlip G
    rw [← inner_gradientFun g ρ p G, abs_of_nonneg hGGnn, one_mul] at h
    have hs := Real.sq_sqrt hGGnn
    have hm := mul_self_le_mul_self hGGnn h
    nlinarith only [h, hs, hm, Real.sqrt_nonneg (g.inner p G G)]
  have hsmall : g.inner p (G - v) (G - v) ≤ 0 := by
    simp only [map_sub, sub_apply, hGv, hvG, hv]
    linarith only [hGG]
  have hzero : G - v = 0 := by
    by_contra hne
    exact (not_lt_of_ge hsmall) (g.pos p (G - v) hne)
  exact sub_eq_zero.mp hzero

theorem mfderiv_radius_ne_zero_of_coneDistance
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (e : OpenPartialHomeomorph M (ℝ × Y))
    (hpositive : ∀ z ∈ e.target, 0 < z.1)
    (hdist : ∀ x ∈ e.source, ∀ y ∈ e.source,
      dist x y = Metric.coneDistance (e x) (e y))
    {p : M} (hp : p ∈ e.source) :
    mfderiv I 𝓘(ℝ, ℝ) (fun x => (e x).1) p ≠ 0 := by
  have hrate := (radial_curve_calibration g hmetric e hpositive hdist hp).2.2.2
  intro hzero
  simp only [mvfderiv, hzero, ContinuousLinearMap.comp_zero] at hrate
  change (0 : ℝ) = 1 at hrate
  exact zero_ne_one hrate

omit [NeZero (Module.finrank ℝ E)] in
theorem gradient_radius_normSq_eq_one_of_coneDistance
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (e : OpenPartialHomeomorph M (ℝ × Y))
    (hpositive : ∀ z ∈ e.target, 0 < z.1)
    (hdist : ∀ x ∈ e.source, ∀ y ∈ e.source,
      dist x y = Metric.coneDistance (e x) (e y))
    {p : M} (hp : p ∈ e.source) :
    g.inner p (gradientFun g (fun x => (e x).1) p)
      (gradientFun g (fun x => (e x).1) p) = 1 := by
  apply gradient_radius_normSq_eq_one_of_riemannianEDistOf_cone g e
    (fun x hx => hpositive (e x) (e.map_source hx)) ?_ hp
  intro x hx y hy
  simpa only [← hmetric, edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hdist x hx y hy

end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ConeRadius.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ConeRadialCurve.lean ======
section


section

noncomputable section
open Bundle Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Riemannian

variable {Y : Type*} [PseudoMetricSpace Y]

private theorem angular_eq_of_dist_eq_zero
    {M : Type*} [TopologicalSpace M] [T0Space M]
    (e : OpenPartialHomeomorph M (ℝ × Y))
    {z : ℝ × Y} (hz : z ∈ e.target) {y : Y} (h : dist z.2 y = 0) : z.2 = y := by
  have hi : Inseparable z (z.1, y) :=
    Inseparable.prod Inseparable.rfl (Metric.inseparable_iff.mpr h)
  have hy : (z.1, y) ∈ e.target := (hi.mem_open_iff e.open_target).mp hz
  have heq : e.symm z = e.symm (z.1, y) :=
    (hi.map_of_continuousAt
      (e.continuousAt_symm hz) (e.continuousAt_symm hy)).eq
  have hpair : z = (z.1, y) := by
    simpa only [e.right_inv hz, e.right_inv hy] using congrArg e heq
  exact congrArg Prod.snd hpair

open DifferentialGeometry.Geometry.Operator

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem radial_image_of_unit_gradient_curve_of_riemannianEDistOf_cone
    (g : SmoothRiemannianMetric I M)
    (e : OpenPartialHomeomorph M (ℝ × Y))
    (hpos : ∀ x ∈ e.source, 0 < (e x).1)
    (hdist : ∀ x ∈ e.source, ∀ y ∈ e.source,
      (riemannianEDistOf g x y).toReal = Metric.coneDistance (e x) (e y))
    {γ : ℝ → M} {J : Set ℝ}
    (hJ : IsOpen J) (hconn : IsPreconnected J)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ J)
    (hstay : ∀ τ ∈ J, γ τ ∈ e.source)
    (hr : ∀ τ ∈ J, MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x => (e x).1) (γ τ))
    (hvel : ∀ τ ∈ J,
      mfderiv 𝓘(ℝ, ℝ) I γ τ 1 = gradientFun g (fun x => (e x).1) (γ τ))
    (hunit : ∀ τ ∈ J,
      g.inner (γ τ) (gradientFun g (fun x => (e x).1) (γ τ))
        (gradientFun g (fun x => (e x).1) (γ τ)) = 1)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    e (γ t) = ((e (γ s)).1 + (t - s), (e (γ s)).2) := by
  let : T1Space M := I.t1Space M
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let r : M → ℝ := fun x => (e x).1
  have hγmd : ∀ τ ∈ J, MDifferentiableAt 𝓘(ℝ, ℝ) I γ τ := by
    intro τ hτ
    exact ((hγ τ hτ).contMDiffAt (hJ.mem_nhds hτ)).mdifferentiableAt (by norm_num)
  have hder : ∀ τ ∈ J, HasDerivAt (fun u => r (γ u)) 1 τ := by
    intro τ hτ
    have hc := ((hr τ hτ).comp τ (hγmd τ hτ)).differentiableAt.hasDerivAt
    have hd := _root_.mvfderiv_comp_apply τ (hr τ hτ) (hγmd τ hτ) (1 : ℝ)
    erw [DifferentialGeometry.mvfderiv_real_model_eq_fderiv (r ∘ γ) τ
      (1 : TangentSpace 𝓘(ℝ, ℝ) τ)] at hd
    change fderiv ℝ (r ∘ γ) τ 1 = mvfderiv I r (γ τ)
      (mfderiv 𝓘(ℝ, ℝ) I γ τ 1) at hd
    rw [fderiv_apply_one_eq_deriv, hvel τ hτ, ← inner_gradientFun g, hunit τ hτ] at hd
    exact hc.congr_deriv hd
  have hder_sub : ∀ τ ∈ J, HasDerivAt (fun u => r (γ u) - u) 0 τ := by
    intro τ hτ
    convert! (hder τ hτ).fun_sub (hasDerivAt_id τ) using 1
    simp only [sub_self]
  have hrad (a b : ℝ) (ha : a ∈ J) (hb : b ∈ J) :
      r (γ b) = r (γ a) + (b - a) := by
    have hconst := hJ.is_const_of_deriv_eq_zero hconn
      (fun τ hτ => (hder_sub τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => (hder_sub τ hτ).deriv) ha hb
    linarith
  have hang (a b : ℝ) (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) :
      (e (γ a)).2 = (e (γ b)).2 := by
    have hsub : Icc a b ⊆ J := hconn.ordConnected.out ha hb
    have hspeed : ∀ τ ∈ Icc a b,
        ‖mfderiv 𝓘(ℝ, ℝ) I γ τ 1‖ₑ ≤ ENNReal.ofReal (1 : ℝ) := by
      intro τ hτ
      have hn : ‖mfderiv 𝓘(ℝ, ℝ) I γ τ 1‖ₑ = ENNReal.ofReal
          (Real.sqrt (g.inner (γ τ) (mfderiv 𝓘(ℝ, ℝ) I γ τ 1)
            (mfderiv 𝓘(ℝ, ℝ) I γ τ 1))) :=
        tensor0SBundle_enorm_eq_riemannianBundle_enorm g (γ τ) _
      rw [hn, hvel τ (hsub hτ), hunit τ (hsub hτ), Real.sqrt_one]
    have hlen := HopfRinow.curve_edist_le_speed_mul_time
      (I := I) (γ := γ) (by norm_num : (0 : ℝ) ≤ 1) hab (hγ.mono hsub) hspeed
    change riemannianEDistOf g (γ a) (γ b) ≤ ENNReal.ofReal (1 * (b - a)) at hlen
    rw [one_mul] at hlen
    have hdist_le : (riemannianEDistOf g (γ a) (γ b)).toReal ≤ b - a := by
      simpa only [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen
    apply angular_eq_of_dist_eq_zero e (e.map_source (hstay a ha))
    apply Metric.dist_snd_eq_zero_of_coneDistance_le_radius_sub
      (hpos (γ a) (hstay a ha)) (hpos (γ b) (hstay b hb))
    rw [← hdist (γ a) (hstay a ha) (γ b) (hstay b hb)]
    change (riemannianEDistOf g (γ a) (γ b)).toReal ≤ r (γ b) - r (γ a)
    rw [hrad a b ha hb]
    linarith
  apply Prod.ext
  · exact hrad s t hs ht
  · rcases le_total s t with hst | hts
    · exact (hang s t hs ht hst).symm
    · exact hang t s ht hs hts

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem radial_image_of_gradient_curve_of_riemannianEDistOf_cone
    (g : SmoothRiemannianMetric I M) (e : OpenPartialHomeomorph M (ℝ × Y))
    (hpos : ∀ x ∈ e.source, 0 < (e x).1)
    (hdist : ∀ x ∈ e.source, ∀ y ∈ e.source,
      (riemannianEDistOf g x y).toReal = Metric.coneDistance (e x) (e y))
    {γ : ℝ → M} {J : Set ℝ}
    (hJ : IsOpen J) (hconn : IsPreconnected J)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ J)
    (hstay : ∀ τ ∈ J, γ τ ∈ e.source)
    (hvel : ∀ τ ∈ J,
      mfderiv 𝓘(ℝ, ℝ) I γ τ 1 = gradientFun g (fun x => (e x).1) (γ τ))
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    e (γ t) = ((e (γ s)).1 + (t - s), (e (γ s)).2) := by
  apply radial_image_of_unit_gradient_curve_of_riemannianEDistOf_cone
    g e hpos hdist hJ hconn hγ hstay ?_ hvel ?_ hs ht
  · intro τ hτ
    exact ((contMDiffOn_radius_of_riemannianEDistOf_cone g e hpos hdist
      (γ τ) (hstay τ hτ)).contMDiffAt
        (e.open_source.mem_nhds (hstay τ hτ))).mdifferentiableAt (by simp)
  · intro τ hτ
    exact gradient_radius_normSq_eq_one_of_riemannianEDistOf_cone g e hpos hdist (hstay τ hτ)

end DifferentialGeometry.Geometry.Riemannian

end

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ConeRadialCurve.lean ======
