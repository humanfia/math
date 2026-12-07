-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/MetricComparison.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductFamilyContinuation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductLengthEvolution.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProjectedAreaBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RampExtension.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RampGlobalExistence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SlopeEstimateReduction.lean, DifferentialGeometry/Geometry/Metric/CompactConvexSourceLipschitz.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SweptAnnulus.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/PreparedGlobalFlow.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/Flow.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Evolution
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.LeastArea
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.MetricComparison
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductFamilyExistence
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductBackground
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductSolution
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Ramps
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.WindowGluing
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductIntegralBounds
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.RampEndpoint
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Families.PreparedRampFlow
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Projection
import Submission.DG.Geometry.Metric.Family.DistanceContinuity
import Submission.DG.Topology.LoopSpace.Lipschitz
import Submission.DG.Geometry.Measure.Area.GeodesicAnnulus
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductLiftInvariants
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LeastAreaConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Families.InitialRampBounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/MetricComparison.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] {D : RealTimeInterval} {a b : ℝ}

theorem RicciBackground.inner_le_exp_mul_inner
    (B : RicciBackground (I := I) (M := M) D a b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (p : M) (v : TangentSpace I p) :
    (B.family.metric s).inner p v v ≤
      Real.exp (2 * B.B₀ * |s - t|) * (B.family.metric t).inner p v v := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply DifferentialGeometry.inner_le_exp_mul_inner_of_abs_deriv_le B.family.metric p v ?_ hs ht
  intro r hr
  refine ⟨-2 * B.family.ricciAt r p (vec2 v v), ?_, ?_⟩
  · have h := metric_derivWithin_eq_neg_two_ricci
      (show SolutionOn (I := I) (M := M) D from ⟨B.family⟩) B.equation
      ⟨r, B.regular hr⟩ p v v
    exact h.mono (fun u hu => D.regular_subset (B.regular hu))
  · have habs := abs_apply_le_norm0S (B.family.metric r) p 2
      (B.family.ricciAt r p) (vec2 v v)
    have hprod : (∏ i : Fin 2, Real.sqrt ((B.family.metric r).inner p
        ((vec2 v v) i) ((vec2 v v) i))) = (B.family.metric r).inner p v v := by
      rw [Fin.prod_univ_two]
      simp only [vec2, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      exact Real.mul_self_sqrt (DifferentialGeometry.metric_inner_self_nonneg
        (B.family.metric r) p v)
    rw [hprod] at habs
    have hnorm : Real.sqrt (normSq0S (B.family.metric r) p 2 (B.family.ricciAt r p)) ≤ B.B₀ :=
      Real.sqrt_le_iff.mpr ⟨B.B₀_nonneg, B.ricci_bound r hr p⟩
    have hb := habs.trans (mul_le_mul_of_nonneg_right hnorm
      (DifferentialGeometry.metric_inner_self_nonneg (B.family.metric r) p v))
    rw [abs_mul, abs_neg, abs_two]
    nlinarith

end

section

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [CompactSpace M]

theorem RicciBackground.leastArea_le_exp_mul_leastArea
    {D : RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (γ : ContinuousFreeLoop M) (hctr : IsContractibleLoop γ)
    (hlip_s : Width.IsLipschitzLoop (B.family.metric s) γ)
    (hlip_t : Width.IsLipschitzLoop (B.family.metric t) γ) :
    Width.leastArea (B.family.metric t) γ hctr hlip_t ≤
      Real.exp (2 * B.B₀ * |t - s|) *
        Width.leastArea (B.family.metric s) γ hctr hlip_s := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let d : ℝ := |t - s|
  let A : ℝ := Real.exp (2 * B.B₀ * d)
  have hA : 0 < A := by
    exact Real.exp_pos _
  have hAeq : (Real.exp (-B.B₀ * d)) ^ 2 = A⁻¹ := by
    dsimp only [A]
    rw [pow_two, ← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  have hBeq : (Real.exp (B.B₀ * d)) ^ 2 = A := by
    dsimp only [A]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hmetric : ∀ q (v : TangentSpace I q),
      (Real.exp (-B.B₀ * d)) ^ 2 * (B.family.metric s).inner q v v ≤
        (B.family.metric t).inner q v v ∧
      (B.family.metric t).inner q v v ≤
        (Real.exp (B.B₀ * d)) ^ 2 * (B.family.metric s).inner q v v := by
    intro q v
    have hst' := B.inner_le_exp_mul_inner hs ht q v
    have hts' := B.inner_le_exp_mul_inner ht hs q v
    have hfirst : (B.family.metric s).inner q v v ≤
        A * (B.family.metric t).inner q v v := by
      simpa only [A, d, abs_sub_comm s t] using hst'
    have hsecond : (B.family.metric t).inner q v v ≤
        A * (B.family.metric s).inner q v v := by
      exact hts'
    have hleft : A⁻¹ * (B.family.metric s).inner q v v ≤
        (B.family.metric t).inner q v v := by
      exact (inv_mul_le_iff₀ hA).mpr hfirst
    rw [hAeq, hBeq]
    exact ⟨hleft, hsecond⟩
  have hexp : Real.exp (-B.B₀ * d) ≤ Real.exp (B.B₀ * d) := by
    apply Real.exp_le_exp.mpr
    have hd : 0 ≤ B.B₀ * d := mul_nonneg B.B₀_nonneg (abs_nonneg _)
    nlinarith
  have hcomp := Width.leastArea_metric_comparison
    (B.family.metric s) (B.family.metric t) (Real.exp_pos _)
    hexp hmetric γ hctr hlip_s hlip_t
  simpa only [hBeq, A, d] using hcomp.2

theorem RicciBackground.leastArea_le_exp_mul_leastArea_of_le
    {D : RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (γ : ContinuousFreeLoop M) (hctr : IsContractibleLoop γ)
    (hlip_s : Width.IsLipschitzLoop (B.family.metric s) γ)
    (hlip_t : Width.IsLipschitzLoop (B.family.metric t) γ) :
    Width.leastArea (B.family.metric t) γ hctr hlip_t ≤
      Real.exp (2 * B.B₀ * (t - s)) *
        Width.leastArea (B.family.metric s) γ hctr hlip_s := by
  simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using
    B.leastArea_le_exp_mul_leastArea hs ht γ hctr hlip_s hlip_t

end

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/MetricComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductFamilyContinuation.lean ======
section


noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  {D : RealTimeInterval} {a b : ℝ}

theorem continuous_product_solution_family_of_initial_agreement
    (B : RicciBackground (I := I) (M := M) D a b)
    (lambda : ℝ) (hlambda : 0 < lambda) {d : ℝ} (had : a < d)
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {P : Type*} [TopologicalSpace P]
    (seed : P → ProductCurve M)
    (hseed : @Continuous P (ProductCurve M) inferInstance
      (smoothProductCylinderTopology e (Icc a d)) seed)
    (hseedsol : ∀ p, (seed p).IsSolutionOn B.family.metric lambda (Icc a d))
    (solutions : P → ProductCurve M)
    (hsol : ∀ p, (solutions p).IsSolutionOn B.family.metric lambda (Icc a b))
    (htrace : ∀ p z, (solutions p).map z a = (seed p).map z a) :
    @Continuous P (ProductCurve M) inferInstance
      (smoothProductCylinderTopology e (Icc a b)) solutions := by
  let A : QuotientProductAtlas I M := quotientProductAtlas
  let _ := A.charts
  let _ := A.smoothManifold
  obtain ⟨D', _, _, hB⟩ := exists_quotientProduct_ricciBackground_on_regular A B
  obtain ⟨Bhat, hf, _, _, _, _⟩ := hB lambda hlambda
  have hm : Bhat.family.metric =
      fun τ => quotientProductMetric A (B.family.metric τ) lambda hlambda :=
    congrArg (fun F => F.metric) hf
  let eP := A.smoothLoopEmbedding e
  have hseedmap := continuous_map_of_continuous_productCurve A e (uniqueDiffOn_Icc had) seed hseed
  have hseedmapSol (p : P) : (seed p).map.IsSolutionOn Bhat.family.metric (Icc a d) := by
    rw [hm]
    exact (seed p).isSolutionOn_map A B.family.metric lambda hlambda
      (uniqueDiffOn_Icc had) (hseedsol p)
  have hmapSol (p : P) : (solutions p).map.IsSolutionOn Bhat.family.metric (Icc a b) := by
    rw [hm]
    exact (solutions p).isSolutionOn_map A B.family.metric lambda hlambda
      (uniqueDiffOn_Icc B.lt) (hsol p)
  let initial : P → SmoothImmersion (I := I.prod 𝓘(ℝ, ℝ))
      (M := M × Surgery.Topology.Circle) := fun p =>
    SmoothImmersion.slice (seed p).map (hseedmapSol p).smooth (hseedmapSol p).immersed
      a ⟨le_rfl, had.le⟩
  let : TopologicalSpace (SmoothImmersion (I := I.prod 𝓘(ℝ, ℝ))
      (M := M × Surgery.Topology.Circle)) := smoothImmersionTopology eP
  have hslices : @Continuous (P × Icc a d) _ inferInstance (smoothImmersionTopology eP)
      (fun q => SmoothImmersion.slice (seed q.1).map (hseedmapSol q.1).smooth
        (hseedmapSol q.1).immersed q.2 q.2.2) :=
    continuous_iff_continuousAt.mpr fun q => continuousAt_slice_smoothImmersion eP had hseedmap
      (fun p => (hseedmapSol p).smooth) (fun p => (hseedmapSol p).immersed) q
  have hinit : @Continuous P _ inferInstance (smoothImmersionTopology eP) initial :=
    hslices.comp (continuous_id.prodMk (continuous_const (y := (⟨a, le_rfl, had.le⟩ : Icc a d))))
  have hmap : @Continuous P (CurveMap (M × Surgery.Topology.Circle)) inferInstance
      (smoothCylinderTopology eP (Icc a b)) (fun p => (solutions p).map) :=
    compact_family_solution_continuous Bhat.toSmoothMetricWindow B.lt le_rfl eP initial hinit
      (fun p => (solutions p).map) hmapSol htrace
      (curveShorteningLocalUniqueness_of_compact Bhat.toSmoothMetricWindow)
  exact continuous_productCurve_of_continuous_map A e (uniqueDiffOn_Icc B.lt) solutions hmap

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductFamilyContinuation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductLengthEvolution.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
    {D : RealTimeInterval} {a b s u : ℝ}

omit [SigmaCompactSpace M] in
theorem map_energy_eq (c : ProductCurve M) (A : QuotientProductAtlas I M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) :
    letI := A.charts
    letI := A.smoothManifold
    c.map.energy (fun τ => quotientProductMetric A (g τ) lambda hlambda) t =
      c.energy g lambda t := by
  let _ := A.charts
  let _ := A.smoothManifold
  simp only [CurveMap.energy, CurveMap.integral, ProductCurve.energy, ProductCurve.integral]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [c.map_curvatureSq_eq A g lambda hlambda hc hi x t ht,
    c.map_speed_eq A g lambda hlambda hc x t ht]

theorem length_energy_bounds
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hc : c.IsSolutionOn B.family.metric lambda J)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b) (hinterval : Icc s u ⊆ J) :
    ContDiffOn ℝ ∞ (c.length B.family.metric lambda) (Icc s u) ∧
      ContinuousOn (c.energy B.family.metric lambda) (Icc s u) ∧
      ∀ r ∈ Icc s u, ∀ t ∈ Icc r u,
        c.length B.family.metric lambda t ≤
          Real.exp (B.B₀ * (t - r)) * c.length B.family.metric lambda r ∧
        (∫ v in r..t, c.energy B.family.metric lambda v) ≤
          Real.exp (B.B₀ * (t - r)) * c.length B.family.metric lambda r := by
  let A : QuotientProductAtlas I M := quotientProductAtlas
  let _ := A.charts
  let _ := A.smoothManifold
  obtain ⟨D', _, _, hB⟩ := exists_quotientProduct_ricciBackground_on_regular A B
  obtain ⟨Bhat, hf, h0, _, _, _⟩ := hB lambda hlambda
  have hm : Bhat.family.metric = fun τ => quotientProductMetric A (B.family.metric τ) lambda hlambda :=
    congrArg (fun F => F.metric) hf
  have hsol : c.map.IsSolutionOn Bhat.family.metric (Icc s u) := by
    rw [hm]
    exact (c.isSolutionOn_map A B.family.metric lambda hlambda hJ hc).mono hinterval
      (fun t ht => ((uniqueDiffOn_Icc hsu) t ht).uniqueMDiffWithinAt)
  have hlength (t : ℝ) (ht : t ∈ Icc s u) :
      c.map.length Bhat.family.metric t = c.length B.family.metric lambda t := by
    rw [hm]
    exact c.map_length_eq A B.family.metric lambda hlambda hc.smooth t (hinterval ht)
  have henergy (t : ℝ) (ht : t ∈ Icc s u) :
      c.map.energy Bhat.family.metric t = c.energy B.family.metric lambda t := by
    rw [hm]
    exact c.map_energy_eq A B.family.metric lambda hlambda hc.smooth hc.immersed t (hinterval ht)
  obtain ⟨hL, _, hE, _, hbound⟩ := rfs_csf_integral_bounds Bhat hsu hwindow c.map hsol
  refine ⟨hL.congr (fun t ht => (hlength t ht).symm),
    hE.congr (fun t ht => (henergy t ht).symm), ?_⟩
  intro r hr t ht
  have htt : t ∈ Icc s u := ⟨hr.1.trans ht.1, ht.2⟩
  have hq := hbound r hr t ht
  have heq : (∫ v in r..t, c.map.energy Bhat.family.metric v) =
      ∫ v in r..t, c.energy B.family.metric lambda v := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le ht.1] at hv
    exact henergy v ⟨hr.1.trans hv.1, hv.2.trans ht.2⟩
  constructor
  · simpa only [h0, hlength r hr, hlength t htt] using hq.1
  · simpa only [h0, hlength r hr, heq] using hq.2.1

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductLengthEvolution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProjectedAreaBounds.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [SigmaCompactSpace M] [hT2 : T2Space M] [hCompact : CompactSpace M]
    [hNonempty : Nonempty M] [hBoundary : I.Boundaryless]
variable {D : RealTimeInterval} {a b s v : ℝ}

include hT2 hCompact hNonempty hBoundary

omit [SigmaCompactSpace M] hNonempty in
theorem rfs_csf_projection_upper_control (B : RicciBackground (I := I) (M := M) D a b)
    (hslope : curveShorteningLeastAreaSlope (I := I) (M := M) B)
    (hcurv : curveShorteningTotalCurvatureBound (I := I) (M := M) B)
    (L₀ Theta₀ A₀ : ℝ) (hL₀ : 0 ≤ L₀) (hTheta₀ : 0 ≤ Theta₀) (hA₀ : 0 ≤ A₀) :
    let delta := b - a
    let ThetaStar := (Theta₀ + L₀) * Real.exp ((B.C + B.B₀) * delta)
    let AStar := Real.exp (2 * B.B₀ * delta) * (A₀ + delta * ThetaStar)
    let C_A := Real.exp (2 * B.B₀ * delta) * (2 * B.B₀ * AStar + ThetaStar)
    ∀ lambda : ℝ, 0 < lambda → lambda ≤ 1 → ∀ c : ProductCurve M,
      c.IsSolutionOn B.family.metric lambda (Icc a b) →
      ∀ γ : ℝ → ContinuousFreeLoop M,
        (∀ z t, t ∈ Icc a b → γ t z = c.projection z t) →
        (∀ t ∈ Icc a b, IsContractibleLoop (γ t)) →
        ContinuousOn (loopFamilyLeastArea B.family.metric γ) (Icc a b) →
        c.length B.family.metric lambda a ≤ L₀ →
        c.totalCurvature B.family.metric lambda a ≤ Theta₀ →
        loopFamilyLeastArea B.family.metric γ a ≤ A₀ →
        (∀ t ∈ Icc a b, 0 ≤ loopFamilyLeastArea B.family.metric γ t ∧
          loopFamilyLeastArea B.family.metric γ t ≤ AStar) ∧
        ∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
          loopFamilyLeastArea B.family.metric γ t - loopFamilyLeastArea B.family.metric γ s ≤
            C_A * (t - s) := by
  dsimp only
  intro lambda hlambda hlambda_one c hc γ hagree hctr hLcont hlen htot hLa
  set d : ℝ := b - a with hd
  set T : ℝ := (Theta₀ + L₀) * Real.exp ((B.C + B.B₀) * d) with hT
  set A : ℝ := Real.exp (2 * B.B₀ * d) * (A₀ + d * T) with hA
  set CA : ℝ := Real.exp (2 * B.B₀ * d) * (2 * B.B₀ * A + T) with hCA
  have hd0 : 0 ≤ d := by
    rw [hd]
    linarith [B.lt.le]
  have hB0' : 0 ≤ 2 * B.B₀ := by linarith [B.B₀_nonneg]
  have hC : 0 ≤ B.C + B.B₀ := by
    rw [RicciBackground.C]
    nlinarith [B.B₀_nonneg, B.B₁_nonneg, B.B₂_nonneg]
  have hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b) := by
    rw [CurveMap.SmoothOn]
    refine hc.smooth.1.congr ?_
    intro p hp
    exact hagree (p.1 : AddCircle (1 : ℝ)) p.2 hp.2
  have hTheta : ∀ t ∈ Icc a b, c.totalCurvature B.family.metric lambda t ≤ T := by
    intro t ht
    have h := totalCurvature_le_mul_exp_of_growth_bound B hcurv lambda hlambda hlambda_one c hc
      Theta₀ L₀ htot hlen t ht
    rw [hT, hd]
    exact h
  have hSle : ∀ t ∈ Icc a b,
      (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) t ≤
        c.totalCurvature B.family.metric lambda t := by
    intro t ht
    have hcongr : (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) t =
        c.projection.sweptDensity B.family.metric (Icc a b) t :=
      CurveMap.sweptDensity_congr (fun z s hs => hagree z s hs) t ht
    rw [hcongr]
    exact ProductCurve.projection_sweptDensity_le_totalCurvature
      c B.family.metric lambda hlambda hc t ht
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact mul_nonneg (add_nonneg hTheta₀ hL₀) (Real.exp_pos _).le
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg hA₀ (mul_nonneg hd0 hT0))
  have hLnn : ∀ t ∈ Icc a b, 0 ≤ loopFamilyLeastArea B.family.metric γ t :=
    fun t ht => loopFamilyLeastArea_nonneg B.family.metric γ hγ hctr t ht
  have hIntS : ∀ (s : ℝ) (t : ℝ), s ∈ Icc a b → t ∈ Icc s b →
      (∫ v in s..t, (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) ≤
        (t - s) * T := by
    intro s t hs ht
    have hst : s ≤ t := ht.1
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have hScont : ContinuousOn (fun v => (curveOfLoopFamily γ).sweptDensity
        B.family.metric (Icc a b) v) (Icc s t) :=
      (continuousOn_sweptDensity B γ hγ).mono hsub
    have hint : IntervalIntegrable (fun v => (curveOfLoopFamily γ).sweptDensity
        B.family.metric (Icc a b) v) volume s t := hScont.intervalIntegrable_of_Icc hst
    have h1 : (∫ v in s..t, (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) ≤
        ∫ v in s..t, T :=
      intervalIntegral.integral_mono_on hst hint intervalIntegrable_const
        (fun v hv => (hSle v (hsub hv)).trans (hTheta v (hsub hv)))
    have h2 : (∫ v in s..t, T) = (t - s) * T := by
      rw [intervalIntegral.integral_const]
      ring
    rw [h2] at h1
    exact h1
  have htight : ∀ t ∈ Icc a b, loopFamilyLeastArea B.family.metric γ t ≤
      Real.exp (2 * B.B₀ * d) * (A₀ + d * T) := by
    intro t ht
    have hs := rfs_csf_swept_annulus B hslope γ hγ hLcont a t
      ⟨le_rfl, B.lt.le⟩ ht
    have hexp : Real.exp (2 * B.B₀ * (t - a)) ≤ Real.exp (2 * B.B₀ * d) := by
      rw [Real.exp_le_exp, hd]
      exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hB0'
    have hI := hIntS a t ⟨le_rfl, B.lt.le⟩ ht
    have hId : (∫ v in a..t, (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) ≤
        d * T := by
      have hta : t - a ≤ d := by
        rw [hd]
        linarith [ht.2]
      nlinarith [hT0, hI, hta]
    have hInn : 0 ≤ ∫ v in a..t,
        (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v :=
      intervalIntegral.integral_nonneg (by linarith [ht.1])
        (fun v _ => CurveMap.sweptDensity_nonneg (c := curveOfLoopFamily γ)
          B.family.metric (Icc a b) v)
    have hsum : loopFamilyLeastArea B.family.metric γ a +
        (∫ v in a..t, (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) ≤
        A₀ + d * T := add_le_add hLa hId
    have hnn_sum : 0 ≤ loopFamilyLeastArea B.family.metric γ a +
        (∫ v in a..t, (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) := by
      linarith [hLnn a ⟨le_rfl, B.lt.le⟩, hInn]
    exact hs.trans (mul_le_mul hexp hsum hnn_sum (Real.exp_pos _).le)
  have hpart1 : ∀ t ∈ Icc a b, 0 ≤ loopFamilyLeastArea B.family.metric γ t ∧
      loopFamilyLeastArea B.family.metric γ t ≤ A := by
    intro t ht
    refine ⟨hLnn t ht, ?_⟩
    rw [hA]
    exact htight t ht
  have hpart2 : ∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
      loopFamilyLeastArea B.family.metric γ t - loopFamilyLeastArea B.family.metric γ s ≤
        CA * (t - s) := by
    intro s hs t ht
    have hst : s ≤ t := ht.1
    have hts : 0 ≤ t - s := sub_nonneg.mpr hst
    have hLsnn : 0 ≤ loopFamilyLeastArea B.family.metric γ s := (hpart1 s hs).1
    have hLAs : loopFamilyLeastArea B.family.metric γ s ≤ A := (hpart1 s hs).2
    have hInc := exp_increment_le (2 * B.B₀) (t - s) d hB0' hts
      (by rw [hd]; linarith [ht.2, hs.1])
    have hExpLe : Real.exp (2 * B.B₀ * (t - s)) ≤ Real.exp (2 * B.B₀ * d) := by
      rw [Real.exp_le_exp, hd]
      exact mul_le_mul_of_nonneg_left (by linarith [ht.2, hs.1]) hB0'
    have hInn : 0 ≤ ∫ v in s..t,
        (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v :=
      intervalIntegral.integral_nonneg hst
        (fun v _ => CurveMap.sweptDensity_nonneg (c := curveOfLoopFamily γ)
          B.family.metric (Icc a b) v)
    have hI := hIntS s t hs ht
    have hswept' := rfs_csf_swept_annulus B hslope γ hγ hLcont s t hs ht
    have hmain : loopFamilyLeastArea B.family.metric γ t -
        loopFamilyLeastArea B.family.metric γ s ≤
        (Real.exp (2 * B.B₀ * (t - s)) - 1) * loopFamilyLeastArea B.family.metric γ s +
          Real.exp (2 * B.B₀ * (t - s)) *
            (∫ v in s..t, (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) := by
      have hsplit : Real.exp (2 * B.B₀ * (t - s)) *
          (loopFamilyLeastArea B.family.metric γ s +
            ∫ v in s..t, (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) =
          Real.exp (2 * B.B₀ * (t - s)) * loopFamilyLeastArea B.family.metric γ s +
            Real.exp (2 * B.B₀ * (t - s)) *
              (∫ v in s..t, (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) :=
        mul_add _ _ _
      linarith [hswept', hsplit]
    have h1 : (Real.exp (2 * B.B₀ * (t - s)) - 1) * loopFamilyLeastArea B.family.metric γ s ≤
        (2 * B.B₀ * Real.exp (2 * B.B₀ * d) * (t - s)) * A := by
      refine mul_le_mul hInc hLAs hLsnn ?_
      exact mul_nonneg (mul_nonneg hB0' (Real.exp_pos _).le) hts
    have h2 : Real.exp (2 * B.B₀ * (t - s)) *
        (∫ v in s..t, (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) ≤
        Real.exp (2 * B.B₀ * d) * ((t - s) * T) :=
      mul_le_mul hExpLe hI hInn (Real.exp_pos _).le
    calc loopFamilyLeastArea B.family.metric γ t -
          loopFamilyLeastArea B.family.metric γ s
        ≤ (Real.exp (2 * B.B₀ * (t - s)) - 1) * loopFamilyLeastArea B.family.metric γ s +
          Real.exp (2 * B.B₀ * (t - s)) *
            (∫ v in s..t, (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) := hmain
      _ ≤ (2 * B.B₀ * Real.exp (2 * B.B₀ * d) * (t - s)) * A +
          Real.exp (2 * B.B₀ * d) * ((t - s) * T) := add_le_add h1 h2
      _ = CA * (t - s) := by
        rw [hCA]
        ring
  exact ⟨hpart1, hpart2⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProjectedAreaBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RampExtension.lean ======
section


noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  {D : RealTimeInterval} {a b : ℝ}

private theorem extend_solution_Icc
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    {T : ℝ} (haT : a < T) (hTb : T < b)
    (hc : c.IsSolutionOn B.family.metric lambda (Icc a T)) :
    ∃ u : ℝ, T < u ∧ u ≤ b ∧ ∃ extended : ProductCurve M,
      extended.IsSolutionOn B.family.metric lambda (Icc a u) ∧
      ∀ z t, t ∈ Icc a T → extended.map z t = c.map z t := by
  let A : QuotientProductAtlas I M := quotientProductAtlas
  let _ := A.charts
  let _ := A.smoothManifold
  obtain ⟨D', _, _, hB⟩ := exists_quotientProduct_ricciBackground_on_regular A B
  obtain ⟨Bhat, hf, _, _, _, _⟩ := hB lambda hlambda
  have hm : Bhat.family.metric =
      fun τ => quotientProductMetric A (B.family.metric τ) lambda hlambda :=
    congrArg (fun F => F.metric) hf
  have hsol : c.map.IsSolutionOn Bhat.family.metric (Icc a T) := by
    rw [hm]
    exact c.isSolutionOn_map A B.family.metric lambda hlambda (uniqueDiffOn_Icc haT) hc
  obtain ⟨u, hTu, hub, solution, hsolution, hagree⟩ :=
    c.map.exists_solution_extension Bhat.toSmoothMetricWindow haT hTb hsol
  obtain ⟨extended, hext, heq⟩ := product_solution_lift A B.family.metric lambda hlambda
    solution (haT.trans hTu) (Icc a u) (Or.inr rfl)
    (by rw [← hm]; exact hsolution)
  exact ⟨u, hTu, hub, extended, hext, fun z t ht =>
    (heq z t ⟨ht.1, ht.2.trans hTu.le⟩).trans (hagree z t ht)⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless] in
private theorem smoothOn_singleton (c : ProductCurve M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) {t : ℝ} (ht : t ∈ J) :
    c.SmoothOn (I := I) {t} :=
  ⟨hc.1.mono (Set.prod_mono Subset.rfl (singleton_subset_iff.mpr ht)),
    hc.2.mono (Set.prod_mono Subset.rfl (singleton_subset_iff.mpr ht))⟩

theorem exists_ramp_extension
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    {T : ℝ} (haT : a < T) (hTb : T < b)
    (hc : c.IsSolutionOn B.family.metric lambda (Icc a T))
    (hramp : c.IsRampOn B.family.metric lambda (Icc a T)) :
    ∃ u : ℝ, T < u ∧ u ≤ b ∧ ∃ extended : ProductCurve M,
      extended.IsSolutionOn B.family.metric lambda (Icc a u) ∧
      extended.IsRampOn B.family.metric lambda (Icc a u) ∧
      ∀ z t, t ∈ Icc a T → extended.map z t = c.map z t := by
  obtain ⟨u, hTu, hub, e, he, heq⟩ := extend_solution_Icc B c lambda hlambda haT hTb hc
  have hr : e.IsRampOn B.family.metric lambda (Icc a T) := by
    refine ⟨fun x t ht => he.immersed x t ⟨ht.1, ht.2.trans hTu.le⟩, ?_⟩
    intro x t ht
    rw [e.angle_eq_of_map_eq c B.family.metric lambda t
      (smoothOn_singleton e he.smooth ⟨ht.1, ht.2.trans hTu.le⟩)
      (smoothOn_singleton c hc.smooth ht) (fun z => heq z t ht) x]
    exact hramp.2 x t ht
  have hTsm : e.SmoothOn (I := I) (Icc T u) :=
    ⟨he.smooth.1.mono (Set.prod_mono Subset.rfl (Icc_subset_Icc haT.le le_rfl)),
      he.smooth.2.mono (Set.prod_mono Subset.rfl (Icc_subset_Icc haT.le le_rfl))⟩
  have hrT : e.IsRampOn B.family.metric lambda {T} :=
    hr.mono (singleton_subset_iff.mpr (show T ∈ Icc a T from ⟨haT.le, le_rfl⟩))
  obtain ⟨δ, hδ, hδu, hδr⟩ := e.exists_isRampOn_Icc_of_smoothOn B.family.metric
    hlambda hTu hTsm hrT
  have hTd : T < T + δ := lt_add_of_pos_right T hδ
  refine ⟨T + δ, hTd, hδu.trans hub, e, he.mono_Icc le_rfl hδu (haT.trans hTd), ?_, ?_⟩
  · refine ⟨fun x t ht => he.immersed x t ⟨ht.1, ht.2.trans hδu⟩, ?_⟩
    intro x t ht
    by_cases htT : t ≤ T
    · exact hr.2 x t ⟨ht.1, htT⟩
    · exact hδr.2 x t ⟨(le_of_not_ge htT), ht.2⟩
  · exact heq

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RampExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RampGlobalExistence.lean ======
section


noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem solutionOn_Ico_of_local_agreement
    (g : ℝ → SmoothRiemannianMetric I M) (q : CurveMap M) {a T : ℝ}
    (hlocal : ∀ t ∈ Ico a T, ∃ r : ℝ, t < r ∧ ∃ c : CurveMap M,
      c.IsSolutionOn g (Icc a r) ∧
      ∀ z τ, τ ∈ Ico a T → τ ≤ r → q z τ = c z τ) :
    q.IsSolutionOn g (Ico a T) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, t⟩ hp
    obtain ⟨r, htr, c, hc, heq⟩ := hlocal t hp.2
    have hV : (univ : Set ℝ) ×ˢ Iio r ∈ 𝓝 (x, t) :=
      (isOpen_univ.prod isOpen_Iio).mem_nhds ⟨mem_univ x, htr⟩
    have hmem : (univ ×ˢ Icc a r) ∈ 𝓝[univ ×ˢ Ico a T] (x, t) :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨univ ×ˢ Iio r, hV, fun p hp => ⟨mem_univ _, hp.2.2.1, hp.1.2.le⟩⟩
    have hs := (hc.smooth (x, t) ⟨mem_univ x, hp.2.1, htr.le⟩).mono_of_mem_nhdsWithin hmem
    apply hs.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hV] with p hp hr
      exact heq p.1 p.2 hp.2 hr.2.le
    · exact heq x t hp.2 htr.le
  · intro x t ht
    obtain ⟨r, htr, c, hc, heq⟩ := hlocal t ht
    rw [CurveMap.X_congr (fun z => heq z t ht htr.le) x]
    exact hc.immersed x t ⟨ht.1, htr.le⟩
  · intro x t ht
    obtain ⟨r, htr, c, hc, heq⟩ := hlocal t ht
    have hset : Ico a T =ᶠ[𝓝 t] Icc a r := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [isOpen_Iio.mem_nhds (Set.mem_Iio.mpr (lt_min ht.2 htr))] with τ hτ
      exact ⟨fun h => ⟨h.1, (hτ.trans_le (min_le_right _ _)).le⟩,
        fun h => ⟨h.1, hτ.trans_le (min_le_left _ _)⟩⟩
    have hev : q.lift x =ᶠ[𝓝[Ico a T] t] c.lift x := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (Set.mem_Iio.mpr htr))] with τ hτ hr
      exact heq x τ hτ hr.le
    have hv : q.velocity (I := I) (Ico a T) x t = c.velocity (I := I) (Icc a r) x t := by
      unfold CurveMap.velocity
      rw [hev.mfderivWithin_eq (heq x t ht htr.le), mfderivWithin_congr_set hset]
      rfl
    rw [hv, hc.equation x t ⟨ht.1, htr.le⟩]
    exact (CurveMap.curvatureVector_congr (fun z => heq z t ht htr.le) x).symm

namespace ProductCurve

variable [T2Space M] [CompactSpace M] [I.Boundaryless]
  {D : RealTimeInterval} {a b : ℝ}

private theorem map_eq_of_isSolutionOn
    (B : RicciBackground (I := I) (M := M) D a b)
    (lambda : ℝ) (hlambda : 0 < lambda) {r s : ℝ}
    (har : a < r) (has : a < s) (hrb : r ≤ b) (hsb : s ≤ b)
    (c d : ProductCurve M)
    (hc : c.IsSolutionOn B.family.metric lambda (Icc a r))
    (hd : d.IsSolutionOn B.family.metric lambda (Icc a s))
    (hinit : ∀ z, c.map z a = d.map z a) :
    ∀ z t, t ∈ Icc a (min r s) → c.map z t = d.map z t := by
  let A : QuotientProductAtlas I M := quotientProductAtlas
  let _ := A.charts
  let _ := A.smoothManifold
  obtain ⟨D', _, _, hB⟩ := exists_quotientProduct_ricciBackground_on_regular A B
  obtain ⟨Bhat, hf, _, _, _, _⟩ := hB lambda hlambda
  have hm : Bhat.family.metric =
      fun τ => quotientProductMetric A (B.family.metric τ) lambda hlambda :=
    congrArg (fun F => F.metric) hf
  have hcm : c.map.IsSolutionOn Bhat.family.metric (Icc a r) := by
    rw [hm]
    exact c.isSolutionOn_map A B.family.metric lambda hlambda (uniqueDiffOn_Icc har) hc
  have hdm : d.map.IsSolutionOn Bhat.family.metric (Icc a s) := by
    rw [hm]
    exact d.isSolutionOn_map A B.family.metric lambda hlambda (uniqueDiffOn_Icc has) hd
  exact curveShorteningLocalUniqueness_of_compact Bhat.toSmoothMetricWindow
    a r s le_rfl har has hrb hsb c.map d.map hcm hdm hinit


theorem exists_ramp_solution_on_Icc
    (B : RicciBackground (I := I) (M := M) D a b)
    (seed : ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    {d : ℝ} (had : a < d) (hdb : d ≤ b)
    (hseed : seed.IsSolutionOn B.family.metric lambda (Icc a d))
    (hrseed : seed.IsRampOn B.family.metric lambda (Icc a d)) :
    ∃ c : ProductCurve M,
      c.IsSolutionOn B.family.metric lambda (Icc a b) ∧
      c.IsRampOn B.family.metric lambda (Icc a b) ∧
      ∀ z t, t ∈ Icc a d → c.map z t = seed.map z t := by
  classical
  rcases hdb.eq_or_lt with hdb | hdb
  · subst d
    exact ⟨seed, hseed, hrseed, fun _ _ _ => rfl⟩
  let S : Set ℝ := {r | d ≤ r ∧ r ≤ b ∧ ∃ c : ProductCurve M,
    c.IsSolutionOn B.family.metric lambda (Icc a r) ∧
    c.IsRampOn B.family.metric lambda (Icc a r) ∧
    ∀ z t, t ∈ Icc a d → c.map z t = seed.map z t}
  have hSne : S.Nonempty := ⟨d, le_rfl, hdb.le, seed, hseed, hrseed, fun _ _ _ => rfl⟩
  have hSbdd : BddAbove S := ⟨b, fun r hr => hr.2.1⟩
  let T : ℝ := sSup S
  have hTb : T ≤ b := csSup_le hSne (fun r hr => hr.2.1)
  obtain ⟨r₁, hdr₁, hr₁b, c₁, hc₁, hrc₁, heq₁⟩ :=
    seed.exists_ramp_extension B lambda hlambda had hdb hseed hrseed
  have hr₁S : r₁ ∈ S := ⟨hdr₁.le, hr₁b, c₁, hc₁, hrc₁, heq₁⟩
  have hdT : d < T := hdr₁.trans_le (le_csSup hSbdd hr₁S)
  have haT : a < T := had.trans hdT
  let horizon := {r : ℝ // r ∈ S}
  let flow : horizon → ProductCurve M := fun r => Classical.choose r.2.2.2
  have hflow (r : horizon) :
      (flow r).IsSolutionOn B.family.metric lambda (Icc a r.1) ∧
      (flow r).IsRampOn B.family.metric lambda (Icc a r.1) ∧
      ∀ z t, t ∈ Icc a d → (flow r).map z t = seed.map z t :=
    Classical.choose_spec r.2.2.2
  have hcover (t : Ico a T) : ∃ r : horizon, (t : ℝ) < r.1 := by
    obtain ⟨r, hr, htr⟩ := exists_lt_of_lt_csSup hSne t.2.2
    exact ⟨⟨r, hr⟩, htr⟩
  choose cover hcover using hcover
  let q : CurveMap (M × Surgery.Topology.Circle) := fun z t =>
    if ht : t ∈ Ico a T then (flow (cover ⟨t, ht⟩)).map z t else seed.map z a
  have hqeq (r : horizon) (z : Surgery.Topology.Circle) (t : ℝ)
      (ht : t ∈ Ico a T) (htr : t ≤ r.1) : q z t = (flow r).map z t := by
    dsimp only [q]
    rw [dite_eq_left ht]
    exact map_eq_of_isSolutionOn B lambda hlambda
      (had.trans_le (cover ⟨t, ht⟩).2.1) (had.trans_le r.2.1)
      (cover ⟨t, ht⟩).2.2.1 r.2.2.1 (flow (cover ⟨t, ht⟩)) (flow r)
      (hflow _).1 (hflow r).1
      (fun z => ((hflow _).2.2 z a ⟨le_rfl, had.le⟩).trans
        ((hflow r).2.2 z a ⟨le_rfl, had.le⟩).symm) z t
      ⟨ht.1, le_min (hcover ⟨t, ht⟩).le htr⟩
  let A : QuotientProductAtlas I M := quotientProductAtlas
  let _ := A.charts
  let _ := A.smoothManifold
  let ghat := fun τ => quotientProductMetric A (B.family.metric τ) lambda hlambda
  have hqsol : q.IsSolutionOn ghat (Ico a T) := by
    apply solutionOn_Ico_of_local_agreement
    intro t ht
    let r := cover ⟨t, ht⟩
    refine ⟨r.1, hcover ⟨t, ht⟩, (flow r).map, ?_, fun z τ hτ hτr => hqeq r z τ hτ hτr⟩
    exact (flow r).isSolutionOn_map A B.family.metric lambda hlambda
      (uniqueDiffOn_Icc (had.trans_le r.2.1)) (hflow r).1
  obtain ⟨c, hc, heq⟩ := product_solution_lift A B.family.metric lambda hlambda q
    haT (Ico a T) (Or.inl rfl) hqsol
  have hr : c.IsRampOn B.family.metric lambda (Ico a T) := by
    refine ⟨hc.immersed, ?_⟩
    intro x t ht
    let r := cover ⟨t, ht⟩
    have htr : t ∈ Icc a r.1 := ⟨ht.1, (hcover ⟨t, ht⟩).le⟩
    have hcsm : c.SmoothOn (I := I) {t} :=
      ⟨hc.smooth.1.mono (Set.prod_mono Subset.rfl (singleton_subset_iff.mpr ht)),
        hc.smooth.2.mono (Set.prod_mono Subset.rfl (singleton_subset_iff.mpr ht))⟩
    have hrsm : (flow r).SmoothOn (I := I) {t} :=
      ⟨(hflow r).1.smooth.1.mono (Set.prod_mono Subset.rfl (singleton_subset_iff.mpr htr)),
        (hflow r).1.smooth.2.mono (Set.prod_mono Subset.rfl (singleton_subset_iff.mpr htr))⟩
    rw [c.angle_eq_of_map_eq (flow r) B.family.metric lambda t hcsm hrsm
      (fun z => (heq z t ht).trans (hqeq r z t ht htr.2)) x]
    exact (hflow r).2.1.2 x t htr
  obtain ⟨closed, hclosed, hrclosed, hclosedEq⟩ :=
    c.exists_isSolutionOn_Icc_isRampOn_of_isRampOn_Ico B lambda hlambda haT hTb hc hr
  have htrace (z : Surgery.Topology.Circle) (t : ℝ) (ht : t ∈ Icc a d) :
      closed.map z t = seed.map z t := by
    have htT : t ∈ Ico a T := ⟨ht.1, ht.2.trans_lt hdT⟩
    rw [hclosedEq z t htT, heq z t htT]
    exact (hqeq ⟨r₁, hr₁S⟩ z t htT (ht.2.trans hdr₁.le)).trans
      ((hflow ⟨r₁, hr₁S⟩).2.2 z t ht)
  have hTb_eq : T = b := by
    by_contra hne
    have hlt : T < b := hTb.lt_of_ne hne
    obtain ⟨u, hTu, hub, ext, hext, hrext, hextEq⟩ :=
      closed.exists_ramp_extension B lambda hlambda haT hlt hclosed hrclosed
    have huS : u ∈ S := ⟨hdT.le.trans hTu.le, hub, ext, hext, hrext, fun z t ht =>
      (hextEq z t ⟨ht.1, ht.2.trans hdT.le⟩).trans (htrace z t ht)⟩
    exact hTu.not_ge (le_csSup hSbdd huS)
  rw [hTb_eq] at hclosed hrclosed
  exact ⟨closed, hclosed, hrclosed, htrace⟩

end ProductCurve
end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RampGlobalExistence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SlopeEstimateReduction.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
variable {D : RealTimeInterval} {a b : ℝ}

omit [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem exists_exp_mul_sub_one_lt (k : ℝ) (hk : 0 ≤ k) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, Real.exp (k * h) - 1 < θ := by
  have hcont : Continuous fun h : ℝ => Real.exp (k * h) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuous_iff.mp hcont 0 θ hθ
  refine ⟨δ, hδpos, fun h hh => ?_⟩
  have hd : dist h 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh.1]
    exact hh.2
  have h1 := hδ h hd
  rw [Real.dist_eq, mul_zero, Real.exp_zero] at h1
  have h2 : 0 ≤ Real.exp (k * h) - 1 := by
    have h3 : (1 : ℝ) ≤ Real.exp (k * h) := Real.one_le_exp (mul_nonneg hk hh.1.le)
    linarith
  rwa [abs_of_nonneg h2] at h1

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
  [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem le_exp_mul_of_right_slope_bound (F : ℝ → ℝ) {s t k : ℝ} (hst : s ≤ t)
    (hcont : ContinuousOn F (Icc s t))
    (hslope : ∀ v ∈ Ico s t, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, v + h ≤ t →
      (F (v + h) - F v) / h ≤ k * F v + ε) :
    F t ≤ Real.exp (k * (t - s)) * F s := by
  have hDini : ∀ v ∈ Ico s t, v ∉ (∅ : Finset ℝ) → ∀ ε > 0, ∃ δ > 0,
      ∀ h ∈ Ioo (0 : ℝ) δ, v + h ≤ t →
        (F (v + h) - F v) / h ≤ -(-k) * F v + 0 + ε := by
    intro v hv _ ε hε
    obtain ⟨δ, hδpos, hδ⟩ := hslope v hv ε hε
    exact ⟨δ, hδpos, fun h hh hb => by
      simpa only [neg_neg, add_zero] using hδ h hh hb⟩
  have hmain := rfs_csf_area_comparison_ode F (fun _ : ℝ => -k) (fun _ : ℝ => 0) s t hst
    hcont continuousOn_const continuousOn_const ∅ hDini
  have hInt : (∫ w in s..t, (-k : ℝ)) = -k * (t - s) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hzero : (∫ v in s..t, Real.exp (∫ w in s..v, (-k : ℝ)) * (0 : ℝ)) = 0 := by
    simp
  rw [hInt, hzero, add_zero] at hmain
  have hexp : Real.exp (k * (t - s)) * Real.exp (-k * (t - s)) = 1 := by
    rw [← Real.exp_add, show k * (t - s) + -k * (t - s) = 0 by ring, Real.exp_zero]
  calc F t = (Real.exp (k * (t - s)) * Real.exp (-k * (t - s))) * F t := by
        rw [hexp, one_mul]
    _ = Real.exp (k * (t - s)) * (Real.exp (-k * (t - s)) * F t) := by ring
    _ ≤ Real.exp (k * (t - s)) * F s :=
        mul_le_mul_of_nonneg_left hmain (Real.exp_nonneg _)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
  [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem le_exp_mul_of_exp_integral_bound (A J : ℝ → ℝ) {s b k : ℝ} (hk : 0 ≤ k)
    (hJnn : ∀ v ∈ Icc s b, 0 ≤ J v)
    (hJcont : ContinuousOn J (Icc s b))
    (hint : ∀ s' ∈ Icc s b, ∀ u ∈ Icc s' b,
      A u ≤ Real.exp (k * (u - s')) * (A s' + ∫ v in s'..u, J v))
    {t : ℝ} (ht : t ∈ Ico s b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (A (t + h) - A t) / h ≤ k * A t + J t + ε := by
  have htIcc : t ∈ Icc s b := ⟨ht.1, ht.2.le⟩
  have h2pos : 0 < ε / 2 := by linarith
  obtain ⟨δJ, hδJpos, hδJ⟩ :=
    (Metric.continuousWithinAt_iff.mp (hJcont.continuousWithinAt htIcc)) (ε / 2) h2pos
  set P : ℝ := k * |A t| + (J t + ε / 2) with hP
  have hPpos : 0 < P := by
    have h1 : 0 ≤ k * |A t| := mul_nonneg hk (abs_nonneg _)
    have h2 : 0 ≤ J t := hJnn t htIcc
    rw [hP]
    linarith
  obtain ⟨δe, hδepos, hδe⟩ :=
    exists_exp_mul_sub_one_lt k hk (θ := (ε / 2) / P) (div_pos h2pos hPpos)
  refine ⟨min δJ δe, lt_min hδJpos hδepos, fun h hh hb => ?_⟩
  have hh0 : 0 < h := hh.1
  have hhδJ : h < δJ := lt_of_lt_of_le hh.2 (min_le_left _ _)
  have hhδe : h < δe := lt_of_lt_of_le hh.2 (min_le_right _ _)
  have hth : t ≤ t + h := by linarith
  have htIcc' : t + h ∈ Icc s b := ⟨by linarith [ht.1, hh0], hb⟩
  have hJv : ∀ v ∈ Icc t (t + h), J v ≤ J t + ε / 2 := by
    intro v hv
    have hvIcc : v ∈ Icc s b := ⟨le_trans ht.1 hv.1, le_trans hv.2 hb⟩
    have hd : dist v t < δJ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hv.1)]
      linarith [hv.2]
    have h1 := hδJ (x := v) hvIcc hd
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2]
  have hintJ : (∫ v in t..t + h, J v) ≤ h * (J t + ε / 2) := by
    have h1 : IntervalIntegrable J volume t (t + h) :=
      (hJcont.mono (Icc_subset_Icc ht.1 hb)).intervalIntegrable_of_Icc hth
    have h2 := intervalIntegral.integral_mono_on hth h1
      (continuous_const.intervalIntegrable (μ := volume) t (t + h)) hJv
    simpa only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] using h2
  have hu := hint t htIcc (t + h) ⟨hth, hb⟩
  rw [add_sub_cancel_left] at hu
  have hstep : A (t + h) ≤ Real.exp (k * h) * (A t + h * (J t + ε / 2)) :=
    hu.trans (mul_le_mul_of_nonneg_left (by linarith [hintJ]) (Real.exp_nonneg _))
  have hφnn : 0 ≤ Real.exp (k * h) - 1 := by
    have h := Real.one_le_exp (mul_nonneg hk hh0.le)
    linarith
  have hEk : (Real.exp (k * h) - 1) / h ≤ k * Real.exp (k * h) := by
    rw [div_le_iff₀ hh0]
    have h := exp_increment_le k h h hk hh0.le le_rfl
    linarith
  have hkE : k ≤ (Real.exp (k * h) - 1) / h := by
    rw [le_div_iff₀ hh0]
    have h := Real.add_one_le_exp (k * h)
    linarith
  have hEcase : ((Real.exp (k * h) - 1) / h) * A t ≤
      k * A t + k * (Real.exp (k * h) - 1) * |A t| := by
    rcases le_total 0 (A t) with hA | hA
    · have h1 : ((Real.exp (k * h) - 1) / h) * A t ≤
          (k * Real.exp (k * h)) * A t := mul_le_mul_of_nonneg_right hEk hA
      have h2 : (k * Real.exp (k * h)) * A t =
          k * A t + k * (Real.exp (k * h) - 1) * |A t| := by
        rw [abs_of_nonneg hA]
        ring
      linarith [h1, h2.le, h2.ge]
    · have h1 : ((Real.exp (k * h) - 1) / h) * A t ≤ k * A t :=
        mul_le_mul_of_nonpos_right hkE hA
      have h2 : 0 ≤ k * (Real.exp (k * h) - 1) * |A t| := by
        have h3 : 0 ≤ k * (Real.exp (k * h) - 1) := mul_nonneg hk hφnn
        exact mul_nonneg h3 (abs_nonneg _)
      linarith
  have hφlt : Real.exp (k * h) - 1 < (ε / 2) / P := hδe h ⟨hh0, hhδe⟩
  have hPle : (Real.exp (k * h) - 1) * P ≤ ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hφlt.le hPpos.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hPpos)] at h1
  have hPe : (Real.exp (k * h) - 1) * P = k * (Real.exp (k * h) - 1) * |A t| +
      (Real.exp (k * h) - 1) * (J t + ε / 2) := by
    rw [hP]
    ring
  have hE2 : Real.exp (k * h) * (J t + ε / 2) =
      (J t + ε / 2) + (Real.exp (k * h) - 1) * (J t + ε / 2) := by
    ring
  have hmain2 : ((Real.exp (k * h) - 1) / h) * A t +
      Real.exp (k * h) * (J t + ε / 2) ≤ k * A t + J t + ε := by
    linarith [hEcase, hE2.le, hE2.ge, hPle, hPe.le, hPe.ge]
  have hAh : A (t + h) - A t ≤
      h * (((Real.exp (k * h) - 1) / h) * A t + Real.exp (k * h) * (J t + ε / 2)) := by
    have h2 : Real.exp (k * h) * (A t + h * (J t + ε / 2)) =
        (Real.exp (k * h) - 1) * A t + A t +
          h * (Real.exp (k * h) * (J t + ε / 2)) := by
      ring
    rw [h2] at hstep
    have h3 : h * (((Real.exp (k * h) - 1) / h) * A t) = (Real.exp (k * h) - 1) * A t := by
      field_simp
    linarith [hstep, h3.le, h3.ge]
  rw [div_le_iff₀ hh0]
  exact (hAh.trans (mul_le_mul_of_nonneg_left hmain2 hh0.le)).trans
    (le_of_eq (mul_comm h (k * A t + J t + ε)))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
  [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem ProductCurve.length_nonneg (g : ℝ → SmoothRiemannianMetric I M) (lambda t : ℝ)
    (c : ProductCurve M) : 0 ≤ c.length g lambda t := by
  rw [ProductCurve.length, ProductCurve.integral]
  exact intervalIntegral.integral_nonneg zero_le_one
    (fun x _ => mul_nonneg zero_le_one (c.speed_nonneg g lambda x t))

def curveShorteningTotalCurvatureSlope (B : RicciBackground (I := I) (M := M) D a b) : Prop :=
  ∀ (lambda : ℝ), 0 < lambda → lambda ≤ 1 → ∀ c : ProductCurve M,
    c.IsSolutionOn B.family.metric lambda (Icc a b) →
    ContinuousOn (fun t => c.totalCurvature B.family.metric lambda t +
      c.length B.family.metric lambda t) (Icc a b) ∧
    ∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      ((c.totalCurvature B.family.metric lambda (t + h) +
          c.length B.family.metric lambda (t + h)) -
        (c.totalCurvature B.family.metric lambda t +
          c.length B.family.metric lambda t)) / h ≤
        (B.C + B.B₀) * (c.totalCurvature B.family.metric lambda t +
          c.length B.family.metric lambda t) + ε

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem curveShorteningTotalCurvatureBound_of_slope
    (B : RicciBackground (I := I) (M := M) D a b)
    (h : curveShorteningTotalCurvatureSlope (I := I) (M := M) B) :
    curveShorteningTotalCurvatureBound (I := I) (M := M) B := by
  intro lambda hlambda hlambda_one c hc t ht
  obtain ⟨hcont, hslope⟩ := h lambda hlambda hlambda_one c hc
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hmain := le_exp_mul_of_right_slope_bound
    (fun u => c.totalCurvature B.family.metric lambda u + c.length B.family.metric lambda u)
    (k := B.C + B.B₀) ht.1 (hcont.mono hsub) ?_
  · exact hmain
  · intro v hv ε hε
    obtain ⟨δ, hδpos, hδ⟩ := hslope v ⟨hv.1, lt_of_lt_of_le hv.2 ht.2⟩ ε hε
    exact ⟨δ, hδpos, fun h hh hb => hδ h hh (le_trans hb ht.2)⟩

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem totalCurvature_add_length_le_exp_at_left_endpoint
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) (c : ProductCurve M) :
    c.totalCurvature B.family.metric lambda a + c.length B.family.metric lambda a ≤
      Real.exp ((B.C + B.B₀) * (a - a)) *
        (c.totalCurvature B.family.metric lambda a + c.length B.family.metric lambda a) := by
  rw [sub_self, mul_zero, Real.exp_zero, one_mul]

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem totalCurvature_add_length_le_of_curvature_zero
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) (c : ProductCurve M)
    (hlength : ∀ t ∈ Icc a b, c.length B.family.metric lambda t ≤
      Real.exp (B.B₀ * (t - a)) * c.length B.family.metric lambda a)
    (hcurv : ∀ t ∈ Icc a b, c.totalCurvature B.family.metric lambda t = 0) :
    ∀ t ∈ Icc a b,
      c.totalCurvature B.family.metric lambda t + c.length B.family.metric lambda t ≤
      Real.exp ((B.C + B.B₀) * (t - a)) *
        (c.totalCurvature B.family.metric lambda a + c.length B.family.metric lambda a) := by
  have hC : 0 ≤ B.C := by
    rw [RicciBackground.C]
    nlinarith [B.B₀_nonneg, B.B₁_nonneg, B.B₂_nonneg]
  have hLnn : ∀ t, 0 ≤ c.length B.family.metric lambda t :=
    fun t => ProductCurve.length_nonneg B.family.metric lambda t c
  intro t ht
  have hexp : Real.exp (B.B₀ * (t - a)) ≤ Real.exp ((B.C + B.B₀) * (t - a)) := by
    rw [Real.exp_le_exp]
    nlinarith [ht.1, hC]
  have h1 : c.length B.family.metric lambda t ≤
      Real.exp (B.B₀ * (t - a)) * c.length B.family.metric lambda a := hlength t ht
  have h2 : Real.exp (B.B₀ * (t - a)) * c.length B.family.metric lambda a ≤
      Real.exp ((B.C + B.B₀) * (t - a)) * c.length B.family.metric lambda a :=
    mul_le_mul_of_nonneg_right hexp (hLnn a)
  have h3 : c.totalCurvature B.family.metric lambda t + c.length B.family.metric lambda t =
      c.length B.family.metric lambda t := by
    rw [hcurv t ht, zero_add]
  have h4 : c.totalCurvature B.family.metric lambda a + c.length B.family.metric lambda a =
      c.length B.family.metric lambda a := by
    rw [hcurv a ⟨le_rfl, B.lt.le⟩, zero_add]
  rw [h3, h4]
  exact h1.trans h2

def curveShorteningLeastAreaIntegratedBound
    (B : RicciBackground (I := I) (M := M) D a b) : Prop :=
  ∀ (γ : ℝ → ContinuousFreeLoop M),
    (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b) →
    ContinuousOn (loopFamilyLeastArea B.family.metric γ) (Icc a b) →
    ∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
      loopFamilyLeastArea B.family.metric γ t ≤
        Real.exp (2 * B.B₀ * (t - s)) *
          (loopFamilyLeastArea B.family.metric γ s +
            ∫ v in s..t, (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v)

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem curveShorteningLeastAreaIntegratedBound_of_slope
    (B : RicciBackground (I := I) (M := M) D a b)
    (h : curveShorteningLeastAreaSlope (I := I) (M := M) B) :
    curveShorteningLeastAreaIntegratedBound (I := I) (M := M) B :=
  fun γ hγ hcont s hs t ht => rfs_csf_swept_annulus B h γ hγ hcont s t hs ht

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem curveShorteningLeastAreaSlope_of_integratedBound
    (B : RicciBackground (I := I) (M := M) D a b)
    (h : curveShorteningLeastAreaIntegratedBound (I := I) (M := M) B) :
    curveShorteningLeastAreaSlope (I := I) (M := M) B := by
  intro γ hγ hcont t ht ε hε
  have hJnn : ∀ v ∈ Icc a b,
      0 ≤ (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v :=
    fun v _ => CurveMap.sweptDensity_nonneg (curveOfLoopFamily γ) B.family.metric (Icc a b) v
  have hint : ∀ s ∈ Icc a b, ∀ u ∈ Icc s b,
      loopFamilyLeastArea B.family.metric γ u ≤
        Real.exp (2 * B.B₀ * (u - s)) *
          (loopFamilyLeastArea B.family.metric γ s +
            ∫ v in s..u, (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) :=
    fun s hs u hu => h γ hγ hcont s hs u hu
  exact le_exp_mul_of_exp_integral_bound
    (fun u => loopFamilyLeastArea B.family.metric γ u)
    (fun v => (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v)
    (k := 2 * B.B₀) (mul_nonneg (by norm_num) B.B₀_nonneg) hJnn
    (continuousOn_sweptDensity B γ hγ) hint ht hε

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem curveShorteningLeastAreaSlope_iff_integratedBound
    (B : RicciBackground (I := I) (M := M) D a b) :
    curveShorteningLeastAreaSlope (I := I) (M := M) B ↔
      curveShorteningLeastAreaIntegratedBound (I := I) (M := M) B :=
  ⟨curveShorteningLeastAreaIntegratedBound_of_slope B,
    curveShorteningLeastAreaSlope_of_integratedBound B⟩

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem exists_right_slope_bound_data (k : ℝ) (hk : 0 ≤ k) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Icc (0 : ℝ) 1) ∧
      ∀ v ∈ Ico (0 : ℝ) 1, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, v + h ≤ 1 →
        (F (v + h) - F v) / h ≤ k * F v + ε := by
  refine ⟨fun _ => 1, continuousOn_const,
    fun v hv ε hε => ⟨1, one_pos, fun h hh hb => ?_⟩⟩
  rw [sub_self, zero_div]
  linarith [hk, hε]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
  [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem loopFamilyLeastArea_eq_zero_of_subsingleton [Subsingleton M]
    (g : ℝ → SmoothRiemannianMetric I M) (γ : ℝ → ContinuousFreeLoop M) (t : ℝ) :
    loopFamilyLeastArea g γ t = 0 := by
  have hmem : Width.diskArea (g t) (fun _ : Width.Disk => γ t 0) ∈
      Width.competitorAreas (g t) (γ t) := by
    refine ⟨⟨Width.constantLipschitzDisk (g t) (γ t 0), fun θ => ?_⟩, rfl⟩
    exact Subsingleton.elim _ _
  have h0 : Width.diskArea (g t) (fun _ : Width.Disk => γ t 0) = 0 :=
    Width.diskArea_const (g t) (γ t 0)
  rw [h0] at hmem
  refine le_antisymm ?_ ?_
  · exact csInf_le (Width.competitorAreas_bddBelow (g t) (γ t)) hmem
  · rw [loopFamilyLeastArea]
    exact le_csInf ⟨_, hmem⟩ (fun u hu => by
      rcases hu with ⟨v, rfl⟩
      exact Width.diskArea_nonneg (g t) v.1.map)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
  [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem sweptDensity_eq_zero_of_subsingleton [Subsingleton M]
    (g : ℝ → SmoothRiemannianMetric I M) (γ : ℝ → ContinuousFreeLoop M)
    (J : Set ℝ) (t : ℝ) :
    (curveOfLoopFamily γ).sweptDensity g J t = 0 := by
  have hvel : ∀ x, (curveOfLoopFamily γ).velocity (I := I) J x t = 0 := by
    intro x
    unfold CurveMap.velocity
    have hlift : (curveOfLoopFamily γ).lift x =
        fun _ : ℝ => (curveOfLoopFamily γ).lift x t := by
      funext u
      exact Subsingleton.elim _ _
    rw [hlift]
    rw [mfderivWithin_const (𝕜 := ℝ) (E := ℝ) (H := ℝ) (I := 𝓘(ℝ, ℝ)) (M := ℝ)
      (E' := E) (H' := H) (I' := I) (M' := M) (s := J) (x := t)
      (c := (curveOfLoopFamily γ).lift x t)]
    exact zero_apply 1
  have hpt : (fun x : ℝ => Real.sqrt (((curveOfLoopFamily γ).normSq g
        ((curveOfLoopFamily γ).velocity (I := I) J) x t)) * (curveOfLoopFamily γ).speed g x t) =
      fun _ : ℝ => 0 := by
    funext x
    have hns : (curveOfLoopFamily γ).normSq g
        ((curveOfLoopFamily γ).velocity (I := I) J) x t = 0 := by
      rw [CurveMap.normSq, hvel x]
      simp
    rw [hns]
    simp
  rw [CurveMap.sweptDensity, hpt, intervalIntegral.integral_zero]

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem curveShorteningLeastAreaSlope_of_subsingleton [Subsingleton M]
    (B : RicciBackground (I := I) (M := M) D a b) :
    curveShorteningLeastAreaSlope (I := I) (M := M) B := by
  intro γ hγ hcont t ht ε hε
  refine ⟨1, one_pos, fun h hh hb => ?_⟩
  rw [loopFamilyLeastArea_eq_zero_of_subsingleton B.family.metric γ (t + h),
    loopFamilyLeastArea_eq_zero_of_subsingleton B.family.metric γ t,
    sweptDensity_eq_zero_of_subsingleton B.family.metric γ (Icc a b) t]
  simp only [sub_self, zero_div, mul_zero, zero_add]
  linarith [hε]

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem curveShorteningLeastAreaIntegratedBound_of_subsingleton [Subsingleton M]
    (B : RicciBackground (I := I) (M := M) D a b) :
    curveShorteningLeastAreaIntegratedBound (I := I) (M := M) B :=
  curveShorteningLeastAreaIntegratedBound_of_slope B
    (curveShorteningLeastAreaSlope_of_subsingleton B)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SlopeEstimateReduction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/CompactConvexSourceLipschitz.lean ======
section


noncomputable section

open Bundle Set
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_compact_convex_source_riemannian_lipschitz
    (g : SmoothRiemannianMetric I M) {f : V → M} {s S : Set V}
    (hf : ContMDiffOn 𝓘(ℝ, V) I 1 f s) (hs : UniqueMDiffOn 𝓘(ℝ, V) s)
    (hS : IsCompact S) (hconv : Convex ℝ S) (hSs : S ⊆ s) :
    ∃ C : ℝ≥0, ∀ x ∈ S, ∀ y ∈ S,
      riemannianEDistOf g (f x) (f y) ≤ (C : ℝ≥0∞) * edist x y := by
  have hquad : Continuous (metricTimeBundleQuad (fun _ : ℝ => g) ({0} : Set ℝ)) :=
    (metricQuad_cont g).comp continuous_snd
  obtain ⟨L, hL, hbound⟩ := exists_sqrt_inner_mfderivWithin_le_of_isCompact
    (fun _ : ℝ => g) (isCompact_singleton (x := (0 : ℝ))) hquad
    hf hs.uniqueDiffOn hSs hS
  have hLnonneg : 0 ≤ L := zero_le_one.trans hL
  refine ⟨⟨L, hLnonneg⟩, fun x hx y hy => ?_⟩
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hspeed : ∀ w ∈ S, ∀ v : V,
      ‖mfderivWithin 𝓘(ℝ, V) I f s w v‖ₑ ≤ ENNReal.ofReal (L * ‖v‖) := by
    intro w hw v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    exact ENNReal.ofReal_le_ofReal (hbound 0 (mem_singleton 0) w hw v)
  have hdist := DifferentialGeometry.riemannianEDist_le_of_mfderivWithin_le
    hf hSs hspeed (hconv.segment_subset hx hy)
  change Manifold.riemannianEDist I (f x) (f y) ≤ _
  convert hdist using 1
  rw [ENNReal.ofReal_mul hLnonneg, ENNReal.ofReal_eq_coe_nnreal hLnonneg, edist_dist]
  rfl

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/CompactConvexSourceLipschitz.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SweptAnnulus.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
theorem CurveMap.continuous_sweptAnnulus (c : CurveMap M) {a b s t : ℝ}
    (hc : c.SmoothOn (I := I) (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) :
    Continuous (fun p : Width.Annulus => c p.2 (s + (t - s) * (p.1 : ℝ))) := by
  have hmem (r : Icc (0 : ℝ) 1) : s + (t - s) * (r : ℝ) ∈ Icc a b := by
    constructor
    · nlinarith [r.property.1, hs.1, ht.1]
    · nlinarith [r.property.2, ht.1, ht.2]
  have hreindex : Continuous (fun p : Icc (0 : ℝ) 1 × ℝ =>
      (p.2, s + (t - s) * (p.1 : ℝ))) := by fun_prop
  have hval : Continuous (fun p : Icc (0 : ℝ) 1 × ℝ =>
      c.lift p.2 (s + (t - s) * (p.1 : ℝ))) :=
    hc.continuousOn.comp_continuous hreindex
      (fun p => ⟨mem_univ _, hmem p.1⟩)
  exact (IsOpenQuotientMap.id.prodMap
    QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff.mp hval

theorem CurveMap.isLipschitz_sweptAnnulus (c : CurveMap M)
    (g : SmoothRiemannianMetric I M) {a b s t : ℝ}
    (hc : c.SmoothOn (I := I) (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) :
    ∃ C : ℝ≥0, ∀ p q : Width.Annulus,
      riemannianEDistOf g (c p.2 (s + (t - s) * (p.1 : ℝ)))
        (c q.2 (s + (t - s) * (q.1 : ℝ))) ≤ (C : ℝ≥0∞) * edist p q := by
  let f : ℝ × ℝ → M := fun p => c.lift p.2 (s + (t - s) * p.1)
  have hmap : MapsTo (fun p : ℝ × ℝ => (p.2, s + (t - s) * p.1))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (univ ×ˢ Icc a b) := by
    intro p hp
    refine ⟨mem_univ _, ?_, ?_⟩
    · nlinarith [hp.1.1, hs.1, ht.1]
    · nlinarith [hp.1.2, ht.1, ht.2]
  have hreindex : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2, s + (t - s) * p.1)) := by
    fun_prop
  have hreindexM : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : ℝ × ℝ => (p.2, s + (t - s) * p.1)) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    hreindex.contMDiff.contMDiffOn
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 f (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    (hc.comp hreindexM hmap).of_le (by simp)
  have huniq : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
    rw [uniqueMDiffOn_iff_uniqueDiffOn]
    exact (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  obtain ⟨C, hC⟩ := Geometry.exists_compact_convex_source_riemannian_lipschitz g hf huniq
    (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 2))
    (Set.prod_mono Subset.rfl (subset_univ (Icc (-1 : ℝ) 2)))
  refine ⟨C, fun p q => ?_⟩
  obtain ⟨x, d, hx0, hx1, hd0, hd1, hxp, hxdq, hdist⟩ :=
    DifferentialGeometry.Topology.exists_short_circle_lifts q.2 p.2
  have hx : x ∈ Icc (-1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hxd : x + d ∈ Icc (-1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hed : edist x (x + d) = edist p.2 q.2 := by
    rw [edist_dist, edist_dist, Real.dist_eq, show x - (x + d) = -d by ring,
      abs_neg, dist_comm p.2 q.2, hdist]
  have hpq : edist ((p.1 : ℝ), x) ((q.1 : ℝ), x + d) = edist p q := by
    rw [Prod.edist_eq, Prod.edist_eq, hed]
    rfl
  have hbound := hC ((p.1 : ℝ), x) ⟨p.1.property, hx⟩
    ((q.1 : ℝ), x + d) ⟨q.1.property, hxd⟩
  simpa only [f, lift, hxp, hxdq, hpq] using hbound

noncomputable def CurveMap.sweptAnnulus (c : CurveMap M)
    (g : SmoothRiemannianMetric I M) {a b s t : ℝ}
    (hc : c.SmoothOn (I := I) (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) : Width.LipschitzAnnulus g where
  map := ⟨fun p => c p.2 (s + (t - s) * (p.1 : ℝ)), c.continuous_sweptAnnulus hc hs ht⟩
  isLipschitz := c.isLipschitz_sweptAnnulus g hc hs ht

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem CurveMap.riemannianAreaDensity_sweptAnnulus_le (c : CurveMap M)
    (g : SmoothRiemannianMetric I M) {a b s t : ℝ}
    (hc : c.SmoothOn (I := I) (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (hst : s < t)
    (z : ℂ) (hz : z.re ∈ Ioo (0 : ℝ) 1) :
    Geometry.riemannianAreaDensity g
        (fun w : ℂ => c.lift w.im (s + (t - s) * w.re)) z ≤
      (t - s) * Real.sqrt (c.normSq (fun _ => g) (c.velocity (I := I) (Icc a b))
        z.im (s + (t - s) * z.re)) *
          c.speed (fun _ => g) z.im (s + (t - s) * z.re) := by
  let tau := s + (t - s) * z.re
  let F : ℝ × ℝ → M := fun p => c.lift p.1 p.2
  let P : ℂ → ℝ × ℝ := fun w => (w.im, s + (t - s) * w.re)
  have htau : tau ∈ Ioo a b := by
    dsimp only [tau]
    constructor
    · nlinarith [hs.1, hz.1]
    · nlinarith [ht.2, hz.2]
  have hnhds : (univ : Set ℝ) ×ˢ Icc a b ∈ 𝓝 (z.im, tau) :=
    prod_mem_nhds (Filter.univ_mem) (Icc_mem_nhds htau.1 htau.2)
  have hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I F (z.im, tau) :=
    ((hc (z.im, tau) ⟨mem_univ _, Ioo_subset_Icc_self htau⟩).contMDiffAt hnhds).mdifferentiableAt (by simp)
  have hP : HasFDerivAt P (Complex.imCLM.prod ((t - s) • Complex.reCLM)) z := by
    simpa only [P, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using!
      Complex.imCLM.hasFDerivAt.prodMk
        (((Complex.reCLM.hasFDerivAt).const_mul (t - s)).const_add s)
  have hchain : mfderiv 𝓘(ℝ, ℂ) I (F ∘ P) z =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I F (z.im, tau)).comp
        (Complex.imCLM.prod ((t - s) • Complex.reCLM)) := by
    rw [mfderiv_comp z hF hP.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hP.fderiv]
    rfl
  have htime : mfderiv 𝓘(ℝ, ℝ × ℝ) I F (z.im, tau) (0, 1) =
      c.velocity (I := I) (Icc a b) z.im tau := by
    have hin : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun u : ℝ => (z.im, u)) tau := by
      exact (differentiableAt_const z.im).prodMk differentiableAt_id |>.mdifferentiableAt
    have heq := mfderiv_comp_apply tau hF hin (1 : ℝ)
    rw [mfderiv_eq_fderiv, (hasFDerivAt_prodMk_right z.im tau).fderiv] at heq
    rw [CurveMap.velocity, mfderivWithin_of_mem_nhds (Icc_mem_nhds htau.1 htau.2)]
    exact heq.symm
  have hspace : mfderiv 𝓘(ℝ, ℝ × ℝ) I F (z.im, tau) (1, 0) =
      c.X (I := I) z.im tau := by
    have hin : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun u : ℝ => (u, tau)) z.im := by
      exact differentiableAt_id.prodMk (differentiableAt_const tau) |>.mdifferentiableAt
    have heq := mfderiv_comp_apply z.im hF hin (1 : ℝ)
    rw [mfderiv_eq_fderiv, (hasFDerivAt_prodMk_left z.im tau).fderiv] at heq
    exact heq.symm
  have hre : mfderiv 𝓘(ℝ, ℂ) I (F ∘ P) z (1 : ℂ) =
      (t - s) • c.velocity (I := I) (Icc a b) z.im tau := by
    rw [hchain]
    change mfderiv 𝓘(ℝ, ℝ × ℝ) I F (z.im, tau) (0, (t - s) * 1) = _
    rw [mul_one]
    let Df : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I F (z.im, tau)
    change Df (0, t - s) = _
    rw [show ((0, t - s) : ℝ × ℝ) = (t - s) • ((0, 1) : ℝ × ℝ) by simp,
      map_smul]
    exact congrArg (fun v : E => (t - s) • v) htime
  have him : mfderiv 𝓘(ℝ, ℂ) I (F ∘ P) z Complex.I = c.X (I := I) z.im tau := by
    rw [hchain]
    change mfderiv 𝓘(ℝ, ℝ × ℝ) I F (z.im, tau) (1, (t - s) * 0) = _
    rw [mul_zero]
    exact hspace
  have hle := Geometry.riemannianAreaDensity_le_mfderiv_speeds g (F ∘ P) z
  rw [hre, him] at hle
  have hscale : Real.sqrt (g.inner (c.lift z.im tau)
      ((t - s) • c.velocity (I := I) (Icc a b) z.im tau)
      ((t - s) • c.velocity (I := I) (Icc a b) z.im tau)) =
      (t - s) * Real.sqrt (g.inner (c.lift z.im tau)
        (c.velocity (I := I) (Icc a b) z.im tau)
        (c.velocity (I := I) (Icc a b) z.im tau)) := by
    have hmul : g.inner (c.lift z.im tau)
        ((t - s) • c.velocity (I := I) (Icc a b) z.im tau)
        ((t - s) • c.velocity (I := I) (Icc a b) z.im tau) =
        (t - s) ^ 2 * g.inner (c.lift z.im tau)
          (c.velocity (I := I) (Icc a b) z.im tau)
          (c.velocity (I := I) (Icc a b) z.im tau) := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      abs_of_pos (sub_pos.mpr hst)]
  exact hle.trans_eq (congrArg
    (fun x => x * c.speed (fun _ => g) z.im tau) hscale)

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem CurveMap.annulusArea_sweptAnnulus_self (c : CurveMap M)
    (g : SmoothRiemannianMetric I M) {a b s : ℝ}
    (hc : c.SmoothOn (I := I) (Icc a b)) (hs : s ∈ Icc a b) :
    Width.annulusArea g (c.sweptAnnulus g hc hs ⟨le_rfl, hs.2⟩).map = 0 := by
  let A := c.sweptAnnulus g hc hs ⟨le_rfl, hs.2⟩
  let U : ℂ → M := fun z => c.lift z.im s
  have hconv : Convex ℝ Width.annulusRectangle :=
    ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm)
  have hext : EqOn (Width.annulusExtension A.map) U Width.annulusRectangle := by
    intro z hz
    rw [Width.annulusExtension_agrees _ hz]
    simp [A, CurveMap.sweptAnnulus, U, CurveMap.lift]
  have hzero (z : ℂ) : Geometry.riemannianAreaDensity g U z = 0 := by
    let f : ℝ → M := fun x => c.lift x s
    let phase : ℂ → ℝ := Complex.im
    have hf : MDifferentiableAt 𝓘(ℝ, ℝ) I f (phase z) :=
      (c.smooth_slice hc hs).mdifferentiableAt (by simp)
    have hp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) phase z :=
      Complex.imCLM.mdifferentiableAt
    have hcomp : U = f ∘ phase := by rfl
    have hd := mfderiv_comp z hf hp
    let A : ℝ →L[ℝ] TangentSpace I (f (phase z)) := mfderiv 𝓘(ℝ, ℝ) I f (phase z)
    let B : ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) phase z
    have hcol (w : ℂ) :
        mfderiv 𝓘(ℝ, ℂ) I (f ∘ phase) z w = B w • A 1 := by
      have he := congrArg (fun L : ℂ →L[ℝ] TangentSpace I (f (phase z)) => L w) hd
      change mfderiv 𝓘(ℝ, ℂ) I (f ∘ phase) z w = A (B w) at he
      calc
        _ = A (B w) := he
        _ = A (B w • (1 : ℝ)) := congrArg A (by simp)
        _ = B w • A 1 := A.map_smul _ _
    rw [hcomp]
    unfold Geometry.riemannianAreaDensity Geometry.tangentTwoJacobian
    rw [hcol, hcol]
    simp only [map_smul, smul_apply, smul_eq_mul]
    apply Real.sqrt_eq_zero_of_nonpos
    exact le_of_eq (by ring)
  unfold Width.annulusArea
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet Width.annulusRectangle by
      unfold Width.annulusRectangle; measurability),
    Width.parametricJacobian_ae_eq_riemannianAreaDensity_of_convex g U hconv]
    with z hz hzdensity
  exact ((Width.parametricJacobian_congr_on g hext hz).trans hzdensity).trans (hzero z)

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [I.Boundaryless]
    {D : RealTimeInterval} {a b : ℝ}

omit [CompactSpace M] [I.Boundaryless] in
theorem CurveMap.riemannianAreaDensity_sweptAnnulus_metric_le
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : CurveMap M) {s t : ℝ} (hc : c.SmoothOn (I := I) (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (hst : s < t)
    (z : ℂ) (hz : z.re ∈ Ioo (0 : ℝ) 1) :
    Geometry.riemannianAreaDensity (B.family.metric t)
        (fun w : ℂ => c.lift w.im (s + (t - s) * w.re)) z ≤
      (Real.exp (2 * B.B₀ * (t - s)) * (t - s)) *
        (Real.sqrt (c.normSq B.family.metric (c.velocity (I := I) (Icc a b))
          z.im (s + (t - s) * z.re)) *
            c.speed B.family.metric z.im (s + (t - s) * z.re)) := by
  let tau := s + (t - s) * z.re
  have htau : tau ∈ Icc s t := by
    dsimp only [tau]
    constructor <;> nlinarith [hz.1, hz.2]
  have htauab : tau ∈ Icc a b := ⟨hs.1.trans htau.1, htau.2.trans ht.2⟩
  have hmetric (p : M) (v : TangentSpace I p) :
      (B.family.metric t).inner p v v ≤
        Real.exp (2 * B.B₀ * (t - s)) * (B.family.metric tau).inner p v v := by
    have h := B.inner_le_exp_mul_inner ⟨hs.1.trans ht.1, ht.2⟩ htauab p v
    rw [abs_of_nonneg (sub_nonneg.mpr htau.2)] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_left htau.1 t) (mul_nonneg (by norm_num) B.B₀_nonneg)))
      (DifferentialGeometry.metric_inner_self_nonneg _ _ _))
  have hmetricArea := Geometry.riemannianAreaDensity_metric_upper
    (B.family.metric tau) (B.family.metric t) (Real.exp_pos (2 * B.B₀ * (t - s)))
    hmetric (fun w : ℂ => c.lift w.im (s + (t - s) * w.re)) z
  have hpoint := c.riemannianAreaDensity_sweptAnnulus_le (B.family.metric tau) hc hs ht hst z hz
  have hle := hmetricArea.trans (mul_le_mul_of_nonneg_left hpoint (Real.exp_pos _).le)
  simpa only [CurveMap.normSq, CurveMap.speed, tau, mul_assoc] using hle

private theorem CurveMap.annulusArea_sweptAnnulus_le_of_lt
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : CurveMap M) {s t : ℝ} (hc : c.SmoothOn (I := I) (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (hst : s < t) :
    Width.annulusArea (B.family.metric t) (c.sweptAnnulus (B.family.metric t) hc hs ht).map ≤
      Real.exp (2 * B.B₀ * (t - s)) *
        ∫ v in s..t, c.sweptDensity B.family.metric (Icc a b) v := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let A := c.sweptAnnulus (B.family.metric t) hc hs ht
  let U : ℂ → M := fun z => c.lift z.im (s + (t - s) * z.re)
  let f := Geometry.riemannianAreaDensity (B.family.metric t) U
  let tau : ℝ → ℝ := fun v => s + (t - s) * v
  let C : ℝ := Real.exp (2 * B.B₀ * (t - s))
  let q : ℝ × ℝ → ℝ := fun p =>
    Real.sqrt (c.normSq B.family.metric (c.velocity (I := I) (Icc a b)) p.1 p.2) *
      c.speed B.family.metric p.1 p.2
  have hq : ContinuousOn q (univ ×ˢ Icc a b) := c.continuousOn_sweptIntegrand B hc
  have htaumem (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : tau v ∈ Icc a b := by
    dsimp only [tau]
    constructor
    · nlinarith [hv.1, hs.1]
    · nlinarith [hv.2, ht.2]
  have hconv : Convex ℝ Width.annulusRectangle :=
    ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm)
  have hext : EqOn (Width.annulusExtension A.map) U Width.annulusRectangle := by
    intro z hz
    rw [Width.annulusExtension_agrees _ hz]
    rfl
  have hjac : Width.parametricJacobian (B.family.metric t)
      (Width.annulusExtension A.map) Width.annulusRectangle =ᵐ[volume.restrict Width.annulusRectangle]
        f := by
    filter_upwards [ae_restrict_mem (show MeasurableSet Width.annulusRectangle by
        unfold Width.annulusRectangle; measurability),
      Width.parametricJacobian_ae_eq_riemannianAreaDensity_of_convex
        (B.family.metric t) U hconv] with z hz hzdensity
    exact (Width.parametricJacobian_congr_on (B.family.metric t) hext hz).trans hzdensity
  have hf : IntegrableOn f Analysis.unitSquare := A.integrable_jacobian.congr hjac
  have harea : Width.annulusArea (B.family.metric t) A.map =
      ∫ z in Analysis.unitSquare, f z := integral_congr_ae hjac
  have hprod : Integrable (fun p : ℝ × ℝ => f (Complex.measurableEquivRealProd.symm p))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact Analysis.integrable_unitSquare_coordinates hf
  have hS : ContinuousOn (fun v => c.sweptDensity B.family.metric (Icc a b) v) (Icc a b) :=
    continuousOn_intervalIntegral_of_continuousOn_rectangle B.lt.le
      (hq.mono (Set.prod_mono (subset_univ _) Subset.rfl))
  have hR : ContinuousOn (fun v => (C * (t - s)) *
      c.sweptDensity B.family.metric (Icc a b) (tau v)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (hS.comp (by fun_prop) htaumem)
  have htime : ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1), v ∈ Ioo (0 : ℝ) 1 := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hbound : ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1),
      (∫ theta in Icc (0 : ℝ) 1, f (Complex.measurableEquivRealProd.symm (v, theta))) ≤
        (C * (t - s)) * c.sweptDensity B.family.metric (Icc a b) (tau v) := by
    filter_upwards [htime, hprod.prod_right_ae] with v hv hvint
    have hslice : ContinuousOn (fun theta => q (theta, tau v)) (Icc (0 : ℝ) 1) :=
      hq.comp (by fun_prop) (fun theta _ => ⟨mem_univ _, htaumem v (Ioo_subset_Icc_self hv)⟩)
    have hpoint : ∀ theta : ℝ,
        f (Complex.measurableEquivRealProd.symm (v, theta)) ≤ (C * (t - s)) * q (theta, tau v) :=
      fun theta => c.riemannianAreaDensity_sweptAnnulus_metric_le B hc hs ht hst
        (Complex.measurableEquivRealProd.symm (v, theta)) hv
    calc
      _ ≤ ∫ theta in Icc (0 : ℝ) 1, (C * (t - s)) * q (theta, tau v) :=
        integral_mono_ae hvint (hslice.const_mul _).integrableOn_Icc
          (ae_of_all _ hpoint)
      _ = (C * (t - s)) * c.sweptDensity B.family.metric (Icc a b) (tau v) := by
        rw [integral_const_mul]
        congr 1
        rw [CurveMap.sweptDensity, intervalIntegral.integral_of_le zero_le_one,
          integral_Icc_eq_integral_Ioc]
  rw [harea, Analysis.integral_unitSquare_eq_iterated hf]
  calc
    _ ≤ ∫ v in Icc (0 : ℝ) 1,
        (C * (t - s)) * c.sweptDensity B.family.metric (Icc a b) (tau v) :=
      integral_mono_ae hprod.integral_prod_left hR.integrableOn_Icc hbound
    _ = C * ∫ v in s..t, c.sweptDensity B.family.metric (Icc a b) v := by
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, mul_assoc]
      congr 1
      have h := intervalIntegral.smul_integral_comp_add_mul
        (c.sweptDensity B.family.metric (Icc a b)) (a := (0 : ℝ)) (b := 1) (t - s) s
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at h
      rw [show s + (t - s) = t by ring] at h
      exact h

theorem CurveMap.annulusArea_sweptAnnulus_le
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : CurveMap M) {s t : ℝ} (hc : c.SmoothOn (I := I) (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) :
    Width.annulusArea (B.family.metric t) (c.sweptAnnulus (B.family.metric t) hc hs ht).map ≤
      Real.exp (2 * B.B₀ * (t - s)) *
        ∫ v in s..t, c.sweptDensity B.family.metric (Icc a b) v := by
  rcases ht.1.eq_or_lt with hst | hst
  · subst t
    rw [c.annulusArea_sweptAnnulus_self (B.family.metric s) hc hs,
      intervalIntegral.integral_same, mul_zero]
  · exact c.annulusArea_sweptAnnulus_le_of_lt B hc hs ht hst

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
theorem loopFamily_homotopic_of_smoothOn
    (γ : ℝ → Surgery.Topology.ContinuousFreeLoop M) {a b s t : ℝ}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) : (γ s).Homotopic (γ t) := by
  refine ⟨{
    toFun := fun p => γ (s + (t - s) * (p.1 : ℝ)) p.2
    continuous_toFun := (curveOfLoopFamily γ).continuous_sweptAnnulus hγ hs ht
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro θ
    simp
  · intro θ
    simp

theorem loopFamilyLeastArea_eq_zero_of_not_isContractibleLoop
    (g : ℝ → SmoothRiemannianMetric I M) (γ : ℝ → Surgery.Topology.ContinuousFreeLoop M)
    (t : ℝ) (hγ : ¬ Surgery.Topology.IsContractibleLoop (γ t)) :
    loopFamilyLeastArea g γ t = 0 := by
  rw [loopFamilyLeastArea, Width.competitorAreas_eq_empty_of_not_isContractibleLoop _ _ hγ,
    Real.sInf_empty]

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
    [I.Boundaryless] {D : RealTimeInterval} {a b : ℝ}

theorem loopFamilyLeastArea_le_add_annulusArea
    (g : SmoothRiemannianMetric I M)
    (γ : ℝ → Surgery.Topology.ContinuousFreeLoop M) {s t : ℝ}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) :
    loopFamilyLeastArea (fun _ => g) γ t ≤ loopFamilyLeastArea (fun _ => g) γ s +
      Width.annulusArea g ((curveOfLoopFamily γ).sweptAnnulus g hγ hs ht).map := by
  by_cases hctr : Surgery.Topology.IsContractibleLoop (γ s)
  · have htt : t ∈ Icc a b := ⟨hs.1.trans ht.1, ht.2⟩
    have hctr' : Surgery.Topology.IsContractibleLoop (γ t) := by
      obtain ⟨q, hq⟩ := hctr
      exact ⟨q, (loopFamily_homotopic_of_smoothOn γ hγ hs ht).symm.trans hq⟩
    let A := (curveOfLoopFamily γ).sweptAnnulus g hγ hs ht
    refine Width.leastArea_le_add_of_disk_attachment g (γ s) (γ t) hctr hctr'
      ((regularLoopSlice γ hγ s hs).isLipschitz g)
      ((regularLoopSlice γ hγ t htt).isLipschitz g) A ?_
    intro u
    refine Width.disk_annulus_gluing g (γ s) (γ t) u A ?_ ?_
    · intro θ
      simp [A, CurveMap.sweptAnnulus, curveOfLoopFamily]
    · intro θ
      simp [A, CurveMap.sweptAnnulus, curveOfLoopFamily]
  · have hctr' : ¬ Surgery.Topology.IsContractibleLoop (γ t) := by
      rintro ⟨q, hq⟩
      exact hctr ⟨q, (loopFamily_homotopic_of_smoothOn γ hγ hs ht).trans hq⟩
    rw [loopFamilyLeastArea_eq_zero_of_not_isContractibleLoop _ γ s hctr,
      loopFamilyLeastArea_eq_zero_of_not_isContractibleLoop _ γ t hctr', zero_add]
    exact Width.annulusArea_nonneg g _

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [I.Boundaryless]
    {D : RealTimeInterval} {a b : ℝ}

theorem loopFamilyLeastArea_le_exp_mul_add_integral_sweptDensity
    (B : RicciBackground (I := I) (M := M) D a b)
    (γ : ℝ → Surgery.Topology.ContinuousFreeLoop M) {s t : ℝ}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) :
    loopFamilyLeastArea B.family.metric γ t ≤ Real.exp (2 * B.B₀ * (t - s)) *
      (loopFamilyLeastArea B.family.metric γ s +
        ∫ v in s..t, (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have htt : t ∈ Icc a b := ⟨hs.1.trans ht.1, ht.2⟩
  have hmetric : loopFamilyLeastArea (fun _ => B.family.metric t) γ s ≤
      Real.exp (2 * B.B₀ * (t - s)) * loopFamilyLeastArea B.family.metric γ s := by
    by_cases hctr : Surgery.Topology.IsContractibleLoop (γ s)
    · exact B.leastArea_le_exp_mul_leastArea_of_le hs htt ht.1 (γ s) hctr
        ((regularLoopSlice γ hγ s hs).isLipschitz (B.family.metric s))
        ((regularLoopSlice γ hγ s hs).isLipschitz (B.family.metric t))
    · rw [loopFamilyLeastArea_eq_zero_of_not_isContractibleLoop _ γ s hctr,
        loopFamilyLeastArea_eq_zero_of_not_isContractibleLoop _ γ s hctr, mul_zero]
  have hattach := loopFamilyLeastArea_le_add_annulusArea (B.family.metric t) γ hγ hs ht
  have harea := (curveOfLoopFamily γ).annulusArea_sweptAnnulus_le B hγ hs ht
  calc
    loopFamilyLeastArea B.family.metric γ t ≤
        loopFamilyLeastArea (fun _ => B.family.metric t) γ s +
          Width.annulusArea (B.family.metric t)
            ((curveOfLoopFamily γ).sweptAnnulus (B.family.metric t) hγ hs ht).map := hattach
    _ ≤ Real.exp (2 * B.B₀ * (t - s)) * loopFamilyLeastArea B.family.metric γ s +
        Real.exp (2 * B.B₀ * (t - s)) *
          ∫ v in s..t, (curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v :=
      add_le_add hmetric harea
    _ = _ := (mul_add _ _ _).symm

theorem RicciBackground.curveShorteningLeastAreaIntegratedBound
    (B : RicciBackground (I := I) (M := M) D a b) :
    curveShorteningLeastAreaIntegratedBound B := by
  intro γ hγ _ s hs t ht
  exact loopFamilyLeastArea_le_exp_mul_add_integral_sweptDensity B γ hγ hs ht

theorem RicciBackground.curveShorteningLeastAreaSlope
    (B : RicciBackground (I := I) (M := M) D a b) :
    curveShorteningLeastAreaSlope B := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact curveShorteningLeastAreaSlope_of_integratedBound B B.curveShorteningLeastAreaIntegratedBound

end

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SweptAnnulus.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/PreparedGlobalFlow.lean ======
section


noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width CurveShortening

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [T2Space Q] [CompactSpace Q]
  {P : Type*} [TopologicalSpace P] [CompactSpace P]
  {D : RealTimeInterval} {a b : ℝ}

theorem exists_continuous_prepared_ramp_family_on_Icc
    (B : RicciBackground (I := I) (M := Q) D a b)
    (lambda : ℝ) (hlambda : 0 < lambda)
    {N : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := Q) N)
    (prepared : RegularFamily (I := I) (Q := Q) P)
    (hsmooth : HasContinuousSmoothLoopJets e prepared) :
    ∃ solutions : P → ProductCurve Q,
      @Continuous P (ProductCurve Q) inferInstance
        (smoothProductCylinderTopology e (Icc a b)) solutions ∧
      ∀ p, (solutions p).IsSolutionOn B.family.metric lambda (Icc a b) ∧
        (solutions p).IsRampOn B.family.metric lambda (Icc a b) ∧
        (solutions p).degree = 1 ∧
        ∀ z, (solutions p).map z a = ((prepared p).1 z, z) := by
  obtain ⟨d, had, hdb, seed, hseed, hseedsol, _, _⟩ :=
    exists_continuous_prepared_ramp_family_curvature_bound B lambda hlambda e prepared hsmooth
  choose solutions hsol hramp hagree using fun p =>
    (seed p).exists_ramp_solution_on_Icc B lambda hlambda had hdb
      (hseedsol p).1 (hseedsol p).2.1
  have htrace (p : P) (z : Surgery.Topology.Circle) :
      (solutions p).map z a = (seed p).map z a := hagree p z a ⟨le_rfl, had.le⟩
  refine ⟨solutions, continuous_product_solution_family_of_initial_agreement B lambda hlambda
    had e seed hseed (fun p => (hseedsol p).1) solutions hsol htrace, ?_⟩
  intro p
  have hycont : Continuous (fun x => (solutions p).y x a) :=
    (contDiffOn_univ.mp ((hsol p).smooth.2.comp
      (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun x _ => ⟨mem_univ x, le_rfl, B.lt.le⟩))).continuous
  have hseedcont : Continuous (fun x => (seed p).y x a) :=
    (contDiffOn_univ.mp ((hseedsol p).1.smooth.2.comp
      (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun x _ => ⟨mem_univ x, le_rfl, had.le⟩))).continuous
  have hdegree : (solutions p).degree = 1 :=
    ((solutions p).degree_eq_of_snd_map_eq (seed p) hycont.continuousOn hseedcont.continuousOn
      (fun z => congrArg Prod.snd (htrace p z))).trans (hseedsol p).2.2.1
  exact ⟨hsol p, hramp p, hdegree, fun z => (htrace p z).trans ((hseedsol p).2.2.2 z)⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/PreparedGlobalFlow.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/Flow.lean ======
section




noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width CurveShortening

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [SigmaCompactSpace Q] [hT2 : T2Space Q] [hCompact : CompactSpace Q]
    [hConnected : ConnectedSpace Q] [hBoundary : I.Boundaryless]
    {D : RealTimeInterval} {a b : ℝ}

include hT2 hCompact hConnected hBoundary

omit [SigmaCompactSpace Q] in
theorem rfs_prepared_family_flow (B : RicciBackground (I := I) (M := Q) D a b)
    {d : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := Q) d)
    (prepared : RegularFamily (I := I) (Q := Q) (Sphere 2))
    (hsmooth : HasContinuousSmoothLoopJets e prepared)
    (lambda : ℝ) (hlambda : 0 < lambda) :
    ∃ solutions : Sphere 2 → ProductCurve Q,
      ∃ projected : C(Icc a b, RegularFamily (I := I) (Q := Q) (Sphere 2)),
        @Continuous (Sphere 2) (ProductCurve Q) inferInstance
          (smoothProductCylinderTopology e (Icc a b)) solutions ∧
        (∀ p, (solutions p).IsSolutionOn B.family.metric lambda (Icc a b) ∧
          (solutions p).IsRampOn B.family.metric lambda (Icc a b) ∧
          (solutions p).degree = 1 ∧
          ∀ z, (solutions p).map z a = ((prepared p).1 z, z)) ∧
        (∀ t : Icc a b, ∀ p z,
          ((projected t) p).1 z = (solutions p).projection z t) ∧
        projected ⟨a, le_rfl, B.lt.le⟩ = prepared ∧
        (∀ t : Icc a b, HasContinuousSmoothLoopJets e (projected t)) ∧
        ∀ t : Icc a b,
          FreeHomotopyClass.mk (contractibleRegularLoopInclusion.comp (projected t)) =
            FreeHomotopyClass.mk (contractibleRegularLoopInclusion.comp prepared) := by
  obtain ⟨solutions, hcont, hsol⟩ :=
    exists_continuous_prepared_ramp_family_on_Icc B lambda hlambda e prepared hsmooth
  obtain ⟨projected, hproj, hstart, hsmooth', hclass⟩ :=
    exists_projected_regular_family e B.lt solutions hcont (fun p => (hsol p).1.smooth)
      prepared (fun p z => congrArg Prod.fst ((hsol p).2.2.2 z))
  exact ⟨solutions, projected, hcont, hsol, hproj, hstart, hsmooth', hclass⟩


private def rampThetabar (B₀ C L₀ Θ₀ a b : ℝ) : ℝ :=
  (Θ₀ + L₀) * Real.exp ((C + B₀) * (b - a))

private def rampAbar (B₀ C L₀ Θ₀ A a b : ℝ) : ℝ :=
  Real.exp (2 * B₀ * (b - a)) * (A + (b - a) * rampThetabar B₀ C L₀ Θ₀ a b)

private def rampCup (B₀ C L₀ Θ₀ A a b : ℝ) : ℝ :=
  Real.exp (2 * B₀ * (b - a)) * (2 * B₀ * rampAbar B₀ C L₀ Θ₀ A a b +
    rampThetabar B₀ C L₀ Θ₀ a b)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace Q] hT2 hCompact hConnected
  hBoundary in
theorem productCurve_length_nonneg (g : ℝ → SmoothRiemannianMetric I Q) (lambda t : ℝ)
    (c : ProductCurve Q) : 0 ≤ c.length g lambda t := by
  rw [ProductCurve.length, ProductCurve.integral]
  exact intervalIntegral.integral_nonneg zero_le_one
    (fun x _ => mul_nonneg zero_le_one (c.speed_nonneg g lambda x t))

omit [SigmaCompactSpace Q] hCompact hConnected hBoundary in
theorem rfs_ramp_uniform_bounds_of_product_bounds
    (B : RicciBackground (I := I) (M := Q) D a b)
    (L₀ Theta₀ Ainit : ℝ) (hL₀ : 0 ≤ L₀) (hTheta₀ : 0 ≤ Theta₀) (hAinit : 0 ≤ Ainit)
    (hproduct : ∀ (lambda : ℝ), 0 < lambda → lambda ≤ 1 → ∀ c : ProductCurve Q,
      c.IsSolutionOn B.family.metric lambda (Icc a b) →
      c.length B.family.metric lambda a ≤ L₀ →
      c.totalCurvature B.family.metric lambda a ≤ Theta₀ →
      ∀ t ∈ Icc a b,
        c.length B.family.metric lambda t ≤ Real.exp (B.B₀ * (t - a)) * L₀ ∧
        (∫ v in a..t, c.energy B.family.metric lambda v) ≤
          Real.exp (B.B₀ * (t - a)) * L₀ ∧
        c.totalCurvature B.family.metric lambda t + c.length B.family.metric lambda t ≤
          Real.exp ((B.C + B.B₀) * (t - a)) * (Theta₀ + L₀))
    (harea : ∀ (lambda : ℝ), 0 < lambda → lambda ≤ 1 → ∀ c : ProductCurve Q,
      c.IsSolutionOn B.family.metric lambda (Icc a b) →
      ∀ γ : ℝ → ContinuousFreeLoop Q,
        (∀ t ∈ Icc a b, ∀ z, γ t z = c.projection z t) →
        (∀ t ∈ Icc a b, IsContractibleLoop (γ t)) →
        c.length B.family.metric lambda a ≤ L₀ →
        c.totalCurvature B.family.metric lambda a ≤ Theta₀ →
        loopFamilyLeastArea B.family.metric γ a ≤ Ainit →
        ContinuousOn (loopFamilyLeastArea B.family.metric γ) (Icc a b) ∧
        (∀ t ∈ Icc a b, 0 ≤ loopFamilyLeastArea B.family.metric γ t ∧
          loopFamilyLeastArea B.family.metric γ t ≤
            rampAbar B.B₀ B.C L₀ Theta₀ Ainit a b) ∧
        (∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
          loopFamilyLeastArea B.family.metric γ t - loopFamilyLeastArea B.family.metric γ s ≤
            rampCup B.B₀ B.C L₀ Theta₀ Ainit a b * (t - s))) :
    let delta := b - a
    let Lbar := Real.exp (B.B₀ * delta) * L₀
    let Thetabar := (Theta₀ + L₀) * Real.exp ((B.C + B.B₀) * delta)
    let Abar := Real.exp (2 * B.B₀ * delta) * (Ainit + delta * Thetabar)
    let Cup := Real.exp (2 * B.B₀ * delta) * (2 * B.B₀ * Abar + Thetabar)
    ∀ lambda : ℝ, 0 < lambda → lambda ≤ 1 → ∀ c : ProductCurve Q,
      c.IsSolutionOn B.family.metric lambda (Icc a b) →
      c.IsRampOn B.family.metric lambda (Icc a b) → c.degree = 1 →
      ∀ γ : ℝ → ContinuousFreeLoop Q,
        (∀ t ∈ Icc a b, ∀ z, γ t z = c.projection z t) →
        (∀ t ∈ Icc a b, IsContractibleLoop (γ t)) →
        c.length B.family.metric lambda a ≤ L₀ →
        c.totalCurvature B.family.metric lambda a ≤ Theta₀ →
        loopFamilyLeastArea B.family.metric γ a ≤ Ainit →
        ContinuousOn (loopFamilyLeastArea B.family.metric γ) (Icc a b) ∧
        (∀ t ∈ Icc a b,
          c.length B.family.metric lambda t ≤ Lbar ∧
          c.totalCurvature B.family.metric lambda t ≤ Thetabar ∧
          0 ≤ loopFamilyLeastArea B.family.metric γ t ∧
          loopFamilyLeastArea B.family.metric γ t ≤ Abar) ∧
        (∫ t in a..b, c.energy B.family.metric lambda t) ≤ Lbar ∧
        ∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
          loopFamilyLeastArea B.family.metric γ t - loopFamilyLeastArea B.family.metric γ s ≤
            Cup * (t - s) := by
  dsimp only [rampThetabar, rampAbar, rampCup]
  let _ := hAinit
  intro lambda hlambda hlambda_one c hsol _hramp _hdeg γ hγ hctr hlen0 hcurv0 hAinit0
  have hC : 0 ≤ B.C + B.B₀ := by
    rw [RicciBackground.C]
    linarith [B.B₀_nonneg, B.B₁_nonneg, B.B₂_nonneg]
  have hTnn : 0 ≤ Theta₀ + L₀ := by linarith
  obtain ⟨hcont, hrange, hslope⟩ :=
    harea lambda hlambda hlambda_one c hsol γ hγ hctr hlen0 hcurv0 hAinit0
  have hkeys := hproduct lambda hlambda hlambda_one c hsol hlen0 hcurv0
  refine ⟨hcont, ?_, ?_, fun s hs t ht => ?_⟩
  · intro t ht
    have hlen_le : c.length B.family.metric lambda t ≤
        Real.exp (B.B₀ * (b - a)) * L₀ :=
      (hkeys t ht).1.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) B.B₀_nonneg)) hL₀)
    have hcurv_le : c.totalCurvature B.family.metric lambda t ≤
        (Theta₀ + L₀) * Real.exp ((B.C + B.B₀) * (b - a)) := by
      have hexp : Real.exp ((B.C + B.B₀) * (t - a)) ≤
          Real.exp ((B.C + B.B₀) * (b - a)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hC)
      have hstep : Real.exp ((B.C + B.B₀) * (t - a)) * (Theta₀ + L₀) ≤
          (Theta₀ + L₀) * Real.exp ((B.C + B.B₀) * (b - a)) := by
        rw [mul_comm (Real.exp ((B.C + B.B₀) * (t - a))) (Theta₀ + L₀)]
        exact mul_le_mul_of_nonneg_left hexp hTnn
      have hlen_nn := productCurve_length_nonneg B.family.metric lambda t c
      linarith [(hkeys t ht).2.2, hstep, hlen_nn]
    exact ⟨hlen_le, hcurv_le, (hrange t ht).1, (hrange t ht).2⟩
  · have hb := (hkeys b ⟨B.lt.le, le_rfl⟩).2.1
    simpa only [sub_self] using hb
  · exact hslope s hs t ht

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ Q] [SigmaCompactSpace Q]
  hT2 hCompact hConnected hBoundary in
private theorem productCurve_slice_y_sub_const (c c₀ : ProductCurve Q) (t t₀ : ℝ)
    (hc : c.SmoothOn (I := I) {t}) (hc₀ : c₀.SmoothOn (I := I) {t₀})
    (hmap : ∀ z, c.map z t = c₀.map z t₀) :
    ∃ k : ℝ, ∀ x, c.y x t - c₀.y x t₀ = k := by
  have hcy : Continuous (fun x : ℝ => c.y x t) := by
    have hz : ContDiffOn ℝ ∞ (fun z : ℝ => (z, t)) univ := by fun_prop
    have h := hc.2.comp hz (fun z _ => ⟨mem_univ z, mem_singleton t⟩)
    exact continuousOn_univ.mp h.continuousOn
  have hc₀y : Continuous (fun x : ℝ => c₀.y x t₀) := by
    have hz : ContDiffOn ℝ ∞ (fun z : ℝ => (z, t₀)) univ := by fun_prop
    have h := hc₀.2.comp hz (fun z _ => ⟨mem_univ z, mem_singleton t₀⟩)
    exact continuousOn_univ.mp h.continuousOn
  have hcont : Continuous (fun x : ℝ => c.y x t - c₀.y x t₀) := hcy.sub hc₀y
  have hint : ∀ x, ∃ n : ℤ, c.y x t - c₀.y x t₀ = (n : ℝ) := by
    intro x
    have hcoe : ((c.y x t - c₀.y x t₀ : ℝ) : Surgery.Topology.Circle) = 0 := by
      rw [AddCircle.coe_sub, c.lift_eq x t, c₀.lift_eq x t₀, hmap (x : Surgery.Topology.Circle),
        sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hcoe
    exact ⟨n, by simpa using hn.symm⟩
  have hconst : ∀ x, c.y x t - c₀.y x t₀ = c.y 0 t - c₀.y 0 t₀ := by
    intro x
    obtain ⟨n, hn⟩ := hint x
    obtain ⟨m, hm⟩ := hint 0
    have hnm : n = m := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : (c.y x t - c₀.y x t₀) + 1 / 2 ∈
            Set.Icc (c.y x t - c₀.y x t₀) (c.y 0 t - c₀.y 0 t₀) := by
          refine ⟨by linarith, ?_⟩
          have h1 : n + 1 ≤ m := by omega
          have h2 : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
          rw [hn, hm]
          linarith
        obtain ⟨z, _, hz⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ x)
          (Set.mem_univ 0) hcont.continuousOn hmem
        obtain ⟨nz, hnz⟩ := hint z
        have hz' : (nz : ℝ) = (n : ℝ) + 1 / 2 := by
          rw [← hnz]
          simpa only [hn] using hz
        have hcast : ((2 * nz : ℤ) : ℝ) = ((2 * n + 1 : ℤ) : ℝ) := by push_cast; linarith
        have hzi : 2 * nz = 2 * n + 1 := Int.cast_inj.mp hcast
        omega
      · have hmem : (c.y 0 t - c₀.y 0 t₀) + 1 / 2 ∈
            Set.Icc (c.y 0 t - c₀.y 0 t₀) (c.y x t - c₀.y x t₀) := by
          refine ⟨by linarith, ?_⟩
          have h1 : m + 1 ≤ n := by omega
          have h2 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
          rw [hn, hm]
          linarith
        obtain ⟨z, _, hz⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ 0)
          (Set.mem_univ x) hcont.continuousOn hmem
        obtain ⟨nz, hnz⟩ := hint z
        have hz' : (nz : ℝ) = (m : ℝ) + 1 / 2 := by
          rw [← hnz]
          simpa only [hm] using hz
        have hcast : ((2 * nz : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by push_cast; linarith
        have hzi : 2 * nz = 2 * m + 1 := Int.cast_inj.mp hcast
        omega
    rw [hn, hm, hnm]
  exact ⟨c.y 0 t - c₀.y 0 t₀, hconst⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace Q]
  hT2 hCompact hConnected hBoundary in
private theorem productCurve_slice_speed_eq (g : SmoothRiemannianMetric I Q) (lambda : ℝ)
    (c c₀ : ProductCurve Q) (t t₀ : ℝ)
    (hc : c.SmoothOn (I := I) {t}) (hc₀ : c₀.SmoothOn (I := I) {t₀})
    (hmap : ∀ z, c.map z t = c₀.map z t₀) :
    ∀ x, c.speed (fun _ => g) lambda x t = c₀.speed (fun _ => g) lambda x t₀ := by
  obtain ⟨k, hk⟩ := productCurve_slice_y_sub_const c c₀ t t₀ hc hc₀ hmap
  have hky : (fun z : ℝ => c.y z t) = fun z : ℝ => c₀.y z t₀ + k := by
    funext z
    linarith [hk z]
  have hd : ∀ x, deriv (fun z : ℝ => c.y z t) x = deriv (fun z : ℝ => c₀.y z t₀) x := by
    intro x
    rw [hky, deriv_add_const]
  have hM : (fun y : ℝ => (c.map (y : Surgery.Topology.Circle) t).1) =
      fun y : ℝ => (c₀.map (y : Surgery.Topology.Circle) t₀).1 := by
    funext y
    exact congrArg Prod.fst (hmap (y : Surgery.Topology.Circle))
  intro x
  have hxM : (c.map (x : Surgery.Topology.Circle) t).1 =
      (c₀.map (x : Surgery.Topology.Circle) t₀).1 :=
    congrArg Prod.fst (hmap (x : Surgery.Topology.Circle))
  simp only [ProductCurve.speed, ProductCurve.inner, ProductCurve.X, ProductCurve.projection,
    CurveMap.lift, CurveMap.X]
  rw [hM, hxM, hd x]
  rfl

omit [CompleteSpace E] [SigmaCompactSpace Q] hT2 hCompact hConnected hBoundary in
private theorem productCurve_slice_curvatureSq_eq (g : SmoothRiemannianMetric I Q) (lambda : ℝ)
    (c c₀ : ProductCurve Q) (t t₀ : ℝ)
    (hc : c.SmoothOn (I := I) {t}) (hc₀ : c₀.SmoothOn (I := I) {t₀})
    (hmap : ∀ z, c.map z t = c₀.map z t₀) :
    ∀ x, c.curvatureSq (fun _ => g) lambda x t =
      c₀.curvatureSq (fun _ => g) lambda x t₀ := by
  obtain ⟨k, hk⟩ := productCurve_slice_y_sub_const c c₀ t t₀ hc hc₀ hmap
  have hY : (fun z : ℝ => deriv (fun w : ℝ => c.y w t) z) =
      fun z : ℝ => deriv (fun w : ℝ => c₀.y w t₀) z := by
    funext z
    have hky : (fun w : ℝ => c.y w t) = fun w : ℝ => c₀.y w t₀ + k := by
      funext w
      linarith [hk w]
    rw [hky, deriv_add_const]
  have hspd := productCurve_slice_speed_eq g lambda c c₀ t t₀ hc hc₀ hmap
  have hM : (fun y : ℝ => (c.map (y : Surgery.Topology.Circle) t).1) =
      fun y : ℝ => (c₀.map (y : Surgery.Topology.Circle) t₀).1 := by
    funext y
    exact congrArg Prod.fst (hmap (y : Surgery.Topology.Circle))
  have hUT : ∀ z : ℝ,
      ((c.unitTangent (fun _ => g) lambda z t).1 : E) =
        ((c₀.unitTangent (fun _ => g) lambda z t₀).1 : E) := by
    intro z
    simp only [ProductCurve.unitTangent, ProductCurve.X, ProductCurve.projection, CurveMap.lift,
      CurveMap.X]
    rw [hM, hspd z]
    rfl
  have hUT2 : ∀ z : ℝ,
      (c.unitTangent (fun _ => g) lambda z t).2 =
        (c₀.unitTangent (fun _ => g) lambda z t₀).2 := by
    intro z
    simp only [ProductCurve.unitTangent, ProductCurve.X]
    rw [hspd z, congrFun hY z]
    rfl
  have hfield1 : (fun z : ℝ => (c.unitTangent (fun _ => g) lambda z t).1) =
      fun z : ℝ => (c₀.unitTangent (fun _ => g) lambda z t₀).1 := funext hUT
  have hfield2 : (fun z : ℝ => (c.unitTangent (fun _ => g) lambda z t).2) =
      fun z : ℝ => (c₀.unitTangent (fun _ => g) lambda z t₀).2 := funext hUT2
  intro x
  have hxM : (c.map (x : Surgery.Topology.Circle) t).1 =
      (c₀.map (x : Surgery.Topology.Circle) t₀).1 :=
    congrArg Prod.fst (hmap (x : Surgery.Topology.Circle))
  simp only [ProductCurve.curvatureSq, ProductCurve.curvatureVector, ProductCurve.Ds,
    ProductCurve.Dx, ProductCurve.normSq, ProductCurve.inner,
    ProductCurve.projection, CurveMap.lift]
  rw [hfield1, hfield2, hM, hxM, hspd x]
  rfl

omit [CompleteSpace E] [SigmaCompactSpace Q] hT2 hCompact hConnected hBoundary in
private theorem productCurve_slice_curvature_eq (g : SmoothRiemannianMetric I Q) (lambda : ℝ)
    (c c₀ : ProductCurve Q) (t t₀ : ℝ)
    (hc : c.SmoothOn (I := I) {t}) (hc₀ : c₀.SmoothOn (I := I) {t₀})
    (hmap : ∀ z, c.map z t = c₀.map z t₀) :
    ∀ x, c.curvature (fun _ => g) lambda x t = c₀.curvature (fun _ => g) lambda x t₀ := by
  intro x
  rw [ProductCurve.curvature, ProductCurve.curvature]
  exact congrArg Real.sqrt (productCurve_slice_curvatureSq_eq g lambda c c₀ t t₀ hc hc₀ hmap x)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace Q]
  hT2 hCompact hConnected hBoundary in
private theorem productCurve_slice_length_eq (g : SmoothRiemannianMetric I Q) (lambda : ℝ)
    (c c₀ : ProductCurve Q) (t t₀ : ℝ)
    (hc : c.SmoothOn (I := I) {t}) (hc₀ : c₀.SmoothOn (I := I) {t₀})
    (hmap : ∀ z, c.map z t = c₀.map z t₀) :
    c.length (fun _ => g) lambda t = c₀.length (fun _ => g) lambda t₀ := by
  simp only [ProductCurve.length, ProductCurve.integral]
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  rw [one_mul, one_mul, productCurve_slice_speed_eq g lambda c c₀ t t₀ hc hc₀ hmap x]

omit [CompleteSpace E] [SigmaCompactSpace Q] hT2 hCompact hConnected hBoundary in
private theorem productCurve_slice_totalCurvature_eq (g : SmoothRiemannianMetric I Q) (lambda : ℝ)
    (c c₀ : ProductCurve Q) (t t₀ : ℝ)
    (hc : c.SmoothOn (I := I) {t}) (hc₀ : c₀.SmoothOn (I := I) {t₀})
    (hmap : ∀ z, c.map z t = c₀.map z t₀) :
    c.totalCurvature (fun _ => g) lambda t = c₀.totalCurvature (fun _ => g) lambda t₀ := by
  simp only [ProductCurve.totalCurvature, ProductCurve.integral]
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  rw [productCurve_slice_curvature_eq g lambda c c₀ t t₀ hc hc₀ hmap x,
    productCurve_slice_speed_eq g lambda c c₀ t t₀ hc hc₀ hmap x]

omit [SigmaCompactSpace Q] hCompact hConnected hBoundary in
theorem rfs_prepared_family_solution_initial_bounds
    (B : RicciBackground (I := I) (M := Q) D a b) (lambda L₀ Theta₀ : ℝ)
    (prepared : RegularFamily (I := I) (Q := Q) (Sphere 2))
    (solutions : Sphere 2 → ProductCurve Q)
    (hinitial : ∀ p, (initialRamp (prepared p).1).SmoothOn (I := I) {0} ∧
      (initialRamp (prepared p).1).length (fun _ => B.family.metric a) lambda 0 ≤ L₀ ∧
      (initialRamp (prepared p).1).totalCurvature (fun _ => B.family.metric a) lambda 0 ≤ Theta₀)
    (hsol : ∀ p, (solutions p).IsSolutionOn B.family.metric lambda (Icc a b))
    (hmap : ∀ p z, (solutions p).map z a = ((prepared p).1 z, z)) :
    ∀ p, (solutions p).length B.family.metric lambda a ≤ L₀ ∧
      (solutions p).totalCurvature B.family.metric lambda a ≤ Theta₀ := by
  intro p
  have haI : ({a} : Set ℝ) ⊆ Icc a b := by
    intro x hx
    rw [mem_singleton_iff] at hx
    subst hx
    exact ⟨le_rfl, B.lt.le⟩
  have hs : (solutions p).SmoothOn (I := I) {a} :=
    ⟨(hsol p).smooth.1.mono (Set.prod_mono Subset.rfl haI),
      (hsol p).smooth.2.mono (Set.prod_mono Subset.rfl haI)⟩
  have hmap' : ∀ z, (solutions p).map z a = (initialRamp ((prepared p).1)).map z 0 := by
    intro z
    rw [hmap p z]
    rfl
  have hlen := productCurve_slice_length_eq (B.family.metric a) lambda (solutions p)
    (initialRamp ((prepared p).1)) a 0 hs (hinitial p).1 hmap'
  have hcurv := productCurve_slice_totalCurvature_eq (B.family.metric a) lambda (solutions p)
    (initialRamp ((prepared p).1)) a 0 hs (hinitial p).1 hmap'
  have hlenβ : (solutions p).length (fun _ => B.family.metric a) lambda a =
      (solutions p).length B.family.metric lambda a := rfl
  have hcurvβ : (solutions p).totalCurvature (fun _ => B.family.metric a) lambda a =
      (solutions p).totalCurvature B.family.metric lambda a := rfl
  refine ⟨?_, ?_⟩
  · rw [← hlenβ]
    exact hlen.trans_le (hinitial p).2.1
  · rw [← hcurvβ]
    exact hcurv.trans_le (hinitial p).2.2

omit hCompact hConnected hBoundary in
def RampProductBounds (B : RicciBackground (I := I) (M := Q) D a b) : Prop :=
  ∀ (L Theta : ℝ), 0 ≤ L → 0 ≤ Theta → ∀ (lambda : ℝ), 0 < lambda → lambda ≤ 1 →
    ∀ c : ProductCurve Q,
      c.IsSolutionOn B.family.metric lambda (Icc a b) →
      c.length B.family.metric lambda a ≤ L →
      c.totalCurvature B.family.metric lambda a ≤ Theta →
      ∀ t ∈ Icc a b,
        c.length B.family.metric lambda t ≤ Real.exp (B.B₀ * (t - a)) * L ∧
        c.length B.family.metric lambda b ≤
          Real.exp (B.B₀ * (b - t)) * c.length B.family.metric lambda t ∧
        (∫ v in a..t, c.energy B.family.metric lambda v) ≤
          Real.exp (B.B₀ * (t - a)) * L ∧
        c.totalCurvature B.family.metric lambda t + c.length B.family.metric lambda t ≤
          Real.exp ((B.C + B.B₀) * (t - a)) * (Theta + L)

omit hCompact hConnected hBoundary in
def RampProjectedLength (B : RicciBackground (I := I) (M := Q) D a b) : Prop :=
  ∀ (lambda : ℝ), 0 < lambda → lambda ≤ 1 → ∀ c : ProductCurve Q,
    c.IsSolutionOn B.family.metric lambda (Icc a b) →
    ∀ γ : ℝ → ContinuousFreeLoop Q, (∀ z, γ b z = c.projection z b) →
      loopLength (B.family.metric b) (γ b) ≤ c.length B.family.metric lambda b

omit [SigmaCompactSpace Q] hCompact hConnected hBoundary in
theorem rfs_ramp_projected_length (B : RicciBackground (I := I) (M := Q) D a b) :
    RampProjectedLength (I := I) (Q := Q) (D := D) (a := a) (b := b) B := by
  intro lambda hlambda hlambda_one c hsol γ hγ
  have hlift : Width.loopLift (γ b) = fun t => c.projection.lift t b := by
    funext t
    simp only [Width.loopLift]
    exact hγ (t : Surgery.Topology.Circle)
  have hb : b ∈ Icc a b := ⟨B.lt.le, le_rfl⟩
  have hspeed_cont : Continuous (fun t => c.speed B.family.metric lambda t b) :=
    (c.speed_contDiff_of_immersedOn B.family.metric lambda hlambda hsol.smooth hsol.immersed b
      hb).continuous
  have hlen : c.length B.family.metric lambda b =
      ∫ t in Icc (0 : ℝ) 1, c.speed B.family.metric lambda t b := by
    rw [ProductCurve.length, ProductCurve.integral,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
    simp
  rw [Width.loopLength_eq_integral_curveSpeed, hlift, hlen]
  refine MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun t => Real.sqrt_nonneg _)
    (hspeed_cont.continuousOn.integrableOn_Icc) (Filter.Eventually.of_forall fun t => ?_)
  exact ProductCurve.projection_speed_le c B.family.metric lambda t b

omit hCompact hConnected hBoundary in
def RampAreaBounds (B : RicciBackground (I := I) (M := Q) D a b) (Ainit : ℝ) : Prop :=
  ∀ (L Theta : ℝ), 0 ≤ L → 0 ≤ Theta → ∀ (lambda : ℝ), 0 < lambda → lambda ≤ 1 →
    ∀ c : ProductCurve Q,
      c.IsSolutionOn B.family.metric lambda (Icc a b) →
      c.length B.family.metric lambda a ≤ L →
      c.totalCurvature B.family.metric lambda a ≤ Theta →
      ∀ γ : ℝ → ContinuousFreeLoop Q,
        (∀ t ∈ Icc a b, ∀ z, γ t z = c.projection z t) →
        (∀ t ∈ Icc a b, IsContractibleLoop (γ t)) →
        loopFamilyLeastArea B.family.metric γ a ≤ Ainit →
        ContinuousOn (loopFamilyLeastArea B.family.metric γ) (Icc a b) ∧
        (∀ t ∈ Icc a b, 0 ≤ loopFamilyLeastArea B.family.metric γ t ∧
          loopFamilyLeastArea B.family.metric γ t ≤
            Real.exp (2 * B.B₀ * (b - a)) *
              (Ainit + (b - a) * ((Theta + L) * Real.exp ((B.C + B.B₀) * (b - a))))) ∧
        (∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
          loopFamilyLeastArea B.family.metric γ t - loopFamilyLeastArea B.family.metric γ s ≤
            Real.exp (2 * B.B₀ * (b - a)) *
              (2 * B.B₀ * (Real.exp (2 * B.B₀ * (b - a)) *
                  (Ainit + (b - a) * ((Theta + L) * Real.exp ((B.C + B.B₀) * (b - a))))) +
                (Theta + L) * Real.exp ((B.C + B.B₀) * (b - a))) * (t - s))

omit [SigmaCompactSpace Q] hCompact hConnected hBoundary in
theorem rfs_ramp_uniform_bounds_of_frontier
    (B : RicciBackground (I := I) (M := Q) D a b)
    (L₀ Theta₀ Ainit : ℝ) (hL₀ : 0 ≤ L₀) (hTheta₀ : 0 ≤ Theta₀) (hAinit : 0 ≤ Ainit)
    (hproduct : RampProductBounds (I := I) (Q := Q) (D := D) (a := a) (b := b) B)
    (harea : RampAreaBounds (I := I) (Q := Q) (D := D) (a := a) (b := b) B Ainit) :
    let delta := b - a
    let Lbar := Real.exp (B.B₀ * delta) * L₀
    let Thetabar := (Theta₀ + L₀) * Real.exp ((B.C + B.B₀) * delta)
    let Abar := Real.exp (2 * B.B₀ * delta) * (Ainit + delta * Thetabar)
    let Cup := Real.exp (2 * B.B₀ * delta) * (2 * B.B₀ * Abar + Thetabar)
    ∀ lambda : ℝ, 0 < lambda → lambda ≤ 1 → ∀ c : ProductCurve Q,
      c.IsSolutionOn B.family.metric lambda (Icc a b) →
      c.IsRampOn B.family.metric lambda (Icc a b) → c.degree = 1 →
      ∀ γ : ℝ → ContinuousFreeLoop Q,
        (∀ t ∈ Icc a b, ∀ z, γ t z = c.projection z t) →
        (∀ t ∈ Icc a b, IsContractibleLoop (γ t)) →
        c.length B.family.metric lambda a ≤ L₀ →
        c.totalCurvature B.family.metric lambda a ≤ Theta₀ →
        loopFamilyLeastArea B.family.metric γ a ≤ Ainit →
        ContinuousOn (loopFamilyLeastArea B.family.metric γ) (Icc a b) ∧
        (∀ t ∈ Icc a b,
          c.length B.family.metric lambda t ≤ Lbar ∧
          c.totalCurvature B.family.metric lambda t ≤ Thetabar ∧
          0 ≤ loopFamilyLeastArea B.family.metric γ t ∧
          loopFamilyLeastArea B.family.metric γ t ≤ Abar) ∧
        (∫ t in a..b, c.energy B.family.metric lambda t) ≤ Lbar ∧
        ∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
          loopFamilyLeastArea B.family.metric γ t - loopFamilyLeastArea B.family.metric γ s ≤
            Cup * (t - s) := by
  refine rfs_ramp_uniform_bounds_of_product_bounds B L₀ Theta₀ Ainit hL₀ hTheta₀ hAinit
    (fun lambda hlambda hlambda_one c hsol hlen hcurv t ht => ?_)
    (fun lambda hlambda hlambda_one c hsol γ hγ hctr hlen hcurv hA => ?_)
  · obtain ⟨h₁, -, h₃, h₄⟩ := hproduct L₀ Theta₀ hL₀ hTheta₀ lambda hlambda hlambda_one c hsol
      hlen hcurv t ht
    exact ⟨h₁, h₃, h₄⟩
  · simpa only [rampThetabar, rampAbar, rampCup] using harea L₀ Theta₀ hL₀ hTheta₀ lambda
      hlambda hlambda_one c hsol hlen hcurv γ hγ hctr hA

omit [SigmaCompactSpace Q] hCompact hConnected hBoundary in
def RampFamilyFlowSolutions (B : RicciBackground (I := I) (M := Q) D a b) {d : ℕ}
    (e : SmoothLoopEmbedding (I := I) (Q := Q) d)
    (prepared : RegularFamily (I := I) (Q := Q) (Sphere 2)) (lambda : ℝ) : Prop :=
  ∃ solutions : Sphere 2 → ProductCurve Q,
    @Continuous (Sphere 2) (ProductCurve Q) inferInstance
      (smoothProductCylinderTopology e (Icc a b)) solutions ∧
    ∀ p, (solutions p).IsSolutionOn B.family.metric lambda (Icc a b) ∧
      (solutions p).IsRampOn B.family.metric lambda (Icc a b) ∧
      (solutions p).degree = 1 ∧
      ∀ z, (solutions p).map z a = ((prepared p).1 z, z)

omit [SigmaCompactSpace Q] hCompact hConnected hBoundary in
def RampFamilyProjectedDeformation (B : RicciBackground (I := I) (M := Q) D a b) {d : ℕ}
    (e : SmoothLoopEmbedding (I := I) (Q := Q) d)
    (prepared : RegularFamily (I := I) (Q := Q) (Sphere 2)) (lambda : ℝ) : Prop :=
  ∀ solutions : Sphere 2 → ProductCurve Q,
    @Continuous (Sphere 2) (ProductCurve Q) inferInstance
      (smoothProductCylinderTopology e (Icc a b)) solutions →
    (∀ p, (solutions p).IsSolutionOn B.family.metric lambda (Icc a b) ∧
      (solutions p).IsRampOn B.family.metric lambda (Icc a b) ∧
      (solutions p).degree = 1 ∧
      ∀ z, (solutions p).map z a = ((prepared p).1 z, z)) →
    ∃ projected : C(Icc a b, RegularFamily (I := I) (Q := Q) (Sphere 2)),
      (∀ t : Icc a b, ∀ p z,
        ((projected t) p).1 z = (solutions p).projection z t) ∧
      projected ⟨a, le_rfl, B.lt.le⟩ = prepared ∧
      (∀ t : Icc a b, HasContinuousSmoothLoopJets e (projected t)) ∧
      ∀ t : Icc a b,
        FreeHomotopyClass.mk (contractibleRegularLoopInclusion.comp (projected t)) =
          FreeHomotopyClass.mk (contractibleRegularLoopInclusion.comp prepared)

omit [SigmaCompactSpace Q] hCompact hConnected hBoundary in
theorem rfs_prepared_family_flow_of_frontier (B : RicciBackground (I := I) (M := Q) D a b)
    {d : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := Q) d)
    (prepared : RegularFamily (I := I) (Q := Q) (Sphere 2))
    (hsmooth : HasContinuousSmoothLoopJets e prepared)
    (lambda : ℝ) (hlambda : 0 < lambda) (hlambda_one : lambda ≤ 1)
    (hsolutions : RampFamilyFlowSolutions (I := I) (Q := Q) (D := D) (a := a) (b := b) B e prepared
      lambda)
    (hprojected : RampFamilyProjectedDeformation (I := I) (Q := Q) (D := D) (a := a) (b := b) B e
      prepared lambda) :
    ∃ solutions : Sphere 2 → ProductCurve Q,
      ∃ projected : C(Icc a b, RegularFamily (I := I) (Q := Q) (Sphere 2)),
        @Continuous (Sphere 2) (ProductCurve Q) inferInstance
          (smoothProductCylinderTopology e (Icc a b)) solutions ∧
        (∀ p, (solutions p).IsSolutionOn B.family.metric lambda (Icc a b) ∧
          (solutions p).IsRampOn B.family.metric lambda (Icc a b) ∧
          (solutions p).degree = 1 ∧
          ∀ z, (solutions p).map z a = ((prepared p).1 z, z)) ∧
        (∀ t : Icc a b, ∀ p z,
          ((projected t) p).1 z = (solutions p).projection z t) ∧
        projected ⟨a, le_rfl, B.lt.le⟩ = prepared ∧
        (∀ t : Icc a b, HasContinuousSmoothLoopJets e (projected t)) ∧
        ∀ t : Icc a b,
          FreeHomotopyClass.mk (contractibleRegularLoopInclusion.comp (projected t)) =
            FreeHomotopyClass.mk (contractibleRegularLoopInclusion.comp prepared) := by
  let _ := hsmooth
  let _ := hlambda
  let _ := hlambda_one
  obtain ⟨solutions, hcont, hdata⟩ := hsolutions
  obtain ⟨projected, hproj, hat, hjets, hclass⟩ := hprojected solutions hcont hdata
  exact ⟨solutions, projected, hcont, hdata, hproj, hat, hjets, hclass⟩

theorem rfs_ramp_uniform_bounds (B : RicciBackground (I := I) (M := Q) D a b)
    (L₀ Theta₀ Ainit : ℝ) (hL₀ : 0 ≤ L₀) (hTheta₀ : 0 ≤ Theta₀) (hAinit : 0 ≤ Ainit) :
    let delta := b - a
    let Lbar := Real.exp (B.B₀ * delta) * L₀
    let Thetabar := (Theta₀ + L₀) * Real.exp ((B.C + B.B₀) * delta)
    let Abar := Real.exp (2 * B.B₀ * delta) * (Ainit + delta * Thetabar)
    let Cup := Real.exp (2 * B.B₀ * delta) * (2 * B.B₀ * Abar + Thetabar)
    ∀ lambda : ℝ, 0 < lambda → lambda ≤ 1 → ∀ c : ProductCurve Q,
      c.IsSolutionOn B.family.metric lambda (Icc a b) →
      c.IsRampOn B.family.metric lambda (Icc a b) → c.degree = 1 →
      ∀ γ : ℝ → ContinuousFreeLoop Q,
        (∀ t ∈ Icc a b, ∀ z, γ t z = c.projection z t) →
        (∀ t ∈ Icc a b, IsContractibleLoop (γ t)) →
        c.length B.family.metric lambda a ≤ L₀ →
        c.totalCurvature B.family.metric lambda a ≤ Theta₀ →
        loopFamilyLeastArea B.family.metric γ a ≤ Ainit →
        ContinuousOn (loopFamilyLeastArea B.family.metric γ) (Icc a b) ∧
        (∀ t ∈ Icc a b,
          c.length B.family.metric lambda t ≤ Lbar ∧
          c.totalCurvature B.family.metric lambda t ≤ Thetabar ∧
          0 ≤ loopFamilyLeastArea B.family.metric γ t ∧
          loopFamilyLeastArea B.family.metric γ t ≤ Abar) ∧
        (∫ t in a..b, c.energy B.family.metric lambda t) ≤ Lbar ∧
        ∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
          loopFamilyLeastArea B.family.metric γ t - loopFamilyLeastArea B.family.metric γ s ≤
            Cup * (t - s) := by
  have hcurv : curveShorteningTotalCurvatureBound (I := I) (M := Q) B := by
    intro lambda hlambda _ c hc t ht
    exact c.totalCurvature_add_length_le_exp B lambda hlambda
      (uniqueDiffOn_Icc B.lt) hc B.lt Subset.rfl Subset.rfl a t
      ⟨le_rfl, B.lt.le⟩ ht
  refine rfs_ramp_uniform_bounds_of_product_bounds B L₀ Theta₀ Ainit hL₀ hTheta₀ hAinit
    (fun lambda hlambda _ c hsol hlen htot t ht => ?_)
    (fun lambda hlambda hlambda_one c hsol γ hγ hctr hlen htot hA => ?_)
  · have hbounds := (c.length_energy_bounds B lambda hlambda (uniqueDiffOn_Icc B.lt)
      hsol B.lt Subset.rfl Subset.rfl).2.2 a ⟨le_rfl, B.lt.le⟩ t ht
    refine ⟨hbounds.1.trans (mul_le_mul_of_nonneg_left hlen (Real.exp_nonneg _)),
      hbounds.2.trans (mul_le_mul_of_nonneg_left hlen (Real.exp_nonneg _)), ?_⟩
    exact (hcurv lambda hlambda (by assumption) c hsol t ht).trans
      (mul_le_mul_of_nonneg_left (add_le_add htot hlen) (Real.exp_nonneg _))
  · have hagree : ∀ z t, t ∈ Icc a b → γ t z = c.projection z t :=
      fun z t ht => hγ t ht z
    have hγsmooth : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b) := by
      rw [CurveMap.SmoothOn]
      refine hsol.smooth.1.congr ?_
      intro p hp
      exact hagree (p.1 : AddCircle (1 : ℝ)) p.2 hp.2
    have hcont := continuousOn_loopFamilyLeastArea_of_contractible B γ hγsmooth hctr
    obtain ⟨hrange, hslope⟩ := rfs_csf_projection_upper_control B
      B.curveShorteningLeastAreaSlope hcurv L₀ Theta₀ Ainit hL₀ hTheta₀ hAinit
      lambda hlambda hlambda_one c hsol γ hagree hctr hcont hlen htot hA
    exact ⟨hcont, hrange, hslope⟩

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [T2Space Q] [CompactSpace Q] [I.Boundaryless]
    {D : RealTimeInterval} {a b : ℝ}

theorem rfs_ramp_area_bounds (B : RicciBackground (I := I) (M := Q) D a b)
    (Ainit : ℝ) (hAinit : 0 ≤ Ainit) : RampAreaBounds B Ainit := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro L Theta hL hTheta lambda hlambda hlambda_one c hsol hlen htot γ hγ hctr hLa
  let _ : Nonempty Q := ⟨γ a 0⟩
  have hcurv : curveShorteningTotalCurvatureBound (I := I) (M := Q) B := by
    intro lambda hlambda _ c hc t ht
    exact c.totalCurvature_add_length_le_exp B lambda hlambda
      (uniqueDiffOn_Icc B.lt) hc B.lt Subset.rfl Subset.rfl a t
      ⟨le_rfl, B.lt.le⟩ ht
  have hagree : ∀ z t, t ∈ Icc a b → γ t z = c.projection z t := fun z t ht => hγ t ht z
  have hγsmooth : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b) := by
    rw [CurveMap.SmoothOn]
    refine hsol.smooth.1.congr ?_
    intro p hp
    exact hagree (p.1 : AddCircle (1 : ℝ)) p.2 hp.2
  have hcont := continuousOn_loopFamilyLeastArea_of_contractible B γ hγsmooth hctr
  obtain ⟨hrange, hslope⟩ := rfs_csf_projection_upper_control B
    B.curveShorteningLeastAreaSlope hcurv L Theta Ainit hL hTheta hAinit
    lambda hlambda hlambda_one c hsol γ hagree hctr hcont hlen htot hLa
  exact ⟨hcont, hrange, hslope⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/Flow.lean ======
