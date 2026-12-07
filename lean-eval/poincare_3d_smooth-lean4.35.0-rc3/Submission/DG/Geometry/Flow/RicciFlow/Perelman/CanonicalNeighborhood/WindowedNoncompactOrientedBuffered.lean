-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedNoncompactPositiveBuffered.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/DiagonalCoverModel.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/DiagonalCoverCanonical.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedDiagonalBuffered.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedNeckCanonicalLimit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/StrongNeckCanonical.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedCylinderBuffered.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedNoncompactOrientedBuffered.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCapCollar
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedCapBufferedLimit
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NoncompactPositiveBufferedCap
import Submission.DG.Geometry.Metric.RicciSoliton.CylinderQuotients
import Submission.DG.Geometry.Metric.Pullback.LocalComposition
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderCoverScalarNormalization
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ShrinkingCylinderMetric
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.DiagonalCanonicalWitness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapRegionStructure
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedCanonicalBoundsLimit
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedCanonicalDomainLimit
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedNeckLimit
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckCapCompactDomains
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBall
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointDerivatives
import Submission.DG.Analysis.Integration.Measure.Riemannian.Properties
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BufferedCanonical
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ShrinkingCylinderNecks
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.OrientedCylinderExclusion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedNoncompactPositiveBuffered.lean ======
section


set_option autoImplicit false

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold I3 ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem exists_buffered_image_with_cap_neck_charts_of_windowed_models_of_noncompact_positive_limit
    {D : ℕ → RealTimeInterval} {S : ∀ i, SolutionOn (I := I3) (M := M i) (D i)}
    (hS : ∀ i, IsSolutionOn (S i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
    {kappaL : ℝ} (hL : IsAncientKappaSolution kappaL L)
    (hnoncompact : NoncompactSpace L.M)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (L.S.base.metric 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn L.S.base.metric (W (phi i)).model.S.base.metric
          (F.map i) K (Icc (-A) 0) order eta))
    (hscalar : L.S.scalar 0 L.basepoint = 1) {alpha : ℝ}
    (ha : 0 < alpha) (hasmall : alpha < 1 / 11) (H : ℝ) :
    ∃ (eps A C0 C : ℝ), 0 < eps ∧ eps < neckModelTolerance (alpha / 4) ∧ 1 ≤ C ∧
      ∃ K : CanonicalWitness L.S eps A C0 L.basepoint 0,
        ∃ (cap : LocalCap L.S eps L.basepoint 0 K.domain.carrier) (v : L.M)
          (neck : StrongNeck L.S eps v 0),
          (∃ depth, K.alternative = CanonicalAlternative.cap cap depth) ∧
          cap.tubeMap = neck.map ∧ v ∈ cap.tube ∧ cap.chain.count = 1 ∧
          (∀ j : Fin cap.chain.count, cap.chain.centers j = v ∧ HEq (cap.chain.necks j) neck ∧
            cap.chain.lo j = 0 ∧ cap.chain.hi j = 1) ∧
          ∀ᶠ i in atTop,
            ∃ Ki : CanonicalWitness (S (phi i)) (2 * (alpha / 4)) (max A 2)
                (max (sourceCurvatureBound 3 C0)
                  (max (4 * C0) (2 * windowedGoodPointConstant (18 * sourceCurvatureBound 3 C0))))
                (x (phi i)) (t (phi i)),
              Ki.domain.carrier =
                (partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' K.domain.carrier ∧
              ∃ capi depthi, Ki.alternative = CanonicalAlternative.cap capi depthi ∧
                capi.tube = (partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' cap.tube ∧
                capi.core.carrier = (partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' cap.core.carrier ∧
                capi.tubeMap = cap.tubeMap.trans
                  (partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) ∧
                ∃ ni : StrongNeck (S (phi i)) alpha ((W (phi i)).embedding (F.map i v)) (t (phi i)),
                  ni.map = neck.map.trans
                    (partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) ∧
                  ∃ B : BufferedCanonical (S (phi i)) alpha C H (x (phi i)) (t (phi i)),
                    B.tolerance = 2 * (alpha / 4) ∧ B.witness.domain.carrier = Ki.domain.carrier ∧
                    B.witness.radius = Ki.radius ∧
                    (∃ capB depthB, B.witness.alternative = CanonicalAlternative.cap capB depthB ∧ HEq capB capi) ∧
                    B.witness.capTubeHasNeckChart alpha := by
  let _ : ConnectedSpace L.M := hL.connected
  let alpha0 := neckModelTolerance (alpha / 4)
  have halpha0 : 0 < alpha0 := neckModelTolerance_pos (by positivity)
  have halpha0small : alpha0 < 1 / 11 := (neckModelTolerance_le (alpha / 4)).trans_lt (by linarith)
  let Hmodel := max 40000 (2 * max H 0)
  obtain ⟨eps, heps, hepstol, _mark, v, _strong, _nk, _hsrc, _htgt, _hcenter, _hmap,
      neck, U, cap, r, _hneck, _hr, _hinner, _houter, hdepth, hcapmap, _hcount, _hchain, hv,
      A, C0, _hA, _hC0, K, hKU, _hKr, hcapExists, _Cbuffer, _hCbuffer, _B, _hB⟩ :=
    exists_bufferedCanonical_of_noncompact_ancient_positive L hL hnoncompact hsec L.basepoint
      halpha0 halpha0small Hmodel
  obtain ⟨capK, depthK, hKalt, hcapK⟩ := hcapExists
  have hcapKmap : capK.tubeMap = neck.map := by
    cases hKU
    rw [eq_of_heq hcapK]
    exact hcapmap
  have hvK : v ∈ capK.tube := by
    cases hKU
    rw [eq_of_heq hcapK]
    exact hv
  have hmodelchain : capK.chain.count = 1 ∧
      ∀ j : Fin capK.chain.count, capK.chain.centers j = v ∧ HEq (capK.chain.necks j) neck ∧
        capK.chain.lo j = 0 ∧ capK.chain.hi j = 1 := by
    cases hKU
    rw [eq_of_heq hcapK]
    exact ⟨_hcount, _hchain⟩
  have hdepthK : ∀ y ∈ capK.tube,
      max 40000 (2 * max H 0) ≤ metricDistance (L.S.base.metric 0) L.basepoint y := by
    cases hKU
    rw [eq_of_heq hcapK]
    intro y hy
    have hh := hdepth y hy
    rw [hscalar, Real.sqrt_one, div_one] at hh
    exact (le_max_right _ _).trans hh
  obtain ⟨C, hC, hsource⟩ := K.exists_eventually_buffered_image_of_windowed_models_of_cap_with_neck_chart
    hS W hdelta hreg L (hL.complete 0 (by simp)) hphi F hcmp hscalar capK ⟨depthK, hKalt⟩
    neck (fun z => congrArg (fun e => e z) hcapKmap) ha hasmall hepstol hdepthK
  exact ⟨eps, A, C0, C, heps, hepstol, hC, K, capK, v, neck, ⟨depthK, hKalt⟩,
    hcapKmap, hvK, hmodelchain.1, hmodelchain.2, hsource⟩

theorem exists_buffered_image_of_windowed_models_of_noncompact_positive_limit
    {D : ℕ → RealTimeInterval} {S : ∀ i, SolutionOn (I := I3) (M := M i) (D i)}
    (hS : ∀ i, IsSolutionOn (S i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
    {kappaL : ℝ} (hL : IsAncientKappaSolution kappaL L)
    (hnoncompact : NoncompactSpace L.M)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (L.S.base.metric 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn L.S.base.metric (W (phi i)).model.S.base.metric
          (F.map i) K (Icc (-A) 0) order eta))
    (hscalar : L.S.scalar 0 L.basepoint = 1) {alpha : ℝ}
    (ha : 0 < alpha) (hasmall : alpha < 1 / 11) (H : ℝ) :
    ∃ (eps A C0 C : ℝ), 0 < eps ∧ eps < neckModelTolerance (alpha / 4) ∧ 1 ≤ C ∧
      ∃ K : CanonicalWitness L.S eps A C0 L.basepoint 0,
        ∃ (cap : LocalCap L.S eps L.basepoint 0 K.domain.carrier) (v : L.M)
          (neck : StrongNeck L.S eps v 0),
          (∃ depth, K.alternative = CanonicalAlternative.cap cap depth) ∧
          cap.tubeMap = neck.map ∧ v ∈ cap.tube ∧ cap.chain.count = 1 ∧
          (∀ j : Fin cap.chain.count, cap.chain.centers j = v ∧ HEq (cap.chain.necks j) neck ∧
            cap.chain.lo j = 0 ∧ cap.chain.hi j = 1) ∧
          ∀ᶠ i in atTop,
            ∃ Ki : CanonicalWitness (S (phi i)) (2 * (alpha / 4)) (max A 2)
                (max (sourceCurvatureBound 3 C0)
                  (max (4 * C0) (2 * windowedGoodPointConstant (18 * sourceCurvatureBound 3 C0))))
                (x (phi i)) (t (phi i)),
              Ki.domain.carrier =
                (partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' K.domain.carrier ∧
              ∃ capi depthi, Ki.alternative = CanonicalAlternative.cap capi depthi ∧
                capi.tube = (partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' cap.tube ∧
                capi.core.carrier = (partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' cap.core.carrier ∧
                capi.tubeMap = cap.tubeMap.trans
                  (partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) ∧
                ∃ ni : StrongNeck (S (phi i)) alpha ((W (phi i)).embedding (F.map i v)) (t (phi i)),
                  ni.map = neck.map.trans
                    (partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) ∧
                  ∃ B : BufferedCanonical (S (phi i)) alpha C H (x (phi i)) (t (phi i)),
                    B.tolerance = 2 * (alpha / 4) ∧ B.witness.domain.carrier = Ki.domain.carrier ∧
                    B.witness.radius = Ki.radius ∧
                    ∃ capB depthB, B.witness.alternative = CanonicalAlternative.cap capB depthB ∧ HEq capB capi := by
  obtain ⟨eps, A, C0, C, heps, hepsTol, hC, K, cap, v, neck, hKcap, hmap, hv,
    hcount, hchain, hsource⟩ := exists_buffered_image_with_cap_neck_charts_of_windowed_models_of_noncompact_positive_limit
      hS W hdelta hreg L hL hnoncompact hsec hphi F hcmp hscalar ha hasmall H
  refine ⟨eps, A, C0, C, heps, hepsTol, hC, K, cap, v, neck, hKcap, hmap, hv,
    hcount, hchain, hsource.mono ?_⟩
  intro i hi
  obtain ⟨Ki, hKi, capi, depthi, hKiAlt, htubei, hcorei, hmapi, ni, hni,
    B, hBeps, hBU, hBr, hBcap, _⟩ := hi
  exact ⟨Ki, hKi, capi, depthi, hKiAlt, htubei, hcorei, hmapi, ni, hni,
    B, hBeps, hBU, hBr, hBcap⟩


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedNoncompactPositiveBuffered.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/DiagonalCoverModel.lean ======
section


section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

private local instance diagonalCoverSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

theorem ShrinkingCylinderCover.exists_diagonal_shrinking_model
    (P : PointedFlowData.{u, 0, 0} ThreeModel ancientTimeInterval)
    (C : ShrinkingCylinderCover P) (hdiagonal : C.DiagonalModel)
    (hbase : PointedFlowScalarAtBase P 1) :
    ∃ d : Geometry.CylinderDiagonalQuotient ≃ₘ⟮SpatialNeckCylinderModel, ThreeModel⟯ P.M,
      (∀ p : SpatialNeckCylinder, d (cylinderDiagonalQuotientMap p) = C.projection p) ∧
      ∀ t : ℝ, ∀ ht : t ≤ 0,
        localPullMetric (Diffeomorph.pullbackMetricCross (P.S.base.metric t) d)
          cylinderDiagonalQuotientMap cylinderDiagonalQuotientMap_isLocalDiffeomorph =
            scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)) := by
  obtain ⟨d, hd⟩ := hdiagonal.1
  have hprojection (p : SpatialNeckCylinder) :
      d (cylinderDiagonalQuotientMap p) = C.projection p := hd p
  have hcomp : (d : Geometry.CylinderDiagonalQuotient → P.M) ∘
      cylinderDiagonalQuotientMap = C.projection := funext hprojection
  refine ⟨d, hprojection, ?_⟩
  intro t ht
  have hmetric : localPullMetric (P.S.base.metric t) C.projection C.projection_local =
      scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro z V W
    have hpull := localPullMetric_inner (P.S.base.metric t) C.projection C.projection_local z V W
    have hh := C.projection_metric t ht z.1 z.2 V.1 W.1 V.2 W.2
    rw [C.extinctionTime_eq_one_of_scalar_at_base_one hbase] at hh
    exact hpull.trans (hh.trans (scalarOneShrinkingCylinderMetric_inner t _ z.1 z.2 V.1 W.1 V.2 W.2).symm)
  rw [Diffeomorph.pullbackMetricCross_eq_localPullMetric]
  have hcompose := localPullMetric_comp (P.S.base.metric t) d cylinderDiagonalQuotientMap
    d.isLocalDiffeomorph cylinderDiagonalQuotientMap_isLocalDiffeomorph
    (isLocalDiffeomorph_comp d.isLocalDiffeomorph cylinderDiagonalQuotientMap_isLocalDiffeomorph)
  rw [hcompose]
  simpa only [hcomp] using hmetric

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/DiagonalCoverModel.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/DiagonalCoverCanonical.lean ======
section


section
set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

private theorem cap_tube_eq_of_heq
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D} {eps : ℝ} {p : M} {t : ℝ}
    {U V : Set M} (hUV : U = V) {a : LocalCap S eps p t U} {b : LocalCap S eps p t V} (h : HEq a b) : a.tube = b.tube := by
  cases hUV
  rw [eq_of_heq h]

private theorem cap_tube_map_eq_of_heq
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D} {eps : ℝ} {p : M} {t : ℝ}
    {U V : Set M} (hUV : U = V) {a : LocalCap S eps p t U} {b : LocalCap S eps p t V}
    (h : HEq a b) : a.tubeMap = b.tubeMap := by
  cases hUV
  rw [eq_of_heq h]

theorem exists_canonicalWitness_with_neck_tube_of_diagonal_cylinder_cover
    (P : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
    (cover : ShrinkingCylinderCover P) (hdiagonal : cover.DiagonalModel)
    (hscalar : PointedFlowScalarAtBase P 1) {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11)
    (H : ℝ) :
    ∃ A C : ℝ, ∃ K : CanonicalWitness P.S eps A C P.basepoint 0,
      ∃ cap : LocalCap P.S eps P.basepoint 0 K.domain.carrier,
        (∃ depth, K.alternative = CanonicalAlternative.cap cap depth) ∧
        ∃ (v : P.M) (neck : StrongNeck P.S eps v 0),
          (∀ z : Cylinder, cap.tubeMap z = neck.map z) ∧ v ∈ cap.tube ∧
          neck.map '' (univ ×ˢ ({0} : Set ℝ)) ⊆ cap.tube ∧
          ∀ y ∈ cap.tube, H < metricDistance (P.S.base.metric 0) P.basepoint y := by
  obtain ⟨d, _hprojection, hmetric⟩ := cover.exists_diagonal_shrinking_model P hdiagonal hscalar
  obtain ⟨p, hp⟩ := cylinderDiagonalQuotientMap_surjective (d.symm P.basepoint)
  have hpbase : d (cylinderDiagonalQuotientMap p) = P.basepoint := by rw [hp, d.apply_symm_apply]
  obtain ⟨L, r, C, _hL, _hpL, _hr, _hC, cap, _hcore, htube, hmap, hcount, hchain, hfar,
      K, hKU, _hKr, capK, depthK, hKalt, hcapK⟩ :=
    exists_canonicalWitness_diagonal_shrinking_model P.S d hmetric heps hsmall p H
  let j : Fin cap.chain.count := ⟨0, by omega⟩
  let v := cap.chain.centers j
  let neck := cap.chain.necks j
  have hv : v ∈ cap.tube := by
    change cap.chain.centers j ∈ cap.tube
    rw [(hchain j).1]
    apply htube.symm.subset
    exact ⟨cylinderDiagonalQuotientMap (p.1, L), ⟨(p.1, L), ⟨mem_univ _, le_rfl, by linarith⟩, rfl⟩, rfl⟩
  have hcentral : neck.map '' (univ ×ˢ ({0} : Set ℝ)) ⊆ cap.tube := by
    rintro y ⟨⟨z, s⟩, hs, rfl⟩
    have hs0 : s = 0 := hs.2
    subst s
    apply cap.tube_eq.subset
    refine ⟨(z, 0), ⟨mem_univ _, by norm_num⟩, ?_⟩
    have hh := (hchain j).2.1 (z, 0)
    change neck.map (z, 0) = _ at hh
    rw [hmap, hh]
    simp only [add_zero, zero_add]
  have hdata : v ∈ capK.tube ∧ neck.map '' (univ ×ˢ ({0} : Set ℝ)) ⊆ capK.tube ∧
      ∀ y ∈ capK.tube, H < metricDistance (P.S.base.metric 0) (d (cylinderDiagonalQuotientMap p)) y := by
    rw [cap_tube_eq_of_heq hKU hcapK]
    exact ⟨hv, hcentral, fun y hy => (le_max_right _ _).trans_lt (hfar y hy)⟩
  have hmaps : ∀ z : Cylinder, capK.tubeMap z = neck.map z := by
    intro z
    rw [cap_tube_map_eq_of_heq hKU hcapK]
    have hneck := (hchain j).2.1 z
    change neck.map z = _ at hneck
    rw [hmap, hneck, add_comm L z.2]
  have hresult : ∃ A C : ℝ, ∃ K : CanonicalWitness P.S eps A C (d (cylinderDiagonalQuotientMap p)) 0,
      ∃ cap : LocalCap P.S eps (d (cylinderDiagonalQuotientMap p)) 0 K.domain.carrier,
        (∃ depth, K.alternative = CanonicalAlternative.cap cap depth) ∧
        ∃ (v : P.M) (neck : StrongNeck P.S eps v 0),
          (∀ z : Cylinder, cap.tubeMap z = neck.map z) ∧ v ∈ cap.tube ∧
          neck.map '' (univ ×ˢ ({0} : Set ℝ)) ⊆ cap.tube ∧
          ∀ y ∈ cap.tube, H < metricDistance (P.S.base.metric 0) (d (cylinderDiagonalQuotientMap p)) y :=
    ⟨r, C, K, capK, ⟨depthK, hKalt⟩, v, neck, hmaps, hdata⟩
  rwa [hpbase] at hresult

theorem exists_canonicalWitness_of_diagonal_cylinder_cover
    (P : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
    (cover : ShrinkingCylinderCover P) (hdiagonal : cover.DiagonalModel)
    (hscalar : PointedFlowScalarAtBase P 1) {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11)
    (H : ℝ) :
    ∃ A C : ℝ, ∃ K : CanonicalWitness P.S eps A C P.basepoint 0,
      ∃ cap : LocalCap P.S eps P.basepoint 0 K.domain.carrier,
        (∃ depth, K.alternative = CanonicalAlternative.cap cap depth) ∧
        ∃ (v : P.M) (neck : StrongNeck P.S eps v 0), v ∈ cap.tube ∧
          neck.map '' (univ ×ˢ ({0} : Set ℝ)) ⊆ cap.tube ∧
          ∀ y ∈ cap.tube, H < metricDistance (P.S.base.metric 0) P.basepoint y := by
  obtain ⟨A, C, K, cap, halt, v, neck, _, hv, hcentral, hfar⟩ :=
    exists_canonicalWitness_with_neck_tube_of_diagonal_cylinder_cover
      P cover hdiagonal hscalar heps hsmall H
  exact ⟨A, C, K, cap, halt, v, neck, hv, hcentral, hfar⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/DiagonalCoverCanonical.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedDiagonalBuffered.lean ======
section


section
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold I3 ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem exists_eventually_buffered_with_cap_neck_charts_of_windowed_models_of_diagonal_cylinder_limit
    {D : ℕ → RealTimeInterval} {S : ∀ i, SolutionOn (I := I3) (M := M i) (D i)}
    (hS : ∀ i, IsSolutionOn (S i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn L.S.base.metric (W (phi i)).model.S.base.metric
          (F.map i) K (Icc (-A) 0) order eta))
    (hscalar : L.S.scalar 0 L.basepoint = 1) (cover : KappaSolutions.ShrinkingCylinderCover L)
    (hdiagonal : cover.DiagonalModel) {alpha : ℝ} (ha : 0 < alpha) (hasmall : alpha < 1 / 11) (H : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop,
      ∃ B : BufferedCanonical (S (phi i)) alpha C H (x (phi i)) (t (phi i)),
        B.witness.capTubeHasNeckChart alpha := by
  let eps := neckModelTolerance (alpha / 4) / 2
  have heps : 0 < eps := half_pos (neckModelTolerance_pos (by positivity))
  have hepslt : eps < neckModelTolerance (alpha / 4) := by
    dsimp only [eps]
    exact half_lt_self (neckModelTolerance_pos (by positivity))
  have hepssmall : eps < 1 / 11 := hepslt.trans_le (neckModelTolerance_le (alpha / 4)) |>.trans (by linarith)
  obtain ⟨A, C0, K, cap, hcap, v, neck, hmap, hv, hcentral, hfar⟩ :=
    exists_canonicalWitness_with_neck_tube_of_diagonal_cylinder_cover L cover hdiagonal hscalar heps hepssmall
      (max 40000 (2 * max H 0))
  obtain ⟨C, hC, hi⟩ := K.exists_eventually_buffered_image_of_windowed_models_of_cap_with_neck_chart
    hS W hdelta hreg L hcomplete hphi F hcmp hscalar cap hcap neck hmap ha hasmall hepslt
    (fun y hy => (hfar y hy).le)
  refine ⟨C, hC, hi.mono ?_⟩
  intro i hi
  obtain ⟨_Ki, _hK, _capi, _depthi, _hKiAlt, _htubei, _hcorei, _hmapi, _ni, _hniMap, B, _heps, _hU, _hr, _hB, hcharts⟩ := hi
  exact ⟨B, hcharts⟩

theorem exists_eventually_buffered_of_windowed_models_of_diagonal_cylinder_limit
    {D : ℕ → RealTimeInterval} {S : ∀ i, SolutionOn (I := I3) (M := M i) (D i)}
    (hS : ∀ i, IsSolutionOn (S i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn L.S.base.metric (W (phi i)).model.S.base.metric
          (F.map i) K (Icc (-A) 0) order eta))
    (hscalar : L.S.scalar 0 L.basepoint = 1) (cover : KappaSolutions.ShrinkingCylinderCover L)
    (hdiagonal : cover.DiagonalModel) {alpha : ℝ} (ha : 0 < alpha) (hasmall : alpha < 1 / 11) (H : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop,
      Nonempty (BufferedCanonical (S (phi i)) alpha C H (x (phi i)) (t (phi i))) := by
  obtain ⟨C, hC, hB⟩ := exists_eventually_buffered_with_cap_neck_charts_of_windowed_models_of_diagonal_cylinder_limit
    hS W hdelta hreg L hcomplete hphi F hcmp hscalar cover hdiagonal ha hasmall H
  exact ⟨C, hC, hB.mono (fun _ ⟨B, _⟩ => ⟨B⟩)⟩


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedDiagonalBuffered.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedNeckCanonicalLimit.lean ======
section


section
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold I3 ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem CanonicalWitness.eventually_neck_image_of_windowed_models
    {D : ℕ → RealTimeInterval} {S : ∀ i, SolutionOn (I := I3) (M := M i) (D i)}
    (hS : ∀ i, IsSolutionOn (S i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn L.S.base.metric (W (phi i)).model.S.base.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {eps alpha C1 C2 : ℝ} (K : CanonicalWitness L.S eps C1 C2 L.basepoint 0)
    (hscalar : L.S.scalar 0 L.basepoint = 1)
    (data : LocalNeck L.S eps L.basepoint 0 K.domain.carrier)
    (hneck : K.alternative = CanonicalAlternative.neck data)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : eps < neckModelTolerance alpha) :
    ∀ᶠ i in atTop, ∃ K' : CanonicalWitness (S (phi i)) (2 * alpha) (max C1 2)
        (max (sourceCurvatureBound 3 C2)
          (max (4 * C2) (2 * windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2))))
        (x (phi i)) (t (phi i)),
      K'.domain.carrier =
        (partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' K.domain.carrier ∧
      ∃ data' : LocalNeck (S (phi i)) (2 * alpha) (x (phi i)) (t (phi i)) K'.domain.carrier,
        K'.alternative = CanonicalAlternative.neck data' ∧
        data'.strong.map = data.strong.map.trans
          (partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) := by
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace ThreeSpace L.M := L.charted
  let _ : IsManifold I3 ∞ L.M := L.smooth
  let _ : T2Space L.M := L.t2
  let _ : SigmaCompactSpace L.M := L.sigmaCompact
  let C := max (sourceCurvatureBound 3 C2)
    (max (4 * C2) (2 * windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2)))
  have hC4 : 4 * C2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCcurv : sourceCurvatureBound 3 C2 ≤ C := le_max_left _ _
  have hCgrad : 2 * windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2) ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hCtime : windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2) ≤ C := by
    linarith [windowedGoodPointConstant_pos (18 * sourceCurvatureBound 3 C2)]
  have hC2 : 0 < C2 := zero_lt_one.trans_le K.one_le_comparison_constant
  have hCinv2 : C⁻¹ ≤ (2 * C2)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < 2 * C2)
      (by linarith : 2 * C2 ≤ C)
  have hCinv4 : C⁻¹ ≤ (4 * C2)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < 4 * C2) hC4
  have hv : K.alternative.requiresVolume := by rw [hneck]; trivial
  let Psi (i : ℕ) : PartialDiffeomorph I3 I3 L.M (M (phi i)) ∞ :=
    partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
  have hsource : ∀ᶠ i in atTop, K.domain.carrier ⊆ (Psi i).source := by
    have hh := WindowedModelWitness.eventually_composed_comparison hS W hdelta
      (fun i s hs => ((W i).normalized_window (hreg i)).2 hs) L hcomplete hphi F hcmp
      K.domain.compact zero_lt_one 0 zero_lt_one
    exact hh.mono fun _ hi => hi.1
  have hballs := K.eventually_image_ball_sandwich_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar
  have hscalars := K.eventually_scalar_bounds_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar
  have hcurvature := K.eventually_curvature_bound_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar
  have hvolume := K.eventually_volume_lower_bound_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar hv
  have hderivatives := K.eventually_scalar_derivative_bounds_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar
  have hnecks := data.strong.eventually_transport_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp ha hsmall heps
  filter_upwards [hsource, hballs, hscalars, hcurvature, hvolume, hderivatives, hnecks]
    with i hsrc hball hscal hrm hvol hderiv hnk
  obtain ⟨r, hrlo, hrhi, hrin, hrout⟩ := hball
  obtain ⟨nk, hmap⟩ := hnk
  let U := K.domain.map (Psi i) hsrc
  have hbase : Psi i L.basepoint = x (phi i) := by
    change (W (phi i)).embedding (F.map i L.basepoint) = x (phi i)
    have hb : F.map i L.basepoint = (W (phi i)).model.basepoint := F.basepoint_map i
    rw [hb, (W (phi i)).base_map]
  have hcenter : x (phi i) ∈ interior U.carrier := by
    change x (phi i) ∈ interior (Psi i '' K.domain.carrier)
    rw [← K.domain.image_interior (Psi i) hsrc]
    exact ⟨L.basepoint, K.center_inside, hbase⟩
  have hnk : ∃ nk : StrongNeck (S (phi i)) (2 * alpha) (x (phi i)) (t (phi i)),
      nk.map = data.strong.map.trans (Psi i) := by
    have hh : ∃ nk : StrongNeck (S (phi i)) (2 * alpha) (Psi i L.basepoint) (t (phi i)),
        nk.map = data.strong.map.trans (Psi i) := ⟨nk, hmap⟩
    rwa [hbase] at hh
  obtain ⟨nk, hnkmap⟩ := hnk
  have hregion : U.carrier = nk.region := by
    change Psi i '' K.domain.carrier = _
    rw [data.region_eq, StrongNeck.region, hnkmap, image_image]
    rfl
  let data' : LocalNeck (S (phi i)) (2 * alpha) (x (phi i)) (t (phi i)) U.carrier := {
    strong := nk
    region_eq := hregion
    boundary_eq := by
      rw [hregion, nk.frontier_region_eq_union_boundary_spheres, ← image_union, ← prod_union]
      rfl }
  let K' : CanonicalWitness (S (phi i)) (2 * alpha) (max C1 2) C (x (phi i)) (t (phi i)) := {
    Q_pos := (W (phi i)).scalar_pos
    time_mem := (W (phi i)).time_mem
    eps_pos := by positivity
    eps_lt_one := by linarith
    domain := U
    center_inside := hcenter
    radius := r
    radius_lower := hrlo
    radius_upper := hrhi
    ball_inside := hrin
    inside_ball := hrout
    scalar_bounds := by
      rintro y ⟨z, hz, rfl⟩
      have hb := hscal z hz
      exact ⟨(mul_le_mul_of_nonneg_right hCinv2 (W (phi i)).scalar_pos.le).trans hb.1,
        hb.2.trans (mul_le_mul_of_nonneg_right (by linarith : 2 * C2 ≤ C) (W (phi i)).scalar_pos.le)⟩
    rm_bound := by
      rintro y ⟨z, hz, rfl⟩
      exact (hrm z hz).trans (mul_le_mul_of_nonneg_right hCcurv (W (phi i)).scalar_pos.le)
    alternative := CanonicalAlternative.neck data'
    volume := by
      intro _
      exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hCinv4
        (mul_nonneg (W (phi i)).scalar_pos.le (Real.sqrt_nonneg _)))).trans hvol
    gradient := by
      intro v
      exact (hderiv.1 v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCgrad (W (phi i)).scalar_pos.le)
          (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    time_derivative := (hderiv.2).trans (mul_le_mul_of_nonneg_right hCtime (sq_nonneg _)) }
  exact ⟨K', rfl, data', rfl, hnkmap⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

end

section

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold I3 ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem CanonicalWitness.eventually_image_of_windowed_models_of_neck
    {D : ℕ → RealTimeInterval} {S : ∀ i, SolutionOn (I := I3) (M := M i) (D i)}
    (hS : ∀ i, IsSolutionOn (S i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn L.S.base.metric (W (phi i)).model.S.base.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {eps alpha C1 C2 : ℝ} (K : CanonicalWitness L.S eps C1 C2 L.basepoint 0)
    (hscalar : L.S.scalar 0 L.basepoint = 1)
    (nk : LocalNeck L.S eps L.basepoint 0 K.domain.carrier)
    (hnk : K.alternative = CanonicalAlternative.neck nk)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : eps < neckModelTolerance alpha) :
    ∀ᶠ i in atTop, ∃ K' : CanonicalWitness (S (phi i)) (2 * alpha) (max C1 2)
        (max (sourceCurvatureBound 3 C2)
          (max (4 * C2) (2 * windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2))))
        (x (phi i)) (t (phi i)),
      K'.domain.carrier =
        (partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) ''
          K.domain.carrier ∧
      ∃ nk', K'.alternative = CanonicalAlternative.neck nk' ∧
        nk'.strong.map = partialDiffeomorphTransMixed nk.strong.map
          (partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) := by
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace ThreeSpace L.M := L.charted
  let _ : IsManifold I3 ∞ L.M := L.smooth
  let _ : T2Space L.M := L.t2
  let _ : SigmaCompactSpace L.M := L.sigmaCompact
  let C := max (sourceCurvatureBound 3 C2)
    (max (4 * C2) (2 * windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2)))
  have hC4 : 4 * C2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCcurv : sourceCurvatureBound 3 C2 ≤ C := le_max_left _ _
  have hCgrad : 2 * windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2) ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hCtime : windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2) ≤ C := by
    linarith [windowedGoodPointConstant_pos (18 * sourceCurvatureBound 3 C2)]
  have hC2 : 0 < C2 := zero_lt_one.trans_le K.one_le_comparison_constant
  have hCinv2 : C⁻¹ ≤ (2 * C2)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < 2 * C2)
      (by linarith : 2 * C2 ≤ C)
  have hCinv4 : C⁻¹ ≤ (4 * C2)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < 4 * C2) hC4
  have hv : K.alternative.requiresVolume := by
    rw [hnk]
    trivial
  let Psi (i : ℕ) : PartialDiffeomorph I3 I3 L.M (M (phi i)) ∞ :=
    partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
  have hsource : ∀ᶠ i in atTop, K.domain.carrier ⊆ (Psi i).source := by
    have hh := WindowedModelWitness.eventually_composed_comparison hS W hdelta
      (fun i s hs => ((W i).normalized_window (hreg i)).2 hs) L hcomplete hphi F hcmp
      K.domain.compact zero_lt_one 0 zero_lt_one
    exact hh.mono fun _ hi => hi.1
  have hballs := K.eventually_image_ball_sandwich_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar
  have hscalars := K.eventually_scalar_bounds_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar
  have hcurvature := K.eventually_curvature_bound_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar
  have hvolume := K.eventually_volume_lower_bound_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar hv
  have hderivatives := K.eventually_scalar_derivative_bounds_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar
  have hnecks := nk.eventually_transport_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp ha hsmall heps
  filter_upwards [hsource, hballs, hscalars, hcurvature, hvolume, hderivatives, hnecks]
    with i hsrc hball hscal hrm hvol hderiv hnk'
  obtain ⟨r, hrlo, hrhi, hrin, hrout⟩ := hball
  obtain ⟨nk₀, hmap₀⟩ := hnk'
  let U := K.domain.map (Psi i) hsrc
  have hbase : Psi i L.basepoint = x (phi i) := by
    change (W (phi i)).embedding (F.map i L.basepoint) = x (phi i)
    have hb : F.map i L.basepoint = (W (phi i)).model.basepoint := F.basepoint_map i
    rw [hb, (W (phi i)).base_map]
  have hout : ∃ out : LocalNeck (S (phi i)) (2 * alpha) (Psi i L.basepoint)
      (t (phi i)) (Psi i '' K.domain.carrier),
      out.strong.map = partialDiffeomorphTransMixed nk.strong.map (Psi i) :=
    ⟨nk₀, hmap₀⟩
  rw [hbase] at hout
  obtain ⟨nk', hmap⟩ := hout
  have hcenter : x (phi i) ∈ interior U.carrier := by
    change x (phi i) ∈ interior (Psi i '' K.domain.carrier)
    rw [← K.domain.image_interior (Psi i) hsrc]
    exact ⟨L.basepoint, K.center_inside, hbase⟩
  let K' : CanonicalWitness (S (phi i)) (2 * alpha) (max C1 2) C (x (phi i)) (t (phi i)) := {
    Q_pos := (W (phi i)).scalar_pos
    time_mem := (W (phi i)).time_mem
    eps_pos := by positivity
    eps_lt_one := by linarith
    domain := U
    center_inside := hcenter
    radius := r
    radius_lower := hrlo
    radius_upper := hrhi
    ball_inside := hrin
    inside_ball := hrout
    scalar_bounds := by
      rintro y ⟨z, hz, rfl⟩
      have hb := hscal z hz
      exact ⟨(mul_le_mul_of_nonneg_right hCinv2 (W (phi i)).scalar_pos.le).trans hb.1,
        hb.2.trans (mul_le_mul_of_nonneg_right (by linarith : 2 * C2 ≤ C) (W (phi i)).scalar_pos.le)⟩
    rm_bound := by
      rintro y ⟨z, hz, rfl⟩
      exact (hrm z hz).trans (mul_le_mul_of_nonneg_right hCcurv (W (phi i)).scalar_pos.le)
    alternative := CanonicalAlternative.neck nk'
    volume := by
      intro _
      exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hCinv4
        (mul_nonneg (W (phi i)).scalar_pos.le (Real.sqrt_nonneg _)))).trans hvol
    gradient := by
      intro v
      exact (hderiv.1 v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCgrad (W (phi i)).scalar_pos.le)
          (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    time_derivative := (hderiv.2).trans (mul_le_mul_of_nonneg_right hCtime (sq_nonneg _)) }
  exact ⟨K', rfl, nk', rfl, hmap⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedNeckCanonicalLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/StrongNeckCanonical.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped _root_.Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure _root_.MeasureTheory
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}
  {x : M} {t : ℝ} {U : Set M}

theorem StrongNeck.exists_canonicalWitness_of_scalar_pos
    {eps : ℝ} (nk : StrongNeck S eps x t)
    (hpositive : ∀ y ∈ nk.region, 0 < S.scalar t y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ K : CanonicalWitness S eps 9 C x t,
      K.domain.carrier = nk.region ∧ K.radius = 9 / Real.sqrt (S.scalar t x) ∧
      ∃ data : LocalNeck S eps x t K.domain.carrier,
        K.alternative = CanonicalAlternative.neck data ∧ data.strong = nk := by
  obtain ⟨domain, hdomain, hxDomain⟩ := nk.exists_compactDomain_region
  have hxU : x ∈ interior nk.region := hdomain ▸ hxDomain
  have hcompact : IsCompact nk.region := hdomain ▸ domain.compact
  let U := nk.region
  let : IsManifold I3 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hx : x ∈ U := interior_subset hxU
  have hUne : U.Nonempty := ⟨x, hx⟩
  have hcont : Continuous (S.scalar t) := (metricScalar_smooth (S.base.metric t)).continuous
  obtain ⟨ymin, hymin, hmin⟩ := hcompact.exists_isMinOn hUne hcont.continuousOn
  obtain ⟨ymax, _, hmax⟩ := hcompact.exists_isMaxOn hUne hcont.continuousOn
  let m := S.scalar t ymin
  let B := S.scalar t ymax
  have hm : 0 < m := hpositive ymin hymin
  let Q := S.scalar t x
  have hQ : 0 < Q := hpositive x hx
  have hroot : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  let curvature : M → ℝ := fun y => Real.sqrt (FlowMetricBall.rmNormSq S t y)
  have hcurvature : Continuous curvature := by
    exact Real.continuous_sqrt.comp
      (DifferentialGeometry.Tensor.RSTensor.normSq0S_smooth
        (S.base.metric t) (metricRm04 (S.base.metric t))).continuous
  obtain ⟨zmax, _, hcurv⟩ := hcompact.exists_isMaxOn hUne hcurvature.continuousOn
  let Bcurv := curvature zmax
  let G := (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 *
    Real.sqrt (nablaKRm04NormSqIntrinsic (I := I3) S 1 t x)
  let T := |derivWithin (fun s => S.scalar s x) (Iic t) t|
  let mu := riemannianVolumeMeasure I3 M (S.base.metric t)
  let : IsLocallyFiniteMeasure mu :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure (S.base.metric t)
  let : mu.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (S.base.metric t)
  have hvol : 0 < mu U :=
    (isOpen_interior.measure_pos mu ⟨x, hxU⟩).trans_le (measure_mono interior_subset)
  have hvfin : mu U ≠ ⊤ := hcompact.measure_lt_top.ne
  let V := (mu U).toReal
  have hV : 0 < V := ENNReal.toReal_pos hvol.ne' hvfin
  obtain ⟨C, hC⟩ := exists_gt (max 1 (max (Q / m) (max (B / Q) (max (Bcurv / Q)
    (max (G / (Q * Real.sqrt Q)) (max (T / Q ^ 2) (V * (Q * Real.sqrt Q))⁻¹))))))
  have hCs : 1 < C ∧ Q / m < C ∧ B / Q < C ∧ Bcurv / Q < C ∧
      G / (Q * Real.sqrt Q) < C ∧ T / Q ^ 2 < C ∧
      (V * (Q * Real.sqrt Q))⁻¹ < C := by simpa only [max_lt_iff] using hC
  obtain ⟨hC1, hCm, hCB, hCrm, hCG, hCT, hCV⟩ := hCs
  have hCp : 0 < C := zero_lt_one.trans hC1
  have hCmin : C⁻¹ * Q ≤ m := by
    rw [← div_eq_inv_mul, div_le_iff₀ hCp]
    simpa only [mul_comm] using (div_le_iff₀ hm).mp hCm.le
  have hCvol : C⁻¹ / (Q * Real.sqrt Q) ≤ V := by
    rw [div_le_iff₀ (mul_pos hQ hroot)]
    exact (inv_le_comm₀ hCp (mul_pos hV (mul_pos hQ hroot))).mpr hCV.le
  have hbound : 9 ≤ 10 * Real.sqrt (1 - eps) := by
    have hroot : (9 / 10 : ℝ) ≤ Real.sqrt (1 - eps) := by
      apply Real.le_sqrt_of_sq_le
      linarith [nk.eps_small]
    linarith
  have hinner : riemannianBallOf (S.base.metric t) x (9 / Real.sqrt Q) ⊆ nk.region :=
    (riemannianBallOf_mono _ _ (div_le_div_of_nonneg_right hbound hroot.le)).trans nk.ball_subset_region
  have houter : nk.region ⊆ riemannianBallOf (S.base.metric t) x (2 * (9 / Real.sqrt Q)) :=
    nk.region_subset_ball.trans (riemannianBallOf_mono _ _ (by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by norm_num) hroot.le))
  let data : LocalNeck S eps x t domain.carrier := {
    strong := nk
    region_eq := hdomain
    boundary_eq := by
      rw [hdomain, nk.frontier_region_eq_union_boundary_spheres, ← image_union, ← prod_union]
      rfl }
  let K : CanonicalWitness S eps 9 C x t := {
    Q_pos := hQ
    time_mem := nk.time_domain ⟨by linarith [inv_pos.mpr nk.Q_pos], le_rfl⟩
    eps_pos := nk.eps_pos
    eps_lt_one := nk.eps_small.trans (by norm_num)
    domain := domain
    center_inside := hxDomain
    radius := 9 / Real.sqrt Q
    radius_lower := by rw [← one_div]; exact div_le_div_of_nonneg_right (by norm_num) hroot.le
    radius_upper := le_rfl
    ball_inside := by rw [hdomain]; exact hinner
    inside_ball := by rw [hdomain]; exact houter
    scalar_bounds := fun y hy => ⟨hCmin.trans (hmin (hdomain ▸ hy)),
      (hmax (hdomain ▸ hy)).trans ((div_le_iff₀ hQ).mp hCB.le)⟩
    rm_bound := fun y hy => (hcurv (hdomain ▸ hy)).trans ((div_le_iff₀ hQ).mp hCrm.le)
    alternative := CanonicalAlternative.neck data
    volume := by
      intro _
      change ENNReal.ofReal (C⁻¹ / (Q * Real.sqrt Q)) ≤ mu domain.carrier
      rw [hdomain]
      exact (ENNReal.ofReal_le_ofReal hCvol).trans (by rw [ENNReal.ofReal_toReal hvfin])
    gradient := by
      intro v
      have h := abs_scalarDifferential_le S t x v
      have hGQ : G ≤ C * Q * Real.sqrt Q := by
        simpa only [mul_assoc] using (div_le_iff₀ (mul_pos hQ hroot)).mp hCG.le
      exact h.trans (mul_le_mul_of_nonneg_right hGQ (Real.sqrt_nonneg _))
    time_derivative := (div_le_iff₀ (sq_pos_of_pos hQ)).mp hCT.le }
  exact ⟨C, hC1.le, K, hdomain, rfl, data, rfl, rfl⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/StrongNeckCanonical.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedCylinderBuffered.lean ======
section

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold I3 ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem exists_eventually_buffered_with_cap_tube_neck_chart_of_windowed_models_of_trivial_cylinder_limit
    {D : ℕ → RealTimeInterval} {S : ∀ i, SolutionOn (I := I3) (M := M i) (D i)}
    (hS : ∀ i, IsSolutionOn (S i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn L.S.base.metric (W (phi i)).model.S.base.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {kappaL : ℝ} (hL : IsAncientKappaSolution kappaL L)
    (hscalar : L.S.scalar 0 L.basepoint = 1) (cover : KappaSolutions.ShrinkingCylinderCover L)
    (htrivial : cover.TrivialModel) {alpha : ℝ} (ha : 0 < alpha) (hasmall : alpha < 1 / 11) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ H : ℝ,
      ∃ B : BufferedCanonical (S (phi i)) alpha C H (x (phi i)) (t (phi i)),
        B.witness.capTubeHasNeckChart alpha := by
  let eps := neckModelTolerance (alpha / 4) / 2
  have heps : 0 < eps := half_pos (neckModelTolerance_pos (by positivity))
  have hepslt : eps < neckModelTolerance (alpha / 4) := by
    dsimp only [eps]
    exact half_lt_self (neckModelTolerance_pos (by positivity))
  have hepssmall : eps < 1 / 11 := hepslt.trans_le (neckModelTolerance_le (alpha / 4)) |>.trans (by linarith)
  obtain ⟨_mark, _e, _hmarked, _hmetric, hnecks⟩ := exists_strongNeck_of_shrinkingCylinderCover_trivialModel L cover htrivial hscalar
  obtain ⟨nk, _hnkmap, _hnkcenter⟩ := hnecks eps heps hepssmall
  obtain ⟨C0, hC0, K, _hKregion, _hKradius, data, hKalt, _hKneck⟩ := nk.exists_canonicalWitness_of_scalar_pos
    (fun y _ => KappaSolutions.ancientKappa_scalar_pos L hL le_rfl y)
  let C1 := max (sourceCurvatureBound 3 C0)
    (max (4 * C0) (2 * windowedGoodPointConstant (18 * sourceCurvatureBound 3 C0)))
  have hC1 : 1 ≤ max (max 9 2) C1 + 1 := by norm_num
  refine ⟨max (max 9 2) C1 + 1, hC1, ?_⟩
  filter_upwards [K.eventually_neck_image_of_windowed_models hS W hdelta hreg L hcomplete hphi F hcmp
    hscalar data hKalt (by positivity : 0 < alpha / 4) (by linarith) hepslt] with i hi
  obtain ⟨Ki, _hKiCarrier, datai, hKiAlt, _hmap⟩ := hi
  intro H
  obtain ⟨B, _hBeps, _hBDomain, _hBradius, nkB, halt, _hBneck⟩ := Ki.exists_bufferedCanonical_of_neck
    (H := H) (by linarith : 2 * (alpha / 4) < alpha) datai hKiAlt
  refine ⟨B, ?_⟩
  intro cap depth hdepth
  rw [halt] at hdepth
  cases hdepth

theorem exists_eventually_buffered_of_windowed_models_of_trivial_cylinder_limit
    {D : ℕ → RealTimeInterval} {S : ∀ i, SolutionOn (I := I3) (M := M i) (D i)}
    (hS : ∀ i, IsSolutionOn (S i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn L.S.base.metric (W (phi i)).model.S.base.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {kappaL : ℝ} (hL : IsAncientKappaSolution kappaL L)
    (hscalar : L.S.scalar 0 L.basepoint = 1) (cover : KappaSolutions.ShrinkingCylinderCover L)
    (htrivial : cover.TrivialModel) {alpha : ℝ} (ha : 0 < alpha) (hasmall : alpha < 1 / 11) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ H : ℝ,
      Nonempty (BufferedCanonical (S (phi i)) alpha C H (x (phi i)) (t (phi i))) := by
  obtain ⟨C, hC, hB⟩ :=
    exists_eventually_buffered_with_cap_tube_neck_chart_of_windowed_models_of_trivial_cylinder_limit
      hS W hdelta hreg L hcomplete hphi F hcmp hL hscalar cover htrivial ha hasmall
  refine ⟨C, hC, ?_⟩
  filter_upwards [hB] with i hi
  intro H
  obtain ⟨B, _⟩ := hi H
  exact ⟨B⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedCylinderBuffered.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedNoncompactOrientedBuffered.lean ======
section


section
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold I3 ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem exists_eventually_buffered_with_cap_neck_charts_of_windowed_models_of_noncompact_oriented_limit
    {D : ℕ → RealTimeInterval} {S : ∀ i, SolutionOn (I := I3) (M := M i) (D i)}
    (hS : ∀ i, IsSolutionOn (S i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn L.S.base.metric (W (phi i)).model.S.base.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {kappaL : ℝ} (hL : IsAncientKappaSolution kappaL L)
    (hnoncompact : NoncompactSpace L.M) (hscalar : L.S.scalar 0 L.basepoint = 1)
    (orient : ∀ i, TangentOrientationSection (W i).model.M)
    {alpha : ℝ} (ha : 0 < alpha) (hasmall : alpha < 1 / 11) (H : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop,
      ∃ B : BufferedCanonical (S (phi i)) alpha C H (x (phi i)) (t (phi i)),
        B.witness.capTubeHasNeckChart alpha := by
  let _ : ConnectedSpace L.M := hL.connected
  have hcomplete : MetricComplete (L.atTime 0) := hL.complete 0 (by simp)
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  rcases (KappaSolutions.ancientKappa_three_dimensional_split_branch L hL hdim).or with hpositive | ⟨cover, hcases⟩
  · have hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (L.S.base.metric 0) :=
      (KappaSolutions.hasPositiveSectionalCurvature_iff_forall_curvatureOperatorPositiveAt
        (L.S.base.metric 0) hdim).mpr (hpositive 0 le_rfl)
    obtain ⟨_eps, _A, _C0, C, _heps, _hepsTol, hC, _K, _cap, _v, _neck,
        _hKcap, _hmap, _hv, _hcount, _hchain, hsource⟩ :=
      exists_buffered_image_with_cap_neck_charts_of_windowed_models_of_noncompact_positive_limit
        hS W hdelta hreg L hL hnoncompact hsec hphi F hcmp hscalar ha hasmall H
    refine ⟨C, hC, hsource.mono ?_⟩
    intro i hi
    obtain ⟨_Ki, _hKi, _capi, _depthi, _hKiCap, _htubei, _hcorei, _hmapi, _ni, _hni, B, _heps, _hBU, _hBr, _hB, hcharts⟩ := hi
    exact ⟨B, hcharts⟩
  · rcases hcases with htrivial | hantipodal | hdiagonal
    · obtain ⟨C, hC, hi⟩ := exists_eventually_buffered_with_cap_tube_neck_chart_of_windowed_models_of_trivial_cylinder_limit
        hS W hdelta hreg L hcomplete hphi F hcmp hL hscalar cover htrivial ha hasmall
      exact ⟨C, hC, hi.mono fun i hi => hi H⟩
    · obtain ⟨d, _hd⟩ := hantipodal.1
      exact (KappaSolutions.pointedLimit_not_antipodalProduct_diffeomorph F orient ⟨d⟩).elim
    · exact exists_eventually_buffered_with_cap_neck_charts_of_windowed_models_of_diagonal_cylinder_limit
        hS W hdelta hreg L hcomplete hphi F hcmp hscalar cover hdiagonal ha hasmall H

theorem exists_eventually_buffered_of_windowed_models_of_noncompact_oriented_limit
    {D : ℕ → RealTimeInterval} {S : ∀ i, SolutionOn (I := I3) (M := M i) (D i)}
    (hS : ∀ i, IsSolutionOn (S i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn L.S.base.metric (W (phi i)).model.S.base.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {kappaL : ℝ} (hL : IsAncientKappaSolution kappaL L)
    (hnoncompact : NoncompactSpace L.M) (hscalar : L.S.scalar 0 L.basepoint = 1)
    (orient : ∀ i, TangentOrientationSection (W i).model.M)
    {alpha : ℝ} (ha : 0 < alpha) (hasmall : alpha < 1 / 11) (H : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop,
      Nonempty (BufferedCanonical (S (phi i)) alpha C H (x (phi i)) (t (phi i))) := by
  obtain ⟨C, hC, hB⟩ := exists_eventually_buffered_with_cap_neck_charts_of_windowed_models_of_noncompact_oriented_limit
    hS W hdelta hreg L hphi F hcmp hL hnoncompact hscalar orient ha hasmall H
  exact ⟨C, hC, hB.mono (fun _ ⟨B, _⟩ => ⟨B⟩)⟩


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedNoncompactOrientedBuffered.lean ======
