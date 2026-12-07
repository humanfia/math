-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/StrongNeckRescaling.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PointedCylinderNecks.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/TerminalNormalizedNeckLimit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/EscapingStrongNecks.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StrongNeck
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CurvatureNormalization
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StrongNeckDetection
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckDetection
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AscrNormalizedSequence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientKappaFixedCompactness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalNormalizedNeck
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderScalarNormalization
import Submission.DG.Geometry.Comparison.Soul.PositiveEuclidean
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckCoreSize

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/StrongNeckRescaling.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle _root_.Manifold Set
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

private local instance strongRescalingSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : RealTimeInterval}

private local instance strongRescalingC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

omit [T2Space M] in
theorem strongNeckNormalizedMetric_curvatureNormalizedSolution
    (S : SolutionOn (I := I) (M := M) D) (p : M) (t : ℝ)
    (ht : t ∈ D.carrier) (hQ : 0 < S.scalar t p)
    {epsilon : ℝ} {f : C(spatialNeckBuffer epsilon, M)}
    (hf : IsSmoothEmbedding SpatialNeckCylinderModel I ∞ f)
    (hR : 0 < (curvatureNormalizedSolution S t (S.scalar t p) hQ ht).scalar 0 p)
    (s : ℝ) :
    strongNeckNormalizedMetric (curvatureNormalizedSolution S t (S.scalar t p) hQ ht)
        p 0 hR hf s = strongNeckNormalizedMetric S p t hQ hf s := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [strongNeckNormalizedMetric_inner, strongNeckNormalizedMetric_inner,
    curvatureNormalizedSolution_scalar_base S t (S.scalar t p) hQ ht p rfl,
    zero_add, div_one, one_mul]
  change (scaleMetric (S.scalar t p) hQ (S.base.metric (parabolicTime t (S.scalar t p) s))).inner
      (f x) (mfderiv SpatialNeckCylinderModel I f x v) (mfderiv SpatialNeckCylinderModel I f x w) = _
  rw [scaleMetric_inner]
  rfl


def StrongNeckWitness.ofCurvatureNormalization
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hcarrier : D.carrier = Iic (0 : ℝ))
    (yStar : SpatialNeckSphere) (p : M) (t : ℝ)
    (ht : t ∈ D.carrier) (hQ : 0 < S.scalar t p) {epsilon : ℝ}
    (W : StrongNeckWitness (curvatureNormalizedSolution S t (S.scalar t p) hQ ht)
      yStar p 0 epsilon) : StrongNeckWitness S yStar p t epsilon where
  dimension_three := W.dimension_three
  isSolution := hS
  epsilon_pos := W.epsilon_pos
  epsilon_lt_one := W.epsilon_lt_one
  scalar_pos := hQ
  time_window := by
    rw [hcarrier] at ht ⊢
    exact fun _ hs => hs.2.trans ht
  embedding := W.embedding
  smooth_embedding := W.smooth_embedding
  marked := W.marked
  jet := W.jet
  jet_zero := by
    intro s hs x v
    rw [W.jet_zero s hs x v,
      strongNeckNormalizedMetric_curvatureNormalizedSolution S p t ht hQ
        W.smooth_embedding W.scalar_pos s]
  jet_succ := W.jet_succ
  closeness := W.closeness


theorem isStrongNeckCenter_of_curvatureNormalizedSolution
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hcarrier : D.carrier = Iic (0 : ℝ))
    (yStar : SpatialNeckSphere) (p : M) (t : ℝ)
    (ht : t ∈ D.carrier) (hQ : 0 < S.scalar t p) {epsilon : ℝ}
    (hneck : IsStrongNeckCenter (curvatureNormalizedSolution S t (S.scalar t p) hQ ht)
      yStar p 0 epsilon) : IsStrongNeckCenter S yStar p t epsilon := by
  obtain ⟨W⟩ := hneck
  exact ⟨W.ofCurvatureNormalization S hS hcarrier yStar p t ht hQ⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/StrongNeckRescaling.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PointedCylinderNecks.lean ======
section


noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private local instance pairedSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

theorem pointedCylinderFlowLimit_eventually_neckWitnesses
    {X : PointedFlowSeq.{u, 0, 0} (I := I3)}
    {L : PointedFlowData.{u, 0, 0} (I := I3) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I3) X (L.atTime (I := I3) 0) phi)
    (hD : X.D = ancientTimeInterval)
    (hscalar : ∀ i, (X.term i).S.scalar 0 (X.term i).basepoint = 1)
    (hconvergence : ∀ K : Set L.M, IsCompact K → ∀ order : ℕ, ∀ delta : ℝ, 0 < delta →
      ∀ᶠ i in atTop, Nonempty (MetricComparisonOn L.S.base.metric
        (X.term (phi i)).S.base.metric (Phi.map i) K (Icc (-1 : ℝ) 0) order delta))
    (C0 : MetricConvergenceData (I := I3) (Phi.atTime (L := L) 0))
    (hC0 : ∀ k, C0.domain k = CanonicalMetricCompactness.canonicalSourceData
      (I := I3) (Phi.atTime (L := L) 0) k)
    (hcomplete : ∀ i, MetricComplete ((X.atZero (I := I3)).obj i))
    (yStar : SpatialNeckSphere)
    (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, I3⟯ L.M)
    (hmarked : e (yStar, 0) = L.basepoint)
    (hmetric : ∀ s : ℝ, ∀ hs : s ≤ 0,
      DifferentialGeometry.Diffeomorph.pullbackMetricCross (L.S.base.metric s) e =
        scalarOneShrinkingCylinderMetric s (hs.trans_lt (by norm_num)))
    (epsilon eta : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1)
    (heta : 0 < eta) :
    ∀ᶠ i in atTop,
      ∃ W : StrongNeckWitness (X.term (phi i)).S yStar
          (X.term (phi i)).basepoint 0 epsilon,
        ∃ V : SpatialNeckWitness ((X.term (phi i)).S.base.metric 0) yStar
            (X.term (phi i)).basepoint eta,
          (∀ z : spatialNeckBuffer epsilon,
            W.embedding z = Phi.map i (e (z : SpatialNeckCylinder))) ∧
          (∀ z : spatialNeckBuffer eta,
            V.embedding z = Phi.map i
              (e (cylinderAxialScale (Real.sqrt 2) (by positivity)
                (z : SpatialNeckCylinder)))) ∧
          W.embedding '' spatialNeckCentralDomain epsilon = V.centralSphere := by
  have hstrong := pointedCylinderFlowLimit_eventually_strongNeckWitness Phi hD hscalar
    hconvergence yStar e hmarked hmetric epsilon hepsilon hepsilon_one
  have hzero : DifferentialGeometry.Diffeomorph.pullbackMetricCross
      (L.S.base.metric 0) e = doubleSphereCylinderMetric :=
    (hmetric 0 le_rfl).trans scalarOneShrinkingCylinderMetric_zero
  obtain ⟨i0, hi0⟩ := pointedCylinderLimit_eventually_spatialNeckWitness
    (Phi.atTime (L := L) 0) C0 hC0 (by simp [ThreeSpace]) hcomplete hscalar
    yStar e hmarked hzero eta heta
  filter_upwards [hstrong, eventually_ge_atTop i0] with i hi hindex
  obtain ⟨W, hW⟩ := hi
  have hiV : ∃ V : SpatialNeckWitness ((X.term (phi i)).S.base.metric 0) yStar
      (X.term (phi i)).basepoint eta,
      ∀ z : spatialNeckBuffer eta, V.embedding z = Phi.map i
        (e (cylinderAxialScale (Real.sqrt 2) (by positivity) (z : SpatialNeckCylinder))) :=
    hi0 i hindex
  obtain ⟨V, hV⟩ := hiV
  refine ⟨W, V, hW, hV, ?_⟩
  rw [V.centralSphere_eq_range]
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z.val.1, ?_⟩
    change V.embedding (spatialNeckCentralPoint eta V.epsilon_pos z.val.1) = W.embedding z
    rw [hV, hW]
    change Phi.map i (e (cylinderAxialScale (Real.sqrt 2) (by positivity) (z.val.1, 0))) = _
    rw [cylinderAxialScale_central]
    exact congrArg (fun x => Phi.map i (e x)) (Prod.ext rfl hz.symm)
  · rintro ⟨y, rfl⟩
    refine ⟨spatialNeckCentralPoint epsilon hepsilon y, rfl, ?_⟩
    change W.embedding (spatialNeckCentralPoint epsilon hepsilon y) =
      V.embedding (spatialNeckCentralPoint eta V.epsilon_pos y)
    rw [hW, hV]
    change Phi.map i (e (y, 0)) =
      Phi.map i (e (cylinderAxialScale (Real.sqrt 2) (by positivity) (y, 0)))
    rw [cylinderAxialScale_central]

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PointedCylinderNecks.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/TerminalNormalizedNeckLimit.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_terminalNormalized_neckWitnesses_limit_of_diffeomorph_euclidean
    (F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F)
    (hEuclidean : Nonempty (F.M ≃ₘ⟮I3, 𝓡 3⟯ ThreeSpace))
    (p : F.M) (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hescape : Tendsto (fun i => (riemannianEDistOf (F.S.base.metric 0) p (x i)).toReal) atTop atTop)
    (hscaled : Tendsto (fun i => Real.sqrt (F.S.scalar 0 (x i)) *
      (riemannianEDistOf (F.S.base.metric 0) p (x i)).toReal) atTop atTop) :
    let hK := ancientKappaThree_toKLim F hF (by simp [ThreeSpace])
    let Y := terminalCurvatureNormalizedFlowSeq F hK x hQ
    ∃ (L : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) (phi : ℕ → ℕ), StrictMono phi ∧
      ∃ Phi : PointedCGHMaps Y (L.atTime 0) phi,
        IsAncientKappaSolution kappa L ∧ PointedFlowScalarAtBase L 1 ∧
        (∀ a b : ℝ, a ≤ b → b ≤ 0 → ∀ K : Set L.M, IsCompact K → ∀ order : ℕ,
          ∀ delta : ℝ, 0 < delta → ∀ᶠ i in atTop,
            Nonempty (MetricComparisonOn L.S.base.metric (Y.term (phi i)).S.base.metric
              (Phi.map i) K (Icc a b) order delta)) ∧
        ∃ (mark : SpatialNeckSphere)
          (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, I3⟯ L.M),
          e (mark, 0) = L.basepoint ∧
          (∀ s : ℝ, ∀ hs : s ≤ 0, Diffeomorph.pullbackMetricCross (L.S.base.metric s) e =
            scalarOneShrinkingCylinderMetric s (hs.trans_lt (by norm_num))) ∧
          ∀ epsilon eta : ℝ, 0 < epsilon → epsilon < 1 → 0 < eta → ∀ᶠ i in atTop,
            ∃ W : StrongNeckWitness F.S mark (x (phi i)) 0 epsilon,
              ∃ V : SpatialNeckWitness (F.S.base.metric 0) mark (x (phi i)) eta,
                (∀ z : spatialNeckBuffer epsilon, W.embedding z = Phi.map i (e (z : SpatialNeckCylinder))) ∧
                (∀ z : spatialNeckBuffer eta, V.embedding z = Phi.map i
                  (e (cylinderAxialScale (Real.sqrt 2) (by positivity) (z : SpatialNeckCylinder)))) ∧
                W.embedding '' spatialNeckCentralDomain epsilon = V.centralSphere := by
  intro hK Y
  have hterms (i : ℕ) : IsAncientKappaSolution kappa (Y.term i) :=
    isAncientKappaSolution_curvatureNormalizedFlow F hF 0 (F.S.scalar 0 (x i))
      (hQ i) (by simp) (x i) rfl
  have hbase : ∀ i, PointedFlowScalarAtBase (Y.term i) 1 :=
    terminalCurvatureNormalizedFlowSeq_scalar_base F hK x hQ
  obtain ⟨L, phi, hphi, Phi, hL, hLbase, _hKL, hconv, hcmp⟩ :=
    exists_ancientKappa_fixed_kappa_compactness (fun i => Y.term i) hterms hbase
  let hPhi : PointedCGHMaps Y (L.atTime 0) phi := Phi
  obtain ⟨C0, hC0⟩ := hconv 0 le_rfl
  obtain ⟨T, hT, d, hmetric⟩ := exists_cylinder_of_terminalCurvatureNormalizedFlowSeq_limit
    F L hK hL (by simp [ThreeSpace]) p x hQ hescape hscaled hphi
      (hPhi.atTime (X := Y) (L := L) (phi := phi) 0) C0 hC0 hEuclidean
  obtain ⟨mark, e, hmarked, _hzero, hflow⟩ := exists_marked_normalized_cylinder
    L.S.base.metric T hT d hmetric L.basepoint hLbase
  have hmodel (s : ℝ) (hs : s ≤ 0) : Diffeomorph.pullbackMetricCross (L.S.base.metric s) e =
      scalarOneShrinkingCylinderMetric s (hs.trans_lt (by norm_num)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro z V W
    have hpull := Diffeomorph.pullbackMetricCross_inner (L.S.base.metric s) e z V W
    have hh := hflow s hs z.1 z.2 V.1 W.1 V.2 W.2
    have hm := scalarOneShrinkingCylinderMetric_inner s (hs.trans_lt (by norm_num)) z.1 z.2 V.1 W.1 V.2 W.2
    exact hpull.trans (hh.trans hm.symm)
  refine ⟨L, phi, hphi, hPhi, hL, hLbase, hcmp, mark, e, hmarked, hmodel, ?_⟩
  intro epsilon eta hepsilon hepsilon1 heta
  have hnecks := pointedCylinderFlowLimit_eventually_neckWitnesses hPhi rfl hbase
    (fun K hK order delta hdelta => hcmp (-1) 0 (by norm_num) le_rfl K hK order delta hdelta)
    C0 hC0 (fun i => (hterms i).complete 0 (show (0 : ℝ) ≤ 0 from le_rfl)) mark e hmarked hmodel
    epsilon eta hepsilon hepsilon1 heta
  filter_upwards [hnecks] with i hi
  obtain ⟨W, V, hW, hV, hcentral⟩ := hi
  let W' := W.ofCurvatureNormalization F.S F.isSolution rfl mark (x (phi i)) 0 (by simp) (hQ (phi i))
  let property (g : SmoothRiemannianMetric I3 F.M) : Prop :=
    ∃ Vs : SpatialNeckWitness g mark (x (phi i)) eta,
      (∀ z : spatialNeckBuffer eta, Vs.embedding z = hPhi.map i
        (e (cylinderAxialScale (Real.sqrt 2) (by positivity) (z : SpatialNeckCylinder)))) ∧
      W.embedding '' spatialNeckCentralDomain epsilon = Vs.centralSphere
  have hproperty : property ((Y.term (phi i)).S.base.metric 0) := ⟨V, hV, hcentral⟩
  have heq := terminalCurvatureNormalizedFlowSeq_metric F hK x hQ (phi i)
  have hscaledProperty : property (scaleMetric (F.S.scalar 0 (x (phi i))) (hQ (phi i)) (F.S.base.metric 0)) :=
    Eq.mp (congrArg property heq) hproperty
  obtain ⟨Vscaled, hVscaled, hcentralScaled⟩ := hscaledProperty
  let V' := Vscaled.ofScaleMetric (F.S.scalar 0 (x (phi i))) (hQ (phi i))
  exact ⟨W', V', hW, hVscaled, hcentralScaled⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact
theorem ancientKappaThree_exists_ascr_strongNeck_limit_of_diffeomorph_euclidean
    (F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F)
    (hEuclidean : Nonempty (F.M ≃ₘ⟮I3, 𝓡 3⟯ ThreeSpace)) (p : F.M) :
    let hK := ancientKappaThree_toKLim F hF (by simp [ThreeSpace])
    let d := fun y z : F.M =>
      (riemannianEDistOf (F.S.base.metric 0) y z).toReal
    ∃ (x : ℕ → F.M) (r eps : ℕ → ℝ) (hQ : ∀ i, 0 < F.S.scalar 0 (x i)),
      (∀ i, 0 < r i ∧ r i ≤ d p (x i) / 6) ∧
      (∀ i, 0 < eps i ∧ eps i < 1) ∧ StrictAnti eps ∧
      Tendsto eps atTop (𝓝 0) ∧
      Pairwise (fun i j =>
        Disjoint
          {z : F.M | riemannianEDistOf (F.S.base.metric 0) z (x i) <
            ENNReal.ofReal (r i)}
          {z : F.M | riemannianEDistOf (F.S.base.metric 0) z (x j) <
            ENNReal.ofReal (r j)}) ∧
      Tendsto (fun i => d p (x i)) atTop atTop ∧
      Tendsto (fun i => F.S.scalar 0 (x i) * r i ^ 2) atTop atTop ∧
      Tendsto (fun i => d p (x i) / r i) atTop atTop ∧
      Tendsto (fun i => r i * Real.sqrt (F.S.scalar 0 (x i))) atTop atTop ∧
      Tendsto (fun i => Real.sqrt (F.S.scalar 0 (x i)) * d p (x i)) atTop atTop ∧
      (∀ i z, d z (x i) < r i →
        F.S.scalar 0 z ≤ (1 + eps i) * F.S.scalar 0 (x i)) ∧
      let Y := terminalCurvatureNormalizedFlowSeq F hK x hQ
      (∀ i, IsAncientKappaSolution kappa (Y.term i)) ∧
      (∀ i, PointedFlowScalarAtBase (Y.term i) 1) ∧
    ∃ (L : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) (phi : ℕ → ℕ), StrictMono phi ∧
      ∃ Phi : PointedCGHMaps Y (L.atTime 0) phi,
        IsAncientKappaSolution kappa L ∧ PointedFlowScalarAtBase L 1 ∧
        (∀ a b : ℝ, a ≤ b → b ≤ 0 → ∀ K : Set L.M, IsCompact K → ∀ order : ℕ,
          ∀ delta : ℝ, 0 < delta → ∀ᶠ i in atTop,
            Nonempty (MetricComparisonOn L.S.base.metric (Y.term (phi i)).S.base.metric
              (Phi.map i) K (Icc a b) order delta)) ∧
        ∃ (mark : SpatialNeckSphere)
          (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, I3⟯ L.M),
          e (mark, 0) = L.basepoint ∧
          (∀ s : ℝ, ∀ hs : s ≤ 0, Diffeomorph.pullbackMetricCross (L.S.base.metric s) e =
            scalarOneShrinkingCylinderMetric s (hs.trans_lt (by norm_num))) ∧
          ∀ epsilon eta : ℝ, 0 < epsilon → epsilon < 1 → 0 < eta → ∀ᶠ i in atTop,
            ∃ W : StrongNeckWitness F.S mark (x (phi i)) 0 epsilon,
              ∃ V : SpatialNeckWitness (F.S.base.metric 0) mark (x (phi i)) eta,
                (∀ z : spatialNeckBuffer epsilon, W.embedding z = Phi.map i (e (z : SpatialNeckCylinder))) ∧
                (∀ z : spatialNeckBuffer eta, V.embedding z = Phi.map i
                  (e (cylinderAxialScale (Real.sqrt 2) (by positivity) (z : SpatialNeckCylinder)))) ∧
                W.embedding '' spatialNeckCentralDomain epsilon = V.centralSphere := by
  intro hK distance
  have hnoncompact : NoncompactSpace F.M := by
    obtain ⟨e⟩ := hEuclidean
    exact e.symm.toHomeomorph.isClosedEmbedding.noncompactSpace
  obtain ⟨x, r, eps, hQ, hr, heps, hanti, hepsLimit, hdisjoint, hescape, hQr, hratio,
      hexpand, hscaled, hlocal, hterms, _hcomplete, _hconnected, _hnoncollapse, _hoperator,
      hbase, _hbackward, _heventual⟩ := ancientKappaThree_exists_ascr_normalized_sequence
    F hF (by simp [ThreeSpace]) hnoncompact p
  refine ⟨x, r, eps, hQ, hr, heps, hanti, hepsLimit, hdisjoint, hescape, hQr, hratio,
    hexpand, hscaled, hlocal, hterms, hbase, ?_⟩
  exact exists_terminalNormalized_neckWitnesses_limit_of_diffeomorph_euclidean
    F hF hEuclidean p x hQ hescape hscaled

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/TerminalNormalizedNeckLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/EscapingStrongNecks.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem ancient_kappa_three_exists_escaping_strong_neck_centers_of_diffeomorph_euclidean
    (F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F)
    (he : Nonempty (F.M ≃ₘ⟮I3, 𝓡 3⟯ ThreeSpace)) (p : F.M)
    {epsilon eta : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) (heta : 0 < eta) :
    ∃ (mark : SpatialNeckSphere) (centers : ℕ → F.M),
      ∃ strong : ∀ i, StrongNeckWitness F.S mark (centers i) 0 epsilon,
        ∃ spatial : ∀ i, SpatialNeckWitness (F.S.base.metric 0) mark (centers i) eta,
          (∀ i, (strong i).embedding '' spatialNeckCentralDomain epsilon = (spatial i).centralSphere) ∧
          Tendsto (fun i => (riemannianEDistOf (F.S.base.metric 0) p (centers i)).toReal) atTop atTop ∧
          Tendsto (fun i => Real.sqrt (F.S.scalar 0 (centers i)) *
            (riemannianEDistOf (F.S.base.metric 0) p (centers i)).toReal) atTop atTop := by
  obtain ⟨x, _r, _eps, _hQ, _hr, _heps, _hanti, _hepsLimit, _hdisjoint,
      hescape, _hQr, _hratio, _hexpand, hscaled, _hlocal, _hterms, _hbase,
      _L, phi, hphi, _Phi, _hL, _hLbase, _hcmp, mark, _e, _hmarked, _hmetric, hnecks⟩ :=
    ancientKappaThree_exists_ascr_strongNeck_limit_of_diffeomorph_euclidean F hF he p
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hnecks epsilon eta hepsilon hepsilon1 heta)
  let tail : ℕ → ℕ := fun i => N + i
  have htail : StrictMono tail := fun i j hij => Nat.add_lt_add_left hij N
  have hpairs (i : ℕ) := hN (tail i) (Nat.le_add_right N i)
  choose strong spatial _hstrong _hspatial hcentral using hpairs
  exact ⟨mark, fun i => x (phi (tail i)), strong, spatial, hcentral,
    hescape.comp (hphi.tendsto_atTop.comp htail.tendsto_atTop),
    hscaled.comp (hphi.tendsto_atTop.comp htail.tendsto_atTop)⟩

attribute [local instance] PointedFlowData.t2TangentBundle

open scoped Bundle

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem ancient_kappa_three_exists_escaping_strong_neck_centers_of_positive_sectional
    (F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (hnoncompact : NoncompactSpace F.M)
    (hsec : HasPositiveSectionalCurvature (F.S.base.metric 0)) (p : F.M)
    {epsilon eta : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) (heta : 0 < eta) :
    ∃ (mark : SpatialNeckSphere) (centers : ℕ → F.M),
      ∃ strong : ∀ i, StrongNeckWitness F.S mark (centers i) 0 epsilon,
        ∃ spatial : ∀ i, SpatialNeckWitness (F.S.base.metric 0) mark (centers i) eta,
          (∀ i, (strong i).embedding '' spatialNeckCentralDomain epsilon = (spatial i).centralSphere) ∧
          Tendsto (fun i => (riemannianEDistOf (F.S.base.metric 0) p (centers i)).toReal) atTop atTop ∧
          Tendsto (fun i => Real.sqrt (F.S.scalar 0 (centers i)) *
            (riemannianEDistOf (F.S.base.metric 0) p (centers i)).toReal) atTop atTop := by
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let _ : ConnectedSpace F.M := hF.connected
  let _ : NoncompactSpace F.M := hnoncompact
  let g := F.S.base.metric 0
  have hcomplete : RiemannianMetricComplete (I := I3) g := ⟨hF.complete 0 (by simp)⟩
  let _ : TopologicalSpace.MetrizableSpace F.M := Manifold.metrizableSpace I3 F.M
  let _ : T3Space F.M := inferInstance
  let _ : Bundle.RiemannianBundle (fun z : F.M => TangentSpace I3 z) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle ThreeSpace (fun z : F.M => TangentSpace I3 z) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let _ : EMetricSpace F.M := EMetricSpace.ofRiemannianMetric I3 F.M
  let _ : CompleteSpace F.M := hcomplete.complete
  have hEnorm : DifferentialGeometry.Geometry.Riemannian.IsMetricNorm g :=
    fun z v => DifferentialGeometry.Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm g z v
  let _ : MetricSpace F.M := DifferentialGeometry.Geometry.Riemannian.HopfRinow.riemMetricSpace (I := I3) (M := F.M)
  let _ : IsRiemannianManifold I3 F.M := ⟨fun z w => by
    rw [edist_dist, DifferentialGeometry.Geometry.Riemannian.HopfRinow.riemMetric_dist_eq (I := I3)]
    exact ENNReal.ofReal_toReal (DifferentialGeometry.Geometry.Riemannian.Exponential.riemannianEDist_ne_top z w)⟩
  obtain ⟨_soul, e, _hsoul⟩ :=
    DifferentialGeometry.Geometry.Topology.exists_diffeomorph_euclidean_three_of_positiveSectionalCurvature
      g hEnorm hsec (by simp [ThreeSpace])
  exact ancient_kappa_three_exists_escaping_strong_neck_centers_of_diffeomorph_euclidean
    F hF ⟨e⟩ p hepsilon hepsilon1 heta

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem ancient_kappa_three_exists_disjoint_escaping_neckWitnesses_of_diffeomorph_euclidean
    (F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F)
    (he : Nonempty (F.M ≃ₘ⟮I3, 𝓡 3⟯ ThreeSpace)) (p : F.M)
    {epsilon eta : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1)
    (heta : 0 < eta) (hetasmall : eta ≤ spatialNeckControlEpsilon) :
    ∃ (mark : SpatialNeckSphere) (centers : ℕ → F.M),
      ∃ strong : ∀ i, StrongNeckWitness F.S mark (centers i) 0 epsilon,
        ∃ spatial : ∀ i, SpatialNeckWitness (F.S.base.metric 0) mark (centers i) eta,
          (∀ i, (strong i).embedding '' spatialNeckCentralDomain epsilon = (spatial i).centralSphere) ∧
          Pairwise (fun i j => Disjoint (spatial i).core (spatial j).core) ∧
          Tendsto (fun i => (riemannianEDistOf (F.S.base.metric 0) p (centers i)).toReal) atTop atTop ∧
          Tendsto (fun i => Real.sqrt (F.S.scalar 0 (centers i)) *
            (riemannianEDistOf (F.S.base.metric 0) p (centers i)).toReal) atTop atTop := by
  obtain ⟨x, r, _eps, hQ, hr, _heps, _hanti, _hepsLimit, hdisjoint,
      hescape, _hQr, _hratio, hexpand, hscaled, _hlocal, _hterms, _hbase,
      _L, phi, hphi, _Phi, _hL, _hLbase, _hcmp, mark, _e, _hmarked, _hmetric, hnecks⟩ :=
    ancientKappaThree_exists_ascr_strongNeck_limit_of_diffeomorph_euclidean F hF he p
  have hlarge : ∀ᶠ i in atTop, spatialNeckCoreRadiusConstant eta <
      r (phi i) * Real.sqrt (F.S.scalar 0 (x (phi i))) :=
    (hexpand.comp hphi.tendsto_atTop).eventually_gt_atTop (spatialNeckCoreRadiusConstant eta)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hnecks epsilon eta hepsilon hepsilon1 heta).and hlarge)
  let tail : ℕ → ℕ := fun i => N + i
  have htail : StrictMono tail := fun i j hij => Nat.add_lt_add_left hij N
  have hpairs (i : ℕ) := (hN (tail i) (Nat.le_add_right N i)).1
  choose strong spatial _hstrong _hspatial hcentral using hpairs
  have hcores (i : ℕ) : (spatial i).core ⊆
      {z : F.M | riemannianEDistOf (F.S.base.metric 0) z (x (phi (tail i))) < ENNReal.ofReal (r (phi (tail i)))} := by
    intro z hz
    have hbound := (spatial i).core_edist_le hetasmall hz
    have hsmall : spatialNeckCoreRadiusConstant eta /
        Real.sqrt (F.S.scalar 0 (x (phi (tail i)))) < r (phi (tail i)) :=
      (div_lt_iff₀ (Real.sqrt_pos.mpr (hQ (phi (tail i))))).mpr
        (hN (tail i) (Nat.le_add_right N i)).2
    exact hbound.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hr (phi (tail i))).1).mpr hsmall)
  refine ⟨mark, fun i => x (phi (tail i)), strong, spatial, hcentral, ?_,
    hescape.comp (hphi.tendsto_atTop.comp htail.tendsto_atTop),
    hscaled.comp (hphi.tendsto_atTop.comp htail.tendsto_atTop)⟩
  intro i j hij
  exact (hdisjoint (fun h => hij (htail.injective (hphi.injective h)))).mono (hcores i) (hcores j)

attribute [local instance] PointedFlowData.t2TangentBundle

open scoped Bundle

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem ancient_kappa_three_exists_disjoint_escaping_neckWitnesses_of_positive_sectional
    (F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (hnoncompact : NoncompactSpace F.M)
    (hsec : HasPositiveSectionalCurvature (F.S.base.metric 0)) (p : F.M)
    {epsilon eta : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) (heta : 0 < eta) (hetasmall : eta ≤ spatialNeckControlEpsilon) :
    ∃ (mark : SpatialNeckSphere) (centers : ℕ → F.M),
      ∃ strong : ∀ i, StrongNeckWitness F.S mark (centers i) 0 epsilon,
        ∃ spatial : ∀ i, SpatialNeckWitness (F.S.base.metric 0) mark (centers i) eta,
          (∀ i, (strong i).embedding '' spatialNeckCentralDomain epsilon = (spatial i).centralSphere) ∧
          Pairwise (fun i j => Disjoint (spatial i).core (spatial j).core) ∧
          Tendsto (fun i => (riemannianEDistOf (F.S.base.metric 0) p (centers i)).toReal) atTop atTop ∧
          Tendsto (fun i => Real.sqrt (F.S.scalar 0 (centers i)) *
            (riemannianEDistOf (F.S.base.metric 0) p (centers i)).toReal) atTop atTop := by
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let _ : ConnectedSpace F.M := hF.connected
  let _ : NoncompactSpace F.M := hnoncompact
  let g := F.S.base.metric 0
  have hcomplete : RiemannianMetricComplete (I := I3) g := ⟨hF.complete 0 (by simp)⟩
  let _ : TopologicalSpace.MetrizableSpace F.M := Manifold.metrizableSpace I3 F.M
  let _ : T3Space F.M := inferInstance
  let _ : Bundle.RiemannianBundle (fun z : F.M => TangentSpace I3 z) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle ThreeSpace (fun z : F.M => TangentSpace I3 z) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let _ : EMetricSpace F.M := EMetricSpace.ofRiemannianMetric I3 F.M
  let _ : CompleteSpace F.M := hcomplete.complete
  have hEnorm : DifferentialGeometry.Geometry.Riemannian.IsMetricNorm g :=
    fun z v => DifferentialGeometry.Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm g z v
  let _ : MetricSpace F.M := DifferentialGeometry.Geometry.Riemannian.HopfRinow.riemMetricSpace (I := I3) (M := F.M)
  let _ : IsRiemannianManifold I3 F.M := ⟨fun z w => by
    rw [edist_dist, DifferentialGeometry.Geometry.Riemannian.HopfRinow.riemMetric_dist_eq (I := I3)]
    exact ENNReal.ofReal_toReal (DifferentialGeometry.Geometry.Riemannian.Exponential.riemannianEDist_ne_top z w)⟩
  obtain ⟨_soul, e, _hsoul⟩ :=
    DifferentialGeometry.Geometry.Topology.exists_diffeomorph_euclidean_three_of_positiveSectionalCurvature
      g hEnorm hsec (by simp [ThreeSpace])
  exact ancient_kappa_three_exists_disjoint_escaping_neckWitnesses_of_diffeomorph_euclidean
    F hF ⟨e⟩ p hepsilon hepsilon1 heta hetasmall

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/EscapingStrongNecks.lean ======
