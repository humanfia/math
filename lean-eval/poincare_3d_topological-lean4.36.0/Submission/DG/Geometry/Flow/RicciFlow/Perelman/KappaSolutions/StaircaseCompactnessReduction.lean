-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientSplittingNegativeTime.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientSplittingNullPlane.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CompactnessFrontierReduction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/StaircaseCompactnessReduction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSplitting
import Mathlib.Geometry.Manifold.Instances.Real
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RiemannianProduct
import Submission.DG.Geometry.Curvature.PositiveSectional
import Submission.DG.Geometry.Metric.UniversalCover.Curvature
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalMetricCompactnessStaircase
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalAncientFlowCompactnessReduction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NoncompactShrinkerMassClassification
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.CenteredJetBounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientSplittingNegativeTime.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance splittingNegativeTimeTopology : TopologicalSpace F.M := F.topology
local instance splittingNegativeTimeCharted : ChartedSpace H F.M := F.charted
local instance splittingNegativeTimeSmooth : IsManifold I ∞ F.M := F.smooth
local instance splittingNegativeTimeC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance splittingNegativeTimeT2 : T2Space F.M := F.t2
local instance splittingNegativeTimeSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance splittingNegativeTimeInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance splittingNegativeTimeLocallyPathConnected :
    LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance splittingNegativeTimeSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

def NegativeTimeUniversalCoverSplitting : Prop :=
  ∃ G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) ancientTimeInterval,
    let _ : TopologicalSpace G.M := G.topology
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
    let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
    let _ : IsManifold (𝓡 2) 1 G.M :=
      IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
    let _ : T2Space G.M := G.t2
    let _ : SigmaCompactSpace G.M := G.sigmaCompact
    ConnectedSpace G.M ∧ SimplyConnectedSpace G.M ∧
      (∀ t : ℝ, t < 0 → MetricComplete (I := 𝓡 2) (G.atTime t)) ∧
      (∀ t : ℝ, t < 0 → ∀ y : G.M, 0 < G.S.scalar t y) ∧
      (∀ y : G.M, 0 < G.S.scalar 0 y) ∧
      ∃ Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
        ∀ (t : ℝ), t < 0 → ∀ (y : G.M) (s : ℝ)
          (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
          (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Phi (y, s))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I (fun z : G.M × ℝ => Phi z) (y, s) (v, a))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I (fun z : G.M × ℝ => Phi z) (y, s) (w, c)) =
            (G.S.family.metric t).inner y v w + a * c


theorem ancient_fixed_universal_cover_product_of_negative_time_splitting
    (hconnected : ConnectedSpace F.M)
    (hcompleteF : ∀ t : ℝ, t ≤ 0 → MetricComplete (I := I) (F.atTime t))
    (hsplit : NegativeTimeUniversalCoverSplitting (I := I) F) :
    let _ : ConnectedSpace F.M := hconnected
    ∃ G' : PointedFlowData.{u, 0, 0} (I := 𝓡 2) ancientTimeInterval,
      let _ : TopologicalSpace G'.M := G'.topology
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G'.M := G'.charted
      let _ : IsManifold (𝓡 2) ∞ G'.M := G'.smooth
      let _ : IsManifold (𝓡 2) 1 G'.M :=
        IsManifold.of_le (I := 𝓡 2) (M := G'.M) (n := ∞) (by decide)
      let _ : T2Space G'.M := G'.t2
      let _ : SigmaCompactSpace G'.M := G'.sigmaCompact
      ConnectedSpace G'.M ∧ SimplyConnectedSpace G'.M ∧
        (∀ t : ℝ, t ≤ 0 → MetricComplete (I := 𝓡 2) (G'.atTime t)) ∧
        (∀ t : ℝ, t ≤ 0 → ∀ y : G'.M, 0 < G'.S.scalar t y) ∧
        ∃ Phi' : (G'.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
          ∀ (t : ℝ), t ≤ 0 → ∀ (y : G'.M) (s : ℝ)
            (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
            (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Phi' (y, s))
                (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi' (y, s) (v, a))
                (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi' (y, s) (w, c)) =
              (G'.S.family.metric t).inner y v w + a * c := by
  obtain ⟨G, hconnG, hsimplyG, hcompleteG, hscalarG, hscalar0, Phi, hprod⟩ := hsplit
  exact ancient_fixed_universal_cover_product_of_negative_splitting
    F G Phi hconnected hcompleteF hconnG hsimplyG hcompleteG hscalarG hprod hscalar0

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientSplittingNegativeTime.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientSplittingNullPlane.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance nullPlaneSplittingTopology : TopologicalSpace F.M := F.topology
local instance nullPlaneSplittingCharted : ChartedSpace H F.M := F.charted
local instance nullPlaneSplittingSmooth : IsManifold I ∞ F.M := F.smooth
local instance nullPlaneSplittingC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance nullPlaneSplittingT2 : T2Space F.M := F.t2
local instance nullPlaneSplittingSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance nullPlaneSplittingInhabited : Inhabited F.M := ⟨F.basepoint⟩

local instance nullPlaneSplittingLocallyPathConnected : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M

local instance nullPlaneSplittingSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

theorem exists_null_plane_of_universal_cover_product
    (G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) ancientTimeInterval)
    (Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M)
    (t : ℝ)
    (hproduct : ∀ (y : G.M) (s : ℝ) (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
      (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Phi (y, s))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
        (G.S.family.metric t).inner y v w + a * c) :
    ∃ x : F.M, ∃ a b : TangentSpace I x,
      0 < (F.S.family.metric t).inner x a a * (F.S.family.metric t).inner x b b -
          ((F.S.family.metric t).inner x a b) ^ 2 ∧
        F.S.base.rm04 t x (vec4 (I := I) a b b a) = 0 := by
  let _ : TopologicalSpace G.M := G.topology
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
  let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
  let _ : IsManifold (𝓡 2) 1 G.M :=
    IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
  let _ : T2Space G.M := G.t2
  let _ : SigmaCompactSpace G.M := G.sigmaCompact
  let y : G.M := G.basepoint
  have hfin : 0 < Module.finrank ℝ (TangentSpace (𝓡 2) y) := by
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) y) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := rfl
    rw [hdim]
    simp
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hfin
  let p : G.M × ℝ := (y, 0)
  let x : F.M := UniversalCover.proj (Phi p)
  let a : TangentSpace I x := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi p (v, (0 : ℝ))
  let b : TangentSpace I x :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi p ((0 : TangentSpace (𝓡 2) y), (1 : ℝ))
  have hAA : (F.S.family.metric t).inner x a a = (G.S.family.metric t).inner y v v := by
    refine (UniversalCover.liftedMetric_inner_eq (I := I) (F.S.family.metric t)
      (Phi p) a a).trans ?_
    have hh := hproduct y 0 v v 0 0
    simpa only [a, p, mul_zero, add_zero] using hh
  have hBB : (F.S.family.metric t).inner x b b = 1 := by
    refine (UniversalCover.liftedMetric_inner_eq (I := I) (F.S.family.metric t)
      (Phi p) b b).trans ?_
    have hh := hproduct y 0 0 0 1 1
    simpa only [b, p, map_zero, mul_zero, zero_mul, one_mul, add_zero, zero_add] using hh
  have hAB : (F.S.family.metric t).inner x a b = 0 := by
    refine (UniversalCover.liftedMetric_inner_eq (I := I) (F.S.family.metric t)
      (Phi p) a b).trans ?_
    have hh := hproduct y 0 v 0 0 1
    simpa only [a, b, p, map_zero, mul_zero, zero_mul, add_zero] using hh
  refine ⟨x, a, b, ?_, ?_⟩
  · rw [hAA, hBB, hAB, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one]
    exact (G.S.family.metric t).pos y v hv
  · let gP : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.M × ℝ) :=
      Diffeomorph.pullbackMetricCross
        (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)) Phi
    have hgP : ∀ (y' : G.M) (s' : ℝ) (v' w' : TangentSpace (𝓡 2) y') (a' c' : ℝ),
        gP.inner (y', s') (v', a') (w', c') =
          (G.S.family.metric t).inner y' v' w' + a' * c' := by
      intro y' s' v' w' a' c'
      exact (Diffeomorph.pullbackMetricCross_inner
        (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)) Phi
        (y', s') (v', a') (w', c')).trans (hproduct y' s' v' w' a' c')
    have hprodRm := metricRm04At_product_real_of_inner_eq (G.S.family.metric t) gP hgP y 0
      (vec4 (I := 𝓡 2) (M := G.M) (x := y) v 0 0 v) (![0, 1, 1, 0] : Fin 4 → ℝ)
    have hslots : (fun i : Fin 4 =>
        ((vec4 (I := 𝓡 2) (M := G.M) (x := y) v 0 0 v) i,
          (![0, 1, 1, 0] : Fin 4 → ℝ) i)) =
        vec4 (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (M := G.M × ℝ) (x := p)
          (v, 0) (0, 1) (0, 1) (v, 0) := by
      funext i
      fin_cases i <;> rfl
    have hzero : metricRm04StandardAt (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) gP p
        (v, 0) (0, 1) (0, 1) (v, 0) = 0 :=
      (congrArg (metricRm04At gP p) hslots.symm).trans
        (hprodRm.trans
          ((metricRm04At (G.S.family.metric t) y).map_coord_zero (1 : Fin 4) (by rfl)))
    have hpull := metricRm04Standard_pullbackCross
      (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)) Phi p
      (v, 0) (0, 1) (0, 1) (v, 0)
    have hlift := UniversalCover.metricRm_lifted (I := I) (F.S.family.metric t) (Phi p) a b b a
    simpa only [metricRm04StandardAt_apply, SolutionOn.family, SolutionFamily.rm04,
      metricRm04_apply] using hlift.symm.trans (hpull.symm.trans hzero)

theorem not_hasPositiveSectionalCurvature_of_universal_cover_product
    (G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) ancientTimeInterval)
    (Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M)
    (t : ℝ)
    (hproduct : ∀ (y : G.M) (s : ℝ) (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
      (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Phi (y, s))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
        (G.S.family.metric t).inner y v w + a * c) :
    ¬ DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I)
      (F.S.family.metric t) := by
  intro hpos
  obtain ⟨x, a, b, hgram, hnull⟩ :=
    exists_null_plane_of_universal_cover_product F G Phi t hproduct
  have hpair : LinearIndependent ℝ ![a, b] :=
    Geometry.Riemannian.linearIndependent_pair_of_sectionalCurvatureDenominator_pos
      (I := I) (M := F.M) (F.S.family.metric t) x a b
      (by simpa only [Geometry.Riemannian.sectionalCurvatureDenominator_def] using hgram)
  exact (ne_of_gt (hpos x a b hpair)) hnull

theorem exists_null_plane_of_negativeTimeUniversalCoverSplitting
    (hsplit : NegativeTimeUniversalCoverSplitting (I := I) F)
    (t : ℝ) (ht : t < 0) :
    ∃ x : F.M, ∃ a b : TangentSpace I x,
      0 < (F.S.family.metric t).inner x a a * (F.S.family.metric t).inner x b b -
          ((F.S.family.metric t).inner x a b) ^ 2 ∧
        F.S.base.rm04 t x (vec4 (I := I) a b b a) = 0 := by
  obtain ⟨G, hconnG, hsimplyG, hcompleteG, hscalarG, hscalar0, Phi, hprod⟩ := hsplit
  exact exists_null_plane_of_universal_cover_product F G Phi t (hprod t ht)

theorem negativeTimeUniversalCoverSplitting_of_ancient_fixed_universal_cover_product
    (h : ∃ G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) ancientTimeInterval,
      let _ : TopologicalSpace G.M := G.topology
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
      let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
      let _ : IsManifold (𝓡 2) 1 G.M :=
        IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
      let _ : T2Space G.M := G.t2
      let _ : SigmaCompactSpace G.M := G.sigmaCompact
      ConnectedSpace G.M ∧ SimplyConnectedSpace G.M ∧
        (∀ t : ℝ, t ≤ 0 → MetricComplete (I := 𝓡 2) (G.atTime t)) ∧
        (∀ t : ℝ, t ≤ 0 → ∀ y : G.M, 0 < G.S.scalar t y) ∧
        ∃ Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
          ∀ (t : ℝ), t ≤ 0 → ∀ (y : G.M) (s : ℝ)
            (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
            (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Phi (y, s))
                (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
                (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
              (G.S.family.metric t).inner y v w + a * c) :
    NegativeTimeUniversalCoverSplitting (I := I) F := by
  obtain ⟨G, hconnG, hsimplyG, hcompleteG, hscalarG, Phi, hprod⟩ := h
  exact ⟨G, hconnG, hsimplyG, fun t ht => hcompleteG t ht.le, fun t ht => hscalarG t ht.le,
    fun y => hscalarG 0 le_rfl y, Phi, fun t ht => hprod t ht.le⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientSplittingNullPlane.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CompactnessFrontierReduction.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

def LocalStaircaseCompactnessFrontier
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I)) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → StaircaseMetricCompactSeedFrontier (I := I) (X.subseq φ)

omit [CompleteSpace E] in
theorem localStaircaseCompactnessFrontier_of_uniform
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (h : ∀ Y : PointedRiemannianSeq.{u, uE, uH} (I := I),
      StaircaseMetricCompactSeedFrontier (I := I) Y) :
    LocalStaircaseCompactnessFrontier (I := I) X :=
  fun _ _ => h _

theorem staircaseApproximateIsometryFrontier_of_seqBoundedGeometry
    (Y : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hgeom : SeqBoundedGeometry (I := I) Y) :
    StaircaseApproximateIsometryFrontier (I := I) Y :=
  fun hcomplete hconnected hinj _hball =>
    hasSubsequencePairwiseApproximateIsometries_of_seqBoundedGeometry (I := I) Y
      hcomplete hconnected hgeom hinj

omit [CompleteSpace E] in
theorem localStaircaseCompactnessFrontier_of_seqBoundedGeometry
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hgeom : SeqBoundedGeometry (I := I) X) :
    LocalStaircaseCompactnessFrontier (I := I) X :=
  fun φ _ => staircaseMetricCompactSeedFrontier_of_seqBoundedGeometry (I := I) (X.subseq φ)
    (hgeom.subseq φ)

theorem exists_local_pointed_metric_compactness_of_localStaircaseCompactnessFrontier
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (hinj : BaseInjBound (I := I) X)
    (hjets : ∀ A : ℝ, 0 < A → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
        let _ : ChartedSpace H (X.obj i).M := (X.obj i).charted
        let _ : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
        let _ : T2Space (X.obj i).M := (X.obj i).t2
        let _ : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
        ∀ x : (X.obj i).M,
          riemannianEDistOf (I := I) (X.obj i).metric (X.obj i).basepoint x ≤
            ENNReal.ofReal A → curvDerivNorm (I := I) p (X.obj i).metric x ≤ C)
    (hfrontier : LocalStaircaseCompactnessFrontier (I := I) X) :
    ∃ P : MetricCompactLimit (I := I) X,
      (∀ k : ℕ, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) ∧
      (∀ k : ℕ,
        let D := P.convergence.metrics.domain k
        let _ : TopologicalSpace (MetricSourceDomain (I := I) P.maps k) := D.topology
        let _ : ChartedSpace H (MetricSourceDomain (I := I) P.maps k) := D.charted
        let _ : IsManifold I ∞ (MetricSourceDomain (I := I) P.maps k) := D.smooth
        D.referenceMetric = D.limitMetric) ∧
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) := by
  obtain ⟨φ, hφ, hball⟩ := exists_subseq_seqBallGeometry_of_local_jets (I := I) X hjets
  obtain ⟨ψ, hψ, b, hd⟩ :=
    hfrontier φ hφ (hcomplete.subseq φ)
      (PointedRiemannianSeq.connected_subseq hconnected φ) (hinj.subseq φ) hball
  exact exists_local_pointed_metric_compactness_of_metricCompactSeed X hcomplete hconnected
    ⟨fun i => φ (ψ i), hφ.comp hψ, b, hd⟩

theorem exists_metricCompactLimit_atZero_of_localStaircaseFrontier
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hD : X.D = ancientTimeInterval)
    (hcomplete : FlowMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.term i).M := (X.term i).topology
      ConnectedSpace (X.term i).M)
    (hinj : FlowScaleInjectivityBound (I := I) X)
    (hzero : AncientZeroBallJetBound (I := I) X)
    (hseed : LocalStaircaseCompactnessFrontier (I := I) (X.atZero (I := I))) :
    ∃ P : MetricCompactLimit.{u, uE, uH} (I := I) (X.atZero (I := I)),
      (∀ k : ℕ, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) ∧
      (∀ k : ℕ,
        let D := P.convergence.metrics.domain k
        let _ : TopologicalSpace (MetricSourceDomain (I := I) P.maps k) := D.topology
        let _ : ChartedSpace H (MetricSourceDomain (I := I) P.maps k) := D.charted
        let _ : IsManifold I ∞ (MetricSourceDomain (I := I) P.maps k) := D.smooth
        D.referenceMetric = D.limitMetric) ∧
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) := by
  have h0 : (0 : ℝ) ∈ X.D.carrier := by
    simp only [hD, ancientTimeInterval_carrier, Set.mem_Iic, le_refl]
  exact exists_local_pointed_metric_compactness_of_localStaircaseCompactnessFrontier
    (X.atZero (I := I)) (hcomplete.at_time h0) (fun i => hconnected i) hinj hzero.bound hseed

theorem exists_local_ancient_flow_compactness_of_localStaircaseFrontier_and_extension
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hD : X.D = ancientTimeInterval)
    (hcomplete : FlowMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.term i).M := (X.term i).topology
      ConnectedSpace (X.term i).M)
    (hinj : FlowScaleInjectivityBound (I := I) X)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hlocal : ∀ A : ℝ, 0 < A → ∀ T : ℝ, 0 < T → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ x : (X.term i).M,
          riemannianEDistOf (I := I) ((X.term i).S.base.metric 0)
              (X.term i).basepoint x ≤ ENNReal.ofReal A →
            (X.term i).rmNormSq (I := I) t x ≤ K)
    (hlower : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace I x,
          c * ((X.term i).S.base.metric 0).inner x v v ≤
            ((X.term i).S.base.metric t).inner x v v)
    (hseed : LocalStaircaseCompactnessFrontier (I := I) (X.atZero (I := I)))
    (hext : ∀ P : MetricCompactLimit.{u, uE, uH} (I := I) (X.atZero (I := I)),
      (∀ k : ℕ, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) →
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) →
      ∃ (phi : ℕ → ℕ) (_ : StrictMono phi)
        (L : PointedFlowData.{u, uE, uH} (I := I) X.D)
        (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi),
        AncientFlowLimitExtension (I := I) X P phi L Phi) :
    ∃ (L : PointedFlowData.{u, uE, uH} (I := I) X.D) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi,
        (let _ : TopologicalSpace L.M := L.topology
         ConnectedSpace L.M) ∧
        (∀ t ∈ X.D.carrier, MetricComplete (I := I) (L.atTime (I := I) t)) ∧
        ∀ t ∈ X.D.carrier,
          ∃ C : MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
            (∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData
              (I := I) (Phi.atTime (L := L) t) k) ∧
            (∀ k,
              let D := C.domain k
              let _ : TopologicalSpace
                (MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.topology
              let _ : ChartedSpace H
                (MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.charted
              let _ : IsManifold I ∞
                (MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.smooth
              D.referenceMetric = D.limitMetric) := by
  obtain ⟨P, hdom, _href, hconn⟩ :=
    exists_metricCompactLimit_atZero_of_localStaircaseFrontier (I := I) X hD hcomplete
      hconnected hinj
      (ancientZeroBallJetBound_of_local_curvature_bound (I := I) X hD hcomplete hdim
        hlocal hlower)
      hseed
  obtain ⟨phi, hphi, L, Phi, he⟩ := hext P hdom hconn
  refine ⟨L, phi, hphi, Phi, ?_, he.slice_complete, fun t ht => ?_⟩
  · exact Eq.subst (motive := fun Q : PointedRiemannianManifold.{u, uE, uH} (I := I) =>
      let _ : TopologicalSpace Q.M := Q.topology
      ConnectedSpace Q.M) he.atTime_zero.symm hconn
  · exact exists_metricConvergenceData_canonicalSourceData (I := I)
      (Phi.atTime (L := L) t) (he.slice_convergence t ht)

section AncientSplittingFrontierAt

variable (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance compactnessFrontierReductionTopology : TopologicalSpace F.M := F.topology
local instance compactnessFrontierReductionCharted : ChartedSpace H F.M := F.charted
local instance compactnessFrontierReductionSmooth : IsManifold I ∞ F.M := F.smooth
local instance compactnessFrontierReductionC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance compactnessFrontierReductionT2 : T2Space F.M := F.t2
local instance compactnessFrontierReductionSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance compactnessFrontierReductionInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance compactnessFrontierReductionLocallyPathConnected :
    LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance compactnessFrontierReductionSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

def NullPlaneUniversalCoverSplittingAt (t₀ : ℝ) : Prop :=
  t₀ ≤ 0 →
    Module.finrank ℝ E = 3 →
    (∀ t : ℝ, t ≤ 0 → MetricComplete (I := I) (F.atTime t)) →
    (∀ t : ℝ, t ≤ 0 → PointedFlowNonnegativeCurvatureOperator (I := I) F t) →
    (∀ a b : ℝ, a < b → b ≤ 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ∀ x : F.M,
        F.rmNormSq (I := I) t x ≤ C) →
    PointedFlowNotFlat (I := I) F →
    ∀ (x₀ : F.M) (v₀ w₀ : TangentSpace I x₀),
      0 <
        (F.S.family.metric t₀).inner x₀ v₀ v₀ *
          (F.S.family.metric t₀).inner x₀ w₀ w₀ -
            ((F.S.family.metric t₀).inner x₀ v₀ w₀) ^ 2 →
      F.S.base.rm04 t₀ x₀ (vec4 (I := I) v₀ w₀ w₀ v₀) = 0 →
      ∃ G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) ancientTimeInterval,
        let _ : TopologicalSpace G.M := G.topology
        let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
        let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
        let _ : IsManifold (𝓡 2) 1 G.M :=
          IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
        let _ : T2Space G.M := G.t2
        let _ : SigmaCompactSpace G.M := G.sigmaCompact
        ∃ Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
          (∀ t : ℝ, t < 0 → ∀ y : G.M, 0 < G.S.scalar t y) ∧
          (∀ y : G.M, 0 < G.S.scalar 0 y) ∧
          ∀ (t : ℝ), t < 0 → ∀ (y : G.M) (s : ℝ)
            (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
            (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Phi (y, s))
                (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
                (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
              (G.S.family.metric t).inner y v w + a * c

omit [NeZero (Module.finrank ℝ E)] in
theorem nullPlaneUniversalCoverSplittingAt_of_global
    (h : NullPlaneUniversalCoverSplitting (I := I) F) (t₀ : ℝ) :
    NullPlaneUniversalCoverSplittingAt (I := I) F t₀ :=
  h t₀

omit [NeZero (Module.finrank ℝ E)] in
theorem nullPlaneUniversalCoverSplittingAt_of_negativeTimeSplitting
    (h : NegativeTimeUniversalCoverSplitting (I := I) F) (t₀ : ℝ) :
    NullPlaneUniversalCoverSplittingAt (I := I) F t₀ := by
  intro _ht₀ _hdim _hcomplete _hcurvature _hbounded _hnotFlat _x₀ _v₀ _w₀ _hplane _hnull
  obtain ⟨G, hconnG, hsimplyG, hcompleteG, hscalarG, hscalar0, Phi, hprod⟩ := h
  exact ⟨G, Phi, hscalarG, hscalar0, hprod⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem ancient_fixed_universal_cover_product_of_null_plane_of_nullPlaneSplittingAt
    (hconnected : ConnectedSpace F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → MetricComplete (I := I) (F.atTime t))
    (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (hdim : Module.finrank ℝ E = 3)
    (hcurvature : ∀ t : ℝ, t ≤ 0 →
      PointedFlowNonnegativeCurvatureOperator (I := I) F t)
    (hbounded : ∀ a b : ℝ, a < b → b ≤ 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ∀ x : F.M,
        F.rmNormSq (I := I) t x ≤ C)
    (hnotFlat : PointedFlowNotFlat (I := I) F)
    (x₀ : F.M) (v₀ w₀ : TangentSpace I x₀)
    (hplane : 0 <
      (F.S.family.metric t₀).inner x₀ v₀ v₀ *
        (F.S.family.metric t₀).inner x₀ w₀ w₀ -
          ((F.S.family.metric t₀).inner x₀ v₀ w₀) ^ 2)
    (hnull : F.S.base.rm04 t₀ x₀ (vec4 (I := I) v₀ w₀ w₀ v₀) = 0)
    (hsplit : NullPlaneUniversalCoverSplittingAt (I := I) F t₀) :
    let _ : ConnectedSpace F.M := hconnected
    ∃ G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) ancientTimeInterval,
      let _ : TopologicalSpace G.M := G.topology
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
      let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
      let _ : IsManifold (𝓡 2) 1 G.M :=
        IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
      let _ : T2Space G.M := G.t2
      let _ : SigmaCompactSpace G.M := G.sigmaCompact
      ConnectedSpace G.M ∧ SimplyConnectedSpace G.M ∧
      (∀ t : ℝ, t ≤ 0 → MetricComplete (I := 𝓡 2) (G.atTime t)) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ y : G.M, 0 < G.S.scalar t y) ∧
      ∃ Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
        ∀ (t : ℝ), t ≤ 0 → ∀ (y : G.M) (s : ℝ)
          (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
          (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Phi (y, s))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
            (G.S.family.metric t).inner y v w + a * c := by
  obtain ⟨G, hG⟩ :=
    hsplit ht₀ hdim hcomplete hcurvature hbounded hnotFlat x₀ v₀ w₀ hplane hnull
  let _ : TopologicalSpace G.M := G.topology
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
  let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
  let _ : IsManifold (𝓡 2) 1 G.M :=
    IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
  let _ : T2Space G.M := G.t2
  let _ : SigmaCompactSpace G.M := G.sigmaCompact
  obtain ⟨Phi, hscalarG, hscalar0, hprod⟩ := hG
  exact ancient_fixed_universal_cover_product_of_negative_time_metric_product
    (I := I) F G Phi hconnected hcomplete hscalarG hscalar0 hprod

end AncientSplittingFrontierAt

section ShrinkerMass

variable (L : PointedRiemannianManifold.{u, uE, uH} (I := I))

local instance compactnessFrontierReductionManifoldTopology : TopologicalSpace L.M := L.topology
local instance compactnessFrontierReductionManifoldCharted : ChartedSpace H L.M := L.charted
local instance compactnessFrontierReductionManifoldSmooth : IsManifold I ∞ L.M := L.smooth
local instance compactnessFrontierReductionManifoldT2 : T2Space L.M := L.t2
local instance compactnessFrontierReductionManifoldSigma : SigmaCompactSpace L.M := L.sigmaCompact

omit [NeZero (Module.finrank ℝ E)] in
theorem normalized_nonflat_three_shrinker_noncompact_mass_dichotomy
    (hdim : Module.finrank ℝ E = 3) (hcomplete : MetricComplete (I := I) L)
    (hconnected : ConnectedSpace L.M)
    (hnonflat : ∃ x : L.M, metricScalarAt L.metric x ≠ 0)
    (hnco : ∀ x : L.M, ∀ (n : ℕ) (c : Fin n → ℝ) (v w : Fin n → TangentSpace I x),
      0 ≤ ∑ i, ∑ j, c i * c j * metricRm04StandardAt L.metric x (v i) (w i) (w j) (v j))
    (f : C^∞⟮I, L.M; ℝ⟯) (hsoliton : gradientRicciSoliton L.metric f 1)
    (hnormal : IsHamiltonNormalizedPotential L.metric f)
    (hnoncompact : ¬ CompactSpace L.M) :
    normalizedShrinkerMass L.metric f = ENNReal.ofReal (2 * Real.exp (-1)) ∨
      normalizedShrinkerMass L.metric f = ENNReal.ofReal (Real.exp (-1)) := by
  rcases normalized_nonflat_three_shrinker_round_or_mass_of_noncompactModels (I := I) L hdim f
    (noncompactShrinkerIsometryModels_of_noncompact_of_nonflat_three_shrinker (I := I) L hdim
      hcomplete hconnected hnonflat hnco f hsoliton hnormal hnoncompact)
    noncompactShrinkerModelMasses with hround | hmass
  · exact absurd hround.1 hnoncompact
  · exact hmass

end ShrinkerMass

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CompactnessFrontierReduction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/StaircaseCompactnessReduction.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

def SeqGlobalCurvatureBound
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I)) : Prop :=
  ∃ C : ℕ → ℝ, (∀ k : ℕ, 0 ≤ C k) ∧
    ∀ (i k : ℕ), HasCurvDerivBound (I := I) (X.obj i) k (C k)

def SeqUniformLocalCurvatureBound
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I)) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ C : ℕ → ℝ, (∀ k : ℕ, 0 ≤ C k) ∧
    ∀ (i k : ℕ) (x : (X.obj i).M),
      HasLocalCurvDerivBound (I := I) (X.obj i) x A k (C k)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem seqUniformLocalCurvatureBound_of_seqGlobalCurvatureBound
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (h : SeqGlobalCurvatureBound (I := I) X) :
    SeqUniformLocalCurvatureBound (I := I) X := by
  obtain ⟨C, hC, hglob⟩ := h
  refine ⟨1, one_pos, C, hC, ?_⟩
  intro i k x
  with_unfolding_all
    intro y _
    exact hglob i k y

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem seqGlobalCurvatureBound_of_seqUniformLocalCurvatureBound
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (h : SeqUniformLocalCurvatureBound (I := I) X) :
    SeqGlobalCurvatureBound (I := I) X := by
  obtain ⟨_A, _hA, C, hC, hloc⟩ := h
  refine ⟨C, hC, fun i k => ?_⟩
  let : TopologicalSpace (X.obj i).M := (X.obj i).topology
  let : ChartedSpace H (X.obj i).M := (X.obj i).charted
  let : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
  let : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
  let : T2Space (X.obj i).M := (X.obj i).t2
  intro x
  exact hloc i k x x (by rw [riemannianEDistOf_self]; exact bot_le)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem seqGlobalCurvatureBound_iff_seqUniformLocalCurvatureBound
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I)) :
    SeqGlobalCurvatureBound (I := I) X ↔ SeqUniformLocalCurvatureBound (I := I) X :=
  ⟨seqUniformLocalCurvatureBound_of_seqGlobalCurvatureBound (I := I) X,
    seqGlobalCurvatureBound_of_seqUniformLocalCurvatureBound (I := I) X⟩

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem seqGlobalCurvatureBound_of_seqBoundedGeometry
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hgeom : SeqBoundedGeometry (I := I) X) :
    SeqGlobalCurvatureBound (I := I) X :=
  ⟨hgeom.C, hgeom.nonneg, fun i k => hgeom.bound i k⟩

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
def seqBoundedGeometryOfSeqGlobalCurvatureBound
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (h : SeqGlobalCurvatureBound (I := I) X) :
    SeqBoundedGeometry (I := I) X := by
  exact ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
def seqBoundedGeometryOfSeqUniformLocalCurvatureBound
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (h : SeqUniformLocalCurvatureBound (I := I) X) :
    SeqBoundedGeometry (I := I) X :=
  seqBoundedGeometryOfSeqGlobalCurvatureBound (I := I) X
    (seqGlobalCurvatureBound_of_seqUniformLocalCurvatureBound (I := I) X h)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem seqUniformLocalCurvatureBound_of_seqBoundedGeometry
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hgeom : SeqBoundedGeometry (I := I) X) :
    SeqUniformLocalCurvatureBound (I := I) X :=
  seqUniformLocalCurvatureBound_of_seqGlobalCurvatureBound (I := I) X
    (seqGlobalCurvatureBound_of_seqBoundedGeometry (I := I) X hgeom)

def LocalCurvatureJetBound
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I)) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ i in atTop,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      let _ : ChartedSpace H (X.obj i).M := (X.obj i).charted
      let _ : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
      let _ : T2Space (X.obj i).M := (X.obj i).t2
      let _ : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
      ∀ x : (X.obj i).M,
        riemannianEDistOf (I := I) (X.obj i).metric (X.obj i).basepoint x ≤
          ENNReal.ofReal A → curvDerivNorm (I := I) p (X.obj i).metric x ≤ C

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem localCurvatureJetBound_of_seqBoundedGeometry
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hgeom : SeqBoundedGeometry (I := I) X) :
    LocalCurvatureJetBound (I := I) X := by
  intro A _hA p
  refine ⟨hgeom.C p, hgeom.nonneg p, ?_⟩
  filter_upwards with i
  exact fun x _hx => hgeom.bound i p x

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem localCurvatureJetBound_of_seqBallGeometry
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hball : SeqBallGeometry (I := I) X) :
    LocalCurvatureJetBound (I := I) X := by
  intro A hA p
  obtain ⟨n, hn⟩ := exists_nat_ge A
  refine ⟨hball.C n p, hball.nonneg n p, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (n + p)] with i hi
  exact fun x hx =>
    hball.bound n p i hi x (hx.trans (ENNReal.ofReal_le_ofReal hn))

def LocalCurvatureJetSeedFrontier
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I)) : Prop :=
  SeqMetricComplete (I := I) X →
  (∀ i : ℕ,
    let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
    ConnectedSpace (X.obj i).M) →
  BaseInjBound (I := I) X →
  LocalCurvatureJetBound (I := I) X →
  ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∃ b : MetricCompactSeed (I := I) (X.subseq ψ),
      Nonempty (BoundedGeometryNormalChartData (I := I) (X.subseq ψ) b.decay)

omit [CompleteSpace E] in
theorem localCurvatureJetSeedFrontier_of_localStaircaseCompactnessFrontier
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (h : LocalStaircaseCompactnessFrontier (I := I) X) :
    LocalCurvatureJetSeedFrontier (I := I) X := by
  intro hcomplete hconn hinj hjets
  obtain ⟨φ, hφ, hball⟩ := exists_subseq_seqBallGeometry_of_local_jets (I := I) X hjets
  obtain ⟨ψ, hψ, b, hd⟩ :=
    h φ hφ (hcomplete.subseq φ)
      (PointedRiemannianSeq.connected_subseq hconn φ) (hinj.subseq φ) hball
  exact ⟨fun i => φ (ψ i), hφ.comp hψ, b, hd⟩

omit [CompleteSpace E] in
theorem localCurvatureJetSeedFrontier_of_staircaseMetricCompactSeedFrontier
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (h : ∀ Y : PointedRiemannianSeq.{u, uE, uH} (I := I),
      StaircaseMetricCompactSeedFrontier (I := I) Y) :
    LocalCurvatureJetSeedFrontier (I := I) X :=
  localCurvatureJetSeedFrontier_of_localStaircaseCompactnessFrontier (I := I) X
    (localStaircaseCompactnessFrontier_of_uniform (I := I) X h)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_subseq_seqBallGeometry_of_localCurvatureJetBound
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hjets : LocalCurvatureJetBound (I := I) X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (SeqBallGeometry (I := I) (X.subseq φ)) :=
  exists_subseq_seqBallGeometry_of_local_jets (I := I) X hjets

def LocalCurvatureJetSeedFrontierUniform
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I)) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → LocalCurvatureJetSeedFrontier (I := I) (X.subseq φ)

omit [CompleteSpace E] in
theorem localCurvatureJetSeedFrontierUniform_of_localStaircaseCompactnessFrontier
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (h : LocalStaircaseCompactnessFrontier (I := I) X) :
    LocalCurvatureJetSeedFrontierUniform (I := I) X := by
  intro φ hφ hcomplete hconn hinj hjets
  obtain ⟨σ, hσ, hball⟩ :=
    exists_subseq_seqBallGeometry_of_local_jets (I := I) (X.subseq φ) hjets
  obtain ⟨ψ, hψ, b, hd⟩ :=
    h (fun i => φ (σ i)) (hφ.comp hσ) (hcomplete.subseq σ)
      (PointedRiemannianSeq.connected_subseq hconn σ) (hinj.subseq σ) hball
  exact ⟨fun i => σ (ψ i), hσ.comp hψ, b, hd⟩

omit [CompleteSpace E] in
theorem localStaircaseCompactnessFrontier_of_localCurvatureJetSeedFrontierUniform
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (h : LocalCurvatureJetSeedFrontierUniform (I := I) X) :
    LocalStaircaseCompactnessFrontier (I := I) X := by
  intro φ hφ hcomplete hconn hinj hball
  exact h φ hφ hcomplete hconn hinj
    (localCurvatureJetBound_of_seqBallGeometry (I := I) (X.subseq φ)
      (Classical.choice hball))

omit [CompleteSpace E] in
theorem localStaircaseCompactnessFrontier_iff_localCurvatureJetSeedFrontierUniform
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I)) :
    LocalStaircaseCompactnessFrontier (I := I) X ↔
      LocalCurvatureJetSeedFrontierUniform (I := I) X :=
  ⟨localCurvatureJetSeedFrontierUniform_of_localStaircaseCompactnessFrontier (I := I) X,
    localStaircaseCompactnessFrontier_of_localCurvatureJetSeedFrontierUniform (I := I) X⟩

theorem localCurvatureJetSeedFrontier_of_seqBoundedGeometry
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hgeom : SeqBoundedGeometry (I := I) X) :
    LocalCurvatureJetSeedFrontier (I := I) X := by
  intro hcomplete hconnected hinj _hjets
  exact exists_metricCompactSeed_of_seqBoundedGeometry (I := I) X hcomplete hconnected
    hgeom hinj

theorem exists_local_pointed_metric_compactness_of_localCurvatureJetSeedFrontier
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (hinj : BaseInjBound (I := I) X)
    (hjets : LocalCurvatureJetBound (I := I) X)
    (hseed : LocalCurvatureJetSeedFrontier (I := I) X) :
    ∃ P : MetricCompactLimit (I := I) X,
      (∀ k : ℕ, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) ∧
      (∀ k : ℕ,
        let D := P.convergence.metrics.domain k
        let _ : TopologicalSpace (MetricSourceDomain (I := I) P.maps k) := D.topology
        let _ : ChartedSpace H (MetricSourceDomain (I := I) P.maps k) := D.charted
        let _ : IsManifold I ∞ (MetricSourceDomain (I := I) P.maps k) := D.smooth
        D.referenceMetric = D.limitMetric) ∧
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) := by
  obtain ⟨ψ, hψ, b, hd⟩ := hseed hcomplete hconnected hinj hjets
  exact exists_local_pointed_metric_compactness_of_metricCompactSeed (I := I) X hcomplete
    hconnected ⟨ψ, hψ, b, hd⟩

theorem exists_local_pointed_metric_compactness_of_seqBoundedGeometry_and_localCurvatureJetBound
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (hinj : BaseInjBound (I := I) X)
    (hjets : LocalCurvatureJetBound (I := I) X)
    (hgeom : SeqBoundedGeometry (I := I) X) :
    ∃ P : MetricCompactLimit (I := I) X,
      (∀ k : ℕ, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) ∧
      (∀ k : ℕ,
        let D := P.convergence.metrics.domain k
        let _ : TopologicalSpace (MetricSourceDomain (I := I) P.maps k) := D.topology
        let _ : ChartedSpace H (MetricSourceDomain (I := I) P.maps k) := D.charted
        let _ : IsManifold I ∞ (MetricSourceDomain (I := I) P.maps k) := D.smooth
        D.referenceMetric = D.limitMetric) ∧
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) :=
  exists_local_pointed_metric_compactness_of_localCurvatureJetSeedFrontier (I := I) X
    hcomplete hconnected hinj hjets
    (localCurvatureJetSeedFrontier_of_seqBoundedGeometry (I := I) X hgeom)

theorem exists_metricCompactLimit_atZero_of_localCurvatureJetSeedFrontier
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hD : X.D = ancientTimeInterval)
    (hcomplete : FlowMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.term i).M := (X.term i).topology
      ConnectedSpace (X.term i).M)
    (hinj : FlowScaleInjectivityBound (I := I) X)
    (hzero : AncientZeroBallJetBound (I := I) X)
    (hseed : LocalCurvatureJetSeedFrontier (I := I) (X.atZero (I := I))) :
    ∃ P : MetricCompactLimit.{u, uE, uH} (I := I) (X.atZero (I := I)),
      (∀ k : ℕ, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) ∧
      (∀ k : ℕ,
        let D := P.convergence.metrics.domain k
        let _ : TopologicalSpace (MetricSourceDomain (I := I) P.maps k) := D.topology
        let _ : ChartedSpace H (MetricSourceDomain (I := I) P.maps k) := D.charted
        let _ : IsManifold I ∞ (MetricSourceDomain (I := I) P.maps k) := D.smooth
        D.referenceMetric = D.limitMetric) ∧
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) := by
  have h0 : (0 : ℝ) ∈ X.D.carrier := by
    simp only [hD, ancientTimeInterval_carrier, Set.mem_Iic, le_refl]
  exact exists_local_pointed_metric_compactness_of_localCurvatureJetSeedFrontier (I := I)
    (X.atZero (I := I)) (hcomplete.at_time h0) (fun i => hconnected i) hinj hzero.bound
    hseed

theorem exists_local_ancient_flow_compactness_of_localCurvatureJetSeedFrontier_and_extension
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hD : X.D = ancientTimeInterval)
    (hcomplete : FlowMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.term i).M := (X.term i).topology
      ConnectedSpace (X.term i).M)
    (hinj : FlowScaleInjectivityBound (I := I) X)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hlocal : ∀ A : ℝ, 0 < A → ∀ T : ℝ, 0 < T → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ x : (X.term i).M,
          riemannianEDistOf (I := I) ((X.term i).S.base.metric 0)
              (X.term i).basepoint x ≤ ENNReal.ofReal A →
            (X.term i).rmNormSq (I := I) t x ≤ K)
    (hlower : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace I x,
          c * ((X.term i).S.base.metric 0).inner x v v ≤
            ((X.term i).S.base.metric t).inner x v v)
    (hseed : LocalCurvatureJetSeedFrontier (I := I) (X.atZero (I := I)))
    (hext : ∀ P : MetricCompactLimit.{u, uE, uH} (I := I) (X.atZero (I := I)),
      (∀ k : ℕ, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) →
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) →
      ∃ (phi : ℕ → ℕ) (_ : StrictMono phi)
        (L : PointedFlowData.{u, uE, uH} (I := I) X.D)
        (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi),
        AncientFlowLimitExtension (I := I) X P phi L Phi) :
    ∃ (L : PointedFlowData.{u, uE, uH} (I := I) X.D) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi,
        (let _ : TopologicalSpace L.M := L.topology
         ConnectedSpace L.M) ∧
        (∀ t ∈ X.D.carrier, MetricComplete (I := I) (L.atTime (I := I) t)) ∧
        ∀ t ∈ X.D.carrier,
          ∃ C : MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
            (∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData
              (I := I) (Phi.atTime (L := L) t) k) ∧
            (∀ k,
              let D := C.domain k
              let _ : TopologicalSpace
                (MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.topology
              let _ : ChartedSpace H
                (MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.charted
              let _ : IsManifold I ∞
                (MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.smooth
              D.referenceMetric = D.limitMetric) := by
  obtain ⟨P, hdom, _href, hconn⟩ :=
    exists_metricCompactLimit_atZero_of_localCurvatureJetSeedFrontier (I := I) X hD hcomplete
      hconnected hinj
      (ancientZeroBallJetBound_of_local_curvature_bound (I := I) X hD hcomplete hdim
        hlocal hlower)
      hseed
  obtain ⟨phi, hphi, L, Phi, he⟩ := hext P hdom hconn
  refine ⟨L, phi, hphi, Phi, ?_, he.slice_complete, fun t ht => ?_⟩
  · exact Eq.subst (motive := fun Q : PointedRiemannianManifold.{u, uE, uH} (I := I) =>
      let _ : TopologicalSpace Q.M := Q.topology
      ConnectedSpace Q.M) he.atTime_zero.symm hconn
  · exact exists_metricConvergenceData_canonicalSourceData (I := I)
      (Phi.atTime (L := L) t) (he.slice_convergence t ht)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/StaircaseCompactnessReduction.lean ======
