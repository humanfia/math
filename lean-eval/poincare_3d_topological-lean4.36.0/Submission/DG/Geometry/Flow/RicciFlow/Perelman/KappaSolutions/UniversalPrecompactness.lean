-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniversalKappaGap.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniversalPrecompactness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NoncompactPointedLimit
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalKappaConstant
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NormalizedRoundRigidity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ScalarPositive
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimThreeDimensionalBounded
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StandardHarnackLimit

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniversalKappaGap.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance universalGapTopology : TopologicalSpace F.M := F.topology
local instance universalGapCharted : ChartedSpace H F.M := F.charted
local instance universalGapSmooth : IsManifold I ∞ F.M := F.smooth
local instance universalGapC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance universalGapT2 : T2Space F.M := F.t2
local instance universalGapSigma : SigmaCompactSpace F.M := F.sigmaCompact


theorem ancientKappaThree_universal_noncollapsed
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow F) :
    PointedFlowNoncollapsedAllScales F universalKappaConstant := by
  intro t B hRm
  let Q : ℝ := F.S.scalar t B.center
  have hQ : 0 < Q := ancientKappa_scalar_pos F hF t.2 B.center
  let G := curvatureNormalizedFlow F rfl rfl t Q hQ t.2 B.center
  have hG : IsAncientKappaSolution kappa G :=
    isAncientKappaSolution_curvatureNormalizedFlow F hF t Q hQ t.2 B.center rfl
  have hnotroundG : ¬ IsShrinkingSphericalSpaceFormFlow G := by
    intro hround
    exact hnotround (round_of_curvatureNormalizedFlow_round F hdim hF.connected
      t Q hQ t.2 B.center hround)
  let s : (parabolicInterval ancientTimeInterval t Q t.2).FlowTime :=
    ⟨0, by
      change parabolicTime t Q 0 ≤ 0
      rw [parabolicTime_zero]
      exact t.2⟩
  let B0 : FlowMetricBall F.S (parabolicFlowTime t Q t.2 s) :=
    ⟨B.center, B.radius, B.radius_pos⟩
  have hRm0 : B0.IsSpatiallyRmControlled := by
    simpa only [FlowMetricBall.IsSpatiallyRmControlled, FlowMetricBall.set,
      FlowMetricBall.setAt, B0, parabolicFlowTime_coe, s, parabolicTime_zero] using hRm
  let Bhat := parabolicBall F.S t Q hQ t.2 s B0
  have hRmhat : Bhat.IsSpatiallyRmControlled :=
    parabolicBall_spatial_rm F.S t Q hQ t.2 s B0 hRm0
  have hcontrol : ∀ x ∈ riemannianBallOf (G.S.base.metric 0) Bhat.center Bhat.radius,
      Bhat.radius ^ 4 * G.rmNormSq (I := I) 0 x ≤ 1 := hRmhat
  have hvolume := ancientKappaThree_terminal_universal_noncollapsed G hG hdim
    hnotroundG Bhat.center Bhat.radius_pos hcontrol
  dsimp (config := { instances := true }) only [G, curvatureNormalizedFlow,
    curvatureNormalizedSolution, SolutionOn.timeRestrict] at hvolume
  have hscaled : Bhat.IsKappaNoncollapsed universalKappaConstant := by
    refine ⟨universalKappaConstant_pos, ?_⟩
    rw [hdim]
    simpa only [ENNReal.ofReal_mul universalKappaConstant_pos.le,
      ENNReal.ofReal_pow Bhat.radius_pos.le, FlowMetricBall.volume,
      volumeMeasureOn, MetricConnectionFamilyOn.metricAt, SolutionOn.family,
      FlowMetricBall.set, FlowMetricBall.setAt, riemannianBallOf, s, G,
      curvatureNormalizedFlow, curvatureNormalizedSolution,
      SolutionOn.timeRestrict] using hvolume
  have hback := (parabolicBall_kappa_iff F.S t Q hQ t.2 s B0 universalKappaConstant).mp hscaled
  simpa only [FlowMetricBall.IsKappaNoncollapsed, FlowMetricBall.volume,
    volumeMeasureOn, MetricConnectionFamilyOn.metricAt, SolutionOn.family,
    FlowMetricBall.set, FlowMetricBall.setAt,
    B0, parabolicFlowTime_coe, s, parabolicTime_zero] using hback


theorem ancientKappaThree_universal_kappa_gap
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3) :
    IsShrinkingSphericalSpaceFormFlow F ∨ IsAncientKappaSolution universalKappaConstant F := by
  by_cases hround : IsShrinkingSphericalSpaceFormFlow F
  · exact Or.inl hround
  · exact Or.inr
      { kappa_pos := universalKappaConstant_pos
        carrier_eq := hF.carrier_eq
        regular_eq := hF.regular_eq
        connected := hF.connected
        complete := hF.complete
        nonnegativeCurvatureOperator := hF.nonnegativeCurvatureOperator
        globalScalarBound := hF.globalScalarBound
        noncollapsed := ancientKappaThree_universal_noncollapsed F hF hdim hround
        notFlat := hF.notFlat }

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

section
set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem IsAncientKappaSolution.universal_kappa_of_noncompact
    (F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (hnoncompact : NoncompactSpace F.M) :
    IsAncientKappaSolution universalKappaConstant F := by
  rcases ancientKappaThree_universal_kappa_gap F hF (by simp [ThreeSpace]) with hround | hgap
  · obtain ⟨_T, _hT, Q, e, _hmetric⟩ := hround
    let _ : CompactSpace Q.Q := Q.proj_surjective.compactSpace Q.proj_smooth.continuous
    have hcompact : CompactSpace F.M := e.symm.surjective.compactSpace e.symm.continuous
    exact (hnoncompact.noncompact_univ hcompact.isCompact_univ).elim
  · exact hgap

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end

end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniversalKappaGap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniversalPrecompactness.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private theorem threeSpace_finrank : Module.finrank ℝ ThreeSpace = 3 := by
  simp [ThreeSpace]

variable (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval)


def universalNormalizedFlow {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I3) kappa F) {t : ℝ} (ht : t ≤ 0) (p : F.M) :
    PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval :=
  curvatureNormalizedFlow F hF.carrier_eq hF.regular_eq t (F.S.scalar t p)
    (ancientKappa_scalar_pos F hF ht p) ht p


theorem universalNormalizedFlow_isAncientKappaSolution {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I3) kappa F) {t : ℝ} (ht : t ≤ 0) (p : F.M) :
    IsAncientKappaSolution (I := I3) kappa (universalNormalizedFlow F hF ht p) :=
  isAncientKappaSolution_curvatureNormalizedFlow F hF t (F.S.scalar t p)
    (ancientKappa_scalar_pos F hF ht p) ht p rfl


theorem universalNormalizedFlow_scalarAtBase {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I3) kappa F) {t : ℝ} (ht : t ≤ 0) (p : F.M) :
    PointedFlowScalarAtBase (I := I3) (universalNormalizedFlow F hF ht p) 1 :=
  curvatureNormalizedFlow_scalar_base F hF.carrier_eq hF.regular_eq t (F.S.scalar t p)
    (ancientKappa_scalar_pos F hF ht p) ht p rfl


theorem universalNormalizedFlow_not_isShrinkingSphericalSpaceFormFlow {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I3) kappa F)
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow (I := I3) F)
    {t : ℝ} (ht : t ≤ 0) (p : F.M) :
    ¬ IsShrinkingSphericalSpaceFormFlow (I := I3) (universalNormalizedFlow F hF ht p) := by
  intro hround
  exact hnotround (round_of_curvatureNormalizedFlow_round F threeSpace_finrank
    hF.connected t (F.S.scalar t p)
    (ancientKappa_scalar_pos F hF ht p) ht p hround)


theorem universalNormalizedFlow_isAncientKappaSolution_universal {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I3) kappa F)
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow (I := I3) F)
    {t : ℝ} (ht : t ≤ 0) (p : F.M) :
    IsAncientKappaSolution (I := I3) universalKappaConstant
      (universalNormalizedFlow F hF ht p) := by
  rcases ancientKappaThree_universal_kappa_gap (universalNormalizedFlow F hF ht p)
    (universalNormalizedFlow_isAncientKappaSolution F hF ht p) threeSpace_finrank with
    hround | huniversal
  · exact absurd hround
      (universalNormalizedFlow_not_isShrinkingSphericalSpaceFormFlow F hF hnotround ht p)
  · exact huniversal


def universalNormalizedSeq
    (X : ℕ → PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval)
    {kappa : ℕ → ℝ} (hX : ∀ i, IsAncientKappaSolution (I := I3) (kappa i) (X i))
    {t : ℕ → ℝ} (ht : ∀ i, t i ≤ 0) (p : ∀ i, (X i).M) :
    PointedFlowSeq.{u, 0, 0} (I := I3) where
  D := ancientTimeInterval
  term := fun i => universalNormalizedFlow (X i) (hX i) (ht i) (p i)


theorem exists_universal_precompactness
    (X : ℕ → PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval)
    {kappa : ℕ → ℝ} (hX : ∀ i, IsAncientKappaSolution (I := I3) (kappa i) (X i))
    (hnotround : ∀ i, ¬ IsShrinkingSphericalSpaceFormFlow (I := I3) (X i))
    {t : ℕ → ℝ} (ht : ∀ i, t i ≤ 0) (p : ∀ i, (X i).M) :
    ∃ (L : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := I3) (universalNormalizedSeq X hX ht p)
        (L.atTime (I := I3) 0) phi,
        IsAncientKappaSolution (I := I3) universalKappaConstant L ∧
        PointedFlowScalarAtBase (I := I3) L 1 ∧
        KLim (I := I3) universalKappaConstant L ∧
        (∀ s : ℝ, s ≤ 0 →
          ∃ C : MetricConvergenceData (I := I3)
            (Phi.atTime (X := universalNormalizedSeq X hX ht p) (L := L) s),
            ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData
              (I := I3)
              (Phi.atTime (X := universalNormalizedSeq X hX ht p) (L := L) s) k) ∧
        (∀ a b : ℝ, a ≤ b → b ≤ 0 → ∀ K : Set L.M, IsCompact K →
          ∀ order : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
            Nonempty (MetricComparisonOn
              (fun s => L.S.base.metric s)
              (fun s => ((universalNormalizedSeq X hX ht p).term (phi i)).S.base.metric s)
              (Phi.map i) K (Icc a b) order ε)) ∧
        ((∀ i, NoncompactSpace (X i).M) → NoncompactSpace L.M) := by
  have hnorm (i : ℕ) : IsAncientKappaSolution (I := I3) universalKappaConstant
      ((universalNormalizedSeq X hX ht p).term i) :=
    universalNormalizedFlow_isAncientKappaSolution_universal (X i) (hX i)
      (hnotround i) (ht i) (p i)
  have hbase (i : ℕ) : PointedFlowScalarAtBase (I := I3)
      ((universalNormalizedSeq X hX ht p).term i) 1 :=
    universalNormalizedFlow_scalarAtBase (X i) (hX i) (ht i) (p i)
  obtain ⟨L, phi, hphi, Phi, hKL, hbaseL, hconv, hcmp, hanc⟩ :=
    exists_fixed_kappa_compactness (universalNormalizedSeq X hX ht p) rfl
      (fun i => ancientKappaThree_toKLim _ (hnorm i) threeSpace_finrank) hbase
  refine ⟨L, phi, hphi, Phi, hanc, hbaseL, hKL, hconv, hcmp, ?_⟩
  intro hnoncompact
  exact klim_pointedLimit_noncompact Phi (fun i => (hX i).connected) hnoncompact

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniversalPrecompactness.lean ======
