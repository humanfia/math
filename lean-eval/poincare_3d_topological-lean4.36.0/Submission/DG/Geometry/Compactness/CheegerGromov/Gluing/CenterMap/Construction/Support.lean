-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/StrictDistance/NormalCoordinates.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/CenterMap/Selection/Equation.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/MetricCompactness/StableNet.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/CenterMap/Construction/Support.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Bounds
import Submission.DG.Geometry.Comparison.Hessian.AlongGeodesic
import Submission.DG.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.Hessian
import Submission.DG.Geometry.Compactness.CheegerGromov.CenterOfMass.Existence
import Submission.DG.Geometry.Compactness.CheegerGromov.CenterOfMass.Construction.Branch
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.AtomWeights.Convergence
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.MetricCompactness.Assumptions
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.CenterMap.Convergence.Support
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.DiagonalInverse.DiagonalSelection

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/StrictDistance/NormalCoordinates.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold NNReal Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open DifferentialGeometry.Integral.DivergenceTheorem

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

namespace HasControlledNormalBranch

theorem strict_distance_convexity
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    (hfull : HasControlledNormalBranch (I := I) (X.obj k) hcomplete hconn x q δ ρ)
    (hqAcc : 3 * hb.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real))
    {ι : Type} [Fintype ι] (points : ι → (X.obj k).M)
    (p : (X.obj k).M) (r R : Real) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    Metric.ball (0 : E) ρ ⊆ normalQuarter (I := I) (X.obj k) x →
      0 < ρ →
      2 * ρ < (q : Real) →
      ρ ≤ hb.radius k x →
      ρ / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj k).metric x →
      0 < r →
      dist x p ≤ R →
      (∀ i, dist p (points i) < r) →
      ENNReal.ofReal (R + 6 * r) < ENNReal.ofReal (ρ / 2) →
      StrictDistanceConvexity (I := I) (X.obj k).metric points
        (minJoin (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k))) p r := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  intro hquarter hρ hρq hρmetric hρexp hr hxp hpts hcage
  let hEnorm := normal_enorm (I := I) (X.obj k)
  let join := minJoin (I := I) (X.obj k).metric hEnorm
  have hfullData := hfull
  dsimp only [HasControlledNormalBranch] at hfullData
  rcases hfullData with
    ⟨hq, e, he, hf, _hclosed, _hδdom, _hhom, _hpair, _hinv,
      _hδinv, _eta, _heta, _happrox⟩
  have hR6pos : 0 < R + 6 * r := by
    nlinarith [show 0 ≤ dist x p from dist_nonneg]
  have hjoin_dist (a b : (X.obj k).M) {t : Real} (ht : 0 ≤ t) :
      dist a (join a b t) ≤ dist a b * t := by
    have hed := minJoin_edist_le (I := I) (X.obj k).metric hEnorm a b ht
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    have hmul : 0 ≤ (riemannianEDist I a b).toReal * t :=
      mul_nonneg ENNReal.toReal_nonneg ht
    rw [ENNReal.toReal_ofReal hmul] at hmono
    simpa only [join, ← HopfRinow.riemMetric_dist_eq] using hmono
  have hjoin_cage (a : (X.obj k).M)
      (ha : a ∈ Metric.closedBall p (2 * r)) (b : (X.obj k).M)
      (hbmem : b ∈ Metric.closedBall p (2 * r)) {t : Real}
      (ht : t ∈ unitInterval) :
      dist x (join a b t) ≤ R + 6 * r := by
    have ha' : dist p a ≤ 2 * r := by
      simpa only [dist_comm] using Metric.mem_closedBall.mp ha
    have hb' : dist p b ≤ 2 * r := by
      simpa only [dist_comm] using Metric.mem_closedBall.mp hbmem
    have hab : dist a b ≤ 4 * r := by
      calc
        dist a b ≤ dist a p + dist p b := dist_triangle _ _ _
        _ ≤ 4 * r := by
          have hap : dist a p ≤ 2 * r := Metric.mem_closedBall.mp ha
          linarith
    have hajoin : dist a (join a b t) ≤ 4 * r := by
      have hraw := hjoin_dist a b ht.1
      have habt : dist a b * t ≤ 4 * r := by
        calc
          dist a b * t ≤ dist a b * 1 :=
            mul_le_mul_of_nonneg_left ht.2 dist_nonneg
          _ ≤ 4 * r := by simpa only [mul_one] using hab
      exact hraw.trans habt
    calc
      dist x (join a b t) ≤ dist x p + dist p a + dist a (join a b t) :=
        dist_triangle4 _ _ _ _
      _ ≤ R + 6 * r := by linarith
  have hriem_eq (a b : (X.obj k).M) :
      riemannianEDist I a b = ENNReal.ofReal (dist a b) := by
    rw [HopfRinow.riemMetric_dist_eq]
    exact (ENNReal.ofReal_toReal
      (riemannianEDist_ne_top (I := I) a b)).symm
  have hpair_cage (pt : (X.obj k).M) (hpt : dist x pt < R + 6 * r)
      (a : (X.obj k).M) (ha : a ∈ Metric.closedBall p (2 * r))
      (b : (X.obj k).M) (hbmem : b ∈ Metric.closedBall p (2 * r))
      {t : Real} (ht : t ∈ unitInterval) :
      max (riemannianEDist I x (join a b t)) (riemannianEDist I x pt) <
        ENNReal.ofReal (ρ / 2) := by
    rw [max_lt_iff]
    constructor
    · have hjoinEd : riemannianEDist I x (join a b t) ≤
          ENNReal.ofReal (R + 6 * r) := by
        rw [hriem_eq]
        exact ENNReal.ofReal_le_ofReal (hjoin_cage a ha b hbmem ht)
      exact hjoinEd.trans_lt hcage
    · have hptEd : riemannianEDist I x pt <
          ENNReal.ofReal (R + 6 * r) := by
        rw [hriem_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff hR6pos).2 hpt
      exact hptEd.trans hcage
  have hpCage : dist x p < R + 6 * r := by linarith
  have hptsCage (i : ι) : dist x (points i) < R + 6 * r := by
    calc
      dist x (points i) ≤ dist x p + dist p (points i) := dist_triangle _ _ _
      _ < R + r := add_lt_add_of_le_of_lt hxp (hpts i)
      _ < R + 6 * r := by nlinarith
  have hstrict_pt (pt : (X.obj k).M) (hpt : dist x pt < R + 6 * r)
      (a : (X.obj k).M) (ha : a ∈ Metric.closedBall p (2 * r))
      (b : (X.obj k).M) (hbmem : b ∈ Metric.closedBall p (2 * r))
      (hab : a ≠ b) :
      StrictConvexOn Real unitInterval
        (fun t : Real => CenterOfMass.halfSqDist pt (join a b t)) := by
    let S : Set (X.obj k).M :=
      {y | max (riemannianEDist I x y) (riemannianEDist I x pt) <
        ENNReal.ofReal (ρ / 2)}
    let γ : Real → (X.obj k).M := join a b
    let v₀ : TangentSpace I a := minimizingVec
      (I := I) (X.obj k).metric hEnorm a b
    have hγ : γ = intrinsicGeodesic (I := I) (X.obj k).metric hEnorm a v₀ := by
      funext t
      with_unfolding_all
        rfl
    have hSopen : IsOpen S := by
      dsimp only [S]
      exact isOpen_lt
        ((continuous_riemannianEDist (I := I) (X.obj k).metric x).max
          continuous_const) continuous_const
    have hsmooth : ContMDiffOn I 𝓘(Real) ∞
        (CenterOfMass.halfSqDist pt) S := by
      simpa only [S] using IsNormalDiag.halfSqDist_contMDiffOn (I := I) hb k hcomplete
        hconn x hq he hf hρ hρq hρmetric hρexp
    have hmap : MapsTo γ unitInterval S := by
      intro t ht
      change max (riemannianEDist I x (join a b t))
          (riemannianEDist I x pt) < ENNReal.ofReal (ρ / 2)
      exact hpair_cage pt hpt a ha b hbmem ht
    have hgeo : IsGeodesic (I := I) (X.obj k).metric γ := by
      rw [hγ]
      exact intrinsicGeodesic_isGeodesic (I := I) (X.obj k).metric hEnorm a v₀
    have hγcont : Continuous γ := by
      simpa only [γ, join] using
        minJoin_cont (I := I) (X.obj k).metric hEnorm a b
    have hγsmooth : ContMDiff 𝓘(Real) I ∞ γ :=
      isGeodesic_contMDiff (I := I) (X.obj k).metric hgeo hγcont
    have hv₀ : v₀ ≠ 0 := by
      intro hvzero
      apply hab
      calc
        a = expMapIntrinsic (I := I) (X.obj k).metric hEnorm a 0 :=
          (expMapIntrinsic_zero (I := I) (X.obj k).metric hEnorm a).symm
        _ = expMapIntrinsic (I := I) (X.obj k).metric hEnorm a v₀ := by
          rw [hvzero]
        _ = b := by
          simpa only [v₀] using
            minimizingVec_exp (I := I) (X.obj k).metric hEnorm a b
    have hvel (t : Real) :
        mfderiv 𝓘(Real) I γ t 1 ≠ 0 := by
      intro hzero
      have hspeed := intrinsicGeodesic_speedSq_eq
        (I := I) (X.obj k).metric hEnorm a v₀ t
      have hspeed' : (X.obj k).metric.inner (γ t)
          (mfderiv 𝓘(Real) I γ t 1) (mfderiv 𝓘(Real) I γ t 1) =
          (X.obj k).metric.inner a v₀ v₀ := by
        rw [hγ]
        exact hspeed
      have hlaunch : 0 < (X.obj k).metric.inner a v₀ v₀ :=
        (X.obj k).metric.pos a v₀ hv₀
      apply (ne_of_gt hlaunch)
      rw [← hspeed', hzero]
      simp
    have hcont : ContinuousOn
        ((CenterOfMass.halfSqDist pt) ∘ γ) unitInterval :=
      hsmooth.continuousOn.comp hγsmooth.continuous.continuousOn hmap
    have hmem : MapsTo γ (interior unitInterval) S :=
      fun t ht => hmap (interior_subset ht)
    have hpos : ∀ t ∈ interior unitInterval,
        0 < hessFun (I := I) (X.obj k).metric
          (CenterOfMass.halfSqDist pt) (γ t)
          (mfderiv 𝓘(Real) I γ t 1) (mfderiv 𝓘(Real) I γ t 1) := by
      intro t ht
      exact HasControlledNormalBranch.hess_pos (I := I) hb k hcomplete hconn x hfull
        hqAcc hquarter hρ hρq hρmetric hρexp
          (by
            have hmemt := hmem ht
            change max (riemannianEDist I x (γ t))
              (riemannianEDist I x pt) < ENNReal.ofReal (ρ / 2) at hmemt
            exact hmemt) (hvel t)
    change StrictConvexOn Real (Set.Icc 0 1)
      ((CenterOfMass.halfSqDist pt) ∘ γ)
    exact strictConvex_geo (I := I) (X.obj k).metric hSopen hsmooth hγsmooth hgeo
      (convex_Icc (0 : Real) 1) hcont hmem hpos
  change StrictDistanceConvexity (I := I) (X.obj k).metric points join p r
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha b hbmem hab
    have hstrictP := hstrict_pt p hpCage a ha b hbmem hab
    have hlt := hstrictP.2 unitInterval.zero_mem unitInterval.one_mem
      (by norm_num : (0 : Real) ≠ 1)
      (by norm_num : (0 : Real) < 1 / 2)
      (by norm_num : (0 : Real) < 1 / 2)
      (by norm_num : (1 / 2 : Real) + 1 / 2 = 1)
    norm_num at hlt
    have hltMid :
        CenterOfMass.halfSqDist p (join a b (1 / 2 : Real)) <
          (1 / 2 : Real) * CenterOfMass.halfSqDist p a +
            (1 / 2 : Real) * CenterOfMass.halfSqDist p b := by
      simpa only [join, minJoin_zero, minJoin_one, one_smul, Function.comp_apply,
        smul_eq_mul] using hlt
    have hRnonneg : 0 ≤ 2 * r := by positivity
    have haDist : dist a p ≤ 2 * r := Metric.mem_closedBall.mp ha
    have hbDist : dist b p ≤ 2 * r := Metric.mem_closedBall.mp hbmem
    have haSq : dist a p ^ 2 ≤ (2 * r) ^ 2 :=
      (sq_le_sq₀ dist_nonneg hRnonneg).2 haDist
    have hbSq : dist b p ^ 2 ≤ (2 * r) ^ 2 :=
      (sq_le_sq₀ dist_nonneg hRnonneg).2 hbDist
    have hsq : dist (join a b (1 / 2 : Real)) p ^ 2 ≤ (2 * r) ^ 2 := by
      simp only [CenterOfMass.halfSqDist] at hltMid
      nlinarith
    exact Metric.mem_closedBall.2 ((sq_le_sq₀ dist_nonneg hRnonneg).1 hsq)
  · intro a _ha b _hb
    exact minJoin_zero (I := I) (X.obj k).metric hEnorm a b
  · intro a _ha b _hb
    exact minJoin_one (I := I) (X.obj k).metric hEnorm a b
  · intro i a ha b hbmem hab
    exact hstrict_pt (points i) (hptsCage i) a ha b hbmem hab

end HasControlledNormalBranch

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/StrictDistance/NormalCoordinates.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/CenterMap/Selection/Equation.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

def HasHatCenterOfMassEquationSolution
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real) (n : Nat)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (q : LiveSlot L pb r → NNReal) (δ : LiveSlot L pb r → Real)
    (mu : Fin (pb.A r) → Real)
    (points : Fin (pb.A r) → (X.obj (L.φ n)).M)
    (join : (X.obj (L.φ n)).M → (X.obj (L.φ n)).M → Real →
      (X.obj (L.φ n)).M)
    (x : (X.obj (L.φ n)).M) (rad : Real)
    (hcm :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : IsManifold I 1 (X.obj (L.φ n)).M := IsManifold.of_le
        (I := I) (M := (X.obj (L.φ n)).M) (n := ∞) (by decide)
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : ConnectedSpace (X.obj (L.φ n)).M := hconn (L.φ n)
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
        Manifold.metrizableSpace I (X.obj (L.φ n)).M
      letI : T3Space (X.obj (L.φ n)).M := inferInstance
      letI : RiemannianBundle
          (fun z : (X.obj (L.φ n)).M ↦ TangentSpace I z) :=
        (X.obj (L.φ n)).riemBundle (I := I)
      letI : (z : (X.obj (L.φ n)).M) →
          InnerProductSpace Real (TangentSpace I z) :=
        (X.obj (L.φ n)).riemInner (I := I)
      letI : IsContinuousRiemannianBundle E
          (fun z : (X.obj (L.φ n)).M ↦ TangentSpace I z) :=
        (X.obj (L.φ n)).riemBundle_cont (I := I)
      letI : EMetricSpace (X.obj (L.φ n)).M :=
        (X.obj (L.φ n)).emetricSpace (I := I)
      letI : CompleteSpace (X.obj (L.φ n)).M :=
        MetricComplete.complete (I := I) (X.obj (L.φ n))
          (hcomplete.complete (L.φ n))
      letI : MetricSpace (X.obj (L.φ n)).M :=
        HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
      CenterOfMassConditions (I := I) (X.obj (L.φ n)).metric mu points join x rad) : Prop :=
  letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
  letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
  letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
  letI : IsManifold I 1 (X.obj (L.φ n)).M := IsManifold.of_le
    (I := I) (M := (X.obj (L.φ n)).M) (n := ∞) (by decide)
  letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
  letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
  letI : ConnectedSpace (X.obj (L.φ n)).M := hconn (L.φ n)
  letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
    (X.obj (L.φ n)).t2TangentBundle
  letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
    Manifold.metrizableSpace I (X.obj (L.φ n)).M
  letI : T3Space (X.obj (L.φ n)).M := inferInstance
  letI : RiemannianBundle
      (fun z : (X.obj (L.φ n)).M ↦ TangentSpace I z) :=
    (X.obj (L.φ n)).riemBundle (I := I)
  letI : (z : (X.obj (L.φ n)).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj (L.φ n)).riemInner (I := I)
  letI : IsContinuousRiemannianBundle E
      (fun z : (X.obj (L.φ n)).M ↦ TangentSpace I z) :=
    (X.obj (L.φ n)).riemBundle_cont (I := I)
  letI : EMetricSpace (X.obj (L.φ n)).M :=
    (X.obj (L.φ n)).emetricSpace (I := I)
  letI : CompleteSpace (X.obj (L.φ n)).M :=
    MetricComplete.complete (I := I) (X.obj (L.φ n))
      (hcomplete.complete (L.φ n))
  letI : MetricSpace (X.obj (L.φ n)).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
  ∃ gamma : LiveSlot L pb r,
    ∃ (hq : 0 < q gamma)
        (e : OpenPartialHomeomorph (E × E) (E × E))
        (he : IsNormalDiag (I := I) (X.obj (L.φ n))
          (hcomplete.complete (L.φ n)) (hconn (L.φ n))
          (seqCenterD hd P L n (gamma.1 : Nat)) (q gamma) (δ gamma) e),
      NormalDiagFence (I := I) (X.obj (L.φ n))
          (seqCenterD hd P L n (gamma.1 : Nat)) (q gamma) e ∧
        let x0 := seqCenterD hd P L n (gamma.1 : Nat)
        let B := IsNormalDiag.toBranch (I := I) (X.obj (L.φ n))
          (hcomplete.complete (L.φ n)) (hconn (L.φ n)) x0 hq he
        let c := centerOfMass (I := I) (X.obj (L.φ n)).metric
          mu points join x rad hcm
        let xi : Fin (pb.A r) → E := fun i =>
          NormalCoordinates.normalChartAt
            (I := I) (X.obj (L.φ n)).metric x0 (points i)
        normalChartCenterOfMassEquationWithBranch (I := I) (X.obj (L.φ n)).metric
          (normal_enorm (I := I) (X.obj (L.φ n))) x0 B
          (NormalCoordinates.normalChartAt
            (I := I) (X.obj (L.φ n)).metric x0 c)
          (mu, xi) = 0

def HasHatStrictCenterOfMassSolutionAt
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real) (n : Nat)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (q : LiveSlot L pb r → NNReal) (δ : LiveSlot L pb r → Real)
    (alpha : LiveSlot L pb r)
    (mu : Fin (pb.A r) → Real)
    (points : Fin (pb.A r) → (X.obj (L.φ n)).M)
    (join : (X.obj (L.φ n)).M → (X.obj (L.φ n)).M → Real →
      (X.obj (L.φ n)).M)
    (x : (X.obj (L.φ n)).M) (rad : Real)
    (hcm :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : IsManifold I 1 (X.obj (L.φ n)).M := IsManifold.of_le
        (I := I) (M := (X.obj (L.φ n)).M) (n := ∞) (by decide)
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : ConnectedSpace (X.obj (L.φ n)).M := hconn (L.φ n)
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
        Manifold.metrizableSpace I (X.obj (L.φ n)).M
      letI : T3Space (X.obj (L.φ n)).M := inferInstance
      letI : RiemannianBundle
          (fun z : (X.obj (L.φ n)).M ↦ TangentSpace I z) :=
        (X.obj (L.φ n)).riemBundle (I := I)
      letI : (z : (X.obj (L.φ n)).M) →
          InnerProductSpace Real (TangentSpace I z) :=
        (X.obj (L.φ n)).riemInner (I := I)
      letI : IsContinuousRiemannianBundle E
          (fun z : (X.obj (L.φ n)).M ↦ TangentSpace I z) :=
        (X.obj (L.φ n)).riemBundle_cont (I := I)
      letI : EMetricSpace (X.obj (L.φ n)).M :=
        (X.obj (L.φ n)).emetricSpace (I := I)
      letI : CompleteSpace (X.obj (L.φ n)).M :=
        MetricComplete.complete (I := I) (X.obj (L.φ n))
          (hcomplete.complete (L.φ n))
      letI : MetricSpace (X.obj (L.φ n)).M :=
        HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
      CenterOfMassConditions (I := I) (X.obj (L.φ n)).metric mu points join x rad) : Prop :=
  letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
  letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
  letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
  letI : IsManifold I 1 (X.obj (L.φ n)).M := IsManifold.of_le
    (I := I) (M := (X.obj (L.φ n)).M) (n := ∞) (by decide)
  letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
  letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
  letI : ConnectedSpace (X.obj (L.φ n)).M := hconn (L.φ n)
  letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
    (X.obj (L.φ n)).t2TangentBundle
  letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
    Manifold.metrizableSpace I (X.obj (L.φ n)).M
  letI : T3Space (X.obj (L.φ n)).M := inferInstance
  letI : RiemannianBundle
      (fun z : (X.obj (L.φ n)).M ↦ TangentSpace I z) :=
    (X.obj (L.φ n)).riemBundle (I := I)
  letI : (z : (X.obj (L.φ n)).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj (L.φ n)).riemInner (I := I)
  letI : IsContinuousRiemannianBundle E
      (fun z : (X.obj (L.φ n)).M ↦ TangentSpace I z) :=
    (X.obj (L.φ n)).riemBundle_cont (I := I)
  letI : EMetricSpace (X.obj (L.φ n)).M :=
    (X.obj (L.φ n)).emetricSpace (I := I)
  letI : CompleteSpace (X.obj (L.φ n)).M :=
    MetricComplete.complete (I := I) (X.obj (L.φ n))
      (hcomplete.complete (L.φ n))
  letI : MetricSpace (X.obj (L.φ n)).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
  ∃ (hq : 0 < q alpha)
        (e : OpenPartialHomeomorph (E × E) (E × E))
        (he : IsNormalDiag (I := I) (X.obj (L.φ n))
          (hcomplete.complete (L.φ n)) (hconn (L.φ n))
          (seqCenterD hd P L n (alpha.1 : Nat)) (q alpha) (δ alpha) e),
      NormalDiagFence (I := I) (X.obj (L.φ n))
          (seqCenterD hd P L n (alpha.1 : Nat)) (q alpha) e ∧
        let x0 := seqCenterD hd P L n (alpha.1 : Nat)
        let B := IsNormalDiag.toBranch (I := I) (X.obj (L.φ n))
          (hcomplete.complete (L.φ n)) (hconn (L.φ n)) x0 hq he
        let c := centerOfMass (I := I) (X.obj (L.φ n)).metric
          mu points join x rad hcm
        let z := NormalCoordinates.normalChartAt
          (I := I) (X.obj (L.φ n)).metric x0 c
        let xi : Fin (pb.A r) → E := fun i =>
          NormalCoordinates.normalChartAt
            (I := I) (X.obj (L.φ n)).metric x0 (points i)
        c ∈ (NormalCoordinates.normalChartAt
            (I := I) (X.obj (L.φ n)).metric x0).source ∧
          (∀ i, (z, xi i) ∈ e.target) ∧
            z ∈ normalBall (I := I) (X.obj (L.φ n)) x0 ∧
            normalChartCenterOfMassEquationWithBranch (I := I) (X.obj (L.φ n)).metric
                (normal_enorm (I := I) (X.obj (L.φ n))) x0 B
                z (mu, xi) = 0 ∧
              ∃ Lcm : E ≃L[Real] E,
                HasFDerivAt
                    (fun u : E => normalChartCenterOfMassEquationWithBranch (I := I) (X.obj (L.φ n)).metric
                      (normal_enorm (I := I) (X.obj (L.φ n))) x0 B
                      u (mu, xi))
                    (Lcm : E →L[Real] E) z ∧
                  ∃ (f : ((Fin (pb.A r) → Real) × (Fin (pb.A r) → E)) → E)
                      (Df : ((Fin (pb.A r) → Real) ×
                        (Fin (pb.A r) → E)) →L[Real] E),
                    f (mu, xi) = z ∧ HasStrictFDerivAt f Df (mu, xi) ∧
                      (∀ᶠ params in nhds (mu, xi),
                        normalChartCenterOfMassEquationWithBranch (I := I) (X.obj (L.φ n)).metric
                          (normal_enorm (I := I) (X.obj (L.φ n))) x0 B
                          (f params) params = 0) ∧
                      (∀ᶠ zp in nhds (z, (mu, xi)),
                        normalChartCenterOfMassEquationWithBranch (I := I) (X.obj (L.φ n)).metric
                            (normal_enorm (I := I) (X.obj (L.φ n))) x0 B
                          zp.1 zp.2 = 0 →
                          zp.1 = f zp.2)

def HasHatStrictCenterOfMassSolution
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real) (n : Nat)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (q : LiveSlot L pb r → NNReal) (δ : LiveSlot L pb r → Real)
    (mu : Fin (pb.A r) → Real)
    (points : Fin (pb.A r) → (X.obj (L.φ n)).M)
    (join : (X.obj (L.φ n)).M → (X.obj (L.φ n)).M → Real →
      (X.obj (L.φ n)).M)
    (x : (X.obj (L.φ n)).M) (rad : Real)
    (hcm :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : IsManifold I 1 (X.obj (L.φ n)).M := IsManifold.of_le
        (I := I) (M := (X.obj (L.φ n)).M) (n := ∞) (by decide)
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : ConnectedSpace (X.obj (L.φ n)).M := hconn (L.φ n)
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
        Manifold.metrizableSpace I (X.obj (L.φ n)).M
      letI : T3Space (X.obj (L.φ n)).M := inferInstance
      letI : RiemannianBundle
          (fun z : (X.obj (L.φ n)).M ↦ TangentSpace I z) :=
        (X.obj (L.φ n)).riemBundle (I := I)
      letI : (z : (X.obj (L.φ n)).M) →
          InnerProductSpace Real (TangentSpace I z) :=
        (X.obj (L.φ n)).riemInner (I := I)
      letI : IsContinuousRiemannianBundle E
          (fun z : (X.obj (L.φ n)).M ↦ TangentSpace I z) :=
        (X.obj (L.φ n)).riemBundle_cont (I := I)
      letI : EMetricSpace (X.obj (L.φ n)).M :=
        (X.obj (L.φ n)).emetricSpace (I := I)
      letI : CompleteSpace (X.obj (L.φ n)).M :=
        MetricComplete.complete (I := I) (X.obj (L.φ n))
          (hcomplete.complete (L.φ n))
      letI : MetricSpace (X.obj (L.φ n)).M :=
        HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
      CenterOfMassConditions (I := I) (X.obj (L.φ n)).metric mu points join x rad) : Prop :=
  ∃ alpha : LiveSlot L pb r,
    HasHatStrictCenterOfMassSolutionAt (I := I) hd P L pb r n hcomplete hconn q δ alpha
      mu points join x rad hcm

theorem exists_hat_center_of_mass_tail
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    {hb : NormalCoordMetricBounds (I := I) X}
    (hprof : NormalRadiusProfile hd hb)
    (hre : hd.RealizesDistance)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M) :
    ∃ aMin : Real, 0 < aMin ∧
      ∀ {D : Real} (_hD : 0 < D)
        (_hphys : 8 * Real.exp hd.C < aMin * D)
        (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
        (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real),
        ∃ q : LiveSlot L pb r → NNReal,
          ∃ δ : LiveSlot L pb r → Real,
            (∀ gamma : LiveSlot L pb r,
              let Rgamma := L.rInf (gamma.1 : Nat) + 1
              let rhoMin := aMin * hd.mu Rgamma
              0 < q gamma ∧ 0 < δ gamma ∧ 0 < rhoMin ∧
                2 * rhoMin < (q gamma : Real)) ∧
            ∀ᶠ n in Filter.atTop,
              letI : TopologicalSpace (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).topology
              letI : ChartedSpace H (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).charted
              letI : IsManifold I ∞ (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).smooth
              letI : IsManifold I 1 (X.obj (L.φ n)).M := IsManifold.of_le
                (I := I) (M := (X.obj (L.φ n)).M) (n := ∞) (by decide)
              letI : SigmaCompactSpace (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).sigmaCompact
              letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
              letI : ConnectedSpace (X.obj (L.φ n)).M := hconn (L.φ n)
              letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
                (X.obj (L.φ n)).t2TangentBundle
              letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
                Manifold.metrizableSpace I (X.obj (L.φ n)).M
              letI : T3Space (X.obj (L.φ n)).M := inferInstance
              letI : RiemannianBundle
                  (fun x : (X.obj (L.φ n)).M ↦ TangentSpace I x) :=
                (X.obj (L.φ n)).riemBundle (I := I)
              letI : (x : (X.obj (L.φ n)).M) →
                  InnerProductSpace Real (TangentSpace I x) :=
                (X.obj (L.φ n)).riemInner (I := I)
              letI : IsContinuousRiemannianBundle E
                  (fun x : (X.obj (L.φ n)).M ↦ TangentSpace I x) :=
                (X.obj (L.φ n)).riemBundle_cont (I := I)
              letI : EMetricSpace (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).emetricSpace (I := I)
              letI : CompleteSpace (X.obj (L.φ n)).M :=
                MetricComplete.complete (I := I) (X.obj (L.φ n))
                  (hcomplete.complete (L.φ n))
              letI : MetricSpace (X.obj (L.φ n)).M :=
                HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
              (∀ gamma : Fin (pb.A r), ∀ c : (X.obj (L.φ n)).M,
                seqCenter hd D P (L.φ n) (gamma : Nat) = some c →
                  c = seqCenterD hd P L n (gamma : Nat) ∧
                    4 * L.lamInf (gamma : Nat) <
                      metricCoerciveExpRadius (I := I) (X.obj (L.φ n)).metric c) ∧
              ∀ (rho :
                  letI : TopologicalSpace (X.obj (L.φ n)).M :=
                    (X.obj (L.φ n)).topology
                  letI : ChartedSpace H (X.obj (L.φ n)).M :=
                    (X.obj (L.φ n)).charted
                  letI : IsManifold I ∞ (X.obj (L.φ n)).M :=
                    (X.obj (L.φ n)).smooth
                  letI : SigmaCompactSpace (X.obj (L.φ n)).M :=
                    (X.obj (L.φ n)).sigmaCompact
                  letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
                  letI : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
                  SmoothPartitionOfUnity (Fin (pb.A r)) I (X.obj (L.φ n)).M
                    (Metric.closedBall (X.obj (L.φ n)).basepoint r))
                (_hrho :
                  letI : TopologicalSpace (X.obj (L.φ n)).M :=
                    (X.obj (L.φ n)).topology
                  letI : ChartedSpace H (X.obj (L.φ n)).M :=
                    (X.obj (L.φ n)).charted
                  letI : IsManifold I ∞ (X.obj (L.φ n)).M :=
                    (X.obj (L.φ n)).smooth
                  letI : SigmaCompactSpace (X.obj (L.φ n)).M :=
                    (X.obj (L.φ n)).sigmaCompact
                  letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
                  letI : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
                  rho.IsSubordinate (fun gamma : Fin (pb.A r) =>
                    (NetLimitData.hatBall (I := I) (X := X) hd D P L pb r n gamma :
                      Set (X.obj (L.φ n)).M)))
                (pointsSeq : Nat → Nat → (X.obj (L.φ n)).M → Fin (pb.A r) →
                  (X.obj (L.φ n)).M)
                (_hpts :
                  letI : TopologicalSpace (X.obj (L.φ n)).M :=
                    (X.obj (L.φ n)).topology
                  letI : ChartedSpace H (X.obj (L.φ n)).M :=
                    (X.obj (L.φ n)).charted
                  letI : IsManifold I ∞ (X.obj (L.φ n)).M :=
                    (X.obj (L.φ n)).smooth
                  letI : SigmaCompactSpace (X.obj (L.φ n)).M :=
                    (X.obj (L.φ n)).sigmaCompact
                  letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
                  letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
                    (X.obj (L.φ n)).t2TangentBundle
                  letI : ConnectedSpace (X.obj (L.φ n)).M := hconn (L.φ n)
                  letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
                    Manifold.metrizableSpace I (X.obj (L.φ n)).M
                  letI : T3Space (X.obj (L.φ n)).M := inferInstance
                  letI : RiemannianBundle
                      (fun x : (X.obj (L.φ n)).M ↦ TangentSpace I x) :=
                    (X.obj (L.φ n)).riemBundle (I := I)
                  letI : (x : (X.obj (L.φ n)).M) →
                      InnerProductSpace Real (TangentSpace I x) :=
                    (X.obj (L.φ n)).riemInner (I := I)
                  letI : IsContinuousRiemannianBundle E
                      (fun x : (X.obj (L.φ n)).M ↦ TangentSpace I x) :=
                    (X.obj (L.φ n)).riemBundle_cont (I := I)
                  letI : EMetricSpace (X.obj (L.φ n)).M :=
                    (X.obj (L.φ n)).emetricSpace (I := I)
                  letI : CompleteSpace (X.obj (L.φ n)).M :=
                    MetricComplete.complete (I := I) (X.obj (L.φ n))
                      (hcomplete.complete (L.φ n))
                  letI : MetricSpace (X.obj (L.φ n)).M :=
                    HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
                  ∀ gamma : Fin (pb.A r), ∀ eps : Real, eps > 0 → ∃ N : Nat,
                    ∀ a ≥ N, ∀ b ≥ N, ∀ x : (X.obj (L.φ n)).M,
                      x ∈ NetLimitData.hatSourceBall (I := I) hd P L r n →
                        x ∈ (NetLimitData.hatBall
                          (I := I) (X := X) hd D P L pb r n gamma :
                            Set (X.obj (L.φ n)).M) →
                          dist x (pointsSeq a b x gamma) < eps),
                  letI : TopologicalSpace (X.obj (L.φ n)).M :=
                    (X.obj (L.φ n)).topology
                  letI : ChartedSpace H (X.obj (L.φ n)).M :=
                    (X.obj (L.φ n)).charted
                  letI : IsManifold I ∞ (X.obj (L.φ n)).M :=
                    (X.obj (L.φ n)).smooth
                  letI : SigmaCompactSpace (X.obj (L.φ n)).M :=
                    (X.obj (L.φ n)).sigmaCompact
                  letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
                  letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
                    (X.obj (L.φ n)).t2TangentBundle
                  letI : ConnectedSpace (X.obj (L.φ n)).M := hconn (L.φ n)
                  letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
                    Manifold.metrizableSpace I (X.obj (L.φ n)).M
                  letI : T3Space (X.obj (L.φ n)).M := inferInstance
                  letI : RiemannianBundle
                      (fun x : (X.obj (L.φ n)).M ↦ TangentSpace I x) :=
                    (X.obj (L.φ n)).riemBundle (I := I)
                  letI : (x : (X.obj (L.φ n)).M) →
                      InnerProductSpace Real (TangentSpace I x) :=
                    (X.obj (L.φ n)).riemInner (I := I)
                  letI : IsContinuousRiemannianBundle E
                      (fun x : (X.obj (L.φ n)).M ↦ TangentSpace I x) :=
                    (X.obj (L.φ n)).riemBundle_cont (I := I)
                  letI : EMetricSpace (X.obj (L.φ n)).M :=
                    (X.obj (L.φ n)).emetricSpace (I := I)
                  letI : CompleteSpace (X.obj (L.φ n)).M :=
                    MetricComplete.complete (I := I) (X.obj (L.φ n))
                      (hcomplete.complete (L.φ n))
                  letI : MetricSpace (X.obj (L.φ n)).M :=
                    HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
                  ∃ radSeq : Nat → Nat → (X.obj (L.φ n)).M → Real,
                    (∀ a b x,
                      x ∈ NetLimitData.hatSourceBall (I := I) hd P L r n →
                        0 < radSeq a b x) ∧
                    (∀ a b x,
                      x ∈ NetLimitData.hatSourceBall (I := I) hd P L r n →
                        ∀ gamma : Fin (pb.A r), rho gamma x ≠ 0 →
                          dist x (pointsSeq a b x gamma) < radSeq a b x) ∧
                    (∀ eps : Real, eps > 0 → ∃ N : Nat,
                      ∀ a ≥ N, ∀ b ≥ N, ∀ x : (X.obj (L.φ n)).M,
                        x ∈ NetLimitData.hatSourceBall (I := I) hd P L r n →
                          radSeq a b x < eps) ∧
                    ∃ N : Nat, ∀ a ≥ N, ∀ b ≥ N,
                      ∀ x : (X.obj (L.φ n)).M,
                        x ∈ NetLimitData.hatSourceBall (I := I) hd P L r n →
                          ∀ (join : (X.obj (L.φ n)).M → (X.obj (L.φ n)).M →
                            Real → (X.obj (L.φ n)).M),
                            StrictDistanceConvexity (I := I) (X.obj (L.φ n)).metric
                              (centerAverage.activeFill
                                (fun y gamma ↦ rho gamma y) (pointsSeq a b)
                                (fun y ↦ y) x)
                              join x (radSeq a b x) →
                              ∃ hcm : CenterOfMassConditions (I := I)
                                (X.obj (L.φ n)).metric (fun gamma ↦ rho gamma x)
                                (centerAverage.activeFill
                                  (fun y gamma ↦ rho gamma y) (pointsSeq a b)
                                  (fun y ↦ y) x)
                                join x (radSeq a b x),
                                HasHatCenterOfMassEquationSolution (I := I) hd P L pb r n hcomplete hconn
                                  q δ (fun gamma ↦ rho gamma x)
                                  (centerAverage.activeFill
                                    (fun y gamma ↦ rho gamma y) (pointsSeq a b)
                                    (fun y ↦ y) x)
                                  join x (radSeq a b x) hcm := by
  classical
  obtain ⟨aMin, haMin, hmin⟩ :=
    exists_slot_min (I := I) hprof hre hcomplete hconn
  refine ⟨aMin, haMin, ?_⟩
  intro D _hD _hphys P L pb r
  obtain ⟨q, δ, hqdata, _hqWide, _hqAcc, _herr, _hinvErr, _hquarter,
      hbranch⟩ := hmin P L pb r
  refine ⟨q, δ, hqdata, ?_⟩
  filter_upwards [hbranch, aliveSlots_tail hd P L pb r] with n hn hstable
  let : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
  let : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
  let : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
  let : IsManifold I 1 (X.obj (L.φ n)).M := IsManifold.of_le
    (I := I) (M := (X.obj (L.φ n)).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
  let : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
  let : ConnectedSpace (X.obj (L.φ n)).M := hconn (L.φ n)
  let : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
    (X.obj (L.φ n)).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
    Manifold.metrizableSpace I (X.obj (L.φ n)).M
  let : T3Space (X.obj (L.φ n)).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj (L.φ n)).M ↦ TangentSpace I z) :=
    (X.obj (L.φ n)).riemBundle (I := I)
  let : (z : (X.obj (L.φ n)).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj (L.φ n)).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj (L.φ n)).M ↦ TangentSpace I z) :=
    (X.obj (L.φ n)).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj (L.φ n)).M :=
    (X.obj (L.φ n)).emetricSpace (I := I)
  let : CompleteSpace (X.obj (L.φ n)).M :=
    MetricComplete.complete (I := I) (X.obj (L.φ n))
      (hcomplete.complete (L.φ n))
  let : MetricSpace (X.obj (L.φ n)).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
  constructor
  · intro gamma c hc
    have halive : L.alive (gamma : Nat) = true := by
      simpa [hc] using (hstable gamma).symm
    let gammaLive : LiveSlot L pb r := ⟨gamma, halive⟩
    have hcD : c = seqCenterD hd P L n (gamma : Nat) := by
      simp [seqCenterD, hc]
    refine ⟨hcD, ?_⟩
    have hfloor := (hn gammaLive).2.2
    rw [hcD]
    exact (lamInf_lt_halfMin hd _hD _hphys P L (gamma : Nat)).trans_le
      (by simpa only [gammaLive] using hfloor)
  · intro rho _hrho pointsSeq _hpts
    obtain ⟨radSeq, hpos, hactive, htail⟩ :=
      NetLimitData.exists_hat_radius (I := I) hd P L pb r n rho _hrho pointsSeq
        (hconn (L.φ n)) _hpts
    refine ⟨radSeq, hpos, hactive, htail, ?_⟩
    obtain ⟨N, hN⟩ := eventually_cage_radius_bound hd _hD haMin _hphys P L pb r n
      (NetLimitData.hatSourceBall (I := I) hd P L r n) radSeq htail
    refine ⟨N, ?_⟩
    intro a ha b hbN x hx join hstrict
    let weights : (X.obj (L.φ n)).M → Fin (pb.A r) → Real :=
      fun y gamma ↦ rho gamma y
    let points := centerAverage.activeFill weights (pointsSeq a b) (fun y ↦ y) x
    let hcomplete' :=
      NetLimitData.sourceComplete (I := I) hd P L n hcomplete (hconn (L.φ n))
    have hdata := NetLimitData.hatPOUDataTwo
      (I := I) hd P L pb r n rho _hrho hx
    have hcm : CenterOfMassConditions (I := I) (X.obj (L.φ n)).metric
        (fun gamma ↦ rho gamma x) points join x (radSeq a b x) := by
      simpa only [weights, points] using
        centerAverage.inputOfFillSelf (I := I)
          (g := (X.obj (L.φ n)).metric) (μ := weights)
          (points := pointsSeq a b) (join := join) (r := radSeq a b)
          (qstar := fun y ↦ y) x hcomplete' (hpos a b x hx)
          (hactive a b x hx) hdata.1.1 hdata.1.2.1 hstrict
    refine ⟨hcm, ?_⟩
    have hout := exists_hat_center_of_mass_equation (I := I) hd P hre L pb r n hcomplete hconn
      q δ hstable hqdata hn (fun gamma ↦ rho gamma x) points join x
      (radSeq a b x) hcm hdata.2 (hN a ha b hbN x hx)
    simpa only [HasHatCenterOfMassEquationSolution] using hout

theorem exists_hat_center_of_mass_tail_support
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    {hb : NormalCoordMetricBounds (I := I) X}
    (hprof : NormalRadiusProfile hd hb)
    (hre : hd.RealizesDistance)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M) :
    ∃ aMin : Real, 0 < aMin ∧
      ∀ {D : Real} (hD : 0 < D)
        (hphys : 8 * Real.exp hd.C < aMin * D)
        (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
        (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real),
        ∃ q : LiveSlot L pb r → NNReal,
          ∃ δ : LiveSlot L pb r → Real,
            (∀ gamma : LiveSlot L pb r,
              let Rgamma := L.rInf (gamma.1 : Nat) + 1
              let rhoMin := aMin * hd.mu Rgamma
              0 < q gamma ∧ 0 < δ gamma ∧ 0 < rhoMin ∧
                2 * rhoMin < (q gamma : Real)) ∧
            ∀ᶠ n in Filter.atTop,
              letI : TopologicalSpace (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).topology
              letI : ChartedSpace H (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).charted
              letI : IsManifold I ∞ (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).smooth
              letI : IsManifold I 1 (X.obj (L.φ n)).M := IsManifold.of_le
                (I := I) (M := (X.obj (L.φ n)).M) (n := ∞) (by decide)
              letI : SigmaCompactSpace (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).sigmaCompact
              letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
              letI : ConnectedSpace (X.obj (L.φ n)).M := hconn (L.φ n)
              letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
                (X.obj (L.φ n)).t2TangentBundle
              letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
                Manifold.metrizableSpace I (X.obj (L.φ n)).M
              letI : T3Space (X.obj (L.φ n)).M := inferInstance
              letI : RiemannianBundle
                  (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
                (X.obj (L.φ n)).riemBundle (I := I)
              letI : (x : (X.obj (L.φ n)).M) →
                  InnerProductSpace Real (TangentSpace I x) :=
                (X.obj (L.φ n)).riemInner (I := I)
              letI : IsContinuousRiemannianBundle E
                  (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
                (X.obj (L.φ n)).riemBundle_cont (I := I)
              letI : EMetricSpace (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).emetricSpace (I := I)
              letI : CompleteSpace (X.obj (L.φ n)).M :=
                MetricComplete.complete (I := I) (X.obj (L.φ n))
                  (hcomplete.complete (L.φ n))
              letI : MetricSpace (X.obj (L.φ n)).M :=
                HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
              (∀ gamma : Fin (pb.A r), ∀ c : (X.obj (L.φ n)).M,
                seqCenter hd D P (L.φ n) (gamma : Nat) = some c →
                  c = seqCenterD hd P L n (gamma : Nat) ∧
                    4 * L.lamInf (gamma : Nat) <
                      metricCoerciveExpRadius (I := I) (X.obj (L.φ n)).metric c) ∧
              ∀ (alpha : LiveSlot L pb r)
                (s : Set (X.obj (L.φ n)).M)
                (hs : s ⊆ NetLimitData.hatBall (I := I) (X := X)
                  hd D P L pb r n alpha.1)
                (mu : (X.obj (L.φ n)).M → Fin (pb.A r) → Real)
                (hmu : centerAverage.WeightDataOn s
                  (fun _ : Fin (pb.A r) => Set.univ) mu)
                (pointsSeq : Nat → Nat → (X.obj (L.φ n)).M →
                  Fin (pb.A r) → (X.obj (L.φ n)).M)
                (hpts : ∀ gamma : Fin (pb.A r), ∀ epsilon : Real,
                  0 < epsilon → ∃ N : Nat,
                    ∀ a ≥ N, ∀ b ≥ N,
                      ∀ x ∈ s, mu x gamma ≠ 0 →
                        dist x (pointsSeq a b x gamma) < epsilon),
                  ∃ radSeq : Nat → Nat → (X.obj (L.φ n)).M → Real,
                    (∀ a b x, x ∈ s → 0 < radSeq a b x) ∧
                    (∀ a b x, x ∈ s → ∀ gamma, mu x gamma ≠ 0 →
                      dist x (pointsSeq a b x gamma) < radSeq a b x) ∧
                    (∀ epsilon > 0, ∃ N : Nat,
                      ∀ a ≥ N, ∀ b ≥ N,
                        ∀ x ∈ s, radSeq a b x < epsilon) ∧
                    ∃ N : Nat, ∀ a ≥ N, ∀ b ≥ N,
                      ∀ x ∈ s,
                        ∀ join : (X.obj (L.φ n)).M →
                            (X.obj (L.φ n)).M → Real → (X.obj (L.φ n)).M,
                          StrictDistanceConvexity (I := I) (X.obj (L.φ n)).metric
                            (centerAverage.activeFill mu (pointsSeq a b)
                              (fun y => y) x)
                            join x (radSeq a b x) →
                          ∃ hcm : CenterOfMassConditions (I := I)
                              (X.obj (L.φ n)).metric (mu x)
                              (centerAverage.activeFill mu (pointsSeq a b)
                                (fun y => y) x)
                              join x (radSeq a b x),
                            HasHatStrictCenterOfMassSolutionAt (I := I) hd P L pb r n hcomplete hconn
                              q δ alpha (mu x)
                              (centerAverage.activeFill mu (pointsSeq a b)
                                (fun y => y) x)
                              join x (radSeq a b x) hcm := by
  classical
  obtain ⟨aMin, haMin, hmin⟩ :=
    exists_slot_min (I := I) hprof hre hcomplete hconn
  refine ⟨aMin, haMin, ?_⟩
  intro D hD hphys P L pb r
  obtain ⟨q, δ, hqdata, _hqWide, _hqAcc, _herr, _hinvErr, _hquarter,
      hbranch⟩ := hmin P L pb r
  refine ⟨q, δ, hqdata, ?_⟩
  filter_upwards [hbranch, aliveSlots_tail hd P L pb r] with n hn hstable
  let : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
  let : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
  let : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
  let : IsManifold I 1 (X.obj (L.φ n)).M := IsManifold.of_le
    (I := I) (M := (X.obj (L.φ n)).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
  let : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
  let : ConnectedSpace (X.obj (L.φ n)).M := hconn (L.φ n)
  let : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
    (X.obj (L.φ n)).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
    Manifold.metrizableSpace I (X.obj (L.φ n)).M
  let : T3Space (X.obj (L.φ n)).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj (L.φ n)).M => TangentSpace I z) :=
    (X.obj (L.φ n)).riemBundle (I := I)
  let : (z : (X.obj (L.φ n)).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj (L.φ n)).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj (L.φ n)).M => TangentSpace I z) :=
    (X.obj (L.φ n)).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj (L.φ n)).M :=
    (X.obj (L.φ n)).emetricSpace (I := I)
  let : CompleteSpace (X.obj (L.φ n)).M :=
    MetricComplete.complete (I := I) (X.obj (L.φ n))
      (hcomplete.complete (L.φ n))
  let : MetricSpace (X.obj (L.φ n)).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
  constructor
  · intro gamma c hc
    have halive : L.alive (gamma : Nat) = true := by
      simpa [hc] using (hstable gamma).symm
    let gammaLive : LiveSlot L pb r := ⟨gamma, halive⟩
    have hcD : c = seqCenterD hd P L n (gamma : Nat) := by
      simp [seqCenterD, hc]
    refine ⟨hcD, ?_⟩
    have hfloor := (hn gammaLive).2.2
    rw [hcD]
    exact (lamInf_lt_halfMin hd hD hphys P L (gamma : Nat)).trans_le
      (by simpa only [gammaLive] using hfloor)
  · intro alpha s hs mu hmu pointsSeq hpts
    obtain ⟨radSeq, hpos, hactive, htail⟩ :=
      centerAverage.exists_active_radius
        (s := s) (target := fun x => x)
        (μSeq := fun _ _ => mu) (pointsSeq := pointsSeq) hpts
    refine ⟨radSeq, ?_, ?_, htail, ?_⟩
    · intro a b x _hx
      exact hpos a b x
    · intro a b x hx gamma hne
      exact hactive a b x hx gamma hne
    · obtain ⟨N, hN⟩ := eventually_cage_radius_bound hd hD haMin hphys P L pb r n
        s radSeq htail
      refine ⟨N, ?_⟩
      intro a ha b hbN x hx join hstrict
      let points := centerAverage.activeFill mu (pointsSeq a b) (fun y => y) x
      let hcomplete' :=
        NetLimitData.sourceComplete (I := I) hd P L n hcomplete (hconn (L.φ n))
      have hcm : CenterOfMassConditions (I := I) (X.obj (L.φ n)).metric
          (mu x) points join x (radSeq a b x) := by
        simpa only [points] using
          centerAverage.inputOfFillSelf (I := I)
            (g := (X.obj (L.φ n)).metric) (μ := mu)
            (points := pointsSeq a b) (join := join) (r := radSeq a b)
            (qstar := fun y => y) x hcomplete' (hpos a b x)
            (hactive a b x hx) (hmu.nonneg x hx) (hmu.pos x hx) hstrict
      refine ⟨hcm, ?_⟩
      have hout := exists_hat_center_of_mass_solution_at (I := I) hd P hre L pb r n
        hcomplete hconn q δ hqdata hn alpha (mu x) points join x
        (radSeq a b x) hcm (hmu.sum_one x hx) (hs hx)
        (hN a ha b hbN x hx alpha)
      simpa only [HasHatStrictCenterOfMassSolutionAt] using hout

theorem exists_hat_center_of_mass_min
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    {hb : NormalCoordMetricBounds (I := I) X}
    (hprof : NormalRadiusProfile hd hb)
    (hre : hd.RealizesDistance)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M) :
    let N : NNReal :=
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊
    let T : NNReal := N⁻¹
    ∃ aMin : Real, 0 < aMin ∧
      ∀ {D : Real} (hD : 0 < D)
        (hphys : 8 * Real.exp hd.C < aMin * D)
        (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
        (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real),
        ∃ q : LiveSlot L pb r → NNReal,
          ∃ δ : LiveSlot L pb r → Real,
            (∀ gamma : LiveSlot L pb r,
              let Rgamma := L.rInf (gamma.1 : Nat) + 1
              let rhoMin := aMin * hd.mu Rgamma
              0 < q gamma ∧ 0 < δ gamma ∧ 0 < rhoMin ∧
                2 * rhoMin < (q gamma : Real)) ∧
            (∀ gamma : LiveSlot L pb r,
              6 * (q gamma : Real) <
                hprof.phaseRadius (L.rInf (gamma.1 : Nat) + 1)) ∧
            (∀ gamma : LiveSlot L pb r,
              3 * hb.metricC 1 * (2 * (q gamma : Real)) ^ 2 ≤
                (2 / 3 : Real) * (q gamma : Real)) ∧
            (∀ gamma : LiveSlot L pb r,
              PhaseFlow.phaseErr (normalPhaseK hb (2 * q gamma)) < T) ∧
            (∀ gamma : LiveSlot L pb r,
              N * (T - PhaseFlow.phaseErr
                    (normalPhaseK hb (2 * q gamma)))⁻¹ *
                  PhaseFlow.phaseErr (normalPhaseK hb (2 * q gamma)) < 1 / 24) ∧
            Filter.Eventually
              (fun n ↦ HasControlledLiveNormalBranches (I := I) P L pb r n
                hcomplete hconn aMin q δ)
              Filter.atTop ∧
            (∀ᶠ n in Filter.atTop, ∀ gamma : LiveSlot L pb r,
              let Rgamma := L.rInf (gamma.1 : Nat) + 1
              let rho := aMin * hd.mu Rgamma
              let x := seqCenterD hd P L n (gamma.1 : Nat)
              letI : TopologicalSpace (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).topology
              letI : ChartedSpace H (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).charted
              letI : IsManifold I ∞ (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).smooth
              letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
                (X.obj (L.φ n)).t2TangentBundle
              Metric.ball (0 : E) rho ⊆
                  normalQuarter (I := I) (X.obj (L.φ n)) x ∧
                rho ≤ hb.radius (L.φ n) x ∧
                rho / 2 ≤ metricCoerciveExpRadius
                  (I := I) (X.obj (L.φ n)).metric x) ∧
            ∀ᶠ n in Filter.atTop,
              letI : TopologicalSpace (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).topology
              letI : ChartedSpace H (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).charted
              letI : IsManifold I ∞ (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).smooth
              letI : IsManifold I 1 (X.obj (L.φ n)).M := IsManifold.of_le
                (I := I) (M := (X.obj (L.φ n)).M) (n := ∞) (by decide)
              letI : SigmaCompactSpace (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).sigmaCompact
              letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
              letI : ConnectedSpace (X.obj (L.φ n)).M := hconn (L.φ n)
              letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
                (X.obj (L.φ n)).t2TangentBundle
              letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
                Manifold.metrizableSpace I (X.obj (L.φ n)).M
              letI : T3Space (X.obj (L.φ n)).M := inferInstance
              letI : RiemannianBundle
                  (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
                (X.obj (L.φ n)).riemBundle (I := I)
              letI : (x : (X.obj (L.φ n)).M) →
                  InnerProductSpace Real (TangentSpace I x) :=
                (X.obj (L.φ n)).riemInner (I := I)
              letI : IsContinuousRiemannianBundle E
                  (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
                (X.obj (L.φ n)).riemBundle_cont (I := I)
              letI : EMetricSpace (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).emetricSpace (I := I)
              letI : CompleteSpace (X.obj (L.φ n)).M :=
                MetricComplete.complete (I := I) (X.obj (L.φ n))
                  (hcomplete.complete (L.φ n))
              letI : MetricSpace (X.obj (L.φ n)).M :=
                HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
              (∀ gamma : Fin (pb.A r), ∀ c : (X.obj (L.φ n)).M,
                seqCenter hd D P (L.φ n) (gamma : Nat) = some c →
                  c = seqCenterD hd P L n (gamma : Nat) ∧
                    4 * L.lamInf (gamma : Nat) <
                      metricCoerciveExpRadius (I := I) (X.obj (L.φ n)).metric c) ∧
              ∀ (alpha : LiveSlot L pb r)
                (s : Set (X.obj (L.φ n)).M)
                (hs : s ⊆ NetLimitData.hatBall (I := I) (X := X)
                  hd D P L pb r n alpha.1)
                (mu : (X.obj (L.φ n)).M → Fin (pb.A r) → Real)
                (hmu : centerAverage.WeightDataOn s
                  (fun _ : Fin (pb.A r) => Set.univ) mu)
                (pointsSeq : Nat → Nat → (X.obj (L.φ n)).M →
                  Fin (pb.A r) → (X.obj (L.φ n)).M)
                (hpts : ∀ gamma : Fin (pb.A r), ∀ epsilon : Real,
                  0 < epsilon → ∃ N : Nat,
                    ∀ a ≥ N, ∀ b ≥ N,
                      ∀ x ∈ s, mu x gamma ≠ 0 →
                        dist x (pointsSeq a b x gamma) < epsilon),
                  ∃ radSeq : Nat → Nat → (X.obj (L.φ n)).M → Real,
                    (∀ a b x, x ∈ s → 0 < radSeq a b x) ∧
                    (∀ a b x, x ∈ s → ∀ gamma, mu x gamma ≠ 0 →
                      dist x (pointsSeq a b x gamma) < radSeq a b x) ∧
                    (∀ epsilon > 0, ∃ N : Nat,
                      ∀ a ≥ N, ∀ b ≥ N,
                        ∀ x ∈ s, radSeq a b x < epsilon) ∧
                    ∃ N : Nat, ∀ a ≥ N, ∀ b ≥ N,
                      ∀ x ∈ s,
                        let join := minJoin (I := I) (X.obj (L.φ n)).metric
                          (normal_enorm (I := I) (X.obj (L.φ n)))
                        let points := centerAverage.activeFill mu (pointsSeq a b)
                          (fun y => y) x
                        ∃ hcm : CenterOfMassConditions (I := I)
                            (X.obj (L.φ n)).metric (mu x) points join x
                            (radSeq a b x),
                          HasHatStrictCenterOfMassSolutionAt (I := I) hd P L pb r n hcomplete hconn
                            q δ alpha (mu x) points join x (radSeq a b x) hcm := by
  classical
  obtain ⟨aMin, haMin, hmin⟩ :=
    exists_slot_min (I := I) hprof hre hcomplete hconn
  refine ⟨aMin, haMin, ?_⟩
  intro D hD hphys P L pb r
  obtain ⟨q, δ, hqdata, hqWide, hqAcc, herr, hinvErr, hquarter, hbranch⟩ :=
    hmin P L pb r
  have hbranchFull : Filter.Eventually
      (fun n ↦ HasControlledLiveNormalBranches (I := I) P L pb r n
        hcomplete hconn aMin q δ) Filter.atTop := by
    filter_upwards [hbranch] with n hn
    intro gamma
    exact (hn gamma).1
  have hscale : ∀ᶠ n in Filter.atTop, ∀ gamma : LiveSlot L pb r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rho := aMin * hd.mu Rgamma
      let x := seqCenterD hd P L n (gamma.1 : Nat)
      letI : TopologicalSpace (X.obj (L.φ n)).M :=
        (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M :=
        (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M :=
        (X.obj (L.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      Metric.ball (0 : E) rho ⊆
          normalQuarter (I := I) (X.obj (L.φ n)) x ∧
        rho ≤ hb.radius (L.φ n) x ∧
        rho / 2 ≤ metricCoerciveExpRadius
          (I := I) (X.obj (L.φ n)).metric x := by
    filter_upwards [hquarter, hbranch] with n hquarterN hn
    intro gamma
    exact ⟨hquarterN gamma, (hn gamma).2⟩
  refine ⟨q, δ, hqdata, hqWide, hqAcc, herr, hinvErr,
    hbranchFull, hscale, ?_⟩
  filter_upwards [hbranch, hquarter, aliveSlots_tail hd P L pb r] with
      n hn hquarterN hstable
  let : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
  let : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
  let : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
  let : IsManifold I 1 (X.obj (L.φ n)).M := IsManifold.of_le
    (I := I) (M := (X.obj (L.φ n)).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
  let : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
  let : ConnectedSpace (X.obj (L.φ n)).M := hconn (L.φ n)
  let : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
    (X.obj (L.φ n)).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
    Manifold.metrizableSpace I (X.obj (L.φ n)).M
  let : T3Space (X.obj (L.φ n)).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj (L.φ n)).M => TangentSpace I z) :=
    (X.obj (L.φ n)).riemBundle (I := I)
  let : (z : (X.obj (L.φ n)).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj (L.φ n)).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj (L.φ n)).M => TangentSpace I z) :=
    (X.obj (L.φ n)).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj (L.φ n)).M :=
    (X.obj (L.φ n)).emetricSpace (I := I)
  let : CompleteSpace (X.obj (L.φ n)).M :=
    MetricComplete.complete (I := I) (X.obj (L.φ n))
      (hcomplete.complete (L.φ n))
  let : MetricSpace (X.obj (L.φ n)).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
  constructor
  · intro gamma c hc
    have halive : L.alive (gamma : Nat) = true := by
      simpa [hc] using (hstable gamma).symm
    let gammaLive : LiveSlot L pb r := ⟨gamma, halive⟩
    have hcD : c = seqCenterD hd P L n (gamma : Nat) := by
      simp [seqCenterD, hc]
    refine ⟨hcD, ?_⟩
    have hfloor := (hn gammaLive).2.2
    rw [hcD]
    exact (lamInf_lt_halfMin hd hD hphys P L (gamma : Nat)).trans_le
      (by simpa only [gammaLive] using hfloor)
  · intro alpha s hs mu hmu pointsSeq hpts
    obtain ⟨radSeq, hpos, hactive, htail⟩ :=
      centerAverage.exists_active_radius
        (s := s) (target := fun x => x)
        (μSeq := fun _ _ => mu) (pointsSeq := pointsSeq) hpts
    refine ⟨radSeq, ?_, ?_, htail, ?_⟩
    · intro a b x _hx
      exact hpos a b x
    · intro a b x hx gamma hne
      exact hactive a b x hx gamma hne
    · have htail3 : ∀ epsilon > 0, ∃ N : Nat,
          ∀ a ≥ N, ∀ b ≥ N, ∀ x ∈ s,
            3 * radSeq a b x < epsilon := by
        intro epsilon hepsilon
        obtain ⟨N, hN⟩ := htail (epsilon / 3) (div_pos hepsilon (by norm_num))
        refine ⟨N, ?_⟩
        intro a ha b hbN x hx
        nlinarith [hN a ha b hbN x hx]
      obtain ⟨N, hN⟩ := eventually_cage_radius_bound hd hD haMin hphys P L pb r n
        s (fun a b x => 3 * radSeq a b x) htail3
      refine ⟨N, ?_⟩
      intro a ha b hbN x hx
      let points := centerAverage.activeFill mu (pointsSeq a b) (fun y => y) x
      let join := minJoin (I := I) (X.obj (L.φ n)).metric
        (normal_enorm (I := I) (X.obj (L.φ n)))
      let x0 := seqCenterD hd P L n (alpha.1 : Nat)
      let rho0 := aMin * hd.mu (L.rInf (alpha.1 : Nat) + 1)
      rcases hqdata alpha with ⟨_hq, _hδ, hρ, hρq⟩
      rcases hn alpha with ⟨hfull, hρmetric, hρexp⟩
      have hproper :
          (letI : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
           dist x x0) < 4 * L.lamInf (alpha.1 : Nat) := by
        simpa only [x0] using hat_dist_centerD hd P L pb r (hs hx)
      have hhd : hd.dist (L.φ n) x x0 < 4 * L.lamInf (alpha.1 : Nat) := by
        rw [← ProperMetricOn.dist_eq hd hre P (L.φ n) x x0]
        exact hproper
      have hed : riemannianEDist I x x0 =
          ENNReal.ofReal (hd.dist (L.φ n) x x0) := by
        have hrealize := hre.edist_eq (L.φ n) x x0
        calc
          riemannianEDist I x x0 = edist x x0 :=
            (IsRiemannianManifold.out (I := I) x x0).symm
          _ = ENNReal.ofReal (hd.dist (L.φ n) x x0) := by
            simpa [PointedRiemannianManifold.emetricSpace] using hrealize
      have hpq : dist x0 x ≤ 4 * L.lamInf (alpha.1 : Nat) := by
        rw [dist_comm, HopfRinow.riemMetric_dist_eq, hed,
          ENNReal.toReal_ofReal (hre.dist_nonneg (L.φ n) x x0)]
        exact hhd.le
      have hptsFilled : ∀ gamma, dist x (points gamma) < radSeq a b x := by
        simpa only [points] using centerAverage.activeFill_close
          (g := (X.obj (L.φ n)).metric) (μ := mu) (points := pointsSeq a b)
            (qstar := fun y => y) (x := x) (hpos a b x)
            (hactive a b x hx)
      have hcage6 : ENNReal.ofReal
            (4 * L.lamInf (alpha.1 : Nat) + 6 * radSeq a b x) <
          ENNReal.ofReal (rho0 / 2) := by
        have hc := hN a ha b hbN x hx alpha
        have heq : 4 * L.lamInf (alpha.1 : Nat) +
            2 * (3 * radSeq a b x) =
            4 * L.lamInf (alpha.1 : Nat) + 6 * radSeq a b x := by
          ring
        rw [heq] at hc
        simpa only [rho0] using hc
      have hstrict : StrictDistanceConvexity (I := I) (X.obj (L.φ n)).metric
          points join x (radSeq a b x) := by
        simpa only [points, join, x0, rho0] using
          HasControlledNormalBranch.strict_distance_convexity (I := I) hb (L.φ n)
            (hcomplete.complete (L.φ n)) (hconn (L.φ n)) x0 hfull
            (hqAcc alpha) points x (radSeq a b x)
            (4 * L.lamInf (alpha.1 : Nat)) (hquarterN alpha)
            hρ hρq hρmetric hρexp (hpos a b x) hpq hptsFilled hcage6
      let hcomplete' :=
        NetLimitData.sourceComplete (I := I) hd P L n hcomplete (hconn (L.φ n))
      have hcm : CenterOfMassConditions (I := I) (X.obj (L.φ n)).metric
          (mu x) points join x (radSeq a b x) := by
        simpa only [points, join] using
          centerAverage.inputOfFillSelf (I := I)
            (g := (X.obj (L.φ n)).metric) (μ := mu)
            (points := pointsSeq a b) (join := join) (r := radSeq a b)
            (qstar := fun y => y) x hcomplete' (hpos a b x)
            (hactive a b x hx) (hmu.nonneg x hx) (hmu.pos x hx) hstrict
      have hradCage : ENNReal.ofReal
            (4 * L.lamInf (alpha.1 : Nat) + 2 * radSeq a b x) <
          ENNReal.ofReal (rho0 / 2) := by
        apply (ENNReal.ofReal_le_ofReal ?_).trans_lt hcage6
        nlinarith [hpos a b x]
      refine ⟨hcm, ?_⟩
      have hout := exists_hat_center_of_mass_solution_at (I := I) hd P hre L pb r n
        hcomplete hconn q δ hqdata hn alpha (mu x) points join x
        (radSeq a b x) hcm (hmu.sum_one x hx) (hs hx) hradCage
      simpa only [HasHatStrictCenterOfMassSolutionAt, points, join] using hout

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/CenterMap/Selection/Equation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/MetricCompactness/StableNet.lean ======
section


open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter
open scoped Manifold ContDiff Topology

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]

namespace MetricCompactnessAssumptions

theorem cap_four
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactnessAssumptions (I := I) X) :
    (4 : Real) * inp.decay.lambda inp.D 0 <= inp.volume.r0 := by
  have hlam : 0 <= inp.decay.lambda inp.D 0 :=
    (inp.decay.lambda_pos inp.divisor_pos 0).le
  have hle :
      (4 : Real) <=
        max 4 (50 * Real.exp (inp.decay.C * (20 * inp.decay.lambda inp.D 0))) :=
    le_max_left _ _
  exact (mul_le_mul_of_nonneg_right hle hlam).trans inp.covering_scale_le_volume_radius

theorem cap_four_of_nonneg
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactnessAssumptions (I := I) X) {R : Real} (hR : 0 <= R) :
    (4 : Real) * inp.decay.lambda inp.D R <= inp.volume.r0 := by
  have hlam : inp.decay.lambda inp.D R <= inp.decay.lambda inp.D 0 :=
    inp.decay.lambda_antitone inp.divisor_pos hR
  have hmul :
      (4 : Real) * inp.decay.lambda inp.D R <=
        (4 : Real) * inp.decay.lambda inp.D 0 :=
    mul_le_mul_of_nonneg_left hlam (by norm_num)
  exact hmul.trans inp.cap_four

theorem cap_inter
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactnessAssumptions (I := I) X) :
    (50 * Real.exp (inp.decay.C * (20 * inp.decay.lambda inp.D 0))) *
        inp.decay.lambda inp.D 0 <= inp.volume.r0 := by
  have hlam : 0 <= inp.decay.lambda inp.D 0 :=
    (inp.decay.lambda_pos inp.divisor_pos 0).le
  have hle :
      50 * Real.exp (inp.decay.C * (20 * inp.decay.lambda inp.D 0)) <=
        max 4 (50 * Real.exp (inp.decay.C * (20 * inp.decay.lambda inp.D 0))) :=
    le_max_right _ _
  exact (mul_le_mul_of_nonneg_right hle hlam).trans inp.covering_scale_le_volume_radius

theorem net_mult
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactnessAssumptions (I := I) X) (k : Nat) {R : Real}
    (hR : 0 <= R) {S : Set ((X.obj k).M)}
    (hS : S.PairwiseDisjoint (inp.decay.lambdaBall inp.D k))
    (hSR : ∀ x ∈ S, inp.decay.dist k x (X.obj k).basepoint <= R)
    (z : (X.obj k).M) (J : Finset ((X.obj k).M)) (hJS : ↑J ⊆ S)
    (hJz : ∀ x ∈ J, inp.decay.dist k x z <= 4 * inp.decay.lambda inp.D R) :
    J.card <= inp.volume.multiplicity 4 := by
  exact InjectivityRadiusDecay.net_multiplicity
    inp.decay inp.D k inp.divisor_pos inp.realizes inp.volume inp.dist_eq R
    (inp.cap_four_of_nonneg hR) hS hSR z J hJS hJz

theorem inter_count
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (α : Nat) :
    ∀ᶠ k in atTop,
      ∀ xα : (X.obj (L.φ k)).M,
        seqCenter inp.decay inp.D P (L.φ k) α = some xα →
      ∀ J : Finset Nat,
        (∀ β ∈ J, BInter inp.decay inp.D P L.lamInf α β (L.φ k)) →
        J.card <=
          inp.volume.multiplicity
            (50 * Real.exp (inp.decay.C * (20 * inp.decay.lambda inp.D 0))) := by
  exact NetLimitData.inter_count inp.decay inp.divisor_pos P L inp.realizes inp.pack
    inp.volume inp.dist_eq inp.cap_inter α

theorem nonempty_net_limit_data
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k)) :
    Nonempty (NetLimitData inp.decay inp.D P) :=
  nonempty_netLimitData inp.decay inp.divisor_pos P

theorem exists_stable_net
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k)) :
    ∃ L : NetLimitData inp.decay inp.D P,
      ∀ α β : Nat,
        (∀ᶠ k in atTop, BInter inp.decay inp.D P L.lamInf α β (L.φ k)) ∨
        (∀ᶠ k in atTop, ¬ BInter inp.decay inp.D P L.lamInf α β (L.φ k)) :=
  exists_netLimitData_with_stable_intersections inp.decay inp.divisor_pos P

theorem exists_stable_net_with_intersection_bound
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k)) :
    ∃ L : NetLimitData inp.decay inp.D P,
      (∀ α β : Nat,
        (∀ᶠ k in atTop, BInter inp.decay inp.D P L.lamInf α β (L.φ k)) ∨
        (∀ᶠ k in atTop, ¬ BInter inp.decay inp.D P L.lamInf α β (L.φ k))) ∧
      (∀ α : Nat,
        ∀ᶠ k in atTop,
          ∀ xα : (X.obj (L.φ k)).M,
            seqCenter inp.decay inp.D P (L.φ k) α = some xα →
          ∀ J : Finset Nat,
            (∀ β ∈ J, BInter inp.decay inp.D P L.lamInf α β (L.φ k)) →
            J.card <=
              inp.volume.multiplicity
                (50 * Real.exp (inp.decay.C * (20 * inp.decay.lambda inp.D 0)))) := by
  obtain ⟨L, hstable⟩ := inp.exists_stable_net P
  exact ⟨L, hstable, fun α => inp.inter_count P L α⟩

theorem exists_stable_net_with_intersection_bound_of_complete_connected
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactnessAssumptions (I := I) X)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : forall k : Nat,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    ∃ L : NetLimitData inp.decay inp.D (properMetricsOfCompleteConnected (I := I) hcomplete hconn),
      (∀ α β : Nat,
        (∀ᶠ k in atTop,
          BInter inp.decay inp.D (properMetricsOfCompleteConnected (I := I) hcomplete hconn)
            L.lamInf α β (L.φ k)) ∨
        (∀ᶠ k in atTop,
          ¬ BInter inp.decay inp.D (properMetricsOfCompleteConnected (I := I) hcomplete hconn)
            L.lamInf α β (L.φ k))) ∧
      (∀ α : Nat,
        ∀ᶠ k in atTop,
          ∀ xα : (X.obj (L.φ k)).M,
            seqCenter inp.decay inp.D (properMetricsOfCompleteConnected (I := I) hcomplete hconn)
              (L.φ k) α = some xα →
          ∀ J : Finset Nat,
            (∀ β ∈ J,
              BInter inp.decay inp.D (properMetricsOfCompleteConnected (I := I) hcomplete hconn)
                L.lamInf α β (L.φ k)) →
            J.card <=
              inp.volume.multiplicity
                (50 * Real.exp (inp.decay.C * (20 * inp.decay.lambda inp.D 0)))) :=
  inp.exists_stable_net_with_intersection_bound (properMetricsOfCompleteConnected (I := I) hcomplete hconn)

theorem exists_stable_net_with_intersection_bound_subsequence
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactnessAssumptions (I := I) X)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : forall k : Nat,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (f : Nat -> Nat) :
    ∃ L : NetLimitData (inp.subseq f).decay (inp.subseq f).D
        (properMetricsOfCompleteConnected (I := I) (hcomplete.subseq f)
          (X.connected_subseq hconn f)),
      (∀ α β : Nat,
        (∀ᶠ k in atTop,
          BInter (inp.subseq f).decay (inp.subseq f).D
            (properMetricsOfCompleteConnected (I := I) (hcomplete.subseq f)
              (X.connected_subseq hconn f))
            L.lamInf α β (L.φ k)) ∨
        (∀ᶠ k in atTop,
          ¬ BInter (inp.subseq f).decay (inp.subseq f).D
            (properMetricsOfCompleteConnected (I := I) (hcomplete.subseq f)
              (X.connected_subseq hconn f))
            L.lamInf α β (L.φ k))) ∧
      (∀ α : Nat,
        ∀ᶠ k in atTop,
          ∀ xα : ((X.subseq f).obj (L.φ k)).M,
            seqCenter (inp.subseq f).decay (inp.subseq f).D
              (properMetricsOfCompleteConnected (I := I) (hcomplete.subseq f)
                (X.connected_subseq hconn f))
              (L.φ k) α = some xα →
          ∀ J : Finset Nat,
            (∀ β ∈ J,
              BInter (inp.subseq f).decay (inp.subseq f).D
                (properMetricsOfCompleteConnected (I := I) (hcomplete.subseq f)
                  (X.connected_subseq hconn f))
                L.lamInf α β (L.φ k)) →
            J.card <=
              (inp.subseq f).volume.multiplicity
                (50 * Real.exp
                  ((inp.subseq f).decay.C *
                    (20 * (inp.subseq f).decay.lambda (inp.subseq f).D 0)))) := by
  exact (inp.subseq f).exists_stable_net_with_intersection_bound_of_complete_connected (hcomplete.subseq f)
    (X.connected_subseq hconn f)

end MetricCompactnessAssumptions


end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/MetricCompactness/StableNet.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/CenterMap/Construction/Support.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter Set Bundle Manifold
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

def HasSupportedFiniteCenterMapConstruction
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real) (n : Nat)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (q : LiveSlot L pb r → NNReal) (δ : LiveSlot L pb r → Real)
    (sourceBall : Set (X.obj (L.φ n)).M)
    (sourcePatch : LiveSlot L pb r → Set (X.obj (L.φ n)).M)
    (mu : LiveSlot L pb r → (X.obj (L.φ n)).M → Fin (pb.A r) → Real)
    (pointsSeq : LiveSlot L pb r → Nat → Nat → (X.obj (L.φ n)).M →
      Fin (pb.A r) → (X.obj (L.φ n)).M) : Prop :=
  let Y := X.obj (L.φ n)
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  letI : SigmaCompactSpace Y.M := Y.sigmaCompact
  letI : T2Space Y.M := Y.t2
  letI : ConnectedSpace Y.M := hconn (L.φ n)
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  letI : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  letI : T3Space Y.M := inferInstance
  letI : RiemannianBundle (fun z : Y.M => TangentSpace I z) :=
    Y.riemBundle (I := I)
  letI : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
    Y.riemInner (I := I)
  letI : IsContinuousRiemannianBundle E
      (fun z : Y.M => TangentSpace I z) := Y.riemBundle_cont (I := I)
  letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
  letI : CompleteSpace Y.M :=
    MetricComplete.complete (I := I) Y (hcomplete.complete (L.φ n))
  letI : MetricSpace Y.M := HopfRinow.riemMetricSpace (I := I) (M := Y.M)
  ∃ radSeq : LiveSlot L pb r → Nat → Nat → Y.M → Real,
    sourceBall ⊆ ⋃ alpha : LiveSlot L pb r, sourcePatch alpha ∧
    (∀ alpha, sourcePatch alpha ⊆
      L.hatBall hd D P pb r n alpha.1) ∧
    (∀ alpha, centerAverage.WeightDataOn (sourcePatch alpha)
      (fun _ : Fin (pb.A r) => Set.univ) (mu alpha)) ∧
    (∀ alpha a b x, x ∈ sourcePatch alpha → 0 < radSeq alpha a b x) ∧
    (∀ alpha a b x, x ∈ sourcePatch alpha → ∀ gamma,
      mu alpha x gamma ≠ 0 →
        dist x (pointsSeq alpha a b x gamma) < radSeq alpha a b x) ∧
    (∀ epsilon > 0, ∃ N : Nat, ∀ a ≥ N, ∀ b ≥ N,
      ∀ alpha, ∀ x ∈ sourcePatch alpha,
        radSeq alpha a b x < epsilon) ∧
    ∃ N : Nat, ∀ a ≥ N, ∀ b ≥ N,
      ∀ alpha, ∀ x ∈ sourcePatch alpha,
        let join := minJoin (I := I) Y.metric (normal_enorm (I := I) Y)
        let points := centerAverage.activeFill (mu alpha) (pointsSeq alpha a b)
          (fun y => y) x
        ∃ hcm : CenterOfMassConditions (I := I) Y.metric (mu alpha x) points join x
            (radSeq alpha a b x),
          HasHatStrictCenterOfMassSolutionAt (I := I) hd P L pb r n hcomplete hconn q δ alpha
            (mu alpha x) points join x (radSeq alpha a b x) hcm

theorem HasSupportedFiniteCenterMapConstruction.subseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real}
    {P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j)}
    {L : NetLimitData hd D P} {pb : hd.PackingBound D} {r : Real} {n : Nat}
    {hcomplete : SeqMetricComplete (I := I) X}
    {hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M}
    {q : LiveSlot L pb r → NNReal} {δ : LiveSlot L pb r → Real}
    {ψ : Nat → Nat} (hψ : StrictMono ψ)
    {sourceBall : Set (X.obj (L.φ (ψ n))).M}
    {sourcePatch : LiveSlot L pb r → Set (X.obj (L.φ (ψ n))).M}
    {mu : LiveSlot L pb r → (X.obj (L.φ (ψ n))).M → Fin (pb.A r) → Real}
    {pointsSeq : LiveSlot L pb r → Nat → Nat → (X.obj (L.φ (ψ n))).M →
      Fin (pb.A r) → (X.obj (L.φ (ψ n))).M}
    (h : HasSupportedFiniteCenterMapConstruction (I := I) hd P L pb r (ψ n) hcomplete hconn q δ
      sourceBall sourcePatch mu pointsSeq) :
    HasSupportedFiniteCenterMapConstruction (I := I) hd P (L.subseq hψ) pb r n hcomplete hconn q δ
      sourceBall sourcePatch mu
      (fun alpha a b x gamma ↦ pointsSeq alpha (ψ a) (ψ b) x gamma) := by
  classical
  dsimp only [HasSupportedFiniteCenterMapConstruction] at h ⊢
  rcases h with ⟨radSeq, hcover, hhat, hweight, hpos, hactive,
    hsmall, N, hN⟩
  let radSeq' := fun alpha a b x ↦ radSeq alpha (ψ a) (ψ b) x
  refine ⟨radSeq', hcover, ?_, hweight, ?_, ?_, ?_, N, ?_⟩
  · intro alpha
    rw [NetLimitData.hatBall_subseq]
    exact hhat alpha
  · intro alpha a b x hx
    exact hpos alpha (ψ a) (ψ b) x hx
  · intro alpha a b x hx gamma hgamma
    exact hactive alpha (ψ a) (ψ b) x hx gamma hgamma
  · intro epsilon hepsilon
    obtain ⟨Nε, hNε⟩ := hsmall epsilon hepsilon
    refine ⟨Nε, fun a ha b hb alpha x hx ↦ ?_⟩
    exact hNε (ψ a) (ha.trans (hψ.id_le a))
      (ψ b) (hb.trans (hψ.id_le b)) alpha x hx
  · intro a ha b hb alpha x hx
    have hout := hN (ψ a) (ha.trans (hψ.id_le a))
      (ψ b) (hb.trans (hψ.id_le b)) alpha x hx
    with_unfolding_all exact hout

def HasSupportedCenterMapConstruction
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P) (r : Real) (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi) (n : Nat)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (U : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (q : LiveSlot L inp.pack r → NNReal)
    (δ : LiveSlot L inp.pack r → Real) : Prop :=
  let Lphi := L.subseq hphi
  let Y := X.obj (Lphi.φ n)
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  letI : SigmaCompactSpace Y.M := Y.sigmaCompact
  letI : T2Space Y.M := Y.t2
  letI : ConnectedSpace Y.M := hconn (Lphi.φ n)
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  letI : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  letI : T3Space Y.M := inferInstance
  letI : RiemannianBundle (fun z : Y.M => TangentSpace I z) :=
    Y.riemBundle (I := I)
  letI : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
    Y.riemInner (I := I)
  letI : IsContinuousRiemannianBundle E
      (fun z : Y.M => TangentSpace I z) := Y.riemBundle_cont (I := I)
  letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
  letI : CompleteSpace Y.M :=
    MetricComplete.complete (I := I) Y (hcomplete.complete (Lphi.φ n))
  letI : MetricSpace Y.M := HopfRinow.riemMetricSpace (I := I) (M := Y.M)
  let beta := fun (k : Nat) (alpha : LiveSlot L inp.pack r) =>
    seqCenterD inp.decay P Lphi k (alpha.1 : Nat)
  let weightInf := fun (alpha : LiveSlot L inp.pack r) (z : E)
      (gamma : Fin (inp.pack.A r)) =>
    rawWeights
      (cutRaw
        (aInf alpha (baseIndex inp.decay inp.realizes inp.pack hr))
        (aInf alpha) (baseIndex inp.decay inp.realizes inp.pack hr))
      z gamma
  let chi := fun (alpha : LiveSlot L inp.pack r) =>
    NormalCoordinates.normalChartAt (I := I) Y.metric (beta n alpha)
  let sourceBall := Lphi.hatSourceBall inp.decay P r n
  let sourcePatch : LiveSlot L inp.pack r → Set Y.M := fun alpha =>
    sourceBall ∩ (chi alpha).source ∩ (chi alpha) ⁻¹' U alpha
  let localWeight := fun (alpha : LiveSlot L inp.pack r)
      (x : Y.M) (gamma : Fin (inp.pack.A r)) =>
    weightInf alpha (chi alpha x) gamma
  let pairPoints : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → Nat → Nat → Y.M → Y.M :=
    fun alpha target a b x =>
      (chi alpha).symm
        (normalTransition (I := I) (X.obj (Lphi.φ b))
          (beta b target.1) (beta b alpha)
          (normalTransition (I := I) (X.obj (Lphi.φ a))
            (beta a alpha) (beta a target.1) (chi alpha x)))
  let points := fun (alpha : LiveSlot L inp.pack r) a b x gamma =>
    totalPoints (X := X) pairPoints alpha a b x gamma
  HasCompactCover sourceBall sourcePatch ∧
    HasSupportedFiniteCenterMapConstruction (I := I) inp.decay P Lphi inp.pack r n
      hcomplete hconn q δ sourceBall sourcePatch localWeight points

theorem HasSupportedCenterMapConstruction.subseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {inp : MetricCompactnessAssumptions (I := I) X}
    {P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j)}
    {L : NetLimitData inp.decay inp.D P} {r : Real} {hr : 0 ≤ r} {n : Nat}
    {hcomplete : SeqMetricComplete (I := I) X}
    {hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M}
    {U : LiveSlot L inp.pack r → Set E}
    {aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real}
    {q : LiveSlot L inp.pack r → NNReal}
    {δ : LiveSlot L inp.pack r → Real}
    {phi ψ : Nat → Nat} {hphi : StrictMono phi} (hψ : StrictMono ψ)
    (h : HasSupportedCenterMapConstruction (I := I) inp P L r hr phi hphi (ψ n)
      hcomplete hconn U aInf q δ) :
    HasSupportedCenterMapConstruction (I := I) inp P L r hr (phi ∘ ψ) (hphi.comp hψ) n
      hcomplete hconn U aInf q δ := by
  classical
  dsimp only [HasSupportedCenterMapConstruction] at h ⊢
  rcases h with ⟨hcover, hcm⟩
  refine ⟨?_, ?_⟩
  · with_unfolding_all exact hcover
  · have hsub := hcm.subseq hψ
    with_unfolding_all exact hsub

def HasSourceFiniteCenterOfMassSolution
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real) (n : Nat)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (q : LiveSlot L pb r → NNReal) (δ : LiveSlot L pb r → Real)
    (sourceBall : Set (X.obj (L.φ n)).M)
    (sourcePatch : LiveSlot L pb r → Set (X.obj (L.φ n)).M)
    (mu : LiveSlot L pb r → (X.obj (L.φ n)).M → Fin (pb.A r) → Real)
    (pointsSeq : LiveSlot L pb r → Nat → Nat → (X.obj (L.φ n)).M →
      Fin (pb.A r) → (X.obj (L.φ n)).M) : Prop :=
  let Y := X.obj (L.φ n)
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  letI : SigmaCompactSpace Y.M := Y.sigmaCompact
  letI : T2Space Y.M := Y.t2
  letI : ConnectedSpace Y.M := hconn (L.φ n)
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  letI : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  letI : T3Space Y.M := inferInstance
  letI : RiemannianBundle (fun z : Y.M => TangentSpace I z) :=
    Y.riemBundle (I := I)
  letI : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
    Y.riemInner (I := I)
  letI : IsContinuousRiemannianBundle E
      (fun z : Y.M => TangentSpace I z) := Y.riemBundle_cont (I := I)
  letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
  letI : CompleteSpace Y.M :=
    MetricComplete.complete (I := I) Y (hcomplete.complete (L.φ n))
  letI : MetricSpace Y.M := HopfRinow.riemMetricSpace (I := I) (M := Y.M)
  ∃ radSeq : LiveSlot L pb r → Nat → Nat → Y.M → Real,
    (∀ alpha a b x, x ∈ sourcePatch alpha → 0 < radSeq alpha a b x) ∧
    (∀ alpha a b x, x ∈ sourcePatch alpha → ∀ gamma,
      mu alpha x gamma ≠ 0 →
        dist x (pointsSeq alpha a b x gamma) < radSeq alpha a b x) ∧
    (∀ epsilon > 0, ∃ N : Nat, ∀ a ≥ N, ∀ b ≥ N,
      ∀ alpha, ∀ x ∈ sourcePatch alpha,
        radSeq alpha a b x < epsilon) ∧
    ∃ N : Nat, ∀ a ≥ N, ∀ b ≥ N,
      ∀ x ∈ sourceBall,
        ∃ alpha : LiveSlot L pb r, x ∈ sourcePatch alpha ∧
          let join := minJoin (I := I) Y.metric (normal_enorm (I := I) Y)
          let points := centerAverage.activeFill (mu alpha) (pointsSeq alpha a b)
            (fun y => y) x
          ∃ hcm : CenterOfMassConditions (I := I) Y.metric (mu alpha x) points join x
              (radSeq alpha a b x),
            HasHatStrictCenterOfMassSolutionAt (I := I) hd P L pb r n hcomplete hconn q δ alpha
              (mu alpha x) points join x (radSeq alpha a b x) hcm

theorem HasSupportedFiniteCenterMapConstruction.toSource
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real}
    {P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j)}
    {L : NetLimitData hd D P} {pb : hd.PackingBound D} {r : Real} {n : Nat}
    {hcomplete : SeqMetricComplete (I := I) X}
    {hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M}
    {q : LiveSlot L pb r → NNReal} {δ : LiveSlot L pb r → Real}
    {sourceBall : Set (X.obj (L.φ n)).M}
    {sourcePatch : LiveSlot L pb r → Set (X.obj (L.φ n)).M}
    {mu : LiveSlot L pb r → (X.obj (L.φ n)).M → Fin (pb.A r) → Real}
    {pointsSeq : LiveSlot L pb r → Nat → Nat → (X.obj (L.φ n)).M →
      Fin (pb.A r) → (X.obj (L.φ n)).M}
    (h : HasSupportedFiniteCenterMapConstruction (I := I) hd P L pb r n hcomplete hconn q δ
      sourceBall sourcePatch mu pointsSeq) :
    HasSourceFiniteCenterOfMassSolution (I := I) hd P L pb r n hcomplete hconn q δ
      sourceBall sourcePatch mu pointsSeq := by
  classical
  dsimp only [HasSupportedFiniteCenterMapConstruction] at h
  rcases h with ⟨radSeq, hcover, _hhat, _hweight, hpos, hactive,
    hsmall, N, hN⟩
  dsimp only [HasSourceFiniteCenterOfMassSolution]
  refine ⟨radSeq, hpos, hactive, hsmall, N, ?_⟩
  intro a ha b hb x hx
  rcases Set.mem_iUnion.mp (hcover hx) with ⟨alpha, hxalpha⟩
  exact ⟨alpha, hxalpha, hN a ha b hb alpha x hxalpha⟩

theorem MetricCompactBase.exists_supported_finite_center_of_mass
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (b : MetricCompactBase (I := I) X)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (r : Real) (hr : 0 ≤ r) :
    let N : NNReal :=
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊
    let T : NNReal := N⁻¹
    ∃ (aMin : Real) (_haMin : 0 < aMin)
        (inp : MetricCompactnessAssumptions (I := I) X)
        (L : NetLimitData inp.decay inp.D
          (properMetricsOfCompleteConnected (I := I) hcomplete hconn))
        (phi : Nat → Nat) (hphi : StrictMono phi)
        (U : LiveSlot L inp.pack r → Set E)
        (C0 C1 : LiveSlot L inp.pack r → Set E)
        (aInf : (alpha : LiveSlot L inp.pack r) →
          Fin (inp.pack.A r) → E → Real)
        (Jinf : (alpha : LiveSlot L inp.pack r) →
          InterSlot L inp.pack r alpha → E → E)
        (Jbarinf : (alpha : LiveSlot L inp.pack r) →
          InterSlot L inp.pack r alpha → E → E)
        (q : LiveSlot L inp.pack r → NNReal)
        (δ : LiveSlot L inp.pack r → Real),
      let P := properMetricsOfCompleteConnected (I := I) hcomplete hconn
      let Lphi := L.subseq hphi
      let beta := fun (n : Nat) (alpha : LiveSlot L inp.pack r) =>
        seqCenterD inp.decay P Lphi n (alpha.1 : Nat)
      let weightInf := fun (alpha : LiveSlot L inp.pack r) (z : E)
          (gamma : Fin (inp.pack.A r)) =>
        rawWeights
          (cutRaw
            (aInf alpha (baseIndex inp.decay inp.realizes inp.pack hr))
            (aInf alpha) (baseIndex inp.decay inp.realizes inp.pack hr))
          z gamma
      HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1 aInf Jinf Jbarinf ∧
      (∀ a b : Nat,
        (∀ᶠ k in Filter.atTop,
          BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
        (∀ᶠ k in Filter.atTop,
          ¬ BInter inp.decay inp.D P L.lamInf a b (L.φ k))) ∧
      8 * Real.exp inp.decay.C < aMin * inp.D ∧
      (8 : Real) < inp.normalRadius.metricCoerciveRatio * inp.D ∧
      2 * exponentialBallRadiusFactor inp.decay inp.D < inp.D ∧
      2 * exponentialBallRadiusFactor inp.decay inp.D <
        inp.normalRadius.ratio * inp.D ∧
      (∀ gamma : LiveSlot L inp.pack r,
        let Rgamma := L.rInf (gamma.1 : Nat) + 1
        let rhoMin := aMin * inp.decay.mu Rgamma
        0 < q gamma ∧ 0 < δ gamma ∧ 0 < rhoMin ∧
          2 * rhoMin < (q gamma : Real)) ∧
      (∀ gamma : LiveSlot L inp.pack r,
        6 * (q gamma : Real) < inp.normalRadius.phaseRadius
          (L.rInf (gamma.1 : Nat) + 1)) ∧
      (∀ gamma : LiveSlot L inp.pack r,
        3 * inp.normalBounds.metricC 1 * (2 * (q gamma : Real)) ^ 2 ≤
          (2 / 3 : Real) * (q gamma : Real)) ∧
      (∀ gamma : LiveSlot L inp.pack r,
        PhaseFlow.phaseErr
            (normalPhaseK inp.normalBounds (2 * q gamma)) < T) ∧
      (∀ gamma : LiveSlot L inp.pack r,
        N * (T - PhaseFlow.phaseErr
              (normalPhaseK inp.normalBounds (2 * q gamma)))⁻¹ *
            PhaseFlow.phaseErr
              (normalPhaseK inp.normalBounds (2 * q gamma)) < 1 / 24) ∧
      (∀ gamma : LiveSlot L inp.pack r,
        C1 gamma ⊆ Metric.ball 0 ((q gamma : Real) / 2)) ∧
      Filter.Eventually
        (fun n ↦ HasControlledLiveNormalBranches (I := I) P Lphi inp.pack r n
          hcomplete hconn aMin q δ)
        Filter.atTop ∧
      (∀ᶠ n in Filter.atTop, ∀ gamma : LiveSlot L inp.pack r,
        let Rgamma := Lphi.rInf (gamma.1 : Nat) + 1
        let rho := aMin * inp.decay.mu Rgamma
        let x := seqCenterD inp.decay P Lphi n (gamma.1 : Nat)
        letI : TopologicalSpace (X.obj (Lphi.φ n)).M :=
          (X.obj (Lphi.φ n)).topology
        letI : ChartedSpace H (X.obj (Lphi.φ n)).M :=
          (X.obj (Lphi.φ n)).charted
        letI : IsManifold I ∞ (X.obj (Lphi.φ n)).M :=
          (X.obj (Lphi.φ n)).smooth
        letI : T2Space (TangentBundle I (X.obj (Lphi.φ n)).M) :=
          (X.obj (Lphi.φ n)).t2TangentBundle
        Metric.ball (0 : E) rho ⊆
            normalQuarter (I := I) (X.obj (Lphi.φ n)) x ∧
          rho ≤ inp.normalBounds.radius (Lphi.φ n) x ∧
          rho / 2 ≤ metricCoerciveExpRadius
            (I := I) (X.obj (Lphi.φ n)).metric x) ∧
      ∀ᶠ n in Filter.atTop,
        let Y := X.obj (Lphi.φ n)
        letI : TopologicalSpace Y.M := Y.topology
        letI : ChartedSpace H Y.M := Y.charted
        letI : IsManifold I ∞ Y.M := Y.smooth
        letI : IsManifold I 1 Y.M := IsManifold.of_le
          (I := I) (M := Y.M) (n := ∞) (by decide)
        letI : SigmaCompactSpace Y.M := Y.sigmaCompact
        letI : T2Space Y.M := Y.t2
        letI : ConnectedSpace Y.M := hconn (Lphi.φ n)
        letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
        letI : TopologicalSpace.MetrizableSpace Y.M :=
          Manifold.metrizableSpace I Y.M
        letI : T3Space Y.M := inferInstance
        letI : RiemannianBundle (fun z : Y.M => TangentSpace I z) :=
          Y.riemBundle (I := I)
        letI : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
          Y.riemInner (I := I)
        letI : IsContinuousRiemannianBundle E
            (fun z : Y.M => TangentSpace I z) := Y.riemBundle_cont (I := I)
        letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
        letI : CompleteSpace Y.M :=
          MetricComplete.complete (I := I) Y (hcomplete.complete (Lphi.φ n))
        letI : MetricSpace Y.M :=
          HopfRinow.riemMetricSpace (I := I) (M := Y.M)
        let chi := fun (alpha : LiveSlot L inp.pack r) =>
          NormalCoordinates.normalChartAt (I := I) Y.metric (beta n alpha)
        let sourceBall := Lphi.hatSourceBall inp.decay P r n
        let sourcePatch : LiveSlot L inp.pack r → Set Y.M := fun alpha =>
          sourceBall ∩ (chi alpha).source ∩ (chi alpha) ⁻¹' U alpha
        let localWeight := fun (alpha : LiveSlot L inp.pack r)
            (x : Y.M) (gamma : Fin (inp.pack.A r)) =>
          weightInf alpha (chi alpha x) gamma
        let pairPoints : (alpha : LiveSlot L inp.pack r) →
            InterSlot L inp.pack r alpha → Nat → Nat → Y.M → Y.M :=
          fun alpha target a b x =>
            (chi alpha).symm
              (normalTransition (I := I) (X.obj (Lphi.φ b))
                (beta b target.1) (beta b alpha)
                (normalTransition (I := I) (X.obj (Lphi.φ a))
                  (beta a alpha) (beta a target.1) (chi alpha x)))
        let points := fun (alpha : LiveSlot L inp.pack r) =>
          totalPoints (X := X) pairPoints alpha
        HasCompactCover sourceBall sourcePatch ∧
          HasSupportedFiniteCenterMapConstruction (I := I) inp.decay P Lphi inp.pack r n
            hcomplete hconn q δ sourceBall sourcePatch localWeight points := by
  classical
  obtain ⟨aMin, haMin, hread⟩ :=
    exists_hat_center_of_mass_min (I := I) b.normalRadius b.realizes
      hcomplete hconn
  let c0 :=
    (8 * Real.exp b.decay.C / aMin) * b.normalRadius.metricCoerciveRatio
  obtain ⟨D, hD_one, _hmuD, hc0, h8, _h16, hradD, hradRatio, hcap⟩ :=
    b.exists_large_divisor_for_exponential_scales c0
  have hD : 0 < D := zero_lt_one.trans hD_one
  let inp := MetricCompactnessAssumptions.ofBase b D hD hcap
  have h8' : (8 : Real) < inp.normalRadius.metricCoerciveRatio * inp.D := by
    simpa only [inp, MetricCompactnessAssumptions.ofBase] using h8
  have hradD' : 2 * exponentialBallRadiusFactor inp.decay inp.D < inp.D := by
    simpa only [inp, MetricCompactnessAssumptions.ofBase] using hradD
  have hradRatio' : 2 * exponentialBallRadiusFactor inp.decay inp.D <
      inp.normalRadius.ratio * inp.D := by
    simpa only [inp, MetricCompactnessAssumptions.ofBase] using hradRatio
  have hc0' :
      (8 * Real.exp inp.decay.C / aMin) * inp.normalRadius.metricCoerciveRatio <
        inp.normalRadius.metricCoerciveRatio * inp.D := by
    simpa only [inp, c0, MetricCompactnessAssumptions.ofBase] using hc0
  have hphys : 8 * Real.exp inp.decay.C < aMin * inp.D :=
    inp.physScale_of_extra haMin hc0'
  let P := properMetricsOfCompleteConnected (I := I) hcomplete hconn
  obtain ⟨L, hstable⟩ := inp.exists_stable_net P
  obtain ⟨phi, hphi, U, C0, C1, aInf, Jinf, Jbarinf, hconv, hptsTail⟩ :=
    inp.exists_support_points_fin h8' hradRatio' P L hstable r hr hconn
  let Lphi := L.subseq hphi
  obtain ⟨q, δ, hqdata, hqWide, hqAcc, herr, hinvErr,
      hbranchTail, hscaleTail, hreadTail⟩ :=
    hread inp.divisor_pos hphys P Lphi inp.pack r
  refine ⟨aMin, haMin, inp, L, phi, hphi, U, C0, C1, aInf, Jinf, Jbarinf,
    q, δ, ?_⟩
  dsimp only
  have hqdata0 : ∀ gamma : LiveSlot L inp.pack r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rhoMin := aMin * inp.decay.mu Rgamma
      0 < q gamma ∧ 0 < δ gamma ∧ 0 < rhoMin ∧
        2 * rhoMin < (q gamma : Real) := by
    with_unfolding_all exact hqdata
  have hqWide0 : ∀ gamma : LiveSlot L inp.pack r,
      6 * (q gamma : Real) < inp.normalRadius.phaseRadius
        (L.rInf (gamma.1 : Nat) + 1) := by
    with_unfolding_all exact hqWide
  have hqAcc0 := hqAcc
  have herr0 := herr
  have hinvErr0 := hinvErr
  simp only [Lphi, NetLimitData.subseq] at hqAcc0 herr0 hinvErr0
  refine ⟨hconv, hstable, hphys, h8', hradD', hradRatio', hqdata0, hqWide0,
    hqAcc0, herr0, hinvErr0,
    ?_, hbranchTail, hscaleTail, ?_⟩
  · intro gamma z hz
    have hconv0 := hconv
    dsimp only [HasSupportedCenterMapConvergence] at hconv0
    have hzBall := (hconv0.2.1 gamma)
      ((hconv0.2.2.2.2.2.1 gamma) hz)
    have hlam := lamInf_lt_halfMin inp.decay inp.divisor_pos hphys P L
      (gamma.1 : Nat)
    have hqGamma := hqdata0 gamma
    dsimp only at hqGamma
    rw [Metric.mem_ball] at hzBall ⊢
    linarith [hqGamma.2.2.2]
  · filter_upwards [hptsTail, hreadTail] with n hn hreadN
    let Y := X.obj (Lphi.φ n)
    let : TopologicalSpace Y.M := Y.topology
    let : ChartedSpace H Y.M := Y.charted
    let : IsManifold I ∞ Y.M := Y.smooth
    let : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    let : SigmaCompactSpace Y.M := Y.sigmaCompact
    let : T2Space Y.M := Y.t2
    let : ConnectedSpace Y.M := hconn (Lphi.φ n)
    let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    let : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    let : T3Space Y.M := inferInstance
    let : RiemannianBundle (fun z : Y.M => TangentSpace I z) :=
      Y.riemBundle (I := I)
    let : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
      Y.riemInner (I := I)
    let : IsContinuousRiemannianBundle E
        (fun z : Y.M => TangentSpace I z) := Y.riemBundle_cont (I := I)
    let : EMetricSpace Y.M := Y.emetricSpace (I := I)
    let : CompleteSpace Y.M :=
      MetricComplete.complete (I := I) Y (hcomplete.complete (Lphi.φ n))
    let : MetricSpace Y.M :=
      HopfRinow.riemMetricSpace (I := I) (M := Y.M)
    let beta := fun (k : Nat) (alpha : LiveSlot L inp.pack r) =>
      seqCenterD inp.decay P Lphi k (alpha.1 : Nat)
    let weightInf := fun (alpha : LiveSlot L inp.pack r) (z : E)
        (gamma : Fin (inp.pack.A r)) =>
      rawWeights
        (cutRaw
          (aInf alpha (baseIndex inp.decay inp.realizes inp.pack hr))
          (aInf alpha) (baseIndex inp.decay inp.realizes inp.pack hr))
        z gamma
    let chi := fun (alpha : LiveSlot L inp.pack r) =>
      NormalCoordinates.normalChartAt (I := I) Y.metric (beta n alpha)
    let sourceBall := Lphi.hatSourceBall inp.decay P r n
    let sourcePatch : LiveSlot L inp.pack r → Set Y.M := fun alpha =>
      sourceBall ∩ (chi alpha).source ∩ (chi alpha) ⁻¹' U alpha
    let localWeight := fun (alpha : LiveSlot L inp.pack r)
        (x : Y.M) (gamma : Fin (inp.pack.A r)) =>
      weightInf alpha (chi alpha x) gamma
    let pairPoints : (alpha : LiveSlot L inp.pack r) →
        InterSlot L inp.pack r alpha → Nat → Nat → Y.M → Y.M :=
      fun alpha target a b x =>
        (chi alpha).symm
          (normalTransition (I := I) (X.obj (Lphi.φ b))
            (beta b target.1) (beta b alpha)
            (normalTransition (I := I) (X.obj (Lphi.φ a))
              (beta a alpha) (beta a target.1) (chi alpha x)))
    let points := fun (alpha : LiveSlot L inp.pack r) =>
      totalPoints (X := X) pairPoints alpha
    dsimp only at hn hreadN
    rcases hn with ⟨hcompact, hcover, hhat, hweight, hpts⟩
    change HasCompactCover sourceBall sourcePatch ∧
      HasSupportedFiniteCenterMapConstruction (I := I) inp.decay P Lphi inp.pack r n
        hcomplete hconn q δ sourceBall sourcePatch localWeight points
    refine ⟨hcompact, ?_⟩
    · dsimp only [HasSupportedFiniteCenterMapConstruction]
      let liveFinite : Finite (LiveSlot Lphi inp.pack r) :=
        Finite.of_injective (fun gamma : LiveSlot Lphi inp.pack r => gamma.1)
          Subtype.val_injective
      have hlocal := fun alpha =>
        hreadN.2 alpha (sourcePatch alpha) (hhat alpha)
          (localWeight alpha) (hweight alpha) (points alpha) (hpts alpha)
      choose radSeq hpos hactive hsmall hcap using hlocal
      refine ⟨radSeq, hcover, hhat, hweight, hpos, hactive, ?_, ?_⟩
      · intro epsilon hepsilon
        exact @finite_cover_two_tail (LiveSlot Lphi inp.pack r) Y.M liveFinite sourcePatch
          (fun alpha a b x => radSeq alpha a b x < epsilon)
          (fun alpha => hsmall alpha epsilon hepsilon)
      · exact @finite_cover_two_tail (LiveSlot Lphi inp.pack r) Y.M liveFinite sourcePatch _ hcap

theorem MetricCompactBase.exists_support_diag_fin
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (b : MetricCompactBase (I := I) X)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (r : Real) (hr : 0 ≤ r) :
    let N : NNReal :=
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊
    let T : NNReal := N⁻¹
    ∃ (aMin : Real) (_haMin : 0 < aMin)
        (inp : MetricCompactnessAssumptions (I := I) X)
        (L : NetLimitData inp.decay inp.D
          (properMetricsOfCompleteConnected (I := I) hcomplete hconn))
        (theta : Nat → Nat) (htheta : StrictMono theta)
        (U : LiveSlot L inp.pack r → Set E)
        (C0 C1 : LiveSlot L inp.pack r → Set E)
        (aInf : (alpha : LiveSlot L inp.pack r) →
          Fin (inp.pack.A r) → E → Real)
        (Jinf : (alpha : LiveSlot L inp.pack r) →
          InterSlot L inp.pack r alpha → E → E)
        (Jbarinf : (alpha : LiveSlot L inp.pack r) →
          InterSlot L inp.pack r alpha → E → E)
        (q : LiveSlot L inp.pack r → NNReal)
        (δ : LiveSlot L inp.pack r → Real)
        (gInf : LiveSlot L inp.pack r →
          E → (E →L[Real] E →L[Real] Real))
        (deltaInf : LiveSlot L inp.pack r → Real)
        (e : LiveSlot L inp.pack r →
          Nat → OpenPartialHomeomorph (E × E) (E × E))
        (eInf : LiveSlot L inp.pack r →
          OpenPartialHomeomorph (E × E) (E × E)),
      let P := properMetricsOfCompleteConnected (I := I) hcomplete hconn
      let Ltheta := L.subseq htheta
      let index : Nat → Nat := fun n ↦ Ltheta.φ n
      let Xtheta : PointedRiemannianSeq.{u, uE, uH} (I := I) := X.subseq index
      let c : LiveSlot L inp.pack r → ∀ n : Nat, (Xtheta.obj n).M :=
        fun alpha n ↦ seqCenterD inp.decay P Ltheta n (alpha.1 : Nat)
      HasSupportedCenterMapConvergence (I := I) inp P L r hr theta htheta U C0 C1
          aInf Jinf Jbarinf ∧
      (∀ a b : Nat,
        (∀ᶠ k in Filter.atTop,
          BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
        (∀ᶠ k in Filter.atTop,
          ¬ BInter inp.decay inp.D P L.lamInf a b (L.φ k))) ∧
      8 * Real.exp inp.decay.C < aMin * inp.D ∧
      (8 : Real) < inp.normalRadius.metricCoerciveRatio * inp.D ∧
      2 * exponentialBallRadiusFactor inp.decay inp.D < inp.D ∧
      2 * exponentialBallRadiusFactor inp.decay inp.D <
        inp.normalRadius.ratio * inp.D ∧
      (∀ gamma : LiveSlot L inp.pack r,
        let Rgamma := L.rInf (gamma.1 : Nat) + 1
        let rhoMin := aMin * inp.decay.mu Rgamma
        0 < q gamma ∧ 0 < δ gamma ∧ 0 < rhoMin ∧
          2 * rhoMin < (q gamma : Real)) ∧
      (∀ gamma : LiveSlot L inp.pack r,
        6 * (q gamma : Real) < inp.normalRadius.phaseRadius
          (L.rInf (gamma.1 : Nat) + 1)) ∧
      (∀ gamma : LiveSlot L inp.pack r,
        3 * inp.normalBounds.metricC 1 * (2 * (q gamma : Real)) ^ 2 ≤
          (2 / 3 : Real) * (q gamma : Real)) ∧
      (∀ gamma : LiveSlot L inp.pack r,
        PhaseFlow.phaseErr
            (normalPhaseK inp.normalBounds (2 * q gamma)) < T) ∧
      (∀ gamma : LiveSlot L inp.pack r,
        N * (T - PhaseFlow.phaseErr
              (normalPhaseK inp.normalBounds (2 * q gamma)))⁻¹ *
            PhaseFlow.phaseErr
              (normalPhaseK inp.normalBounds (2 * q gamma)) < 1 / 24) ∧
      (∀ gamma : LiveSlot L inp.pack r,
        C1 gamma ⊆ Metric.ball 0 ((q gamma : Real) / 2)) ∧
      (∀ n (alpha : LiveSlot L inp.pack r),
        inp.decay.dist (Ltheta.φ n) (c alpha n)
          (X.obj (Ltheta.φ n)).basepoint ≤
            L.rInf (alpha.1 : Nat) + 1) ∧
      (∀ alpha : LiveSlot L inp.pack r,
        let Ralpha := L.rInf (alpha.1 : Nat) + 1
        let Ualpha := Metric.ball (0 : E)
          (inp.normalRadius.phaseRadius Ralpha)
        ContDiffOn Real (∞ : WithTop ℕ∞) (gInf alpha) Ualpha ∧
        MapCInfConvergenceOnCompacts Ualpha
          (fun n ↦ normalCoordMetric (I := I)
            (X.obj (Ltheta.φ n)) (c alpha n))
          (gInf alpha) ∧
        ∀ z ∈ Ualpha, ∀ v : E,
          (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf alpha z v v ∧
            gInf alpha z v v ≤ 2 * ‖v‖ ^ 2) ∧
      (∀ n, HasControlledLiveNormalBranches (I := I) P Ltheta inp.pack r n
        hcomplete hconn aMin q δ) ∧
      (∀ n (gamma : LiveSlot L inp.pack r),
        let Rgamma := Ltheta.rInf (gamma.1 : Nat) + 1
        let rho := aMin * inp.decay.mu Rgamma
        let x := seqCenterD inp.decay P Ltheta n (gamma.1 : Nat)
        letI : TopologicalSpace (X.obj (Ltheta.φ n)).M :=
          (X.obj (Ltheta.φ n)).topology
        letI : ChartedSpace H (X.obj (Ltheta.φ n)).M :=
          (X.obj (Ltheta.φ n)).charted
        letI : IsManifold I ∞ (X.obj (Ltheta.φ n)).M :=
          (X.obj (Ltheta.φ n)).smooth
        letI : T2Space (TangentBundle I (X.obj (Ltheta.φ n)).M) :=
          (X.obj (Ltheta.φ n)).t2TangentBundle
        Metric.ball (0 : E) rho ⊆
            normalQuarter (I := I) (X.obj (Ltheta.φ n)) x ∧
          rho ≤ inp.normalBounds.radius (Ltheta.φ n) x ∧
          rho / 2 ≤ metricCoerciveExpRadius
            (I := I) (X.obj (Ltheta.φ n)).metric x) ∧
      (∀ alpha,
        HasDiagPairConvergence (I := I) (hcomplete.subseq index)
          (PointedRiemannianSeq.connected_subseq hconn index)
          (c alpha) (q alpha) (q alpha / 2)
          (δ alpha) (deltaInf alpha) (e alpha) (eInf alpha) ∧
        ∀ n, NormalDiagFence (I := I) (Xtheta.obj n)
          (c alpha n) (q alpha) (e alpha n)) ∧
      ∀ n, HasSupportedCenterMapConstruction (I := I) inp P L r hr theta htheta n
        hcomplete hconn U aInf q δ := by
  classical
  obtain ⟨aMin, haMin, inp, L, phi, hphi, U, C0, C1, aInf, Jinf,
      Jbarinf, q, δ, hconv, hstable, hphys, h8, hradD, hradRatio, hqdata, hqWide,
      hqAcc, herr, hinvErr,
      hcore, hbranch, hscaleTail, hcapTail⟩ :=
    b.exists_supported_finite_center_of_mass hcomplete hconn r hr
  let P := properMetricsOfCompleteConnected (I := I) hcomplete hconn
  let Lphi := L.subseq hphi
  have hq : ∀ alpha : LiveSlot L inp.pack r, 0 < q alpha := by
    intro alpha
    have h := hqdata alpha
    dsimp only at h
    exact h.1
  have hδ : ∀ alpha : LiveSlot L inp.pack r, 0 < δ alpha := by
    intro alpha
    have h := hqdata alpha
    dsimp only at h
    exact h.2.1
  have hqWidePhi : ∀ alpha : LiveSlot L inp.pack r,
      6 * (q alpha : Real) < inp.normalRadius.phaseRadius
        (Lphi.rInf (alpha.1 : Nat) + 1) := by
    simpa only [Lphi, NetLimitData.subseq] using hqWide
  let ScaleAt : Nat → Prop := fun n ↦
    ∀ gamma : LiveSlot L inp.pack r,
      let Rgamma := Lphi.rInf (gamma.1 : Nat) + 1
      let rho := aMin * inp.decay.mu Rgamma
      let x := seqCenterD inp.decay P Lphi n (gamma.1 : Nat)
      letI : TopologicalSpace (X.obj (Lphi.φ n)).M :=
        (X.obj (Lphi.φ n)).topology
      letI : ChartedSpace H (X.obj (Lphi.φ n)).M :=
        (X.obj (Lphi.φ n)).charted
      letI : IsManifold I ∞ (X.obj (Lphi.φ n)).M :=
        (X.obj (Lphi.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (Lphi.φ n)).M) :=
        (X.obj (Lphi.φ n)).t2TangentBundle
      Metric.ball (0 : E) rho ⊆
          normalQuarter (I := I) (X.obj (Lphi.φ n)) x ∧
        rho ≤ inp.normalBounds.radius (Lphi.φ n) x ∧
        rho / 2 ≤ metricCoerciveExpRadius
          (I := I) (X.obj (Lphi.φ n)).metric x
  let Q : Nat → Prop := fun n ↦
    HasSupportedCenterMapConstruction (I := I) inp P L r hr phi hphi n
        hcomplete hconn U aInf q δ ∧
      ScaleAt n
  have hQ : ∀ᶠ n in Filter.atTop, Q n := by
    filter_upwards [hcapTail, hscaleTail] with n hcap hscale
    exact ⟨hcap, hscale⟩
  obtain ⟨psi, hpsi, gInf, deltaInf, e, eInf,
      hcenter0, hQAll, hmetric0, hbranchAll, hpair0⟩ :=
    inp.exists_diagonal_subsequence_of_eventually P Lphi r hcomplete hconn aMin q δ hq hδ
      hqWidePhi hqAcc herr hinvErr hbranch Q hQ
  let theta := phi ∘ psi
  have htheta : StrictMono theta := hphi.comp hpsi
  let Ltheta := L.subseq htheta
  have hconvTheta :
      HasSupportedCenterMapConvergence (I := I) inp P L r hr theta htheta U C0 C1
        aInf Jinf Jbarinf := by
    simpa only [theta] using
      HasSupportedCenterMapConvergence.subseq inp P L r hr hphi U C0 C1 aInf Jinf Jbarinf
        hconv hpsi
  have hcenter : ∀ n (alpha : LiveSlot L inp.pack r),
      inp.decay.dist (Ltheta.φ n)
        (seqCenterD inp.decay P Ltheta n (alpha.1 : Nat))
        (X.obj (Ltheta.φ n)).basepoint ≤
          L.rInf (alpha.1 : Nat) + 1 := by
    intro n alpha
    with_unfolding_all exact hcenter0 n alpha
  have hmetric : ∀ alpha : LiveSlot L inp.pack r,
      let Ralpha := L.rInf (alpha.1 : Nat) + 1
      let Ualpha := Metric.ball (0 : E)
        (inp.normalRadius.phaseRadius Ralpha)
      ContDiffOn Real (∞ : WithTop ℕ∞) (gInf alpha) Ualpha ∧
      MapCInfConvergenceOnCompacts Ualpha
        (fun n ↦ normalCoordMetric (I := I)
          (X.obj (Ltheta.φ n))
          (seqCenterD inp.decay P Ltheta n (alpha.1 : Nat)))
        (gInf alpha) ∧
      ∀ z ∈ Ualpha, ∀ v : E,
        (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf alpha z v v ∧
          gInf alpha z v v ≤ 2 * ‖v‖ ^ 2 := by
    intro alpha
    with_unfolding_all exact hmetric0 alpha
  have hbranchTheta : ∀ n,
      HasControlledLiveNormalBranches (I := I) P Ltheta inp.pack r n
        hcomplete hconn aMin q δ := by
    intro n
    with_unfolding_all exact hbranchAll n
  have hscaleAll : ∀ n (gamma : LiveSlot L inp.pack r),
      let Rgamma := Ltheta.rInf (gamma.1 : Nat) + 1
      let rho := aMin * inp.decay.mu Rgamma
      let x := seqCenterD inp.decay P Ltheta n (gamma.1 : Nat)
      letI : TopologicalSpace (X.obj (Ltheta.φ n)).M :=
        (X.obj (Ltheta.φ n)).topology
      letI : ChartedSpace H (X.obj (Ltheta.φ n)).M :=
        (X.obj (Ltheta.φ n)).charted
      letI : IsManifold I ∞ (X.obj (Ltheta.φ n)).M :=
        (X.obj (Ltheta.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (Ltheta.φ n)).M) :=
        (X.obj (Ltheta.φ n)).t2TangentBundle
      Metric.ball (0 : E) rho ⊆
          normalQuarter (I := I) (X.obj (Ltheta.φ n)) x ∧
        rho ≤ inp.normalBounds.radius (Ltheta.φ n) x ∧
        rho / 2 ≤ metricCoerciveExpRadius
          (I := I) (X.obj (Ltheta.φ n)).metric x := by
    intro n gamma
    have hn := hQAll n
    dsimp only [Q] at hn
    with_unfolding_all exact hn.2 gamma
  let index : Nat → Nat := fun n ↦ Ltheta.φ n
  let Xtheta : PointedRiemannianSeq.{u, uE, uH} (I := I) := X.subseq index
  let c : LiveSlot L inp.pack r → ∀ n : Nat, (Xtheta.obj n).M :=
    fun alpha n ↦ seqCenterD inp.decay P Ltheta n (alpha.1 : Nat)
  have hpair : ∀ alpha,
      HasDiagPairConvergence (I := I) (hcomplete.subseq index)
          (PointedRiemannianSeq.connected_subseq hconn index)
          (c alpha) (q alpha) (q alpha / 2)
          (δ alpha) (deltaInf alpha) (e alpha) (eInf alpha) ∧
        ∀ n, NormalDiagFence (I := I) (Xtheta.obj n)
          (c alpha n) (q alpha) (e alpha n) := by
    intro alpha
    with_unfolding_all exact hpair0 alpha
  have hcapAll : ∀ n,
      HasSupportedCenterMapConstruction (I := I) inp P L r hr theta htheta n
        hcomplete hconn U aInf q δ := by
    intro n
    have hQn := hQAll n
    dsimp only [Q] at hQn
    have hn := HasSupportedCenterMapConstruction.subseq (I := I) hpsi hQn.1
    simpa only [Q, theta] using hn
  refine ⟨aMin, haMin, inp, L, theta, htheta, U, C0, C1, aInf, Jinf,
    Jbarinf, q, δ, gInf, deltaInf, e, eInf, ?_⟩
  dsimp only
  exact ⟨hconvTheta, hstable, hphys, h8, hradD, hradRatio, hqdata, hqWide, hqAcc,
    herr, hinvErr, hcore,
    hcenter, hmetric, hbranchTheta, hscaleAll, hpair, hcapAll⟩

theorem MetricCompactBase.exists_center_of_mass_on_source
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (b : MetricCompactBase (I := I) X)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (r : Real) (hr : 0 ≤ r) :
    ∃ (aMin : Real) (_haMin : 0 < aMin)
        (inp : MetricCompactnessAssumptions (I := I) X)
        (L : NetLimitData inp.decay inp.D
          (properMetricsOfCompleteConnected (I := I) hcomplete hconn))
        (phi : Nat → Nat) (hphi : StrictMono phi)
        (U : LiveSlot L inp.pack r → Set E)
        (aInf : (alpha : LiveSlot L inp.pack r) →
          Fin (inp.pack.A r) → E → Real)
        (q : LiveSlot L inp.pack r → NNReal)
        (δ : LiveSlot L inp.pack r → Real),
      let P := properMetricsOfCompleteConnected (I := I) hcomplete hconn
      let Lphi := L.subseq hphi
      let beta := fun (n : Nat) (alpha : LiveSlot L inp.pack r) =>
        seqCenterD inp.decay P Lphi n (alpha.1 : Nat)
      let weightInf := fun (alpha : LiveSlot L inp.pack r) (z : E)
          (gamma : Fin (inp.pack.A r)) =>
        rawWeights
          (cutRaw
            (aInf alpha (baseIndex inp.decay inp.realizes inp.pack hr))
            (aInf alpha) (baseIndex inp.decay inp.realizes inp.pack hr))
          z gamma
      (∀ gamma : LiveSlot L inp.pack r,
        let Rgamma := L.rInf (gamma.1 : Nat) + 1
        let rhoMin := aMin * inp.decay.mu Rgamma
        0 < q gamma ∧ 0 < δ gamma ∧ 0 < rhoMin ∧
          2 * rhoMin < (q gamma : Real)) ∧
      ∀ᶠ n in Filter.atTop,
        let Y := X.obj (Lphi.φ n)
        letI : TopologicalSpace Y.M := Y.topology
        letI : ChartedSpace H Y.M := Y.charted
        letI : IsManifold I ∞ Y.M := Y.smooth
        letI : IsManifold I 1 Y.M := IsManifold.of_le
          (I := I) (M := Y.M) (n := ∞) (by decide)
        letI : SigmaCompactSpace Y.M := Y.sigmaCompact
        letI : T2Space Y.M := Y.t2
        letI : ConnectedSpace Y.M := hconn (Lphi.φ n)
        letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
        letI : TopologicalSpace.MetrizableSpace Y.M :=
          Manifold.metrizableSpace I Y.M
        letI : T3Space Y.M := inferInstance
        letI : RiemannianBundle (fun z : Y.M => TangentSpace I z) :=
          Y.riemBundle (I := I)
        letI : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
          Y.riemInner (I := I)
        letI : IsContinuousRiemannianBundle E
            (fun z : Y.M => TangentSpace I z) := Y.riemBundle_cont (I := I)
        letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
        letI : CompleteSpace Y.M :=
          MetricComplete.complete (I := I) Y (hcomplete.complete (Lphi.φ n))
        letI : MetricSpace Y.M :=
          HopfRinow.riemMetricSpace (I := I) (M := Y.M)
        let chi := fun (alpha : LiveSlot L inp.pack r) =>
          NormalCoordinates.normalChartAt (I := I) Y.metric (beta n alpha)
        let sourceBall := Lphi.hatSourceBall inp.decay P r n
        let sourcePatch : LiveSlot L inp.pack r → Set Y.M := fun alpha =>
          sourceBall ∩ (chi alpha).source ∩ (chi alpha) ⁻¹' U alpha
        let localWeight := fun (alpha : LiveSlot L inp.pack r)
            (x : Y.M) (gamma : Fin (inp.pack.A r)) =>
          weightInf alpha (chi alpha x) gamma
        let pairPoints : (alpha : LiveSlot L inp.pack r) →
            InterSlot L inp.pack r alpha → Nat → Nat → Y.M → Y.M :=
          fun alpha target a b x =>
            (chi alpha).symm
              (normalTransition (I := I) (X.obj (Lphi.φ b))
                (beta b target.1) (beta b alpha)
                (normalTransition (I := I) (X.obj (Lphi.φ a))
                  (beta a alpha) (beta a target.1) (chi alpha x)))
        let points := fun (alpha : LiveSlot L inp.pack r) =>
          totalPoints (X := X) pairPoints alpha
        HasSourceFiniteCenterOfMassSolution (I := I) inp.decay P Lphi inp.pack r n
          hcomplete hconn q δ sourceBall sourcePatch localWeight points := by
  obtain ⟨aMin, haMin, inp, L, phi, hphi, U, _C0, _C1, aInf, _Jinf,
      _Jbarinf, q, δ, _hconv, _hstable, _hphys, _h8, _hradD, _hradRatio, hqdata,
      _hqWide, _hqAcc, _herr, _hinvErr, _hcore, _hbranch, _hscale, htail⟩ :=
    b.exists_supported_finite_center_of_mass hcomplete hconn r hr
  refine ⟨aMin, haMin, inp, L, phi, hphi, U, aInf, q, δ, ?_⟩
  dsimp only
  refine ⟨hqdata, ?_⟩
  filter_upwards [htail] with n hn
  exact hn.2.toSource

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/CenterMap/Construction/Support.lean ======
