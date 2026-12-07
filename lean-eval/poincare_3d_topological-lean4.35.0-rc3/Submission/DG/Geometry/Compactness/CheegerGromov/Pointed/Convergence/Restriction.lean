-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/Restriction/Ball.lean, DifferentialGeometry/Analysis/Integration/Measure/OpenSubtypeBall.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/ConnectedComponent.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/ConnectedComponentVolume.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/Restriction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.Restriction
import Submission.DG.Geometry.Metric.Distance.Ball
import Submission.DG.Geometry.Metric.ConnectedComponentDistance
import Submission.DG.Geometry.Measure.OpenSubtypeVolume
import Submission.DG.Geometry.Comparison.Distance.Continuity
import Submission.DG.Topology.SigmaCompactOpen
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Restriction
import Submission.DG.Topology.Manifold.ConnectedComponent
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.LocalJetBounds
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Defs
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Opens
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Composition
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Compactness.MetricExtension

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/Restriction/Ball.lean ======
section


open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem riemannianBallOf_eq_image_restrictOpen_of_isClosed
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) [T2Space U]
    (hU : IsClosed (U : Set M)) (x : U) (r : ℝ) :
    riemannianBallOf g x.val r =
      Subtype.val '' riemannianBallOf (g.restrictOpen U) x r := by
  ext y
  constructor
  · intro hy
    have hycomp : y ∈ connectedComponent x.val :=
      Geometry.Metric.edistOf_ball_subset_connCompOpen g x.val r hy
    have hyU : y ∈ U :=
      (show IsClopen (U : Set M) from ⟨hU, U.isOpen⟩).connectedComponent_subset x.property hycomp
    refine ⟨⟨y, hyU⟩, ?_, rfl⟩
    change riemannianEDistOf (g.restrictOpen U) x ⟨y, hyU⟩ < ENNReal.ofReal r
    rw [riemannianEDistOf_restrictOpen_of_isClosed g U hU]
    exact hy
  · rintro ⟨z, hz, rfl⟩
    change riemannianEDistOf g x.val z.val < ENNReal.ofReal r
    rw [← riemannianEDistOf_restrictOpen_of_isClosed g U hU x z]
    exact hz

end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Metric/Restriction/Ball.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/OpenSubtypeBall.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Integral.Measure

open Set Manifold
open scoped Manifold ContDiff ENNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem riemannianVolumeMeasure_ball_restrictOpen_of_isClosed
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (hU : IsClosed (U : Set M)) (x : U) (r : ℝ) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    riemannianVolumeMeasure I U (g.restrictOpen U)
        (riemannianBallOf (g.restrictOpen U) x r) =
      riemannianVolumeMeasure I M g (riemannianBallOf g x.val r) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  have hpre : riemannianBallOf (g.restrictOpen U) x r =
      Subtype.val ⁻¹' riemannianBallOf g x.val r := by
    ext y
    change riemannianEDistOf (g.restrictOpen U) x y < ENNReal.ofReal r ↔
      riemannianEDistOf g x.val y.val < ENNReal.ofReal r
    rw [riemannianEDistOf_restrictOpen_of_isClosed g U hU]
  have hball : MeasurableSet (riemannianBallOf g x.val r) :=
    (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g x.val)
      continuous_const).measurableSet
  have hsub : riemannianBallOf g x.val r ⊆ U := by
    rw [riemannianBallOf_eq_image_restrictOpen_of_isClosed g U hU x r]
    rintro y ⟨z,_,rfl⟩
    exact z.property
  rw [hpre]
  exact Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
    g U hball hsub

end DifferentialGeometry.Integral.Measure
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/OpenSubtypeBall.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/ConnectedComponent.lean ======
section


noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.CheegerGromovCompactness

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

namespace PointedRiemannianManifold

variable (X : PointedRiemannianManifold I)

local instance : TopologicalSpace X.M := X.topology
local instance : ChartedSpace H X.M := X.charted

def connectedComponent : PointedRiemannianManifold I :=
  X.restrictOpen (connectedComponentOpen (I := I) X.basepoint) mem_connectedComponent

theorem connectedComponent_connected :
    letI : TopologicalSpace X.connectedComponent.M := X.connectedComponent.topology
    ConnectedSpace X.connectedComponent.M := by
  change ConnectedSpace (connectedComponentOpen (I := I) X.basepoint)
  exact connectedComponentOpen_connectedSpace X.basepoint

end PointedRiemannianManifold

theorem MetricComplete.connectedComponent
    {X : PointedRiemannianManifold I} (hX : MetricComplete X) :
    MetricComplete X.connectedComponent := by
  let : TopologicalSpace X.M := X.topology
  let : ChartedSpace H X.M := X.charted
  exact metricComplete_restrictOpen X _ mem_connectedComponent isClosed_connectedComponent hX

theorem HasCurvDerivBound.connectedComponent
    {X : PointedRiemannianManifold I} {k : ℕ} {C : ℝ}
    (hX : HasCurvDerivBound X k C) : HasCurvDerivBound X.connectedComponent k C := by
  let : TopologicalSpace X.M := X.topology
  let : ChartedSpace H X.M := X.charted
  exact hasCurvDerivBound_restrictOpen X _ mem_connectedComponent k C hX

namespace PointedRiemannianSeq

variable (S : PointedRiemannianSeq I)

local instance (i : ℕ) : TopologicalSpace (S.obj i).M := (S.obj i).topology
local instance (i : ℕ) : ChartedSpace H (S.obj i).M := (S.obj i).charted

def connectedComponent : PointedRiemannianSeq I :=
  S.restrictOpen (fun i => connectedComponentOpen (I := I) (S.obj i).basepoint)
    (fun _ => mem_connectedComponent)

end PointedRiemannianSeq

theorem SeqMetricComplete.connectedComponent
    {S : PointedRiemannianSeq I} (hS : SeqMetricComplete S) :
    SeqMetricComplete S.connectedComponent where
  complete i := (hS.complete i).connectedComponent

def SeqBoundedGeometry.connectedComponent
    {S : PointedRiemannianSeq I} (hS : SeqBoundedGeometry S) :
    SeqBoundedGeometry S.connectedComponent where
  C := hS.C
  nonneg := hS.nonneg
  bound i k := (hS.bound i k).connectedComponent

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

def BaseInjBound.connectedComponent
    {S : PointedRiemannianSeq I} (hρ : BaseInjBound S) (hS : SeqMetricComplete S) :
    BaseInjBound S.connectedComponent where
  ρ := hρ.ρ
  pos := hρ.pos
  bound i := by
    let : TopologicalSpace (S.obj i).M := (S.obj i).topology
    let : ChartedSpace H (S.obj i).M := (S.obj i).charted
    exact (hasInjRadiusAt_restrictOpen_iff (S.obj i) _ mem_connectedComponent
      isClosed_connectedComponent (hS.complete i) _ hρ.ρ).mpr (hρ.bound i)

end InnerProduct

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/ConnectedComponent.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/ConnectedComponentVolume.lean ======
section


noncomputable section
open Set Filter DifferentialGeometry
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.CheegerGromovCompactness

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem PointedRiemannianManifold.connectedComponent_closedBall
    (X : PointedRiemannianManifold.{u, uE, uH} I) (r : ℝ) :
    riemannianClosedBallOf X.connectedComponent.metric X.connectedComponent.basepoint r =
      (Subtype.val : connectedComponentOpen (I := I) X.basepoint → X.M) ⁻¹'
        riemannianClosedBallOf X.metric X.basepoint r := by
  ext y
  change riemannianEDistOf (X.metric.restrictOpen (connectedComponentOpen (I := I) X.basepoint))
      ⟨X.basepoint, mem_connectedComponent⟩ y ≤ ENNReal.ofReal r ↔
    riemannianEDistOf X.metric X.basepoint y.val ≤ ENNReal.ofReal r
  exact (congrArg (fun t : ℝ≥0∞ => t ≤ ENNReal.ofReal r)
    (riemannianEDistOf_restrictOpen_of_isClosed X.metric
    (connectedComponentOpen (I := I) X.basepoint) isClosed_connectedComponent
    ⟨X.basepoint, mem_connectedComponent⟩ y)).to_iff


theorem PointedRiemannianManifold.connectedComponent_ball_volume
    (X : PointedRiemannianManifold.{u, uE, uH} I) (x : X.connectedComponent.M) (r : ℝ) :
    Integral.Measure.riemannianVolumeMeasure I X.connectedComponent.M X.connectedComponent.metric
        (riemannianBallOf X.connectedComponent.metric x r) =
      Integral.Measure.riemannianVolumeMeasure I X.M X.metric
        (riemannianBallOf X.metric x.val r) :=
  Integral.Measure.riemannianVolumeMeasure_ball_restrictOpen_of_isClosed
    X.metric (connectedComponentOpen (I := I) X.basepoint) isClosed_connectedComponent x r

theorem PointedRiemannianSeq.inner_ball_volume_lower_bound_connectedComponent
    (X : PointedRiemannianSeq.{u, uE, uH} I) (rho : ℝ)
    (hvol : ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r,
        ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
          Integral.Measure.riemannianVolumeMeasure I (X.obj n).M (X.obj n).metric
            (riemannianBallOf (X.obj n).metric x a)) :
    ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop,
        ∀ x ∈ riemannianClosedBallOf (X.connectedComponent.obj n).metric
            (X.connectedComponent.obj n).basepoint r,
          ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
            Integral.Measure.riemannianVolumeMeasure I (X.connectedComponent.obj n).M
              (X.connectedComponent.obj n).metric
              (riemannianBallOf (X.connectedComponent.obj n).metric x a) := by
  intro r R hr hrR hR C hC
  obtain ⟨a,κ,ha,hκ,hra,hac,hv⟩ := hvol r R hr hrR hR C hC
  refine ⟨a,κ,ha,hκ,hra,hac,?_⟩
  filter_upwards [hv] with n hn x hx
  have hcenter : x.val ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r := by
    exact (Set.ext_iff.mp ((X.obj n).connectedComponent_closedBall r) x).mp hx
  have heq := (X.obj n).connectedComponent_ball_volume x a
  exact (hn x.val hcenter).trans_eq heq.symm

end DifferentialGeometry.CheegerGromovCompactness

end

noncomputable section
open Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.CheegerGromovCompactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem PointedRiemannianManifold.isCompact_closedBall_connectedComponent
    (X : PointedRiemannianManifold.{u, uE, uH} I) (R : ℝ)
    (hcompact : IsCompact (riemannianClosedBallOf X.metric X.basepoint R)) :
    IsCompact (riemannianClosedBallOf X.connectedComponent.metric X.connectedComponent.basepoint R) := by
  rw [X.connectedComponent_closedBall R]
  have hsubset : riemannianClosedBallOf X.metric X.basepoint R ⊆
      (connectedComponentOpen (I := I) X.basepoint : Set X.M) := by
    intro y hy
    apply Geometry.Metric.edistOf_ball_subset_connCompOpen
      (I := I) X.metric X.basepoint (max R 0 + 1)
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (by linarith [le_max_left R 0]))
  change IsCompact ((Subtype.val : connectedComponentOpen (I := I) X.basepoint →
    X.M) ⁻¹' riemannianClosedBallOf X.metric X.basepoint R)
  exact _root_.Topology.IsInducing.subtypeVal.isCompact_preimage' hcompact
    (fun y hy => ⟨⟨y, hsubset hy⟩, rfl⟩)

end DifferentialGeometry.CheegerGromovCompactness

end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.CheegerGromovCompactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem HasLocalCurvDerivBound.connectedComponent
    {X : PointedRiemannianManifold.{u, uE, uH} I} {R C : ℝ} {p : ℕ}
    (h : HasLocalCurvDerivBound (I := I) X X.basepoint R p C) :
    HasLocalCurvDerivBound (I := I) X.connectedComponent X.connectedComponent.basepoint R p C := by
  intro y hy
  have hy' : y.val ∈ riemannianClosedBallOf X.metric X.basepoint R :=
    (Set.ext_iff.mp (X.connectedComponent_closedBall R) y).mp hy
  exact (curvDerivNorm_restrictOpen X.metric
    (connectedComponentOpen (I := I) X.basepoint) p y).trans_le (h y.val hy')

end DifferentialGeometry.CheegerGromovCompactness

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/ConnectedComponentVolume.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/Restriction.lean ======
section


noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.CheegerGromovCompactness

section OpenTarget

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

private def liftPartialDiffeomorphTarget {U : TopologicalSpace.Opens N} [Nonempty U]
    (Φ : PartialDiffeomorph I J M U (∞ : WithTop ℕ∞)) :
    PartialDiffeomorph I J M N (∞ : WithTop ℕ∞) := by
  let inclusion := DifferentialGeometry.PartialDiffeomorph.liftTargetOpen
    (DifferentialGeometry.PartialDiffeomorph.refl (I := J) U) rfl
  let Ψ := Φ.trans inclusion
  have hs : Ψ.source = Φ.source := by
    change Φ.source ∩ Φ ⁻¹' Set.univ = Φ.source
    simp
  exact {
    toPartialEquiv := Ψ.toPartialEquiv.copy Ψ rfl Ψ.symm rfl Φ.source hs Ψ.target rfl
    open_source := Φ.open_source
    open_target := Ψ.open_target
    contMDiffOn_toFun := by
      change ContMDiffOn I J ∞ (Ψ : M → N) Φ.source
      rw [← hs]
      exact Ψ.contMDiffOn_toFun
    contMDiffOn_invFun := Ψ.contMDiffOn_invFun }

end OpenTarget

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : PointedRiemannianSeq I} {L : PointedRiemannianManifold I} {subseq : ℕ → ℕ}

local instance : TopologicalSpace L.M := L.topology
local instance : ChartedSpace H L.M := L.charted
local instance (i : ℕ) : TopologicalSpace (S.obj i).M := (S.obj i).topology
local instance (i : ℕ) : ChartedSpace H (S.obj i).M := (S.obj i).charted

variable (U : ∀ i, TopologicalSpace.Opens (S.obj i).M)
  (hp : ∀ i, (S.obj i).basepoint ∈ U i)

def PointedRiemannianConvergenceMaps.liftTargetOpen
    (Φ : PointedRiemannianConvergenceMaps (S.restrictOpen U hp) L subseq) :
    PointedRiemannianConvergenceMaps S L subseq where
  partialDiffeomorph k := by
    let : Nonempty (U (subseq k)) := ⟨⟨(S.obj (subseq k)).basepoint, hp (subseq k)⟩⟩
    exact liftPartialDiffeomorphTarget (Φ.partialDiffeomorph k)
  source_exhausts := Φ.source_exhausts
  base_mem := Φ.base_mem
  basepoint_map k := congrArg Subtype.val (Φ.basepoint_map k)

theorem PointedRiemannianConvergenceMaps.liftTargetOpen_source
    (Φ : PointedRiemannianConvergenceMaps (S.restrictOpen U hp) L subseq) :
    (Φ.liftTargetOpen U hp).source = Φ.source := rfl

theorem PointedRiemannianConvergenceMaps.liftTargetOpen_map
    (Φ : PointedRiemannianConvergenceMaps (S.restrictOpen U hp) L subseq) (k : ℕ) (x : L.M) :
    (Φ.liftTargetOpen U hp).map k x =
      Subtype.val (show U (subseq k) from Φ.map k x) := rfl

theorem PointedRiemannianConvergenceMaps.liftTargetOpen_target
    (Φ : PointedRiemannianConvergenceMaps (S.restrictOpen U hp) L subseq) (k : ℕ) :
    (Φ.liftTargetOpen U hp).target k =
      Subtype.val '' (show Set (U (subseq k)) from Φ.target k) := by
  let f : L.M → U (subseq k) := fun x => Φ.map k x
  have hf : f '' Φ.source k = (show Set (U (subseq k)) from Φ.target k) :=
    (Φ.partialDiffeomorph k).toPartialEquiv.image_source_eq_target
  calc
    (Φ.liftTargetOpen U hp).target k =
        (fun x => (f x : (S.obj (subseq k)).M)) '' Φ.source k :=
      ((Φ.liftTargetOpen U hp).partialDiffeomorph k).toPartialEquiv.image_source_eq_target.symm
    _ = Subtype.val '' (f '' Φ.source k) := (Set.image_image _ _ _).symm
    _ = _ := congrArg (fun A : Set (U (subseq k)) => Subtype.val '' A) hf

theorem PointedRiemannianConvergenceMaps.liftTargetOpen_symm_apply
    (Φ : PointedRiemannianConvergenceMaps (S.restrictOpen U hp) L subseq) (k : ℕ)
    (x : U (subseq k)) :
    ((Φ.liftTargetOpen U hp).partialDiffeomorph k).symm (x : (S.obj (subseq k)).M) =
      (Φ.partialDiffeomorph k).symm (show ((S.restrictOpen U hp).obj (subseq k)).M from x) := by
  let : Nonempty (U (subseq k)) := ⟨x⟩
  exact congrArg (fun y : U (subseq k) =>
    (Φ.partialDiffeomorph k).symm (show ((S.restrictOpen U hp).obj (subseq k)).M from y))
    (Function.leftInverse_invFun (U (subseq k)).isOpenEmbedding'.injective x)

def MetricSourceData.liftTargetOpen
    {Φ : PointedRiemannianConvergenceMaps (S.restrictOpen U hp) L subseq}
    {k : ℕ} (D : MetricSourceData Φ k) : MetricSourceData (Φ.liftTargetOpen U hp) k where
  topology := D.topology
  charted := D.charted
  t2 := D.t2
  smooth := D.smooth
  sigmaCompact := D.sigmaCompact
  limitMetric := D.limitMetric
  pullbackMetric := D.pullbackMetric
  referenceMetric := D.referenceMetric
  compact_preimage := D.compact_preimage
  limit_inner := D.limit_inner
  pullback_inner := by
    let : TopologicalSpace (MetricSourceDomain Φ k) := D.topology
    let : ChartedSpace H (MetricSourceDomain Φ k) := D.charted
    let : IsManifold I ∞ (S.obj (subseq k)).M := (S.obj (subseq k)).smooth
    intro x v w
    let f : MetricSourceDomain Φ k → U (subseq k) := fun y => Φ.map k (y : L.M)
    have hd := mfderiv_subtypeVal_comp (I := I) (J := I) f x
    have hv := congrArg (fun A => A v) hd
    have hw := congrArg (fun A => A w) hd
    refine (D.pullback_inner x v w).trans ?_
    change (S.obj (subseq k)).metric.inner (f x : (S.obj (subseq k)).M)
        (mfderiv I I f x v) (mfderiv I I f x w) =
      (S.obj (subseq k)).metric.inner (f x : (S.obj (subseq k)).M)
        (mfderiv I I (fun y => (f y : (S.obj (subseq k)).M)) x v)
        (mfderiv I I (fun y => (f y : (S.obj (subseq k)).M)) x w)
    exact congrArg₂ (fun (a b : TangentSpace I (f x : (S.obj (subseq k)).M)) =>
      (S.obj (subseq k)).metric.inner (f x : (S.obj (subseq k)).M) a b)
      hv.symm hw.symm

theorem MetricSourceData.liftTargetOpen_limitMetric
    {Φ : PointedRiemannianConvergenceMaps (S.restrictOpen U hp) L subseq}
    {k : ℕ} (D : MetricSourceData Φ k) :
    (D.liftTargetOpen U hp).limitMetric = D.limitMetric := rfl

theorem MetricSourceData.liftTargetOpen_pullbackMetric
    {Φ : PointedRiemannianConvergenceMaps (S.restrictOpen U hp) L subseq}
    {k : ℕ} (D : MetricSourceData Φ k) :
    (D.liftTargetOpen U hp).pullbackMetric = D.pullbackMetric := rfl

theorem MetricSourceData.liftTargetOpen_referenceMetric
    {Φ : PointedRiemannianConvergenceMaps (S.restrictOpen U hp) L subseq}
    {k : ℕ} (D : MetricSourceData Φ k) :
    (D.liftTargetOpen U hp).referenceMetric = D.referenceMetric := rfl

theorem MetricSourceData.liftTargetOpen_deriv_norm_sup_on
    {Φ : PointedRiemannianConvergenceMaps (S.restrictOpen U hp) L subseq}
    {k : ℕ} (D : MetricSourceData Φ k) (K : Set L.M) (p : ℕ) :
    (D.liftTargetOpen U hp).derivNormSupOn K p = D.derivNormSupOn K p := rfl

def MetricConvergenceData.liftTargetOpen
    {Φ : PointedRiemannianConvergenceMaps (S.restrictOpen U hp) L subseq}
    (C : MetricConvergenceData Φ) : MetricConvergenceData (Φ.liftTargetOpen U hp) where
  domain k := (C.domain k).liftTargetOpen U hp
  converges := C.converges

theorem MetricConvergenceData.liftTargetOpen_domain
    {Φ : PointedRiemannianConvergenceMaps (S.restrictOpen U hp) L subseq}
    (C : MetricConvergenceData Φ) (k : ℕ) :
    (C.liftTargetOpen U hp).domain k = (C.domain k).liftTargetOpen U hp := rfl

def PointedRiemannianConverges.liftTargetOpen
    {Φ : PointedRiemannianConvergenceMaps (S.restrictOpen U hp) L subseq}
    (C : PointedRiemannianConverges (S.restrictOpen U hp) L subseq Φ) :
    PointedRiemannianConverges S L subseq (Φ.liftTargetOpen U hp) where
  metrics := C.metrics.liftTargetOpen U hp

theorem PointedRiemannianConverges.liftTargetOpen_metrics
    {Φ : PointedRiemannianConvergenceMaps (S.restrictOpen U hp) L subseq}
    (C : PointedRiemannianConverges (S.restrictOpen U hp) L subseq Φ) :
    (C.liftTargetOpen U hp).metrics = C.metrics.liftTargetOpen U hp := rfl

end DifferentialGeometry.CheegerGromovCompactness

end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem canonicalSourceData_derivNormSupOn_liftTargetOpen
    {X : PointedRiemannianSeq.{u, uE, uH} I} {L : PointedRiemannianManifold.{u, uE, uH} I} {f : ℕ → ℕ}
    (U : ∀ n, TopologicalSpace.Opens (X.obj n).M) (hp : ∀ n, (X.obj n).basepoint ∈ U n)
    (F : PointedRiemannianConvergenceMaps (X.restrictOpen U hp) L f)
    (n : ℕ) (K : Set L.M) (hK : K ⊆ F.source n) (p : ℕ) :
    (CanonicalMetricCompactness.canonicalSourceData (F.liftTargetOpen U hp) n).derivNormSupOn K p =
      (CanonicalMetricCompactness.canonicalSourceData F n).derivNormSupOn K p := by
  let D := CanonicalMetricCompactness.canonicalSourceData F n
  let V : TopologicalSpace.Opens L.M := metricSourceOpenSubset F n
  let A : SmoothRiemannianMetric I V := D.pullbackMetric
  have hA : ∀ (x : V) (v w : TangentSpace I x),
      A.inner x v w = ((X.restrictOpen U hp).obj (f n)).metric.inner (F.map n x)
        (mfderiv I I (F.map n) x v) (mfderiv I I (F.map n) x w) := by
    intro x v w
    have hh := D.pullback_inner x v w
    have hd (z : TangentSpace I x) :
        mfderiv I I (fun y : V => F.map n (y : L.M)) x z = mfderiv I I (F.map n) (x : L.M) z :=
      congrArg (fun d => d z) (DifferentialGeometry.mfderiv_restrict_open (I := I) (J := I) (F.map n) V x)
    exact hh.trans (congrArg₂ (fun v' w' => ((X.restrictOpen U hp).obj (f n)).metric.inner (F.map n x) v' w')
      (hd v) (hd w))
  have hAlift : ∀ (x : V) (v w : TangentSpace I x),
      A.inner x v w = (X.obj (f n)).metric.inner ((F.liftTargetOpen U hp).map n x)
        (mfderiv I I ((F.liftTargetOpen U hp).map n) x v)
        (mfderiv I I ((F.liftTargetOpen U hp).map n) x w) := by
    intro x v w
    have hd := DifferentialGeometry.mfderiv_subtypeVal_comp (I := I) (J := I)
      (F.map n : L.M → U (f n)) (x : L.M)
    change A.inner x v w = (X.obj (f n)).metric.inner (F.map n x).val
      (mfderiv I I (fun z => (F.map n z).val) x v) (mfderiv I I (fun z => (F.map n z).val) x w)
    rw [hd]
    exact hA x v w
  rw [canonicalSourceData_derivNormSupOn_eq_of_open_pullback (F.liftTargetOpen U hp) n V (Subset.refl _)
      A K hK p hAlift,
    canonicalSourceData_derivNormSupOn_eq_of_open_pullback F n V (Subset.refl _) A K hK p hA]

theorem PointedRiemannianConvergenceMaps.exists_canonical_metric_convergence_liftTargetOpen
    {X : PointedRiemannianSeq.{u, uE, uH} I} {L : PointedRiemannianManifold.{u, uE, uH} I} {f : ℕ → ℕ}
    (U : ∀ n, TopologicalSpace.Opens (X.obj n).M) (hp : ∀ n, (X.obj n).basepoint ∈ U n)
    (F : PointedRiemannianConvergenceMaps (X.restrictOpen U hp) L f)
    (C : MetricConvergenceData F)
    (hC : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n) :
    ∃ C' : MetricConvergenceData (F.liftTargetOpen U hp),
      ∀ n, C'.domain n = CanonicalMetricCompactness.canonicalSourceData (F.liftTargetOpen U hp) n := by
  obtain ⟨C', hC', _⟩ := exists_metricConvergenceData_canonicalSourceData (F.liftTargetOpen U hp) (by
    intro K hK p eps heps
    obtain ⟨N, hN⟩ := C.converges K hK p eps heps
    refine ⟨N, fun n hn => ?_⟩
    have hh := hN n hn
    rw [canonicalSourceData_derivNormSupOn_liftTargetOpen U hp F n K hh.1 p, ← hC n]
    exact hh.2)
  refine ⟨C', hC'⟩

end DifferentialGeometry.CheegerGromovCompactness

end

noncomputable section
open Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.CheegerGromovCompactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem PointedRiemannianConvergenceMaps.liftTargetOpen_closedBall_subset_target
    {X : PointedRiemannianSeq.{u, uE, uH} I} {L : PointedRiemannianManifold.{u, uE, uH} I}
    {f : ℕ → ℕ} (F : PointedRiemannianConvergenceMaps X.connectedComponent L f)
    (r : ℕ → ℝ)
    (hcapture : ∀ n, riemannianClosedBallOf
        (X.connectedComponent.obj (f n)).metric
        (X.connectedComponent.obj (f n)).basepoint (r n) ⊆ F.target n) :
    ∀ n, riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint (r n) ⊆
      (F.liftTargetOpen
        (fun i => connectedComponentOpen (I := I) (X.obj i).basepoint)
        (fun i => (mem_connectedComponent :
          (X.obj i).basepoint ∈ (connectedComponentOpen (I := I) (X.obj i).basepoint :
            Set (X.obj i).M)))).target n := by
  intro n y hy
  let U : TopologicalSpace.Opens (X.obj (f n)).M :=
    connectedComponentOpen (I := I) (X.obj (f n)).basepoint
  have hyU : y ∈ (U : Set (X.obj (f n)).M) := by
    apply Geometry.Metric.edistOf_ball_subset_connCompOpen
      (I := I) (X.obj (f n)).metric (X.obj (f n)).basepoint (max (r n) 0 + 1)
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (by linarith [le_max_left (r n) 0]))
  let y' : (X.connectedComponent.obj (f n)).M := ⟨y, hyU⟩
  have hy' : y' ∈ riemannianClosedBallOf
      (X.connectedComponent.obj (f n)).metric
      (X.connectedComponent.obj (f n)).basepoint (r n) := by
    exact (Set.ext_iff.mp ((X.obj (f n)).connectedComponent_closedBall (r n)) y').mpr hy
  have hyt : y' ∈ F.target n := hcapture n hy'
  rw [PointedRiemannianConvergenceMaps.liftTargetOpen_target
    (U := fun i => connectedComponentOpen (I := I) (X.obj i).basepoint)
    (hp := fun i => (mem_connectedComponent :
      (X.obj i).basepoint ∈ (connectedComponentOpen (I := I) (X.obj i).basepoint :
        Set (X.obj i).M))) F n]
  exact ⟨y', hyt, rfl⟩

end DifferentialGeometry.CheegerGromovCompactness

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/Restriction.lean ======
