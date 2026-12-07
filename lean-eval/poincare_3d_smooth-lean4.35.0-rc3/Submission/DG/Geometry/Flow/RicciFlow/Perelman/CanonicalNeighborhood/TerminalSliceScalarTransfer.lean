-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/NoncollapseLocalization.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalSliceScalarTransfer.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.CheegerGromovTaylor.Pullback.CompleteMetricExtension
import Submission.DG.Geometry.Comparison.DistanceHessianLocal
import Submission.DG.Geometry.Measure.MetricComparison
import Submission.DG.Geometry.Metric.Distance.Ball
import Submission.DG.Analysis.Integration.Measure.Family.Metric
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Parabolic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Predicates
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RecenteredSourceInputs
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RecenteredScalarBoundReduction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedWitnessTransport
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ScalarComparison
import Submission.DG.Geometry.Metric.Convergence.Scalar
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Estimate.QuadraticForm
import Submission.DG.Geometry.Metric.Convergence.Metric.UniformEquivalence
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Metric.Canonical.ReferenceChange

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/NoncollapseLocalization.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

theorem MetricFiberData.hom_inner_congr_of_inner_eq {V W : Type*}
    [AddCommGroup V] [Module Real V]
    [FiniteDimensional Real V]
    [AddCommGroup W] [Module Real W]
    [FiniteDimensional Real W]
    (DV DV' : MetricFiberData V) (DW DW' : MetricFiberData W)
    (hV : ∀ v w : V, DV.inner v w = DV'.inner v w)
    (hW : ∀ v w : W, DW.inner v w = DW'.inner v w) (A B : V →ₗ[Real] W) :
    (MetricFiberData.hom DV DW).inner A B = (MetricFiberData.hom DV' DW').inner A B := by
  simpa using MetricFiberData.hom_inner_congr DV' DW' DV DW
    (LinearEquiv.refl Real V) (LinearEquiv.refl Real W)
    (fun v w => by simpa using hV v w) (fun v w => by simpa using hW v w) A B

theorem MetricFiberData.homCLM_inner_congr_of_inner_eq {V W : Type*}
    [AddCommGroup V] [Module Real V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul Real V] [T2Space V] [FiniteDimensional Real V]
    [AddCommGroup W] [Module Real W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul Real W] [FiniteDimensional Real W]
    (DV DV' : MetricFiberData V) (DW DW' : MetricFiberData W)
    (hV : ∀ v w : V, DV.inner v w = DV'.inner v w)
    (hW : ∀ v w : W, DW.inner v w = DW'.inner v w) (A B : V →L[Real] W) :
    (MetricFiberData.homCLM DV DW).inner A B =
      (MetricFiberData.homCLM DV' DW').inner A B := by
  rw [MetricFiberData.homCLM, MetricFiberData.homCLM, MetricFiberData.pullback_inner,
    MetricFiberData.pullback_inner]
  exact MetricFiberData.hom_inner_congr_of_inner_eq DV DV' DW DW' hV hW _ _

end DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

omit [T2Space M] in
theorem inner0S_eq_of_inner_eq (g h : SmoothRiemannianMetric I M) (x : M)
    (hgh : ∀ v w : TangentSpace I x, g.inner x v w = h.inner x v w) :
    ∀ (s : Nat) (A B : Tensor0SSpace s I x), inner0S (I := I) g x s A B =
      inner0S (I := I) h x s A B := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro A B
    rcases s with _ | _ | s
    · exact rfl
    · change cotangentInner (I := I) g x A B = cotangentInner (I := I) h x A B
      have hsharp : (tangentMetricData (I := I) g x).metric.sharp =
          (tangentMetricData (I := I) h x).metric.sharp := by
        have hflat : (tangentMetricData (I := I) g x).metric.flat =
            (tangentMetricData (I := I) h x).metric.flat := by
          refine LinearEquiv.ext fun v => LinearMap.ext fun w => ?_
          rw [← MetricFiberData.inner_apply, ← MetricFiberData.inner_apply,
            TangentMetricData.inner_eq (tangentMetricData (I := I) g x) v w,
            TangentMetricData.inner_eq (tangentMetricData (I := I) h x) v w]
          exact hgh v w
        rw [MetricFiberData.sharp, MetricFiberData.sharp, hflat]
      rw [cotangentInner, cotangentInner, cotangentSharpLinear, cotangentSharpLinear, hsharp]
      exact hgh _ _
    · have hD : ∀ (P Q : Tensor0SSpace (s + 1) I x),
          (tensor0SMetricData (I := I) g x (s + 1)).inner P Q =
            (tensor0SMetricData (I := I) h x (s + 1)).inner P Q :=
        ih (s + 1) (by omega)
      have hDt : ∀ (P Q : TangentSpace I x),
          (tangentMetricData (I := I) g x).metric.inner P Q =
            (tangentMetricData (I := I) h x).metric.inner P Q := by
        intro P Q
        rw [TangentMetricData.inner_eq (tangentMetricData (I := I) g x) P Q,
          TangentMetricData.inner_eq (tangentMetricData (I := I) h x) P Q]
        exact hgh P Q
      simp only [inner0S, tensor0SMetricData, tensor0SMetricStep, MetricFiberData.pullback_inner]
      exact MetricFiberData.homCLM_inner_congr_of_inner_eq _ _ _ _ hDt hD _ _

variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}

theorem rmNormSq_eq_of_metric_eventuallyEq (S S' : SolutionOn (I := I) (M := M) D)
    {s : Real} {x : M}
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      (S.base.metric s).inner y v w = (S'.base.metric s).inner y v w) :
    FlowMetricBall.rmNormSq S' s x = FlowMetricBall.rmNormSq S s x := by
  have hx : ∀ v w : TangentSpace I x,
      (S.base.metric s).inner x v w = (S'.base.metric s).inner x v w := hmetric.self_of_nhds
  have hrm : S.base.rm04 s x = S'.base.rm04 s x := by
    simpa only [SolutionFamily.rm04, Geometry.Curvature.metricRm04_apply] using
      Geometry.Curvature.metricRm04At_eq_of_metric_eventuallyEq (S.base.metric s)
        (S'.base.metric s) x hmetric
  simp only [FlowMetricBall.rmNormSq, Tensor0SBundle.normSq0S_eq_inner, ← hrm]
  exact inner0S_eq_of_inner_eq (S'.base.metric s) (S.base.metric s) x
    (fun v w => (hx v w).symm) 4 _ _

end DifferentialGeometry.PDE.RicciFlow.Perelman

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional Real E] [T2Space M] [SigmaCompactSpace M] in
theorem riemannianBallOf_eq_of_eqOn_closedBall (g g' : SmoothRiemannianMetric I M)
    {W : Set M} {p : M} {R : Real}
    (hW : riemannianClosedBallOf (I := I) g p R ⊆ W)
    (heq : ∀ z ∈ W, ∀ v w : TangentSpace I z, g'.inner z v w = g.inner z v w)
    (hle : ∀ (z : M) (v : TangentSpace I z), g.inner z v v ≤ g'.inner z v v) :
    riemannianBallOf (I := I) g' p R = riemannianBallOf (I := I) g p R := by
  have heq' : ∀ z ∈ W, g'.inner z = g.inner z := fun z hz => by
    ext v w
    exact heq z hz v w
  refine Set.Subset.antisymm ?_ ?_
  · intro y hy
    exact lt_of_le_of_lt (edistOf_mono (I := I) g g' (fun z v => hle z v) p y) hy
  · intro y hy
    have hy' : riemannianEDistOf (I := I) g p y < ENNReal.ofReal R := hy
    have h := riemannianEDistOf_eq_of_eqOn_ball (I := I) g g' hW heq' hle hy'
    simpa [riemannianBallOf, h] using hy

theorem riemannianVolumeMeasure_congr_of_inner_eqOn (g g' : SmoothRiemannianMetric I M)
    {K : Set M} (hK : MeasurableSet K)
    (heq : ∀ x ∈ K, ∀ v w : TangentSpace I x, g'.inner x v w = g.inner x v w) :
    riemannianVolumeMeasure (I := I) (M := M) g' K =
      riemannianVolumeMeasure (I := I) (M := M) g K := by
  refine le_antisymm ?_ ?_
  · have h := Geometry.Measure.riemannianVolumeMeasure_apply_le_of_inner_le
      (I := I) (M := M) g g' (C := 1) one_pos hK fun x hx v => by
        rw [heq x hx v v, one_mul]
    simpa only [one_pow, Real.sqrt_one, ENNReal.ofReal_one, one_mul] using h
  · have h := Geometry.Measure.riemannianVolumeMeasure_apply_le_of_inner_le
      (I := I) (M := M) g' g (C := 1) one_pos hK fun x hx v => by
        rw [← heq x hx v v, one_mul]
    simpa only [one_pow, Real.sqrt_one, ENNReal.ofReal_one, one_mul] using h

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem isOpen_riemannianBallOf (g : SmoothRiemannianMetric I M) (p : M) (r : Real) :
    IsOpen (riemannianBallOf (I := I) g p r) := by
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have : RegularSpace M := inferInstance
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  have hcont : Continuous (fun y : M => riemannianEDistOf (I := I) g p y) :=
    continuous_const.edist continuous_id
  exact isOpen_lt hcont continuous_const

omit [FiniteDimensional Real E] [T2Space M] [SigmaCompactSpace M] in
theorem riemannianBallOf_subset_of_inner_le (g g' : SmoothRiemannianMetric I M)
    (hle : ∀ (z : M) (v : TangentSpace I z), g'.inner z v v ≤ g.inner z v v)
    (p : M) (r : Real) :
    riemannianBallOf (I := I) g p r ⊆ riemannianBallOf (I := I) g' p r :=
  fun y hy =>
    lt_of_le_of_lt (edistOf_mono (I := I) g' g (fun z v => hle z v) p y) hy

end DifferentialGeometry

namespace DifferentialGeometry
namespace PDE
namespace RicciFlow
namespace Surgery

open DifferentialGeometry.PDE.RicciFlow.Perelman

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [T2Space M] [SigmaCompactSpace M]
variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem FlowMetricBall.setAt_eq_of_eqOn_closedBall (S S' : SolutionOn (I := I) (M := M) D)
    {t : D.FlowTime} (B : FlowMetricBall S t) (B' : FlowMetricBall S' t)
    (hcenter : B'.center = B.center) (hradius : B'.radius = B.radius) {s : Real} {W : Set M}
    (hW : riemannianClosedBallOf (I := I) (S.base.metric s) B.center B.radius ⊆ W)
    (heq : ∀ z ∈ W, ∀ v w : TangentSpace I z,
      (S'.base.metric s).inner z v w = (S.base.metric s).inner z v w)
    (hle : ∀ (z : M) (v : TangentSpace I z),
      (S.base.metric s).inner z v v ≤ (S'.base.metric s).inner z v v) :
    B'.setAt s = B.setAt s := by
  simpa only [FlowMetricBall.setAt, riemannianBallOf, hcenter, hradius] using
    riemannianBallOf_eq_of_eqOn_closedBall (I := I) (S.base.metric s) (S'.base.metric s)
      hW heq hle

theorem FlowMetricBall.volume_eq_of_inner_eqOn (S S' : SolutionOn (I := I) (M := M) D)
    {t : D.FlowTime} (B : FlowMetricBall S t) (B' : FlowMetricBall S' t)
    (hset : B'.set = B.set) (hmeas : MeasurableSet B.set)
    (heq : ∀ x ∈ B.set, ∀ v w : TangentSpace I x,
      (S'.base.metric (t : Real)).inner x v w = (S.base.metric (t : Real)).inner x v w) :
    B'.volume = B.volume := by
  unfold FlowMetricBall.volume
  rw [volumeMeasureOn_eq_metric, volumeMeasureOn_eq_metric, hset]
  exact riemannianVolumeMeasure_congr_of_inner_eqOn (I := I) (M := M)
    (S.base.metric (t : Real)) (S'.base.metric (t : Real)) hmeas heq

theorem FlowMetricBall.volume_le_of_metric_agreesOn (S S' : SolutionOn (I := I) (M := M) D)
    {t : D.FlowTime} (B : FlowMetricBall S t) (B' : FlowMetricBall S' t)
    (hsubset : B.set ⊆ B'.set)
    (heq : ∀ x ∈ B.set, ∀ v w : TangentSpace I x,
      (S'.base.metric (t : Real)).inner x v w = (S.base.metric (t : Real)).inner x v w) :
    B.volume ≤ B'.volume := by
  have hmeas : MeasurableSet B.set := by
    have hopen : IsOpen (riemannianBallOf (I := I) (S.base.metric (t : Real)) B.center
        B.radius) := isOpen_riemannianBallOf (I := I) (S.base.metric (t : Real)) B.center
      B.radius
    simpa only [FlowMetricBall.set, FlowMetricBall.setAt, riemannianBallOf] using
      hopen.measurableSet
  have hvol_eq : riemannianVolumeMeasure (I := I) (M := M) (S.base.metric (t : Real)) B.set =
      riemannianVolumeMeasure (I := I) (M := M) (S'.base.metric (t : Real)) B.set := by
    rw [← riemannianVolumeMeasure_congr_of_inner_eqOn (I := I) (M := M)
      (S.base.metric (t : Real)) (S'.base.metric (t : Real)) hmeas heq]
  have hmono : riemannianVolumeMeasure (I := I) (M := M) (S'.base.metric (t : Real)) B.set ≤
      riemannianVolumeMeasure (I := I) (M := M) (S'.base.metric (t : Real)) B'.set :=
    MeasureTheory.measure_mono (by simpa only [FlowMetricBall.set] using hsubset)
  unfold FlowMetricBall.volume
  rw [volumeMeasureOn_eq_metric, volumeMeasureOn_eq_metric]
  exact hvol_eq.le.trans hmono

omit [SigmaCompactSpace M] in
theorem isRmControlled_of_setAt_subset_of_rmNormSq_eq
    (S S' : SolutionOn (I := I) (M := M) D) {t : D.FlowTime}
    (B : FlowMetricBall S t) (B' : FlowMetricBall S' t)
    (hradius : B'.radius = B.radius) (hB : B.IsRmControlled)
    (hset : ∀ s ∈ Set.Icc ((t : Real) - B.radius ^ 2) (t : Real), B'.setAt s ⊆ B.setAt s)
    (hnorm : ∀ s ∈ Set.Icc ((t : Real) - B.radius ^ 2) (t : Real), ∀ x ∈ B'.setAt s,
      FlowMetricBall.rmNormSq S' s x = FlowMetricBall.rmNormSq S s x) :
    B'.IsRmControlled := by
  refine ⟨?_, ?_⟩
  · simpa only [hradius] using hB.1
  · intro s hs x hx
    have hs' : s ∈ Set.Icc ((t : Real) - B.radius ^ 2) (t : Real) := by
      simpa only [hradius] using hs
    rw [hradius, hnorm s hs' x hx]
    exact hB.2 s hs' x (hset s hs' hx)

theorem isKappaNoncollapsed_of_volume_le (S S' : SolutionOn (I := I) (M := M) D)
    {t : D.FlowTime} (B : FlowMetricBall S t) (B' : FlowMetricBall S' t) {kappa : Real}
    (hradius : B'.radius = B.radius) (hvol : B.volume ≤ B'.volume)
    (h : B.IsKappaNoncollapsed kappa) : B'.IsKappaNoncollapsed kappa := by
  obtain ⟨hk, hle⟩ := h
  refine ⟨hk, ?_⟩
  rw [hradius]
  exact hle.trans hvol

def surgeryRegionAgreesOnParabolicBalls (S S' : SolutionOn (I := I) (M := M) D)
    (rho : Real) : Prop :=
  ∀ (t : D.FlowTime) (B' : FlowMetricBall S' t), B'.radius ≤ rho →
    ∀ s ∈ Set.Icc ((t : Real) - B'.radius ^ 2) (t : Real),
      ∃ U : Set M, IsOpen U ∧ B'.setAt s ⊆ U ∧
        ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (S'.base.metric s).inner x v w = (S.base.metric s).inner x v w

def metricDomination (S S' : SolutionOn (I := I) (M := M) D) (rho : Real) : Prop :=
  ∀ (t : D.FlowTime) (r : Real), 0 < r → r ≤ rho →
    ∀ s ∈ Set.Icc ((t : Real) - r ^ 2) (t : Real), ∀ x (v : TangentSpace I x),
      (S'.base.metric s).inner x v v ≤ (S.base.metric s).inner x v v

def isSurgeryNoncollapsingStep (S S' : SolutionOn (I := I) (M := M) D) (rho : Real) : Prop :=
  metricDomination S S' rho ∧ surgeryRegionAgreesOnParabolicBalls S S' rho

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem isSurgeryNoncollapsingStep.metricDomination {S S' : SolutionOn (I := I) (M := M) D}
    {rho : Real} (h : isSurgeryNoncollapsingStep S S' rho) : metricDomination S S' rho :=
  h.1

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem isSurgeryNoncollapsingStep.agrees {S S' : SolutionOn (I := I) (M := M) D}
    {rho : Real} (h : isSurgeryNoncollapsingStep S S' rho) :
    surgeryRegionAgreesOnParabolicBalls S S' rho :=
  h.2

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem isSurgeryNoncollapsingStep_mono {S S' : SolutionOn (I := I) (M := M) D} {rho rho' : Real}
    (h : rho ≤ rho') (hstep : isSurgeryNoncollapsingStep S S' rho') :
    isSurgeryNoncollapsingStep S S' rho :=
  ⟨fun t r hr hrle => hstep.1 t r hr (le_trans hrle h),
    fun t B' hr => hstep.2 t B' (le_trans hr h)⟩

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem surgeryRegionAgreesOnParabolicBalls_self (S : SolutionOn (I := I) (M := M) D)
    (rho : Real) : surgeryRegionAgreesOnParabolicBalls S S rho :=
  fun _ _ _ _ _ => ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun _ _ _ _ => rfl⟩

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem metricDomination_self (S : SolutionOn (I := I) (M := M) D) (rho : Real) :
    metricDomination S S rho :=
  fun _ _ _ _ _ _ _ _ => le_rfl

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem isSurgeryNoncollapsingStep_self (S : SolutionOn (I := I) (M := M) D) (rho : Real) :
    isSurgeryNoncollapsingStep S S rho :=
  ⟨metricDomination_self S rho, surgeryRegionAgreesOnParabolicBalls_self S rho⟩

theorem kappaNoncollapsedBelowScale_of_surgeryRegionAgreesOnParabolicBalls
    (S S' : SolutionOn (I := I) (M := M) D) (kappa rho : Real)
    (h : KappaNoncollapsedBelowScale S kappa rho)
    (hle : ∀ (t : D.FlowTime) (r : Real), 0 < r → r ≤ rho →
      ∀ s ∈ Set.Icc ((t : Real) - r ^ 2) (t : Real), ∀ x (v : TangentSpace I x),
        (S'.base.metric s).inner x v v ≤ (S.base.metric s).inner x v v)
    (havoid : surgeryRegionAgreesOnParabolicBalls S S' rho) :
    KappaNoncollapsedBelowScale S' kappa rho := by
  refine ⟨h.1, fun t B' hr hB' => ?_⟩
  let B : FlowMetricBall S t := ⟨B'.center, B'.radius, B'.radius_pos⟩
  have hradius : B'.radius = B.radius := rfl
  have hsubset : ∀ s ∈ Set.Icc ((t : Real) - B'.radius ^ 2) (t : Real),
      B.setAt s ⊆ B'.setAt s := by
    intro s hs x hx
    have hmono : riemannianEDistOf (I := I) (S'.base.metric s) B.center x ≤
        riemannianEDistOf (I := I) (S.base.metric s) B.center x :=
      edistOf_mono (I := I) (S'.base.metric s) (S.base.metric s)
        (fun z v => hle t B'.radius B'.radius_pos hr s hs z v) B.center x
    exact lt_of_le_of_lt hmono hx
  have hnorm : ∀ s ∈ Set.Icc ((t : Real) - B'.radius ^ 2) (t : Real),
      ∀ x ∈ B.setAt s, FlowMetricBall.rmNormSq S s x = FlowMetricBall.rmNormSq S' s x := by
    intro s hs x hx
    obtain ⟨U, hUopen, hball, hagree⟩ := havoid t B' hr s hs
    have hxU : x ∈ U := hball (hsubset s hs hx)
    have hmetric : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
        (S.base.metric s).inner y v w = (S'.base.metric s).inner y v w := by
      filter_upwards [hUopen.mem_nhds hxU] with y hy v w
      exact (hagree y hy v w).symm
    exact (rmNormSq_eq_of_metric_eventuallyEq (S := S) (S' := S') hmetric).symm
  have hB : B.IsRmControlled :=
    isRmControlled_of_setAt_subset_of_rmNormSq_eq (S := S') (S' := S) B' B hradius hB'
      hsubset hnorm
  have hvol : B.volume ≤ B'.volume := by
    have hagree : ∀ x ∈ B.set, ∀ v w : TangentSpace I x,
        (S'.base.metric (t : Real)).inner x v w = (S.base.metric (t : Real)).inner x v w := by
      intro x hx v w
      obtain ⟨U, _hUopen, hball, hagree⟩ := havoid t B' hr (t : Real)
        ⟨by linarith [sq_nonneg B.radius], le_rfl⟩
      exact hagree x (hball (by
        simpa only [hradius] using hsubset (t : Real)
          ⟨by linarith [sq_nonneg B.radius], le_rfl⟩ hx)) v w
    exact FlowMetricBall.volume_le_of_metric_agreesOn (S := S) (S' := S') B B'
      (hsubset (t : Real) ⟨by linarith [sq_nonneg B.radius], le_rfl⟩) hagree
  exact isKappaNoncollapsed_of_volume_le (S := S) (S' := S') B B' hradius hvol
    (h.2 t B hr hB)

theorem kappaNoncollapsedBelowScale_of_isSurgeryNoncollapsingStep
    (S S' : SolutionOn (I := I) (M := M) D) (kappa rho : Real)
    (h : KappaNoncollapsedBelowScale S kappa rho)
    (hstep : isSurgeryNoncollapsingStep S S' rho) :
    KappaNoncollapsedBelowScale S' kappa rho :=
  kappaNoncollapsedBelowScale_of_surgeryRegionAgreesOnParabolicBalls S S' kappa rho h
    hstep.1 hstep.2

theorem spatiallyKappaNoncollapsedBelowScale_of_surgeryRegionAgreesOnParabolicBalls
    (S S' : SolutionOn (I := I) (M := M) D) (kappa rho : Real)
    (h : SpatiallyKappaNoncollapsedBelowScale S kappa rho)
    (hle : ∀ (t : D.FlowTime) (r : Real), 0 < r → r ≤ rho →
      ∀ s ∈ Set.Icc ((t : Real) - r ^ 2) (t : Real), ∀ x (v : TangentSpace I x),
        (S'.base.metric s).inner x v v ≤ (S.base.metric s).inner x v v)
    (havoid : surgeryRegionAgreesOnParabolicBalls S S' rho) :
    SpatiallyKappaNoncollapsedBelowScale S' kappa rho := by
  refine ⟨h.1, fun t B' hr hspat' => ?_⟩
  let B : FlowMetricBall S t := ⟨B'.center, B'.radius, B'.radius_pos⟩
  have hradius : B'.radius = B.radius := rfl
  have htime : (t : Real) ∈ Set.Icc ((t : Real) - B'.radius ^ 2) (t : Real) :=
    ⟨by linarith [sq_nonneg B'.radius], le_rfl⟩
  have hsubset : B.set ⊆ B'.set := by
    intro x hx
    have hmono : riemannianEDistOf (I := I) (S'.base.metric (t : Real)) B.center x ≤
        riemannianEDistOf (I := I) (S.base.metric (t : Real)) B.center x :=
      edistOf_mono (I := I) (S'.base.metric (t : Real)) (S.base.metric (t : Real))
        (fun z v => hle t B'.radius B'.radius_pos hr (t : Real) htime z v) B.center x
    exact lt_of_le_of_lt hmono hx
  have hagree : ∀ x ∈ B.set, ∀ v w : TangentSpace I x,
      (S'.base.metric (t : Real)).inner x v w = (S.base.metric (t : Real)).inner x v w := by
    intro x hx v w
    obtain ⟨U, _hUopen, hball, hagree⟩ := havoid t B' hr (t : Real) htime
    exact hagree x (hball (hsubset hx)) v w
  have hspat : B.IsSpatiallyRmControlled := by
    intro x hx
    obtain ⟨U, hUopen, hball, hagreeU⟩ := havoid t B' hr (t : Real) htime
    have hxU : x ∈ U := hball (hsubset hx)
    have hmetric : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
        (S.base.metric (t : Real)).inner y v w = (S'.base.metric (t : Real)).inner y v w := by
      filter_upwards [hUopen.mem_nhds hxU] with y hy v w
      exact (hagreeU y hy v w).symm
    have hnorm : FlowMetricBall.rmNormSq S' (t : Real) x = FlowMetricBall.rmNormSq S (t : Real) x :=
      rmNormSq_eq_of_metric_eventuallyEq (S := S) (S' := S') hmetric
    have hb := hspat' x (hsubset hx)
    rw [← hradius, ← hnorm]
    exact hb
  exact isKappaNoncollapsed_of_volume_le (S := S) (S' := S') B B' hradius
    (FlowMetricBall.volume_le_of_metric_agreesOn (S := S) (S' := S') B B' hsubset hagree)
    (h.2 t B hr hspat)

theorem spatiallyKappaNoncollapsedBelowScale_of_isSurgeryNoncollapsingStep
    (S S' : SolutionOn (I := I) (M := M) D) (kappa rho : Real)
    (h : SpatiallyKappaNoncollapsedBelowScale S kappa rho)
    (hstep : isSurgeryNoncollapsingStep S S' rho) :
    SpatiallyKappaNoncollapsedBelowScale S' kappa rho :=
  spatiallyKappaNoncollapsedBelowScale_of_surgeryRegionAgreesOnParabolicBalls S S' kappa rho h
    hstep.1 hstep.2

theorem noLocalCollapsing_of_isSurgeryNoncollapsingStep
    (S S' : SolutionOn (I := I) (M := M) D) (rho : Real)
    (h : NoLocalCollapsing S rho) (hstep : isSurgeryNoncollapsingStep S S' rho) :
    NoLocalCollapsing S' rho := by
  obtain ⟨kappa, hkappa, hbelow⟩ := h
  exact ⟨kappa, hkappa,
    kappaNoncollapsedBelowScale_of_isSurgeryNoncollapsingStep S S' kappa rho hbelow hstep⟩

theorem spatialNoLocalCollapsing_of_isSurgeryNoncollapsingStep
    (S S' : SolutionOn (I := I) (M := M) D) (rho : Real)
    (h : SpatialNoLocalCollapsing S rho) (hstep : isSurgeryNoncollapsingStep S S' rho) :
    SpatialNoLocalCollapsing S' rho := by
  obtain ⟨kappa, hkappa, hbelow⟩ := h
  exact ⟨kappa, hkappa,
    spatiallyKappaNoncollapsedBelowScale_of_isSurgeryNoncollapsingStep S S' kappa rho hbelow hstep⟩

end Surgery
end RicciFlow
end PDE
end DifferentialGeometry

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.PDE.RicciFlow.Surgery

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [T2Space M] [SigmaCompactSpace M]
variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}

theorem recenteredSource_inputs_of_isSurgeryNoncollapsingStep
    (S S' : SolutionOn (I := I) (M := M) D)
    {Hd s B eps kappa rho : Real} (hB : 2 < B)
    (hs : s ∈ Set.Icc (-Hd) 0)
    (hwindow : Set.Icc (-Hd) 0 ⊆ D.carrier)
    {Phi : Real → Real}
    (hpinch : DifferentialGeometry.PDE.RicciFlow.Perelman.PhiAlmostNonnegative
      (I := I) (M := M) S' (Set.Icc (-Hd) 0) Phi)
    (hnc : DifferentialGeometry.PDE.RicciFlow.Perelman.SpatiallyKappaNoncollapsedBelowScale
      (I := I) S kappa rho)
    (hstep : isSurgeryNoncollapsingStep S S' rho)
    (hgood : ∀ (x : M) (t : Real), t ∈ Set.Icc (-Hd) 0 →
      2 ≤ S'.scalar t x → IsGoodPoint.{u, uE, uH} (I := I) eps kappa S' x t)
    {w : M} (hw : S'.scalar s w = B) :
    let hBpos : 0 < B := lt_trans (by norm_num : (0 : Real) < 2) hB
    let SR := DifferentialGeometry.PDE.RicciFlow.parabolicSolution S' s B hBpos (hwindow hs)
    SR.scalar 0 w = 1 ∧
      IsGoodPoint.{u, uE, uH} (I := I) eps kappa SR w 0 ∧
      Set.Icc (-(B * (Hd + s))) 0 ⊆
        (DifferentialGeometry.PDE.RicciFlow.parabolicInterval D s B (hwindow hs)).carrier ∧
      (∀ (x : M) (u : Real), u ∈ Set.Icc (-(B * (Hd + s))) 0 →
        2 ≤ SR.scalar u x → IsGoodPoint.{u, uE, uH} (I := I) eps kappa SR x u) ∧
      DifferentialGeometry.PDE.RicciFlow.Perelman.PhiAlmostNonnegative (I := I) (M := M) SR
        (Set.Icc (-(B * (Hd + s))) 0)
        (DifferentialGeometry.PDE.RicciFlow.Perelman.rescalePinchingFunction B Phi) ∧
      DifferentialGeometry.PDE.RicciFlow.Perelman.SpatiallyKappaNoncollapsedBelowScale
        (I := I) SR kappa (Real.sqrt B * rho) :=
  recenteredSource_inputs S' hB hs hwindow hpinch
    (spatiallyKappaNoncollapsedBelowScale_of_isSurgeryNoncollapsingStep S S' kappa rho hnc hstep)
    hgood hw

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/NoncollapseLocalization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalSliceScalarTransfer.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

section SliceBridge

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold I3 ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance sliceBridgeSourceC1 : IsManifold I3 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

private local instance sliceBridgeLimitC1 : IsManifold I3 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

omit [SigmaCompactSpace M] in
theorem metricDerivNorm_zero_le_of_equiv_pointwise
    (gk g₀ : SmoothRiemannianMetric I3 M) {C : ℝ} (hCge : 1 ≤ C) {y : M}
    (hbounds : ∀ v : TangentSpace I3 y,
      C⁻¹ * g₀.inner y v v ≤ gk.inner y v v ∧ gk.inner y v v ≤ C * g₀.inner y v v) :
    metricDerivNorm (I := I3) 0 gk g₀ g₀ y ≤
      4 * (Module.finrank ℝ (TangentSpace I3 y) : ℝ) * (C - 1) := by
  classical
  set nE : ℕ := Module.finrank ℝ (TangentSpace I3 y) with hnE
  obtain ⟨basis, hON⟩ := Tensor0SBundle.exists_orthonormal_basis (I := I3) g₀ y
  have hinv : Tensor0SBundle.MetricInverseInBasis (I := I3) g₀ y basis
      (Tensor0SBundle.identityInvMetric
        (Idx := Fin (Module.finrank ℝ (TangentSpace I3 y)))) := by
    have h := Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I3) g₀ basis hON
    intro i j
    simpa [Tensor0SBundle.identityInvMetric, Tensor0SBundle.diagonalInvMetric] using h i j
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hCge
  have hq : ∀ v : TangentSpace I3 y,
      |gk.inner y v v - g₀.inner y v v| ≤ (C - 1) * g₀.inner y v v := by
    intro v
    have hgnn : 0 ≤ g₀.inner y v v := metric_inner_self_nonneg (I := I3) g₀ y v
    obtain ⟨hlow, hhigh⟩ := hbounds v
    have hCC : C⁻¹ * C = 1 := inv_mul_cancel₀ (ne_of_gt hCpos)
    have hinvnn : 0 ≤ C⁻¹ * g₀.inner y v v :=
      mul_nonneg (le_of_lt (inv_pos.mpr hCpos)) hgnn
    rw [abs_le]
    constructor <;> nlinarith [hlow, hhigh, hgnn, hCC, hinvnn, hCge,
      mul_nonneg hgnn hgnn]
  have hcomp := metricDifference_comp_le (I := I3) gk g₀ hCge y basis hON hq
  have hnsq : Tensor0SBundle.normSq0S (I := I3) g₀ y 2
        (metricDiffCovDerivAt (I := I3) 0 gk g₀ g₀ y) ≤
      (nE : ℝ) ^ 2 * (4 * (C - 1)) ^ 2 := by
    rw [Tensor0SBundle.normSq0S_identity_eq_sum_sq (I := I3) g₀ y 2 basis hinv _]
    have hterm : ∀ slots : Fin 2 → Fin nE,
        (Tensor0SBundle.component0S (I := I3) basis
          (metricDiffCovDerivAt (I := I3) 0 gk g₀ g₀ y) slots) ^ 2
          ≤ (4 * (C - 1)) ^ 2 := by
      intro slots
      have heq : Tensor0SBundle.component0S (I := I3) basis
            (metricDiffCovDerivAt (I := I3) 0 gk g₀ g₀ y) slots
          = gk.inner y (basis (slots 0)) (basis (slots 1))
            - g₀.inner y (basis (slots 0)) (basis (slots 1)) := by
        rw [Tensor0SBundle.component0S_apply]
        rw [show (fun a => basis (slots a))
            = vec2 (I := I3) (basis (slots 0)) (basis (slots 1)) from by
          funext a; fin_cases a <;> rfl]
        exact metricDiffCovDerivAt_zero_apply (I := I3) gk g₀ g₀ y _ _
      rw [heq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcomp (slots 0) (slots 1)) 2
    calc ∑ slots : Fin 2 → Fin nE,
            (Tensor0SBundle.component0S (I := I3) basis
              (metricDiffCovDerivAt (I := I3) 0 gk g₀ g₀ y) slots) ^ 2
        ≤ ∑ _slots : Fin 2 → Fin nE, (4 * (C - 1)) ^ 2 :=
          Finset.sum_le_sum (fun slots _ => hterm slots)
      _ = (nE : ℝ) ^ 2 * (4 * (C - 1)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hCnn : 0 ≤ C - 1 := by linarith
  rw [metricDerivNorm]
  have hbnn : 0 ≤ 4 * (nE : ℝ) * (C - 1) := by positivity
  calc Real.sqrt (Tensor0SBundle.normSq0S (I := I3) g₀ y 2
          (metricDiffCovDerivAt (I := I3) 0 gk g₀ g₀ y))
      ≤ Real.sqrt ((nE : ℝ) ^ 2 * (4 * (C - 1)) ^ 2) := Real.sqrt_le_sqrt hnsq
    _ = 4 * (nE : ℝ) * (C - 1) := by
        rw [show (nE : ℝ) ^ 2 * (4 * (C - 1)) ^ 2 = (4 * (nE : ℝ) * (C - 1)) ^ 2
          from by ring, Real.sqrt_sq hbnn]

theorem metricComparisonOn_scalar_sub_le_of_ball
    {g₀ : SmoothRiemannianMetric I3 N} (hg₀ : RiemannianMetricComplete g₀)
    {p : N} {R : ℝ} (hR : 0 < R)
    {order : ℕ} {eps : ℝ} (heps0 : 0 ≤ eps) (heps1 : eps < 1) (horder : 2 ≤ order)
    {h : ℝ → SmoothRiemannianMetric I3 N} {g : ℝ → SmoothRiemannianMetric I3 M}
    {F : PartialDiffeomorph I3 I3 N M ∞} {J : Set ℝ}
    (C : MetricComparisonOn h g F (riemannianClosedBallOf (I := I3) g₀ p R) J order eps)
    {s : ℝ} (hs : s ∈ J) {Kb delta : ℝ}
    (hdelta0 : 0 ≤ delta) (hdelta1 : delta ≤ 1)
    (hsmall : (Module.finrank ℝ ThreeSpace : ℝ) * delta ≤ 1 / 2)
    (hepsd : eps ≤ delta)
    (hlambda : 4 * (Module.finrank ℝ ThreeSpace : ℝ) * (witnessLambda eps - 1) ≤ delta)
    (hKb : ∀ y ∈ riemannianClosedBallOf (I := I3) g₀ p R, ∀ v : TangentSpace I3 y,
      |ricciTensor (I := I3) (h s) y v v| ≤ Kb * (h s).inner y v v) :
    ∀ xu : sourceOpen F, (xu : N) ∈ riemannianClosedBallOf (I := I3) g₀ p R →
      |metricScalarAt (I := I3) (g s) (F xu) - metricScalarAt (I := I3) (h s) (xu : N)| ≤
        (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * (864 + 2 * Kb) * delta := by
  let _ : SigmaCompactSpace (sourceOpen F) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I3 (sourceOpen F).isOpen)
  intro xu hxu
  have hxuK : xu ∈
      (Subtype.val ⁻¹' riemannianClosedBallOf (I := I3) g₀ p R : Set (sourceOpen F)) := hxu
  have hEq := C.metricUniformEquivalentOn heps0 heps1 hs
  have hcov1 := C.metricCovDerivOrderBoundOn g₀ hg₀ p hR hs (a := 1) le_rfl (by omega)
  have hcov2 := C.metricCovDerivOrderBoundOn g₀ hg₀ p hR hs (a := 2) (by omega) horder
  have hjet : ∀ a : ℕ, a ≤ 2 →
      metricDerivNorm (I := I3) a (witnessPullbackMetric F g s) (witnessModelMetric F h s)
        (witnessModelMetric F h s) xu ≤ delta := by
    intro a ha
    interval_cases a
    · have hzero := metricDerivNorm_zero_le_of_equiv_pointwise
        (witnessPullbackMetric F g s) (witnessModelMetric F h s) hEq.1
        (fun v => hEq.2 xu hxuK v)
      have hfin : (Module.finrank ℝ (TangentSpace I3 xu) : ℝ) =
          (Module.finrank ℝ ThreeSpace : ℝ) := rfl
      have hstep : metricDerivNorm (I := I3) 0 (witnessPullbackMetric F g s)
          (witnessModelMetric F h s) (witnessModelMetric F h s) xu ≤
          4 * (Module.finrank ℝ ThreeSpace : ℝ) * (witnessLambda eps - 1) := by
        simpa only [hfin] using hzero
      exact hstep.trans hlambda
    · rw [metricDerivNorm_succ_self_reference (I := I3)
        (A := witnessPullbackMetric F g s) (gRef := witnessModelMetric F h s) 0 xu]
      exact (hcov1 xu hxuK).trans hepsd
    · rw [metricDerivNorm_succ_self_reference (I := I3)
        (A := witnessPullbackMetric F g s) (gRef := witnessModelMetric F h s) 1 xu]
      exact (hcov2 xu hxuK).trans hepsd
  have hKbU : ∀ v : TangentSpace I3 xu,
      |ricciTensor (I := I3) (witnessModelMetric F h s) xu v v| ≤
        Kb * (witnessModelMetric F h s).inner xu v v := by
    intro v
    have hv : mfderiv I3 I3 (Subtype.val : sourceOpen F → N) xu v = v :=
      mfderiv_subtype_val_apply (I := I3) (sourceOpen F) xu v
    change |ricciTensor (I := I3) ((h s).restrictOpen (sourceOpen F)) xu v v| ≤
      Kb * ((h s).restrictOpen (sourceOpen F)).inner xu v v
    rw [DifferentialGeometry.CheegerGromovCompactness.ricciTensor_restrictOpen, SmoothRiemannianMetric.restrictOpen_inner, hv]
    exact hKb (xu : N) hxu v
  have hmain := metricScalar_difference_le_relative_two_jets (I := I3)
    (g := witnessModelMetric F h s) (h := witnessPullbackMetric F g s) xu
    hdelta0 hdelta1 hsmall hjet hKbU
  simp only [witnessPullbackMetric, witnessModelMetric, openPullbackMetric_scalar,
    metricScalarAt_restrictOpen] at hmain
  exact hmain

end SliceBridge

theorem ricci_quadratic_form_bound_of_slice_rm_bound
    {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold I3 ∞ N]
    [T2Space N]
    {D : RealTimeInterval} (S : SolutionOn (I := I3) (M := N) D) {t C : ℝ}
    (hC : ∀ x : N, FlowMetricBall.rmNormSq S t x ≤ C) :
    ∀ (y : N) (v : TangentSpace I3 y),
      |ricciTensor (I := I3) (S.base.metric t) y v v| ≤
        (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt C *
          (S.base.metric t).inner y v v := by
  intro y v
  exact ricci_quadratic_form_bound_of_solution_curvature_bound (I := I3) S y v
    (by simpa only [FlowMetricBall.rmNormSq] using hC y)

theorem terminal_slice_scalar_transfer {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    TerminalSliceScalarTransfer.{u} kappa sigma Phi := by
  refine ⟨1, one_pos, ?_⟩
  intro eps heps hle
  refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
  intro X L J B s hs K hK
  have hIcc : Set.Icc s s ⊆ J.carrier := by
    simpa only [Set.Icc_self, Set.singleton_subset_iff] using hs
  have hrs : RiemannianMetricComplete (I := I3) (B.solution.base.metric s) :=
    ⟨MetricComplete.complete { L.space with metric := B.solution.base.metric s }
      (B.complete s hs)⟩
  obtain ⟨C, hC⟩ := B.compact_time_bound s s le_rfl hIcc
  have hC' : ∀ x : L.space.M,
      FlowMetricBall.rmNormSq B.solution s x ≤ max C 0 := fun x =>
    (hC s (Set.left_mem_Icc.mpr le_rfl) x).trans (le_max_left _ _)
  set Kb : ℝ := (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt (max C 0) with hKbdef
  have hKb : ∀ (y : L.space.M) (v : TangentSpace I3 y),
      |ricciTensor (I := I3) (B.solution.base.metric s) y v v| ≤
        Kb * (B.solution.base.metric s).inner y v v := by
    intro y v
    rw [hKbdef]
    exact ricci_quadratic_form_bound_of_slice_rm_bound B.solution hC' y v
  set nR : ℝ := (Module.finrank ℝ ThreeSpace : ℝ) with hnR
  have hnR0 : 0 ≤ nR := Nat.cast_nonneg _
  set delta : ℝ := min 1 (min (1 / (2 * (nR + 1)))
    (1 / (4 * (nR ^ 2 * (864 + 2 * Kb) + 1)))) with hdeltadef
  have hdelta_pos : 0 < delta := by
    rw [hdeltadef]
    exact lt_min one_pos (lt_min (by positivity) (by positivity))
  have hdelta_le_one : delta ≤ 1 := by rw [hdeltadef]; exact min_le_left _ _
  have hsmall : nR * delta ≤ 1 / 2 := by
    have h1 : delta ≤ 1 / (2 * (nR + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : (0 : ℝ) < 2 * (nR + 1) := by positivity
    have hm := (le_div_iff₀ h2).mp h1
    nlinarith [hnR0, hdelta_pos.le]
  have hnum : nR ^ 2 * (864 + 2 * Kb) * delta ≤ 1 / 4 := by
    have h1 : delta ≤ 1 / (4 * (nR ^ 2 * (864 + 2 * Kb) + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (0 : ℝ) < 4 * (nR ^ 2 * (864 + 2 * Kb) + 1) := by positivity
    have hm := (le_div_iff₀ h2).mp h1
    have hpos : 0 ≤ nR ^ 2 * (864 + 2 * Kb) := by positivity
    nlinarith [hm, hpos]
  set eps' : ℝ := min 1 (min delta (delta / (8 * nR + 8))) with heps'def
  have heps'_pos : 0 < eps' := by
    rw [heps'def]
    exact lt_min one_pos (lt_min hdelta_pos (by positivity))
  have heps'_le_delta : eps' ≤ delta := (min_le_right _ _).trans (min_le_left _ _)
  have hdelta_le_half : delta ≤ 1 / 2 := by
    have h1 : delta ≤ 1 / (2 * (nR + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : (1 : ℝ) / (2 * (nR + 1)) ≤ 1 / 2 := by
      apply div_le_div_of_nonneg_left <;> linarith
    linarith
  have heps'_le_half : eps' ≤ 1 / 2 := heps'_le_delta.trans hdelta_le_half
  have heps'_lambda : 4 * nR * (witnessLambda eps' - 1) ≤ delta := by
    have hlam := witnessLambda_sub_one_le heps'_pos.le heps'_le_half
    have h1 : eps' ≤ delta / (8 * nR + 8) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (0 : ℝ) < 8 * nR + 8 := by positivity
    have hm := (le_div_iff₀ h2).mp h1
    nlinarith [hlam, hm, hnR0]
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (ι := ↥K)
    (fun p : ↥K => riemannianBallOf (I := I3) (B.solution.base.metric s) (p : L.space.M) 1)
    (fun p => isOpen_riemannianBallOf (I := I3) (B.solution.base.metric s) (p : L.space.M) 1)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by
      change riemannianEDistOf (I := I3) (B.solution.base.metric s) x x < ENNReal.ofReal 1
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr one_pos⟩)
  have hev : ∀ᶠ i in Filter.atTop, ∀ p ∈ t,
      riemannianClosedBallOf (I := I3) (B.solution.base.metric s) (p : L.space.M) 1 ⊆
          (L.maps.partialDiffeomorph (B.subseq i)).source ∧
        Nonempty (MetricComparisonOn (fun t => B.solution.base.metric t)
          (fun t => (X.term (L.subseq (B.subseq i))).S.base.metric t)
          (L.maps.partialDiffeomorph (B.subseq i))
          (riemannianClosedBallOf (I := I3) (B.solution.base.metric s) (p : L.space.M) 1)
          (Set.Icc s s) 2 eps') := by
    rw [Filter.eventually_all_finset]
    intro p _
    have hball : IsCompact (riemannianClosedBallOf (I := I3) (B.solution.base.metric s)
        (p : L.space.M) 1) :=
      RiemannianMetricComplete.closedEBall_isCompact hrs (p : L.space.M) 1
    filter_upwards [B.convergence (riemannianClosedBallOf (I := I3)
      (B.solution.base.metric s) (p : L.space.M) 1) hball s s le_rfl hIcc 2 eps'
      heps'_pos] with i hi
    exact ⟨hi.2.1, hi.2.2⟩
  filter_upwards [hev] with i hi
  intro y hy
  obtain ⟨p, hp, hyp⟩ := by
    simpa only [Set.mem_iUnion] using ht hy
  obtain ⟨hp_mem, hne⟩ := hi p hp
  have hyc : y ∈ riemannianClosedBallOf (I := I3) (B.solution.base.metric s)
      (p : L.space.M) 1 := by
    change riemannianEDistOf (I := I3) (B.solution.base.metric s) (p : L.space.M) y ≤
      ENNReal.ofReal 1
    exact le_of_lt hyp
  have hsrc : y ∈ (L.maps.partialDiffeomorph (B.subseq i)).source := hp_mem hyc
  obtain ⟨Cm⟩ := hne
  have hb := metricComparisonOn_scalar_sub_le_of_ball hrs (p := (p : L.space.M))
    (R := 1) one_pos (eps := eps') (heps0 := heps'_pos.le) (heps1 := by linarith)
    (horder := by norm_num) (order := 2) Cm (Set.left_mem_Icc.mpr le_rfl)
    (hdelta0 := hdelta_pos.le) (hdelta1 := hdelta_le_one) (hsmall := hsmall)
    (hepsd := heps'_le_delta) (hlambda := heps'_lambda)
    (hKb := fun y' _ v => hKb y' v) ⟨y, hsrc⟩ hyc
  rw [abs_sub_comm]
  exact hb.trans hnum

theorem uniform_moving_slice_propagation_of_recenteredSourceBound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsrc : RecenteredSourceBound.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ A D : ℝ, 0 ≤ D → ∃ C : ℝ,
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
          (J : RealTimeInterval) (B : BackwardExtension L J),
          ∀ s ∈ J.carrier, ∀ z y : L.space.M,
            B.solution.scalar s z ≤ A →
            metricDistance (B.solution.base.metric s) z y ≤ D →
              B.solution.scalar s y ≤ C :=
  uniform_moving_slice_propagation_of_recenteredSourceBound_and_scalarTransfer hsrc
    terminal_slice_scalar_transfer

theorem uniform_moving_slice_propagation_of_canonical_beyondRadius
    {kappa sigma c : ℝ} {Phi : ℝ → ℝ}
    (hsigma : 0 < sigma) (hPhi : AdmissiblePinchingFunction Phi) (hc : 0 < c)
    (hlocal : TerminalLocalPropagationBound.{u} kappa c)
    (hfar : RecenteredScalarBoundBeyondRadius.{u} kappa sigma Phi 1) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ A D : ℝ, 0 ≤ D → ∃ C : ℝ,
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
          (J : RealTimeInterval) (B : BackwardExtension L J),
          ∀ s ∈ J.carrier, ∀ z y : L.space.M,
            B.solution.scalar s z ≤ A →
            metricDistance (B.solution.base.metric s) z y ≤ D →
              B.solution.scalar s y ≤ C :=
  uniform_moving_slice_propagation_of_canonical_beyondRadius_and_scalarTransfer
    hsigma hPhi hc hlocal hfar terminal_slice_scalar_transfer

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalSliceScalarTransfer.lean ======
