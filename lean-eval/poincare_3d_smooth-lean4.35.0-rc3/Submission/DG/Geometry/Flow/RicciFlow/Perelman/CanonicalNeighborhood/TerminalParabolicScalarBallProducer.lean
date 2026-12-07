-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalParabolicRmBallAtBase.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalParabolicRmBallAtSameTime.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornBoundedCurvature.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalParabolicScalarBall.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalParabolicRmBallWindow.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalParabolicScalarBallProducer.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalSliceNoncollapse
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornStructure
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalParabolicBallNesting
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ScalarBoundAdditiveDistance
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornConstruction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.LocalPropagation
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RmNormFromEigenvalues
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BoundedAtDistanceFromRmBallBound
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalParabolicRmBallAtBase.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem exists_eventually_curvDerivNormSq_le_at_boundedDistance {kappa : ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} I3 kappa) :
    ∃ epsStar c C : ℝ, 0 < epsStar ∧ 0 < c ∧ 0 < C ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in Filter.atTop,
            ∀ t ∈ Set.Icc (-(c / 2)) 0, ∀ y : (X.term i).M,
              metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y
                ≤ c / Real.sqrt 2 →
              curvDerivNormSq (I := I3) 0 ((X.term i).S.base.metric t) y ≤ C := by
  obtain ⟨epsStar, c, C, hepsStar, hc, hC, hprop⟩ := local_propagation_of_modelBound hmod
  refine ⟨epsStar, c, (3 * C) ^ 2, hepsStar, hc, by positivity, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X
  have hscal : ∀ i, (X.term i).S.scalar 0 (X.term i).basepoint = 1 := by
    intro i
    simpa only [PointedFlowScalarAtBase, SolutionOn.scalar, SolutionFamily.scalar]
      using X.base_one i
  filter_upwards [hprop eps heps hle sigma hsigma Phi hPhi X,
    X.pinching_error_eventually hPhi (L0 := 2) (eta := 1) one_pos] with i hcyl hpinch
  intro t ht y hy
  have hL : 1 + |(X.term i).S.scalar 0 (X.term i).basepoint| = 2 := by rw [hscal i]; norm_num
  have hmem : (y, t) ∈ frozenBackwardCylinder (X.term i).S (X.term i).basepoint 0 c c
      (1 + |(X.term i).S.scalar 0 (X.term i).basepoint|) := by
    have : PreconnectedSpace (X.term i).M := (X.connected i).toPreconnectedSpace
    refine ⟨?_, ?_⟩
    · rw [hL]
      exact (ENNReal.le_ofReal_iff_toReal_le
        (riemannianEDistOf_ne_top (I := I3) ((X.term i).S.base.metric 0)
          (X.term i).basepoint y) (by positivity)).mpr hy
    · rw [hL]
      exact ⟨by linarith [ht.1, hc], ht.2⟩
  have hs : (0 : ℝ) ∈ Set.Icc (-(X.depth i / 2)) 0 :=
    ⟨by linarith [X.depth_pos i], le_rfl⟩
  obtain ⟨-, hrm⟩ := hcyl 0 hs (X.term i).basepoint
  have hbound := hrm y t hmem
  have heta : (Phi (4 * X.scale i * 2) + Phi 0) / X.scale i < 1 :=
    hpinch 2 ⟨by norm_num, le_rfl⟩
  have hrmle : Real.sqrt (FlowMetricBall.rmNormSq (X.term i).S t y) ≤ 3 * C := by
    refine le_trans hbound.2.2 ?_
    rw [hL]
    nlinarith [hC.le, heta]
  have hbridge : FlowMetricBall.rmNormSq (X.term i).S t y =
      curvDerivNormSq (I := I3) 0 ((X.term i).S.base.metric t) y := rfl
  rw [hbridge] at hrmle
  have h3 : Real.sqrt ((3 * C) ^ 2) = 3 * C := Real.sqrt_sq (by positivity)
  exact (Real.sqrt_le_sqrt_iff (by positivity : (0 : ℝ) ≤ (3 * C) ^ 2)).mp (by rw [h3]; exact hrmle)

theorem exists_eventually_scalar_le_at_boundedDistance {kappa : ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} I3 kappa) :
    ∃ epsStar r C : ℝ, 0 < epsStar ∧ 0 < r ∧ 0 < C ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in Filter.atTop,
            ∀ y : (X.term i).M,
              metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y ≤ r →
              (X.term i).S.scalar 0 y ≤ C := by
  obtain ⟨epsStar, c, C, hepsStar, hc, hC, hprop⟩ :=
    exists_eventually_curvDerivNormSq_le_at_boundedDistance hmod
  refine ⟨epsStar, c / Real.sqrt 2,
    (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt C, hepsStar, by positivity, ?_, ?_⟩
  · have h3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    rw [h3]
    positivity
  intro eps heps hle sigma hsigma Phi hPhi X
  filter_upwards [hprop eps heps hle sigma hsigma Phi hPhi X] with i hb
  intro y hy
  have h0 : curvDerivNormSq (I := I3) 0 ((X.term i).S.base.metric 0) y ≤ C :=
    hb 0 ⟨by linarith [hc], le_rfl⟩ y hy
  have hzero : curvCovDeriv (I := I3) (M := (X.term i).M) ((X.term i).S.base.metric 0) 0 =
      metricRm04 (I := I3) (M := (X.term i).M) ((X.term i).S.base.metric 0) := rfl
  have hrm : normSq0S (I := I3) ((X.term i).S.base.metric 0) y 4
      (metricRm04At (I := I3) ((X.term i).S.base.metric 0) y) ≤ C := by
    rw [curvDerivNormSq, hzero, metricRm04_apply] at h0
    exact h0
  have hsq : Real.sqrt (normSq0S (I := I3) ((X.term i).S.base.metric 0) y 4
      (metricRm04At (I := I3) ((X.term i).S.base.metric 0) y)) ≤ Real.sqrt C :=
    Real.sqrt_le_sqrt hrm
  have hdim : Module.finrank ℝ (TangentSpace I3 y) = Module.finrank ℝ ThreeSpace := rfl
  have hscal := DifferentialGeometry.Geometry.Curvature.scalar_abs_le_rm (I := I3)
    (M := (X.term i).M) ((X.term i).S.base.metric 0) y
  rw [hdim] at hscal
  exact le_trans (le_abs_self _) (le_trans hscal
    (mul_le_mul_of_nonneg_left hsq (by positivity)))

theorem terminalParabolicRmBallBound_of_rmBoundOnInitialBall
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (start ρ K : ℝ) (hstart : start ≤ 0) (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (hcarrier : ∀ i, Set.Icc start 0 ⊆ (X.interval i).carrier)
    (hregular : ∀ i, Set.Ioo start 0 ⊆ (X.interval i).regular)
    (hric : ∀ i, ∀ s ∈ Set.Icc start 0, ∀ x : (X.term i).M, ∀ v : TangentSpace I3 x,
      0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
        (X.term i).S.ricciAt s x (vec2 v v) ≤
          ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
            ((X.term i).S.base.metric s).inner x v v)
    (hball : ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ t ∈ Set.Icc start 0, ∀ y : (X.term i).M,
      metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y ≤ ρ →
        curvDerivNormSq (I := I3) 0 ((X.term i).S.base.metric t) y ≤ C) :
    TerminalParabolicRmBallBound X start ρ := by
  obtain ⟨C, hC, hball⟩ := hball
  refine ⟨C, hC, fun i t ht y hy => hball i t ht y ?_⟩
  have hdim : 2 ≤ Module.finrank ℝ ThreeSpace := by
    have h3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    rw [h3]
    norm_num
  have : PreconnectedSpace (X.term i).M := (X.connected i).toPreconnectedSpace
  have hcomplete : ∀ s ∈ Set.Icc start 0, RiemannianMetricComplete (I := I3)
      ((X.term i).S.base.metric s) := fun s hs => ⟨X.complete i s (hcarrier i hs)⟩
  have hadd := KappaSolutions.ricciFlow_additive_distance_bound_of_ricci_upper (I := I3)
    (S := (X.term i).S) (X.term i).isSolution hdim (X.connected i) hstart hK
    (hcarrier i) (hregular i) hcomplete (hric i) (X.term i).basepoint y
  have hstart_le : (riemannianEDistOf (I := I3) ((X.term i).S.base.metric start)
      (X.term i).basepoint y).toReal ≤ ρ :=
    (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top (I := I3)
      ((X.term i).S.base.metric start) (X.term i).basepoint y) hρ).mp hy
  have hzero_le : (riemannianEDistOf (I := I3) ((X.term i).S.base.metric 0)
      (X.term i).basepoint y).toReal ≤ ρ := by
    linarith [hadd.1, hstart_le]
  simpa only [metricDistance] using hzero_le

theorem exists_eventually_terminalParabolicRmBallBound_of_ricciTensorBound
    {kappa K : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} I3 kappa) (hK : 0 ≤ K) :
    ∃ epsStar c C : ℝ, 0 < epsStar ∧ 0 < c ∧ 0 < C ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            (∀ i, ∀ s ∈ Set.Icc (-(c / 2)) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace I3 x,
              0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
                (X.term i).S.ricciAt s x (vec2 v v) ≤
                  ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
                    ((X.term i).S.base.metric s).inner x v v) →
              ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (-(c / 2)) 0, ∀ y : (X.term i).M,
                riemannianEDistOf (I := I3) ((X.term i).S.base.metric (-(c / 2)))
                  (X.term i).basepoint y ≤ ENNReal.ofReal (c / Real.sqrt 2) →
                curvDerivNormSq (I := I3) 0 ((X.term i).S.base.metric t) y ≤ C := by
  obtain ⟨epsStar, c, C, hepsStar, hc, hC, hprop⟩ :=
    exists_eventually_curvDerivNormSq_le_at_boundedDistance hmod
  refine ⟨epsStar, c, C, hepsStar, hc, hC, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X hric
  have hdim : 2 ≤ Module.finrank ℝ ThreeSpace := by
    have h3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    rw [h3]
    norm_num
  filter_upwards [hprop eps heps hle sigma hsigma Phi hPhi X,
    X.depth_tendsto.eventually (Filter.eventually_ge_atTop (c / 4))] with i hb hdeep
  intro t ht y hy
  have hcarrier : Set.Icc (-(c / 2)) 0 ⊆ (X.interval i).carrier := by
    rw [X.carrier_eq i]
    intro s hs
    exact ⟨by linarith [hs.1], hs.2⟩
  have hregular : Set.Ioo (-(c / 2)) 0 ⊆ (X.interval i).regular := by
    rw [X.regular_eq i]
    intro s hs
    exact ⟨by linarith [hs.1], hs.2⟩
  have : PreconnectedSpace (X.term i).M := (X.connected i).toPreconnectedSpace
  have hcomplete : ∀ s ∈ Set.Icc (-(c / 2)) 0, RiemannianMetricComplete (I := I3)
      ((X.term i).S.base.metric s) := fun s hs => ⟨X.complete i s (hcarrier hs)⟩
  have hadd := KappaSolutions.ricciFlow_additive_distance_bound_of_ricci_upper (I := I3)
    (S := (X.term i).S) (X.term i).isSolution hdim (X.connected i) (by linarith [hc])
    hK hcarrier hregular hcomplete (hric i) (X.term i).basepoint y
  have hstart_le : (riemannianEDistOf (I := I3) ((X.term i).S.base.metric (-(c / 2)))
      (X.term i).basepoint y).toReal ≤ c / Real.sqrt 2 :=
    (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top (I := I3)
      ((X.term i).S.base.metric (-(c / 2))) (X.term i).basepoint y)
      (by positivity)).mp hy
  have hzero_le : metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y
      ≤ c / Real.sqrt 2 := by
    simpa only [metricDistance] using (by linarith [hadd.1, hstart_le] :
      (riemannianEDistOf (I := I3) ((X.term i).S.base.metric 0)
        (X.term i).basepoint y).toReal ≤ c / Real.sqrt 2)
  exact hb t ht y hzero_le

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalParabolicRmBallAtBase.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalParabolicRmBallAtSameTime.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W] [SigmaCompactSpace W]

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W] [SigmaCompactSpace W]

def TerminalParabolicRmBallBoundAtSameTime {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (start ρ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ t ∈ Set.Icc start 0, ∀ y : (X.term i).M,
    riemannianEDistOf (I := I3) ((X.term i).S.base.metric t) (X.term i).basepoint y ≤
      ENNReal.ofReal ρ →
    curvDerivNormSq (I := I3) 0 ((X.term i).S.base.metric t) y ≤ C

theorem terminalParabolicRmBallBound_of_rmBallBoundAtSameTime
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (start ρ K : ℝ) (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (hcarrier : ∀ i, Set.Icc start 0 ⊆ (X.interval i).carrier)
    (hregular : ∀ i, Set.Ioo start 0 ⊆ (X.interval i).regular)
    (hric : ∀ i, ∀ s ∈ Set.Icc start 0, ∀ x : (X.term i).M, ∀ v : TangentSpace I3 x,
      0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
        (X.term i).S.ricciAt s x (vec2 v v) ≤
          ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
            ((X.term i).S.base.metric s).inner x v v)
    (h : TerminalParabolicRmBallBoundAtSameTime X start ρ) :
    TerminalParabolicRmBallBound X start ρ := by
  obtain ⟨C, hC, hb⟩ := h
  have hdim : 2 ≤ Module.finrank ℝ ThreeSpace := by
    have h3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    omega
  refine ⟨C, hC, fun i t ht y hy => ?_⟩
  have : PreconnectedSpace (X.term i).M := (X.connected i).toPreconnectedSpace
  have hcarrier' : Set.Icc start t ⊆ (X.interval i).carrier :=
    fun s hs => hcarrier i ⟨hs.1, hs.2.trans ht.2⟩
  have hregular' : Set.Ioo start t ⊆ (X.interval i).regular :=
    fun s hs => hregular i ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hcomp : ∀ s ∈ Set.Icc start t,
      RiemannianMetricComplete (I := I3) ((X.term i).S.base.metric s) :=
    fun s hs => ⟨X.complete i s (hcarrier' hs)⟩
  have hadd := KappaSolutions.ricciFlow_additive_distance_bound_of_ricci_upper (I := I3)
    (S := (X.term i).S) (X.term i).isSolution hdim (X.connected i) ht.1 hK hcarrier' hregular'
    hcomp (fun s hs => hric i s ⟨hs.1, hs.2.trans ht.2⟩) (X.term i).basepoint y
  have hstart_le : (riemannianEDistOf (I := I3) ((X.term i).S.base.metric start)
      (X.term i).basepoint y).toReal ≤ ρ :=
    (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top (I := I3)
      ((X.term i).S.base.metric start) (X.term i).basepoint y) hρ).mp hy
  have ht_le : (riemannianEDistOf (I := I3) ((X.term i).S.base.metric t)
      (X.term i).basepoint y).toReal ≤ ρ := by
    linarith [hadd.1]
  exact hb i t ht y ((ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top (I := I3)
    ((X.term i).S.base.metric t) (X.term i).basepoint y) hρ).mpr ht_le)

theorem bounded_curvature_at_distance_of_rmBallBoundAtSameTime_and_ricciTensorBound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hrm : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ ρ : ℝ, 0 < ρ →
        TerminalParabolicRmBallBoundAtSameTime X (-(modelDepth eps)) ρ)
    (hric : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
        ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace I3 x,
          0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
            (X.term i).S.ricciAt s x (vec2 v v) ≤
              ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
                ((X.term i).S.base.metric s).inner x v v) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X ∧ TerminalDerivativeBounds X := by
  obtain ⟨e₁, he₁, hrm₁⟩ := hrm
  obtain ⟨e₂, he₂, hric₂⟩ := hric
  refine bounded_curvature_at_distance_of_rmBallBound_and_ricciTensorBound hK
    ⟨min e₁ e₂, lt_min he₁ he₂, fun eps hp hle X ρ hρ => ?_⟩
    ⟨min e₁ e₂, lt_min he₁ he₂,
      fun eps hp hle X => hric₂ eps hp (hle.trans (min_le_right e₁ e₂)) X⟩
  have hm : 0 < modelDepth eps := by
    simp only [modelDepth]
    exact inv_pos.mpr hp
  have hwin := normalizedSequence_modelDepth_window X hp
  exact terminalParabolicRmBallBound_of_rmBallBoundAtSameTime X (-(modelDepth eps)) ρ K
    hρ.le hK (fun i => (hwin i).1)
    (fun i s hs => (hwin i).2 ⟨hs.1.le, hs.2⟩)
    (fun i s hs => hric₂ eps hp (hle.trans (min_le_right e₁ e₂)) X i s hs)
    (hrm₁ eps hp (hle.trans (min_le_left e₁ e₂)) X ρ hρ)

theorem exists_eventually_terminalParabolicRmBallBoundAtSameTime_of_ricciTensorBound
    {kappa K : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} I3 kappa) (hK : 0 ≤ K) :
    ∃ epsStar c C : ℝ, 0 < epsStar ∧ 0 < c ∧ 0 < C ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            (∀ i, ∀ s ∈ Set.Icc (-(c / 2)) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace I3 x,
              0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
                (X.term i).S.ricciAt s x (vec2 v v) ≤
                  ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
                    ((X.term i).S.base.metric s).inner x v v) →
              ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (-(c / 2)) 0, ∀ y : (X.term i).M,
                riemannianEDistOf (I := I3) ((X.term i).S.base.metric t)
                  (X.term i).basepoint y ≤ ENNReal.ofReal (c / Real.sqrt 2) →
                curvDerivNormSq (I := I3) 0 ((X.term i).S.base.metric t) y ≤ C := by
  obtain ⟨epsStar, c, C, hepsStar, hc, hC, hprop⟩ :=
    exists_eventually_curvDerivNormSq_le_at_boundedDistance hmod
  refine ⟨epsStar, c, C, hepsStar, hc, hC, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X hric
  have hdim : 2 ≤ Module.finrank ℝ ThreeSpace := by
    have h3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    omega
  filter_upwards [hprop eps heps hle sigma hsigma Phi hPhi X,
    X.depth_tendsto.eventually (Filter.eventually_ge_atTop (c / 4))] with i hi hdeep
  intro t ht y hy
  have hcarrier : Set.Icc (-(c / 2)) 0 ⊆ (X.interval i).carrier := by
    rw [X.carrier_eq i]
    exact fun s hs => ⟨by linarith [hs.1, hdeep], hs.2⟩
  have hregular : Set.Ioo (-(c / 2)) 0 ⊆ (X.interval i).regular := by
    rw [X.regular_eq i]
    exact fun s hs => ⟨by linarith [hs.1, hdeep], hs.2⟩
  have : PreconnectedSpace (X.term i).M := (X.connected i).toPreconnectedSpace
  have hcomp : ∀ s ∈ Set.Icc t 0,
      RiemannianMetricComplete (I := I3) ((X.term i).S.base.metric s) :=
    fun s hs => ⟨X.complete i s (hcarrier ⟨by linarith [hs.1, ht.1], hs.2⟩)⟩
  have hadd := KappaSolutions.ricciFlow_additive_distance_bound_of_ricci_upper (I := I3)
    (S := (X.term i).S) (X.term i).isSolution hdim (X.connected i) ht.2 hK
    (fun s hs => hcarrier ⟨by linarith [hs.1, ht.1], hs.2⟩)
    (fun s hs => hregular ⟨by linarith [hs.1, ht.1], hs.2⟩) hcomp
    (fun s hs => hric i s ⟨le_trans ht.1 hs.1, hs.2⟩) (X.term i).basepoint y
  have ht_le : (riemannianEDistOf (I := I3) ((X.term i).S.base.metric t)
      (X.term i).basepoint y).toReal ≤ c / Real.sqrt 2 :=
    (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top (I := I3)
      ((X.term i).S.base.metric t) (X.term i).basepoint y) (by positivity)).mp hy
  have hzero_le : (riemannianEDistOf (I := I3) ((X.term i).S.base.metric 0)
      (X.term i).basepoint y).toReal ≤ c / Real.sqrt 2 := by
    linarith [hadd.1]
  exact hi t ht y (by simpa only [metricDistance] using hzero_le)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalParabolicRmBallAtSameTime.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornBoundedCurvature.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact
  RealizedFiniteHorn.metricSpace RealizedFiniteHorn.charted RealizedFiniteHorn.smooth
  RealizedFiniteHorn.sigmaCompact

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W] [SigmaCompactSpace W]

theorem finite_horn_construction_of_rmBallBoundAtSameTime_and_ricciTensorBound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} {K : ℝ} (hkappa : 0 < kappa) (hsigma : 0 < sigma)
    (hPhi : AdmissiblePinchingFunction Phi) (hK : 0 ≤ K)
    (hrm : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ ρ : ℝ, 0 < ρ →
        TerminalParabolicRmBallBoundAtSameTime X (-(modelDepth eps)) ρ)
    (hric : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
        ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M,
        ∀ v : TangentSpace I3 x,
          0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
            (X.term i).S.ricciAt s x (vec2 v v) ≤
              ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
                ((X.term i).S.base.metric s).inner x v v) :
    ∃ alphaMax collarMin : ℝ, 0 < alphaMax ∧ alphaMax < 1 / 11 ∧ 0 < collarMin ∧
      ∀ alpha : ℝ, 0 < alpha → alpha ≤ alphaMax → ∀ collar : ℝ, collarMin ≤ collar →
        ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            FiniteControlledRadius X → ∃ H : RealizedFiniteHorn X.toFlowSequence,
              H.horn.neckPrecision = alpha ∧ collar ≤ H.horn.collarDepth :=
  finite_horn_construction_of_boundedAtDistance hkappa hsigma hPhi (by
    obtain ⟨e, he, h⟩ :=
      bounded_curvature_at_distance_of_rmBallBoundAtSameTime_and_ricciTensorBound hK hrm hric
    exact ⟨e, he, fun eps hp hle X => (h eps hp hle X).1⟩)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornBoundedCurvature.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalParabolicScalarBall.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact
  RealizedFiniteHorn.metricSpace RealizedFiniteHorn.charted RealizedFiniteHorn.smooth
  RealizedFiniteHorn.sigmaCompact

def TerminalParabolicScalarBallBoundAtSameTime {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (start ρ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ t ∈ Set.Icc start 0, ∀ y : (X.term i).M,
    riemannianEDistOf (I := I3) ((X.term i).S.base.metric t) (X.term i).basepoint y ≤
      ENNReal.ofReal ρ →
    (X.term i).S.scalar t y ≤ C

theorem terminalParabolicScalarBallBoundAtSameTime_of_rmBallBoundAtSameTime
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (start ρ : ℝ) (h : TerminalParabolicRmBallBoundAtSameTime X start ρ) :
    TerminalParabolicScalarBallBoundAtSameTime X start ρ := by
  obtain ⟨C, hC, hb⟩ := h
  have hpos : 0 < (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt C := by
    have h3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    exact mul_pos (by rw [h3]; norm_num) (Real.sqrt_pos.mpr hC)
  refine ⟨(Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt C, hpos, ?_⟩
  intro i t ht y hy
  have hzero : curvCovDeriv (I := I3) (M := (X.term i).M) ((X.term i).S.base.metric t) 0 =
      metricRm04 (I := I3) (M := (X.term i).M) ((X.term i).S.base.metric t) := rfl
  have hrm : normSq0S (I := I3) ((X.term i).S.base.metric t) y 4
      (metricRm04At (I := I3) ((X.term i).S.base.metric t) y) ≤ C := by
    have h0 := hb i t ht y hy
    rw [curvDerivNormSq, hzero, metricRm04_apply] at h0
    exact h0
  have hscal := DifferentialGeometry.Geometry.Curvature.scalar_abs_le_rm
    (I := I3) ((X.term i).S.base.metric t) y
  have hdim : Module.finrank ℝ (TangentSpace I3 y) = Module.finrank ℝ ThreeSpace := rfl
  rw [hdim] at hscal
  exact le_trans (le_abs_self _) (le_trans hscal
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrm) (by positivity)))

private theorem exists_forall_lt_rescalePinchingFunction_le (Phi : ℝ → ℝ) (Q : ℕ → ℝ) (B : ℝ) :
    ∀ N : ℕ, ∃ tol : ℝ, ∀ i, i < N → rescalePinchingFunction (Q i) Phi B ≤ tol := by
  intro N
  induction N with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    obtain ⟨tol, htol⟩ := ih
    refine ⟨max tol (rescalePinchingFunction (Q N) Phi B), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact le_trans (htol i hlt) (le_max_left _ _)
    · subst heq
      exact le_max_right _ _

private theorem pinchingTolerance_of_tendsto {Phi : ℝ → ℝ}
    (hPhi : AdmissiblePinchingFunction Phi) {Q : ℕ → ℝ} (hQ : ∀ i, 0 < Q i)
    (hQtend : Filter.Tendsto Q Filter.atTop Filter.atTop) (B : ℝ) :
    ∃ tol : ℝ, 0 < tol ∧ ∀ i, ∀ u ∈ Set.Icc 0 B,
      rescalePinchingFunction (Q i) Phi u ≤ tol := by
  obtain ⟨Q₀, hQ₀, htail⟩ := exists_forall_rescalePinchingFunction_le hPhi one_pos (B := B)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hQtend.eventually (Filter.eventually_ge_atTop Q₀))
  obtain ⟨tol, htol⟩ := exists_forall_lt_rescalePinchingFunction_le Phi Q B N
  refine ⟨max tol 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun i u hu => ?_⟩
  by_cases hi : i < N
  · refine le_trans ?_ (le_max_left _ _)
    exact le_trans ((hPhi.rescale (hQ i)).mono hu.2) (htol i hi)
  · exact le_trans (htail (Q i) (hN i (le_of_not_gt hi)) u hu) (le_max_right _ _)

theorem terminalParabolicRmBallBoundAtSameTime_of_scalarBallBoundAtSameTime
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (hPhi : AdmissiblePinchingFunction Phi) (start ρ : ℝ)
    (hcarrier : ∀ i, Set.Icc start 0 ⊆ (X.interval i).carrier)
    (hscl : TerminalParabolicScalarBallBoundAtSameTime X start ρ) :
    TerminalParabolicRmBallBoundAtSameTime X start ρ := by
  obtain ⟨C, hC, hscl⟩ := hscl
  have hP : 0 < C / 4 := by linarith
  obtain ⟨tol, htolpos, htol⟩ := pinchingTolerance_of_tendsto hPhi (fun i => X.scale_pos i)
    X.scale_tendsto (4 * (C / 4))
  have hKpos : 0 < 2 * (2 * Real.sqrt 3) * (C / 4 + tol + tol) :=
    mul_pos (by positivity : (0 : ℝ) < 2 * (2 * Real.sqrt 3)) (by linarith)
  refine ⟨(2 * (2 * Real.sqrt 3) * (C / 4 + tol + tol)) ^ 2, pow_pos hKpos 2, ?_⟩
  intro i t ht y hy
  have hbridge : RmNormBoundOn (X.term i).S (2 * Real.sqrt 3) := fun t w basis horth a ha =>
    sqrt_rmNormSq_le_of_abs_orderedSectionalCurvaturesAt_le (X.term i).S t w basis horth ha
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hub : (X.term i).S.scalar t y ≤ 4 * (C / 4) := by linarith [hscl i t ht y hy]
  have hrm := sqrt_rmNormSq_le_of_scalar_le (I := I3) (by positivity) hbridge
    (hPhi.rescale (X.scale_pos i)) (X.pinching i) hdim (hcarrier i ht) y hP hub
  have hA : rescalePinchingFunction (X.scale i) Phi (4 * (C / 4)) ≤ tol :=
    htol i (4 * (C / 4)) ⟨by linarith [hP], le_rfl⟩
  have hB : rescalePinchingFunction (X.scale i) Phi 0 ≤ tol :=
    htol i 0 ⟨le_rfl, by linarith [hP]⟩
  have hle : 2 * (2 * Real.sqrt 3) *
        (C / 4 + rescalePinchingFunction (X.scale i) Phi (4 * (C / 4)) +
          rescalePinchingFunction (X.scale i) Phi 0) ≤
      2 * (2 * Real.sqrt 3) * (C / 4 + tol + tol) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsq : FlowMetricBall.rmNormSq (X.term i).S t y ≤
      (2 * (2 * Real.sqrt 3) * (C / 4 + tol + tol)) ^ 2 :=
    (Real.sqrt_le_iff.mp (hrm.trans hle)).2
  have hcurv : FlowMetricBall.rmNormSq (X.term i).S t y =
      curvDerivNormSq (I := I3) 0 ((X.term i).S.base.metric t) y := rfl
  rwa [hcurv] at hsq

theorem terminalParabolicRmBallBoundAtSameTime_iff_scalarBallBoundAtSameTime
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (hPhi : AdmissiblePinchingFunction Phi) (start ρ : ℝ)
    (hcarrier : ∀ i, Set.Icc start 0 ⊆ (X.interval i).carrier) :
    TerminalParabolicRmBallBoundAtSameTime X start ρ ↔
      TerminalParabolicScalarBallBoundAtSameTime X start ρ :=
  ⟨terminalParabolicScalarBallBoundAtSameTime_of_rmBallBoundAtSameTime X start ρ,
    terminalParabolicRmBallBoundAtSameTime_of_scalarBallBoundAtSameTime X hPhi start ρ hcarrier⟩

theorem bounded_curvature_at_distance_of_scalarBallBoundAtSameTime_and_ricciTensorBound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} {K : ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (hK : 0 ≤ K)
    (hscl : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ ρ : ℝ, 0 < ρ →
        TerminalParabolicScalarBallBoundAtSameTime X (-(modelDepth eps)) ρ)
    (hric : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
        ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace I3 x,
          0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
            (X.term i).S.ricciAt s x (vec2 v v) ≤
              ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
                ((X.term i).S.base.metric s).inner x v v) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X ∧ TerminalDerivativeBounds X := by
  obtain ⟨e, he, hscl⟩ := hscl
  refine bounded_curvature_at_distance_of_rmBallBoundAtSameTime_and_ricciTensorBound hK
    ⟨e, he, fun eps hp hle X ρ hρ =>
      terminalParabolicRmBallBoundAtSameTime_of_scalarBallBoundAtSameTime X hPhi
        (-(modelDepth eps)) ρ (fun i => (normalizedSequence_modelDepth_window X hp i).1)
        (hscl eps hp hle X ρ hρ)⟩ hric

theorem finite_horn_construction_of_scalarBallBoundAtSameTime_and_ricciTensorBound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} {K : ℝ} (hkappa : 0 < kappa) (hsigma : 0 < sigma)
    (hPhi : AdmissiblePinchingFunction Phi) (hK : 0 ≤ K)
    (hscl : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ ρ : ℝ, 0 < ρ →
        TerminalParabolicScalarBallBoundAtSameTime X (-(modelDepth eps)) ρ)
    (hric : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
        ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace I3 x,
          0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
            (X.term i).S.ricciAt s x (vec2 v v) ≤
              ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
                ((X.term i).S.base.metric s).inner x v v) :
    ∃ alphaMax collarMin : ℝ, 0 < alphaMax ∧ alphaMax < 1 / 11 ∧ 0 < collarMin ∧
      ∀ alpha : ℝ, 0 < alpha → alpha ≤ alphaMax → ∀ collar : ℝ, collarMin ≤ collar →
        ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            FiniteControlledRadius X → ∃ H : RealizedFiniteHorn X.toFlowSequence,
              H.horn.neckPrecision = alpha ∧ collar ≤ H.horn.collarDepth := by
  obtain ⟨e, he, hscl⟩ := hscl
  exact finite_horn_construction_of_rmBallBoundAtSameTime_and_ricciTensorBound hkappa hsigma
    hPhi hK
    ⟨e, he, fun eps hp hle X ρ hρ =>
      terminalParabolicRmBallBoundAtSameTime_of_scalarBallBoundAtSameTime X hPhi
        (-(modelDepth eps)) ρ (fun i => (normalizedSequence_modelDepth_window X hp i).1)
        (hscl eps hp hle X ρ hρ)⟩ hric

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalParabolicScalarBall.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalParabolicRmBallWindow.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

def TerminalParabolicRmBallWindow {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (start : ℝ) : Prop :=
  ∀ rho : ℝ, 0 < rho → ∃ ρ : ℝ, 0 < ρ ∧
    TerminalParabolicRmBallBound X start (2 * ρ) ∧
    TerminalParabolicBallNesting X start rho ρ

theorem terminalParabolicRmBallWindow_iff_curvatureBound {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (start : ℝ) :
    TerminalParabolicRmBallWindow X start ↔ TerminalParabolicCurvatureBound X start :=
  (terminalParabolicCurvatureBound_iff_scale_windows X start).symm

theorem terminalDerivativeBounds_of_terminalParabolicRmBallWindow
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (heps : 0 < eps) (h : TerminalParabolicRmBallWindow X (-(modelDepth eps))) :
    TerminalDerivativeBounds X :=
  terminalDerivativeBounds_of_parabolicCurvatureBounds X
    (parabolicCurvatureBoundsAtBase_of_terminalParabolicCurvatureControl X heps
      (terminalParabolicCurvatureControl_of_bound X heps
        ((terminalParabolicRmBallWindow_iff_curvatureBound X (-(modelDepth eps))).mp h)))

abbrev TerminalParabolicRmBallWindowProducer.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi,
      TerminalParabolicRmBallWindow X (-(modelDepth eps))

theorem terminalParabolicRmBallWindowProducer_iff_terminalParabolicCurvatureBoundProducer
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    TerminalParabolicRmBallWindowProducer.{u} kappa sigma Phi ↔
      TerminalParabolicCurvatureBoundProducer.{u} kappa sigma Phi := by
  constructor
  · rintro ⟨e, he, hw⟩
    exact ⟨e, he, fun eps hp hle X =>
      (terminalParabolicRmBallWindow_iff_curvatureBound X (-(modelDepth eps))).mp
        (hw eps hp hle X)⟩
  · rintro ⟨e, he, hw⟩
    exact ⟨e, he, fun eps hp hle X =>
      (terminalParabolicRmBallWindow_iff_curvatureBound X (-(modelDepth eps))).mpr
        (hw eps hp hle X)⟩

theorem terminalDerivativeBoundProducer_of_terminalParabolicRmBallWindowProducer
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : TerminalParabolicRmBallWindowProducer.{u} kappa sigma Phi) :
    TerminalDerivativeBoundProducer.{u} kappa sigma Phi := by
  obtain ⟨e, he, hw⟩ := h
  exact ⟨e, he, fun eps hp hle X =>
    terminalDerivativeBounds_of_terminalParabolicRmBallWindow X hp (hw eps hp hle X)⟩

def TerminalRmBallBoundAtZero {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) : Prop :=
  ∀ rho : ℝ, 0 < rho → TerminalParabolicRmBallBound X 0 rho

def TerminalHigherDerivativeBounds {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) : Prop :=
  ∀ rho : ℝ, 0 < rho → ∀ a : ℕ, 1 ≤ a → ∃ C : ℝ, ∀ i, ∀ y,
    metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y ≤ rho →
      curvDerivNorm (I := I3) a ((X.term i).S.base.metric 0) y ≤ C

theorem terminalDerivativeBounds_iff_rmBallBoundAtZero_and_higherDerivativeBounds
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi) :
    TerminalDerivativeBounds X ↔
      TerminalRmBallBoundAtZero X ∧ TerminalHigherDerivativeBounds X := by
  constructor
  · intro h
    exact ⟨terminalRmBallBound_at_zero_of_terminalDerivativeBounds X h,
      fun rho hrho a _ => h rho hrho a⟩
  · rintro ⟨h0, hh⟩ rho hrho a
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · obtain ⟨C, hC, hb⟩ := h0 rho hrho
      refine ⟨Real.sqrt C, fun i y hy => ?_⟩
      have : PreconnectedSpace (X.term i).M := (X.connected i).toPreconnectedSpace
      have hy' : riemannianEDistOf (I := I3) ((X.term i).S.base.metric 0)
          (X.term i).basepoint y ≤ ENNReal.ofReal rho :=
        (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top (I := I3)
          ((X.term i).S.base.metric 0) (X.term i).basepoint y) hrho.le).mpr
          (by simpa only [metricDistance] using hy)
      rw [curvDerivNorm]
      exact Real.sqrt_le_sqrt (hb i 0 ⟨le_rfl, le_rfl⟩ y hy')
    · exact hh rho hrho a (Nat.succ_le_of_lt ha)

theorem pointedFlowNotFlat_of_normalizedSequence {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ) :
    PointedFlowNotFlat (X.term i) := by
  refine pointedFlowNotFlat_of_scalar_ne_zero (X.term i) (t := 0) ?_ (X.term i).basepoint ?_
  · rw [X.carrier_eq i]
    exact ⟨by linarith [X.depth_pos i], le_rfl⟩
  · rw [X.base_one i]
    norm_num

abbrev TerminalRmBallBoundAtSameTimeProducer.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi, ∀ ρ : ℝ, 0 < ρ →
      TerminalParabolicRmBallBoundAtSameTime X (-(modelDepth eps)) ρ

abbrev RicciTensorBoundProducer.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi, ∀ i : ℕ,
      ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace I3 x,
        0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
          (X.term i).S.ricciAt s x (vec2 v v) ≤
            ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
              ((X.term i).S.base.metric s).inner x v v

theorem terminalDerivativeBoundProducer_of_rmBallBoundAtSameTimeProducer_and_ricciTensorBoundProducer
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hrm : TerminalRmBallBoundAtSameTimeProducer.{u} kappa sigma Phi)
    (hric : RicciTensorBoundProducer.{u} kappa sigma Phi) :
    TerminalDerivativeBoundProducer.{u} kappa sigma Phi := by
  obtain ⟨K, hK, hric⟩ := hric
  obtain ⟨e, he, hb⟩ :=
    bounded_curvature_at_distance_of_rmBallBoundAtSameTime_and_ricciTensorBound
      (kappa := kappa) (sigma := sigma) (Phi := Phi) hK hrm hric
  exact ⟨e, he, fun eps hp hle X => (hb eps hp hle X).2⟩

theorem terminalParabolicRmBallWindowProducer_of_rmBallBoundAtSameTimeProducer_and_ricciTensorBoundProducer
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hrm : TerminalRmBallBoundAtSameTimeProducer.{u} kappa sigma Phi)
    (hric : RicciTensorBoundProducer.{u} kappa sigma Phi) :
    TerminalParabolicRmBallWindowProducer.{u} kappa sigma Phi := by
  obtain ⟨K, hK, e₂, he₂, hric₂⟩ := hric
  obtain ⟨e₁, he₁, hrm₁⟩ := hrm
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun eps hp hle X rho hrho => ?_⟩
  have hwin := normalizedSequence_modelDepth_window X hp
  have hric' : ∀ i : ℕ, ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M,
      ∀ v : TangentSpace I3 x,
        0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
          (X.term i).S.ricciAt s x (vec2 v v) ≤
            ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
              ((X.term i).S.base.metric s).inner x v v :=
    hric₂ eps hp (hle.trans (min_le_right e₁ e₂)) X
  obtain ⟨ρ, hρ, hnest⟩ :=
    terminalParabolicBallNesting_modelDepth_of_ricciTensorBound X hp hK hric' rho hrho
  refine ⟨ρ, hρ, ?_, hnest⟩
  exact terminalParabolicRmBallBound_of_rmBallBoundAtSameTime X (-(modelDepth eps)) (2 * ρ) K
    (by positivity) hK (fun i => (hwin i).1)
    (fun i s hs => (hwin i).2 ⟨hs.1.le, hs.2⟩) hric'
    (hrm₁ eps hp (hle.trans (min_le_left e₁ e₂)) X (2 * ρ) (by positivity))

abbrev TerminalScalarBallBoundAtSameTimeProducer.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi, ∀ ρ : ℝ, 0 < ρ →
      TerminalParabolicScalarBallBoundAtSameTime X (-(modelDepth eps)) ρ

theorem terminalDerivativeBoundProducer_of_scalarBallBoundAtSameTimeProducer_and_ricciTensorBoundProducer
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (hscl : TerminalScalarBallBoundAtSameTimeProducer.{u} kappa sigma Phi)
    (hric : RicciTensorBoundProducer.{u} kappa sigma Phi) :
    TerminalDerivativeBoundProducer.{u} kappa sigma Phi := by
  obtain ⟨K, hK, hric⟩ := hric
  obtain ⟨e, he, hb⟩ :=
    bounded_curvature_at_distance_of_scalarBallBoundAtSameTime_and_ricciTensorBound
      (kappa := kappa) (sigma := sigma) (Phi := Phi) hPhi hK hscl hric
  exact ⟨e, he, fun eps hp hle X => (hb eps hp hle X).2⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalParabolicRmBallWindow.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalParabolicScalarBallProducer.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem rmNormSq_eq_curvDerivNormSq {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ) (t : ℝ) (y : (X.term i).M) :
    (X.term i).rmNormSq t y =
      curvDerivNormSq (I := I3) 0 ((X.term i).S.base.metric t) y := by
  rw [PointedFlowData.rmNormSq, curvDerivNormSq]
  congr 1

private theorem exists_curvDerivNormSq_le_of_source_bound {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (start : ℝ)
    (hcarrier : ∀ i, Set.Icc start 0 ⊆ (X.interval i).carrier) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, i < N → ∀ t ∈ Set.Icc start 0, ∀ y : (X.term i).M,
      curvDerivNormSq (I := I3) 0 ((X.term i).S.base.metric t) y ≤ C := by
  induction N with
  | zero => exact ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    obtain ⟨C, hC, hb⟩ := ih
    obtain ⟨C', hC'⟩ := X.source_bound N
    refine ⟨max C (max C' 0), lt_max_of_lt_left hC, ?_⟩
    intro i hi t ht y
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact le_trans (hb i hlt t ht y) (le_max_left _ _)
    · subst heq
      have hbound : curvDerivNormSq (I := I3) 0 ((X.term i).S.base.metric t) y ≤ C' := by
        rw [← rmNormSq_eq_curvDerivNormSq X i t y]
        exact hC' t (hcarrier i ht) y
      exact le_trans hbound (le_trans (le_max_left _ _) (le_max_right _ _))

private theorem exists_scalar_le_of_source_bound {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (start : ℝ)
    (hcarrier : ∀ i, Set.Icc start 0 ⊆ (X.interval i).carrier) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, i < N → ∀ t ∈ Set.Icc start 0, ∀ y : (X.term i).M,
      (X.term i).S.scalar t y ≤ C := by
  induction N with
  | zero => exact ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    obtain ⟨C, hC, hb⟩ := ih
    obtain ⟨C', hC'⟩ := X.source_bound N
    have hpos : 0 < (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 *
        Real.sqrt (max C' 0) + 1 := by
      have h3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
      have hnn : 0 ≤ Real.sqrt (max C' 0) := Real.sqrt_nonneg _
      nlinarith
    refine ⟨max C ((Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt (max C' 0) + 1),
      lt_max_of_lt_left hC, fun i hi t ht y => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact le_trans (hb i hlt t ht y) (le_max_left _ _)
    · subst heq
      have hrm : normSq0S (I := I3) ((X.term i).S.base.metric t) y 4
          (metricRm04At (I := I3) ((X.term i).S.base.metric t) y) ≤ max C' 0 :=
        le_trans (hC' t (hcarrier i ht) y) (le_max_left _ _)
      have hscal := DifferentialGeometry.Geometry.Curvature.scalar_abs_le_rm
        (I := I3) ((X.term i).S.base.metric t) y
      have hdim : Module.finrank ℝ (TangentSpace I3 y) = Module.finrank ℝ ThreeSpace := rfl
      rw [hdim] at hscal
      have hkey : (X.term i).S.scalar t y ≤
          (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt (max C' 0) :=
        le_trans (le_abs_self _) (le_trans hscal
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrm) (by positivity)))
      exact le_trans (le_trans hkey (le_add_of_nonneg_right zero_le_one)) (le_max_right _ _)

theorem terminalParabolicRmBallBoundAtSameTime_of_eventually
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    {start ρ : ℝ} (hcarrier : ∀ i, Set.Icc start 0 ⊆ (X.interval i).carrier)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc start 0, ∀ y : (X.term i).M,
      riemannianEDistOf (I := I3) ((X.term i).S.base.metric t) (X.term i).basepoint y ≤
        ENNReal.ofReal ρ →
      curvDerivNormSq (I := I3) 0 ((X.term i).S.base.metric t) y ≤ C) :
    TerminalParabolicRmBallBoundAtSameTime X start ρ := by
  obtain ⟨C, hC, hev⟩ := h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨Cexc, hCexc, hexc⟩ := exists_curvDerivNormSq_le_of_source_bound X start hcarrier N
  exact ⟨max C Cexc, lt_max_of_lt_left hC, fun i t ht y hy => by
    by_cases hi : i < N
    · exact le_trans (hexc i hi t ht y) (le_max_right _ _)
    · exact le_trans (hN i (le_of_not_gt hi) t ht y hy) (le_max_left _ _)⟩

theorem terminalParabolicScalarBallBoundAtSameTime_of_eventually
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    {start ρ : ℝ} (hcarrier : ∀ i, Set.Icc start 0 ⊆ (X.interval i).carrier)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc start 0, ∀ y : (X.term i).M,
      riemannianEDistOf (I := I3) ((X.term i).S.base.metric t) (X.term i).basepoint y ≤
        ENNReal.ofReal ρ →
      (X.term i).S.scalar t y ≤ C) :
    TerminalParabolicScalarBallBoundAtSameTime X start ρ := by
  obtain ⟨C, hC, hev⟩ := h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨Cexc, hCexc, hexc⟩ := exists_scalar_le_of_source_bound X start hcarrier N
  exact ⟨max C Cexc, lt_max_of_lt_left hC, fun i t ht y hy => by
    by_cases hi : i < N
    · exact le_trans (hexc i hi t ht y) (le_max_right _ _)
    · exact le_trans (hN i (le_of_not_gt hi) t ht y hy) (le_max_left _ _)⟩

abbrev TerminalRmBallBoundAtSameTimeEventuallyProducer.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) :
    Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi, ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (-(modelDepth eps)) 0, ∀ y : (X.term i).M,
        riemannianEDistOf (I := I3) ((X.term i).S.base.metric t) (X.term i).basepoint y ≤
          ENNReal.ofReal ρ →
        curvDerivNormSq (I := I3) 0 ((X.term i).S.base.metric t) y ≤ C

abbrev TerminalScalarBallBoundAtSameTimeEventuallyProducer.{v} (kappa sigma : ℝ)
    (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi, ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (-(modelDepth eps)) 0, ∀ y : (X.term i).M,
        riemannianEDistOf (I := I3) ((X.term i).S.base.metric t) (X.term i).basepoint y ≤
          ENNReal.ofReal ρ →
        (X.term i).S.scalar t y ≤ C

theorem terminalRmBallBoundAtSameTimeProducer_iff_eventuallyProducer
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    TerminalRmBallBoundAtSameTimeProducer.{u} kappa sigma Phi ↔
      TerminalRmBallBoundAtSameTimeEventuallyProducer.{u} kappa sigma Phi := by
  constructor
  · rintro ⟨e, he, h⟩
    refine ⟨e, he, fun eps hp hle X ρ hρ => ?_⟩
    obtain ⟨C, hC, hbound⟩ := h eps hp hle X ρ hρ
    exact ⟨C, hC, Filter.Eventually.of_forall hbound⟩
  · rintro ⟨e, he, h⟩
    refine ⟨e, he, fun eps hp hle X ρ hρ => ?_⟩
    obtain ⟨C, hC, hev⟩ := h eps hp hle X ρ hρ
    exact terminalParabolicRmBallBoundAtSameTime_of_eventually X
      (fun i => (normalizedSequence_modelDepth_window X hp i).1) ⟨C, hC, hev⟩

theorem terminalScalarBallBoundAtSameTimeProducer_iff_eventuallyProducer
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    TerminalScalarBallBoundAtSameTimeProducer.{u} kappa sigma Phi ↔
      TerminalScalarBallBoundAtSameTimeEventuallyProducer.{u} kappa sigma Phi := by
  constructor
  · rintro ⟨e, he, h⟩
    refine ⟨e, he, fun eps hp hle X ρ hρ => ?_⟩
    obtain ⟨C, hC, hbound⟩ := h eps hp hle X ρ hρ
    exact ⟨C, hC, Filter.Eventually.of_forall hbound⟩
  · rintro ⟨e, he, h⟩
    refine ⟨e, he, fun eps hp hle X ρ hρ => ?_⟩
    obtain ⟨C, hC, hev⟩ := h eps hp hle X ρ hρ
    exact terminalParabolicScalarBallBoundAtSameTime_of_eventually X
      (fun i => (normalizedSequence_modelDepth_window X hp i).1) ⟨C, hC, hev⟩

theorem terminalRmBallBoundAtSameTimeProducer_iff_terminalScalarBallBoundAtSameTimeProducer
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi) :
    TerminalRmBallBoundAtSameTimeProducer.{u} kappa sigma Phi ↔
      TerminalScalarBallBoundAtSameTimeProducer.{u} kappa sigma Phi := by
  constructor
  · intro h
    obtain ⟨e, he, hb⟩ := h
    refine ⟨e, he, fun eps hp hle X ρ hρ =>
      terminalParabolicScalarBallBoundAtSameTime_of_rmBallBoundAtSameTime X
        (-(modelDepth eps)) ρ (hb eps hp hle X ρ hρ)⟩
  · intro h
    obtain ⟨e, he, hb⟩ := h
    refine ⟨e, he, fun eps hp hle X ρ hρ =>
      terminalParabolicRmBallBoundAtSameTime_of_scalarBallBoundAtSameTime X hPhi
        (-(modelDepth eps)) ρ (fun i => (normalizedSequence_modelDepth_window X hp i).1)
        (hb eps hp hle X ρ hρ)⟩

theorem exists_terminalParabolicRmBallBoundAtSameTime_modelScale
    {kappa K : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} I3 kappa) (hK : 0 ≤ K) :
    ∃ epsStar c C : ℝ, 0 < epsStar ∧ 0 < c ∧ 0 < C ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            (∀ i, ∀ s ∈ Set.Icc (-(c / 2)) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace I3 x,
              0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
                (X.term i).S.ricciAt s x (vec2 v v) ≤
                  ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
                    ((X.term i).S.base.metric s).inner x v v) →
              ∀ ρ : ℝ, 0 < ρ → ρ ≤ c / Real.sqrt 2 →
                TerminalParabolicRmBallBoundAtSameTime X (-(c / 2)) ρ := by
  obtain ⟨epsStar, c, C, hepsStar, hc, hC, hprop⟩ :=
    exists_eventually_terminalParabolicRmBallBoundAtSameTime_of_ricciTensorBound
      (kappa := kappa) hmod hK
  refine ⟨min epsStar (2 / c), c, C, lt_min hepsStar (by positivity), hc, hC, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X hric ρ hρ hρc
  have hmodelDepth : c / 2 ≤ modelDepth eps := by
    have h2 : eps ≤ 2 / c := hle.trans (min_le_right _ _)
    have h1 : c / 2 ≤ 1 / eps := by
      rw [show c / 2 = 1 / (2 / c) by field_simp]
      exact one_div_le_one_div_of_le heps h2
    simpa [modelDepth, one_div] using h1
  have hcarrier : ∀ i, Set.Icc (-(c / 2)) 0 ⊆ (X.interval i).carrier := by
    intro i x hx
    exact (normalizedSequence_modelDepth_window X heps i).1
      ⟨by linarith [hmodelDepth, hx.1], hx.2⟩
  refine terminalParabolicRmBallBoundAtSameTime_of_eventually X hcarrier ⟨C, hC, ?_⟩
  filter_upwards [hprop eps heps (hle.trans (min_le_left _ _)) sigma hsigma Phi hPhi X hric]
    with i hi
  intro t ht y hy
  exact hi t ht y (le_trans hy (ENNReal.ofReal_le_ofReal hρc))

theorem exists_terminalParabolicScalarBallBoundAtSameTime_modelScale
    {kappa K : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} I3 kappa) (hK : 0 ≤ K) :
    ∃ epsStar c C : ℝ, 0 < epsStar ∧ 0 < c ∧ 0 < C ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            (∀ i, ∀ s ∈ Set.Icc (-(c / 2)) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace I3 x,
              0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
                (X.term i).S.ricciAt s x (vec2 v v) ≤
                  ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
                    ((X.term i).S.base.metric s).inner x v v) →
              ∀ ρ : ℝ, 0 < ρ → ρ ≤ c / Real.sqrt 2 →
                TerminalParabolicScalarBallBoundAtSameTime X (-(c / 2)) ρ := by
  obtain ⟨epsStar, c, C, hepsStar, hc, hC, hprop⟩ :=
    exists_terminalParabolicRmBallBoundAtSameTime_modelScale hmod hK
  refine ⟨epsStar, c, (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt C,
    hepsStar, hc, ?_, ?_⟩
  · have h3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    rw [h3]
    positivity
  · intro eps heps hle sigma hsigma Phi hPhi X hric ρ hρ hρc
    exact terminalParabolicScalarBallBoundAtSameTime_of_rmBallBoundAtSameTime X
      (-(c / 2)) ρ (hprop eps heps hle sigma hsigma Phi hPhi X hric ρ hρ hρc)

theorem exists_terminalParabolicScalarBallBoundAtSameTime_baseScale
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} I3 kappa) :
    ∃ epsStar r C : ℝ, 0 < epsStar ∧ 0 < r ∧ 0 < C ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
            TerminalParabolicScalarBallBoundAtSameTime X 0 ρ := by
  obtain ⟨epsStar, r, C, hepsStar, hr, hC, hprop⟩ :=
    exists_eventually_scalar_le_at_boundedDistance (kappa := kappa) hmod
  refine ⟨epsStar, r, C, hepsStar, hr, hC, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X ρ hρ hρr
  refine terminalParabolicScalarBallBoundAtSameTime_of_eventually X ?_ ⟨C, hC, ?_⟩
  · intro i y hy
    rw [X.carrier_eq i]
    exact ⟨by linarith [X.depth_pos i, hy.1], hy.2⟩
  · filter_upwards [hprop eps heps hle sigma hsigma Phi hPhi X] with i hi
    intro t ht y hy
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    refine hi y ?_
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
    have hle' : (riemannianEDistOf (I := I3) ((X.term i).S.base.metric 0)
        (X.term i).basepoint y).toReal ≤ ρ := by
      simpa only [ENNReal.toReal_ofReal hρ.le] using hmono
    simpa only [metricDistance] using le_trans hle' hρr

theorem ricciTensorBoundProducer_of_uniformScalarBound_and_curvatureOperatorNonnegative
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} {C epsStar : ℝ} (hC : 0 < C) (hepsStar : 0 < epsStar)
    (hscal : ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
        ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M,
          (X.term i).S.scalar s x ≤ C)
    (hcone : ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
        ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M,
          metricAlgebraicCurvatureTensorAt (I := I3) ((X.term i).S.base.metric s) x ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I3) (M := (X.term i).M)) :
    RicciTensorBoundProducer.{u} kappa sigma Phi := by
  refine ⟨C / 2, by linarith, epsStar, hepsStar, ?_⟩
  intro eps heps hle X i s hs x v
  have hcone' := hcone eps heps hle X i s hs x
  have hscal' : metricScalarAt (I := I3) ((X.term i).S.base.metric s) x ≤ C :=
    hscal eps heps hle X i s hs x
  have hv : 0 ≤ ((X.term i).S.base.metric s).inner x v v := by
    by_cases hv0 : v = 0
    · simp [hv0]
    · exact (((X.term i).S.base.metric s).pos x v hv0).le
  have hdim : ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * (C / 2) = C := by
    have h3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    rw [h3]
    ring
  refine ⟨metricRicciAt_nonnegative_of_curvatureOperator_nonnegative (I := I3)
    (M := (X.term i).M) ((X.term i).S.base.metric s) x hcone' v, ?_⟩
  refine le_trans (metricRicciAt_le_half_scalar_mul_inner_of_curvatureOperator_nonnegative
    (I := I3) (M := (X.term i).M) ((X.term i).S.base.metric s) x hcone' v) ?_
  have hhalf : metricScalarAt (I := I3) ((X.term i).S.base.metric s) x / 2 ≤ C / 2 := by
    linarith
  have hstep : (metricScalarAt (I := I3) ((X.term i).S.base.metric s) x / 2) *
      ((X.term i).S.base.metric s).inner x v v ≤ (C / 2) *
        ((X.term i).S.base.metric s).inner x v v :=
    mul_le_mul_of_nonneg_right hhalf hv
  refine le_trans hstep ?_
  rw [hdim]
  have : C / 2 ≤ C := by linarith
  exact mul_le_mul_of_nonneg_right this hv

def TerminalParabolicRecenteredScalarBallBound (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ A ρ : ℝ, 0 < A → 0 < ρ → ∃ C : ℝ,
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
        ∀ t ∈ Set.Icc (-(modelDepth eps)) 0, ∀ z y : (X.term i).M,
          (X.term i).S.scalar t z ≤ A →
          riemannianEDistOf (I := I3) ((X.term i).S.base.metric t) z y ≤
            ENNReal.ofReal ρ →
          (X.term i).S.scalar t y ≤ C

def TerminalScalarBaseWindowBound (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∃ A : ℝ, 0 < A ∧
      ∀ i : ℕ, ∀ t ∈ Set.Icc (-(modelDepth eps)) 0,
        (X.term i).S.scalar t (X.term i).basepoint ≤ A

theorem terminalScalarBallBoundAtSameTimeProducer_of_recentered_and_baseWindow
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hbase : TerminalScalarBaseWindowBound.{u} kappa sigma Phi)
    (hrec : TerminalParabolicRecenteredScalarBallBound.{u} kappa sigma Phi) :
    TerminalScalarBallBoundAtSameTimeProducer.{u} kappa sigma Phi := by
  obtain ⟨e₁, he₁, hbase⟩ := hbase
  obtain ⟨e₂, he₂, hrec⟩ := hrec
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun eps hp hle X ρ hρ => ?_⟩
  obtain ⟨A, hA, hbp⟩ := hbase eps hp (hle.trans (min_le_left e₁ e₂)) X
  obtain ⟨C, hC⟩ := hrec eps hp (hle.trans (min_le_right e₁ e₂)) A ρ hA hρ
  exact ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right C 1), fun i t ht y hy =>
    le_trans (hC X i t ht (X.term i).basepoint y (hbp i t ht) hy) (le_max_left _ _)⟩

theorem bounded_curvature_at_distance_of_recentered_and_baseWindow_and_ricciTensorBound
    {kappa sigma K : ℝ} {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi) (hK : 0 ≤ K)
    (hbase : TerminalScalarBaseWindowBound.{u} kappa sigma Phi)
    (hrec : TerminalParabolicRecenteredScalarBallBound.{u} kappa sigma Phi)
    (hric : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
        ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace I3 x,
          0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
            (X.term i).S.ricciAt s x (vec2 v v) ≤
              ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
                ((X.term i).S.base.metric s).inner x v v) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X ∧ TerminalDerivativeBounds X :=
  bounded_curvature_at_distance_of_scalarBallBoundAtSameTime_and_ricciTensorBound hPhi hK
    (terminalScalarBallBoundAtSameTimeProducer_of_recentered_and_baseWindow hbase hrec) hric

theorem one_le_of_terminalParabolicScalarBallBoundAtSameTime {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi) {start ρ : ℝ}
    (hstart : start ≤ 0)
    (h : TerminalParabolicScalarBallBoundAtSameTime X start ρ) :
    ∃ C : ℝ, 0 < C ∧ 1 ≤ C ∧ ∀ i, ∀ t ∈ Set.Icc start 0, ∀ y : (X.term i).M,
      riemannianEDistOf (I := I3) ((X.term i).S.base.metric t) (X.term i).basepoint y ≤
        ENNReal.ofReal ρ →
      (X.term i).S.scalar t y ≤ C := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, hC, ?_, hb⟩
  have hmem : (0 : ℝ) ∈ Set.Icc start 0 := ⟨hstart, le_rfl⟩
  have hdist : riemannianEDistOf (I := I3) ((X.term 0).S.base.metric 0) (X.term 0).basepoint
      (X.term 0).basepoint ≤ ENNReal.ofReal ρ := by
    rw [riemannianEDistOf_self]
    exact zero_le
  have hbound := hb 0 0 hmem (X.term 0).basepoint hdist
  have hbase : (X.term 0).S.scalar 0 (X.term 0).basepoint = 1 := by
    simpa only [PointedFlowScalarAtBase, SolutionOn.scalar, SolutionFamily.scalar]
      using X.base_one 0
  rwa [hbase] at hbound

theorem one_div_eighty_one_le_of_rmBallBoundAtSameTime {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) {start ρ : ℝ} (hstart : start ≤ 0)
    (h : TerminalParabolicRmBallBoundAtSameTime X start ρ) :
    ∃ C : ℝ, 0 < C ∧ 1 / 81 ≤ C ∧ ∀ i, ∀ t ∈ Set.Icc start 0, ∀ y : (X.term i).M,
      riemannianEDistOf (I := I3) ((X.term i).S.base.metric t) (X.term i).basepoint y ≤
        ENNReal.ofReal ρ →
      curvDerivNormSq (I := I3) 0 ((X.term i).S.base.metric t) y ≤ C := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, hC, ?_, hb⟩
  have hmem : (0 : ℝ) ∈ Set.Icc start 0 := ⟨hstart, le_rfl⟩
  have hdist : riemannianEDistOf (I := I3) ((X.term 0).S.base.metric 0) (X.term 0).basepoint
      (X.term 0).basepoint ≤ ENNReal.ofReal ρ := by
    rw [riemannianEDistOf_self]
    exact zero_le
  have hrm : normSq0S (I := I3) ((X.term 0).S.base.metric 0) (X.term 0).basepoint 4
      (metricRm04At (I := I3) ((X.term 0).S.base.metric 0) (X.term 0).basepoint) ≤ C := by
    have hb0 := hb 0 0 hmem (X.term 0).basepoint hdist
    rwa [← rmNormSq_eq_curvDerivNormSq X 0 0 (X.term 0).basepoint] at hb0
  have hscal := DifferentialGeometry.Geometry.Curvature.scalar_abs_le_rm
    (I := I3) ((X.term 0).S.base.metric 0) (X.term 0).basepoint
  have hdim : Module.finrank ℝ (TangentSpace I3 (X.term 0).basepoint) =
      Module.finrank ℝ ThreeSpace := rfl
  rw [hdim] at hscal
  have hbase : (X.term 0).S.scalar 0 (X.term 0).basepoint = 1 := by
    simpa only [PointedFlowScalarAtBase, SolutionOn.scalar, SolutionFamily.scalar]
      using X.base_one 0
  have hle : (1 : ℝ) ≤ (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt C := by
    have h1 : (1 : ℝ) ≤ |metricScalarAt (I := I3) ((X.term 0).S.base.metric 0)
        (X.term 0).basepoint| := by
      rw [← hbase]
      exact le_abs_self _
    exact le_trans h1 (le_trans hscal (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hrm) (by positivity)))
  have h3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have h3r : ((Module.finrank ℝ ThreeSpace : ℕ) : ℝ) = 3 := by exact_mod_cast h3
  rw [h3r] at hle
  have hsqrt : (1 : ℝ) / 9 ≤ Real.sqrt C := by nlinarith [Real.sqrt_nonneg C]
  nlinarith [hsqrt, Real.sq_sqrt hC.le]

theorem standardRmNormSq3_roundSphere_scalar_one :
    standardRmNormSq3 (standardRmDiag3 (1 / 3) (1 / 3) (1 / 3)) = 1 / 3 := by
  rw [standardRmNormSq3_diag]
  norm_num [rmSecNormSq3, sec12Ric3, sec13Ric3, sec23Ric3]

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalParabolicScalarBallProducer.lean ======
