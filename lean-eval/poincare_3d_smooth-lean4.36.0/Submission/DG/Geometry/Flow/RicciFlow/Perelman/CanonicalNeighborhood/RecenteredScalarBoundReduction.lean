-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalLimitConstruction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/AncientExtensionTerminalInputs.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/RecenteredScalarBoundReduction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedScalarConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.LocalPropagation
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalBackwardExtension
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CrossModelDistanceTransfer
import Submission.DG.Geometry.Metric.Distance.Finiteness
import Submission.DG.Geometry.Comparison.HopfRinow.Proper

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalLimitConstruction.lean ======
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
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

def TerminalLimit.ofMetricCompactLimit {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} (hPhi : AdmissiblePinchingFunction Phi)
    (P : MetricCompactLimit.{u, 0, 0} (I := I3) (X.toFlowSequence.atTime 0))
    (hcanonical : ∀ k, P.convergence.metrics.domain k =
      CanonicalMetricCompactness.canonicalSourceData P.maps k)
    (capture : MetricSourceCapture P.maps)
    (precompact : ∀ i, IsCompact (closure (P.maps.partialDiffeomorph i).source))
    (connected_domains : ∀ i, IsConnected (P.maps.partialDiffeomorph i).source)
    (nested : ∀ i, closure (P.maps.partialDiffeomorph i).source ⊆
      (P.maps.partialDiffeomorph (i + 1)).source)
    (orientation : TangentOrientationSection P.limit.M)
    (orientation_preserved : ∀ i y, y ∈ (P.maps.partialDiffeomorph i).source →
      ∃ hf : Function.Bijective (mfderiv I3 I3 (P.maps.partialDiffeomorph i) y),
        PreservesTangentOrientationAt orientation (X.orientation (P.subseq i))
          (P.maps.partialDiffeomorph i) y hf)
    (scalar_bound : ∃ C : ℝ, ∀ x, metricScalarAt P.limit.metric x ≤ C)
    (noncollapse : ∃ kappa' : ℝ, 0 < kappa' ∧ MetricNoncollapsed P.limit kappa' (Set.Ioc 0 1))
    (hconnected : ConnectedSpace P.limit.M) :
    TerminalLimit X := by
  have hscalar_one : metricScalarAt P.limit.metric P.limit.basepoint = 1 :=
    DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.pointedScalar_base_eq_of_metricCG_canonical_domains
      P.convergence.metrics hcanonical
      (c := 1) (fun k => by
        have hk := X.base_one (P.subseq k)
        simp only [PointedFlowScalarAtBase, SolutionOn.scalar, SolutionFamily.scalar] at hk ⊢
        exact hk)
  exact {
    space := P.limit
    subseq := P.subseq
    strictMono := P.strictMono
    maps := P.maps
    converges := P.convergence.metrics
    canonical_domains := hcanonical
    capture := capture
    precompact := precompact
    connected_domains := connected_domains
    nested := nested
    connected := hconnected
    orientation := orientation
    orientation_preserved := orientation_preserved
    complete := P.limit_complete
    nonnegative := blowup_limit_nonnegative X hPhi
      P.limit P.subseq P.strictMono P.maps P.convergence.metrics hcanonical
    scalar_one := hscalar_one
    scalar_bound := scalar_bound
    noncollapse := noncollapse }

theorem terminal_limit_of_metric_compact_limit {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} (hPhi : AdmissiblePinchingFunction Phi)
    (P : MetricCompactLimit.{u, 0, 0} (I := I3) (X.toFlowSequence.atTime 0))
    (hcanonical : ∀ k, P.convergence.metrics.domain k =
      CanonicalMetricCompactness.canonicalSourceData P.maps k)
    (capture : MetricSourceCapture P.maps)
    (precompact : ∀ i, IsCompact (closure (P.maps.partialDiffeomorph i).source))
    (connected_domains : ∀ i, IsConnected (P.maps.partialDiffeomorph i).source)
    (nested : ∀ i, closure (P.maps.partialDiffeomorph i).source ⊆
      (P.maps.partialDiffeomorph (i + 1)).source)
    (orientation : TangentOrientationSection P.limit.M)
    (orientation_preserved : ∀ i y, y ∈ (P.maps.partialDiffeomorph i).source →
      ∃ hf : Function.Bijective (mfderiv I3 I3 (P.maps.partialDiffeomorph i) y),
        PreservesTangentOrientationAt orientation (X.orientation (P.subseq i))
          (P.maps.partialDiffeomorph i) y hf)
    (scalar_bound : ∃ C : ℝ, ∀ x, metricScalarAt P.limit.metric x ≤ C)
    (noncollapse : ∃ kappa' : ℝ, 0 < kappa' ∧ MetricNoncollapsed P.limit kappa' (Set.Ioc 0 1))
    (hconnected : ConnectedSpace P.limit.M) :
    Nonempty (TerminalLimit X) :=
  ⟨TerminalLimit.ofMetricCompactLimit hPhi P hcanonical capture precompact connected_domains nested
    orientation orientation_preserved scalar_bound noncollapse hconnected⟩

theorem terminal_limit_global_bound_of_frontier {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hkappa : 0 < kappa) (hsigma : 0 < sigma) (hPhi : AdmissiblePinchingFunction Phi)
    (hcompactness : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X → TerminalDerivativeBounds X →
        ∃ P : MetricCompactLimit.{u, 0, 0} (I := I3) (X.toFlowSequence.atTime 0),
          (∀ k, P.convergence.metrics.domain k =
            CanonicalMetricCompactness.canonicalSourceData P.maps k) ∧
          ConnectedSpace P.limit.M ∧
          MetricSourceCapture P.maps ∧
          (∀ i, IsCompact (closure (P.maps.partialDiffeomorph i).source)) ∧
          (∀ i, IsConnected (P.maps.partialDiffeomorph i).source) ∧
          (∀ i, closure (P.maps.partialDiffeomorph i).source ⊆
            (P.maps.partialDiffeomorph (i + 1)).source) ∧
          (∃ o : TangentOrientationSection P.limit.M,
            ∀ i y, y ∈ (P.maps.partialDiffeomorph i).source →
              ∃ hf : Function.Bijective (mfderiv I3 I3 (P.maps.partialDiffeomorph i) y),
                PreservesTangentOrientationAt o (X.orientation (P.subseq i))
                  (P.maps.partialDiffeomorph i) y hf) ∧
          (∃ C : ℝ, ∀ x, metricScalarAt P.limit.metric x ≤ C) ∧
          (∃ kappa' : ℝ, 0 < kappa' ∧ MetricNoncollapsed P.limit kappa' (Set.Ioc 0 1))) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X → TerminalDerivativeBounds X → Nonempty (TerminalLimit X) := by
  let _ := hkappa
  let _ := hsigma
  obtain ⟨epsStar, hpos, h⟩ := hcompactness
  refine ⟨epsStar, hpos, fun eps heps hle X hb hd => ?_⟩
  obtain ⟨P, hcanonical, hconn, hcap, hpre, hcd, hnested, ⟨o, hor⟩, hsb, hnc⟩ :=
    h eps heps hle X hb hd
  exact terminal_limit_of_metric_compact_limit hPhi P hcanonical hcap hpre hcd hnested o hor
    hsb hnc hconn


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalLimitConstruction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/AncientExtensionTerminalInputs.lean ======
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
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

def TerminalCompactnessInput (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
      BoundedAtDistance X → TerminalDerivativeBounds X →
      ∃ P : MetricCompactLimit.{u, 0, 0} (I := I3) (X.toFlowSequence.atTime 0),
        (∀ k : ℕ, P.convergence.metrics.domain k =
          CanonicalMetricCompactness.canonicalSourceData P.maps k) ∧
        ConnectedSpace P.limit.M ∧
        MetricSourceCapture P.maps ∧
        (∀ i : ℕ, IsCompact (closure (P.maps.partialDiffeomorph i).source)) ∧
        (∀ i : ℕ, IsConnected (P.maps.partialDiffeomorph i).source) ∧
        (∀ i : ℕ, closure (P.maps.partialDiffeomorph i).source ⊆
          (P.maps.partialDiffeomorph (i + 1)).source) ∧
        (∃ o : TangentOrientationSection P.limit.M,
          ∀ i y, y ∈ (P.maps.partialDiffeomorph i).source →
            ∃ hf : Function.Bijective (mfderiv I3 I3 (P.maps.partialDiffeomorph i) y),
              PreservesTangentOrientationAt o (X.orientation (P.subseq i))
                (P.maps.partialDiffeomorph i) y hf) ∧
        (∃ C : ℝ, ∀ x, metricScalarAt P.limit.metric x ≤ C) ∧
        (∃ kappa' : ℝ, 0 < kappa' ∧ MetricNoncollapsed P.limit kappa' (Set.Ioc 0 1))

theorem terminal_limit_global_bound_of_compactnessInput {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hkappa : 0 < kappa) (hsigma : 0 < sigma) (hPhi : AdmissiblePinchingFunction Phi)
    (h : TerminalCompactnessInput.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X → TerminalDerivativeBounds X → Nonempty (TerminalLimit X) :=
  terminal_limit_global_bound_of_frontier hkappa hsigma hPhi h

def TerminalSlabInputShell (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X),
      TerminalLimitSlabInputs X L

theorem first_backward_slab_of_slabInputShell {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hkappa : 0 < kappa) (hsigma : 0 < sigma) (hPhi : AdmissiblePinchingFunction Phi)
    (h : TerminalSlabInputShell.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X),
        ∃ delta : ℝ, ∃ hd : 0 < delta,
          Nonempty (BackwardExtension L (RealTimeInterval.closed (-delta) 0 (by linarith))) := by
  let _ := hkappa
  let _ := hsigma
  let _ := hPhi
  exact first_backward_slab_of_terminal_limit_slab_inputs h

def TerminalLocalPropagationBound (kappa : ℝ) (c : ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in Filter.atTop,
        ∀ s ∈ Set.Icc (-(X.depth i / 2)) 0, ∀ z : (X.term i).M,
          Set.Icc (s - c / (1 + |(X.term i).S.scalar s z|)) s ⊆ (X.interval i).carrier ∧
            ∀ y v, (y, v) ∈ frozenBackwardCylinder (X.term i).S z s c c
              (1 + |(X.term i).S.scalar s z|) →
              (X.term i).S.scalar v y ≤ 4 * (1 + |(X.term i).S.scalar s z|)

theorem exists_scalar_le_of_mem_recenteredBall_of_localPropagation {kappa : ℝ} {c : ℝ}
    (hc : 0 < c) (hlocal : TerminalLocalPropagationBound.{u} kappa c) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
        ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in Filter.atTop,
            ∀ s ∈ Set.Icc (-(X.depth i / 2)) 0, ∀ z y : (X.term i).M,
              (X.term i).S.scalar s z ≤ A →
              metricDistance ((X.term i).S.base.metric s) z y ≤
                c / Real.sqrt (1 + max A (6 * Phi 0)) →
                (X.term i).S.scalar s y ≤ 4 * (1 + max A (6 * Phi 0)) := by
  obtain ⟨epsStar, hepsStar, hprop⟩ := hlocal
  refine ⟨epsStar, hepsStar, fun eps heps hle sigma hsigma Phi hPhi A hA => ?_⟩
  have hPhi0 : 0 < Phi 0 := hPhi.pos 0
  have hLam : 0 < 1 + max A (6 * Phi 0) := by linarith [le_max_right A (6 * Phi 0)]
  refine ⟨4 * (1 + max A (6 * Phi 0)), by linarith, fun X => ?_⟩
  filter_upwards [hprop eps heps hle sigma hsigma Phi hPhi X,
    X.scale_tendsto.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with i hcyl hscale
  intro s hs z y hz hd
  have hdim3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hcarrier : s ∈ (X.interval i).carrier := by
    rw [X.carrier_eq i]
    exact ⟨by linarith [X.depth_pos i, hs.1], hs.2⟩
  have hlow : -6 * Phi 0 ≤ (X.term i).S.scalar s z := by
    have h := neg_six_mul_phi_zero_le_scalar (hPhi.rescale (X.scale_pos i))
      (X.pinching i) hdim3 hcarrier z
    have hres : rescalePinchingFunction (X.scale i) Phi 0 = (X.scale i)⁻¹ * Phi 0 := by
      simp only [rescalePinchingFunction, mul_zero]
    rw [hres] at h
    have hinv : (X.scale i)⁻¹ * Phi 0 ≤ Phi 0 := by
      have h1 : (X.scale i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hscale
      nlinarith [hPhi0]
    linarith
  have hL : 1 + |(X.term i).S.scalar s z| ≤ 1 + max A (6 * Phi 0) := by
    have habs : |(X.term i).S.scalar s z| ≤ max A (6 * Phi 0) :=
      abs_le.mpr ⟨by linarith [le_max_right A (6 * Phi 0), hlow],
        le_trans hz (le_max_left A (6 * Phi 0))⟩
    linarith
  have hLpos : 0 < 1 + |(X.term i).S.scalar s z| := by positivity
  have hrad : c / Real.sqrt (1 + max A (6 * Phi 0)) ≤
      c / Real.sqrt (1 + |(X.term i).S.scalar s z|) :=
    div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr hLpos) (Real.sqrt_le_sqrt hL)
  have hmem : (y, s) ∈ frozenBackwardCylinder (X.term i).S z s c c
      (1 + |(X.term i).S.scalar s z|) := by
    refine ⟨?_, ?_⟩
    · refine le_trans ?_ (ENNReal.ofReal_le_ofReal hrad)
      have : PreconnectedSpace (X.term i).M := (X.connected i).toPreconnectedSpace
      have hfin : riemannianEDistOf (I := I3) ((X.term i).S.base.metric s) z y ≠ ⊤ :=
        riemannianEDistOf_ne_top (I := I3) ((X.term i).S.base.metric s) z y
      exact (ENNReal.le_ofReal_iff_toReal_le hfin
        (div_pos hc (Real.sqrt_pos.mpr hLam)).le).mpr
        (by simpa only [metricDistance] using hd)
    · refine ⟨?_, le_rfl⟩
      have hcL : 0 < c / (1 + |(X.term i).S.scalar s z|) := div_pos hc hLpos
      linarith
  obtain ⟨-, hbound⟩ := hcyl s hs z
  exact le_trans (hbound y s hmem) (by linarith)

def RecenteredScalarBoundBeyondRadius (kappa sigma : ℝ) (Phi : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ A D : ℝ, 0 < A → 0 ≤ D → c / Real.sqrt (1 + max A (6 * Phi 0)) < D →
      ∃ C : ℝ, ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in Filter.atTop,
        ∀ s ∈ Set.Icc (-(X.depth i / 2)) 0, ∀ z y : (X.term i).M,
          (X.term i).S.scalar s z ≤ A →
          metricDistance ((X.term i).S.base.metric s) z y ≤ D →
            (X.term i).S.scalar s y ≤ C

theorem recentered_source_bound_of_beyondRadius {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsigma : 0 < sigma) (hPhi : AdmissiblePinchingFunction Phi) {c : ℝ} (hc : 0 < c)
    (hlocal : TerminalLocalPropagationBound.{u} kappa c)
    (hfar : RecenteredScalarBoundBeyondRadius.{u} kappa sigma Phi c) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ A D : ℝ, 0 ≤ D → ∃ C : ℝ,
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in Filter.atTop,
          ∀ s ∈ Set.Icc (-(X.depth i / 2)) 0, ∀ z y : (X.term i).M,
            (X.term i).S.scalar s z ≤ A →
            metricDistance ((X.term i).S.base.metric s) z y ≤ D →
              (X.term i).S.scalar s y ≤ C := by
  obtain ⟨epsStarL, hepsStarL, hloc⟩ :=
    exists_scalar_le_of_mem_recenteredBall_of_localPropagation hc hlocal
  obtain ⟨epsStarF, hepsStarF, hfar⟩ := hfar
  refine ⟨min epsStarL epsStarF, lt_min hepsStarL hepsStarF, fun eps heps hle A D hD => ?_⟩
  have hleL : eps ≤ epsStarL := le_trans hle (min_le_left _ _)
  have hleF : eps ≤ epsStarF := le_trans hle (min_le_right _ _)
  have hA' : 0 < max A 1 := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  by_cases hDle : D ≤ c / Real.sqrt (1 + max (max A 1) (6 * Phi 0))
  · obtain ⟨_C, _hC, hbound⟩ := hloc eps heps hleL sigma hsigma Phi hPhi (max A 1) hA'
    exact ⟨4 * (1 + max (max A 1) (6 * Phi 0)), fun X => by
      filter_upwards [hbound X] with i hi
      intro s hs z y hz hd
      exact hi s hs z y (le_trans hz (le_max_left A 1)) (le_trans hd hDle)⟩
  · obtain ⟨C, hbound⟩ := hfar eps heps hleF (max A 1) D hA' hD (lt_of_not_ge hDle)
    exact ⟨C, fun X => by
      filter_upwards [hbound X] with i hi
      intro s hs z y hz hd
      exact hi s hs z y (le_trans hz (le_max_left A 1)) hd⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/AncientExtensionTerminalInputs.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/RecenteredScalarBoundReduction.lean ======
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
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

private theorem recenteredScalarBoundBeyondRadius_of_pos
    {kappa sigma c c' : ℝ} {Phi : ℝ → ℝ}
    (hc : 0 < c) (hc' : 0 < c')
    (h : RecenteredScalarBoundBeyondRadius.{u} kappa sigma Phi c') :
    RecenteredScalarBoundBeyondRadius.{u} kappa sigma Phi c := by
  obtain ⟨epsStar, hepsStar, hmain⟩ := h
  refine ⟨epsStar, hepsStar, fun eps heps hle A D hA hD hrad => ?_⟩
  have hsqrtpos : 0 < Real.sqrt (1 + max A (6 * Phi 0)) :=
    Real.sqrt_pos.mpr (by linarith [le_max_left A (6 * Phi 0)])
  have hDpos : 0 < D := lt_of_lt_of_le (div_pos hc hsqrtpos) hrad.le
  have hsqpos : 0 < c' / D := div_pos hc' hDpos
  have hA'le : (c' / D) ^ 2 ≤ max (max A ((c' / D) ^ 2)) (6 * Phi 0) :=
    le_trans (le_max_right A ((c' / D) ^ 2)) (le_max_left _ _)
  have hsqrt : c' / D < Real.sqrt (1 + max (max A ((c' / D) ^ 2)) (6 * Phi 0)) := by
    have hlt : (c' / D) ^ 2 < 1 + max (max A ((c' / D) ^ 2)) (6 * Phi 0) := by linarith
    have h := Real.sqrt_lt_sqrt (sq_nonneg (c' / D)) hlt
    rwa [Real.sqrt_sq_eq_abs, abs_of_pos hsqpos] at h
  have hrad' : c' / Real.sqrt (1 + max (max A ((c' / D) ^ 2)) (6 * Phi 0)) < D := by
    have h := div_lt_div_of_pos_left hc' hsqpos hsqrt
    rwa [div_div_cancel₀ (ne_of_gt hc')] at h
  obtain ⟨C, hC⟩ := hmain eps heps hle (max A ((c' / D) ^ 2)) D
    (lt_of_lt_of_le hA (le_max_left _ _)) hD hrad'
  exact ⟨C, fun X => by
    filter_upwards [hC X] with i hi
    intro s hs z y hz hd
    exact hi s hs z y (le_trans hz (le_max_left A ((c' / D) ^ 2))) hd⟩

theorem recenteredScalarBoundBeyondRadius_iff_of_pos {kappa sigma c c' : ℝ} {Phi : ℝ → ℝ}
    (hc : 0 < c) (hc' : 0 < c') :
    RecenteredScalarBoundBeyondRadius.{u} kappa sigma Phi c ↔
      RecenteredScalarBoundBeyondRadius.{u} kappa sigma Phi c' :=
  ⟨recenteredScalarBoundBeyondRadius_of_pos hc' hc,
    recenteredScalarBoundBeyondRadius_of_pos hc hc'⟩

theorem recenteredScalarBoundBeyondRadius_iff_one {kappa sigma c : ℝ} {Phi : ℝ → ℝ}
    (hc : 0 < c) :
    RecenteredScalarBoundBeyondRadius.{u} kappa sigma Phi c ↔
      RecenteredScalarBoundBeyondRadius.{u} kappa sigma Phi 1 :=
  recenteredScalarBoundBeyondRadius_iff_of_pos hc one_pos

def RecenteredSourceBound (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ A D : ℝ, 0 ≤ D → ∃ C : ℝ,
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in Filter.atTop,
        ∀ s ∈ Set.Icc (-(X.depth i / 2)) 0, ∀ z y : (X.term i).M,
          (X.term i).S.scalar s z ≤ A →
          metricDistance ((X.term i).S.base.metric s) z y ≤ D →
            (X.term i).S.scalar s y ≤ C

theorem recentered_source_bound_of_canonical_beyondRadius {kappa sigma c : ℝ} {Phi : ℝ → ℝ}
    (hsigma : 0 < sigma) (hPhi : AdmissiblePinchingFunction Phi) (hc : 0 < c)
    (hlocal : TerminalLocalPropagationBound.{u} kappa c)
    (hfar : RecenteredScalarBoundBeyondRadius.{u} kappa sigma Phi 1) :
    RecenteredSourceBound.{u} kappa sigma Phi :=
  recentered_source_bound_of_beyondRadius hsigma hPhi hc hlocal
    ((recenteredScalarBoundBeyondRadius_iff_one hc).mpr hfar)

def TerminalSliceScalarTransfer (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∃ eta : ℝ, 0 ≤ eta ∧ eta ≤ 1 / 4 ∧
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
        (J : RealTimeInterval) (B : BackwardExtension L J),
        ∀ s : ℝ, s ∈ J.carrier → ∀ K : Set L.space.M, IsCompact K →
          ∀ᶠ i in Filter.atTop, ∀ y ∈ K,
            |B.solution.scalar s y -
              (X.term (L.subseq (B.subseq i))).S.scalar s
                (L.maps.partialDiffeomorph (B.subseq i) y)| ≤ eta

theorem eventually_mem_backwardWindow {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : RealTimeInterval} (B : BackwardExtension L J) {s : ℝ} (hs : s ∈ J.carrier) :
    ∀ᶠ i in Filter.atTop,
      s ∈ Set.Icc (-(X.depth (L.subseq (B.subseq i)) / 2)) 0 := by
  have hcomp := B.convergence (∅ : Set L.space.M) isCompact_empty s s le_rfl
    (by simpa only [Set.Icc_self, Set.singleton_subset_iff] using hs) 0 1 one_pos
  have hsle : s ≤ 0 := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hcomp
    have hwin := (hN N le_rfl).1 (Set.left_mem_Icc.mpr le_rfl)
    simp only [Function.comp_apply] at hwin
    rw [X.carrier_eq (L.subseq (B.subseq N))] at hwin
    exact hwin.2
  have hσ : Filter.Tendsto (fun i => X.depth (L.subseq (B.subseq i)))
      Filter.atTop Filter.atTop :=
    X.depth_tendsto.comp (L.strictMono.tendsto_atTop.comp B.strictMono.tendsto_atTop)
  filter_upwards [hσ.eventually (Filter.eventually_ge_atTop (-(2 * s)))] with i hi
  exact ⟨by linarith, hsle⟩

theorem metricDistance_slice_transfer {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : RealTimeInterval} (B : BackwardExtension L J) {s : ℝ} (hs : s ∈ J.carrier)
    {eps₀ rho : ℝ} (he₀ : 0 < eps₀) (he₁ : eps₀ ≤ 1 / 2) (hrho : 0 ≤ rho)
    {z y : L.space.M}
    (hd : metricDistance (B.solution.base.metric s) z y ≤ rho) :
    ∀ᶠ i in Filter.atTop,
      metricDistance ((X.term (L.subseq (B.subseq i))).S.base.metric s)
          (L.maps.partialDiffeomorph (B.subseq i) z)
          (L.maps.partialDiffeomorph (B.subseq i) y) ≤
        Real.sqrt (1 + eps₀) * rho := by
  have hR : 0 < 12 * (rho + 1) := by linarith
  have hrs : RiemannianMetricComplete (I := I3) (B.solution.base.metric s) :=
    ⟨MetricComplete.complete { L.space with metric := B.solution.base.metric s }
      (B.complete s hs)⟩
  have hK : IsCompact
      (riemannianClosedBallOf (I := I3) (B.solution.base.metric s) z (12 * (rho + 1))) :=
    RiemannianMetricComplete.closedEBall_isCompact hrs z (12 * (rho + 1))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (B.convergence (riemannianClosedBallOf (I := I3) (B.solution.base.metric s) z
        (12 * (rho + 1))) hK s s le_rfl
      (by simpa only [Set.Icc_self, Set.singleton_subset_iff] using hs) 4 eps₀ he₀)
  filter_upwards [Filter.eventually_ge_atTop N] with i hi
  obtain ⟨-, hsrc, hne⟩ := hN i hi
  obtain ⟨C⟩ := hne
  have hequiv : ∀ y' ∈ riemannianClosedBallOf (I := I3) (B.solution.base.metric s) z
      (12 * (rho + 1)), ∀ v : TangentSpace I3 y',
      (1 - eps₀) * (B.solution.base.metric s).inner y' v v ≤
          ((X.term (L.subseq (B.subseq i))).S.base.metric s).inner
            (L.maps.partialDiffeomorph (B.subseq i) y')
            (mfderiv I3 I3 (L.maps.partialDiffeomorph (B.subseq i)) y' v)
            (mfderiv I3 I3 (L.maps.partialDiffeomorph (B.subseq i)) y' v) ∧
        ((X.term (L.subseq (B.subseq i))).S.base.metric s).inner
            (L.maps.partialDiffeomorph (B.subseq i) y')
            (mfderiv I3 I3 (L.maps.partialDiffeomorph (B.subseq i)) y' v)
            (mfderiv I3 I3 (L.maps.partialDiffeomorph (B.subseq i)) y' v) ≤
          (1 + eps₀) * (B.solution.base.metric s).inner y' v v := by
    intro y' hy' v
    have heq := C.pullback_eq s y' hy' (fun _ => v)
    have hcm := C.equivalence s (Set.left_mem_Icc.mpr le_rfl) y' hy' v
    exact ⟨hcm.1.trans (le_of_eq heq), (le_of_eq heq.symm).trans hcm.2⟩
  have hroom : Real.sqrt (1 + eps₀) * (3 * rho) <
      Real.sqrt (1 - eps₀) * (12 * (rho + 1)) := by
    have h1 : Real.sqrt (1 + eps₀) ≤ 3 / 2 := by
      have hs1 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + eps₀ by linarith)
      nlinarith [Real.sqrt_nonneg (1 + eps₀)]
    have h2 : (1 / 2 : ℝ) ≤ Real.sqrt (1 - eps₀) := by
      have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - eps₀ by linarith)
      nlinarith [Real.sqrt_nonneg (1 - eps₀)]
    have hL : Real.sqrt (1 + eps₀) * (3 * rho) ≤ (3 / 2) * (3 * rho) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have hRu : (1 / 2 : ℝ) * (12 * (rho + 1)) ≤
        Real.sqrt (1 - eps₀) * (12 * (rho + 1)) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    linarith
  have : PreconnectedSpace L.space.M := L.connected.toPreconnectedSpace
  have hfin : riemannianEDistOf (I := I3) (B.solution.base.metric s) z y ≠ ⊤ :=
    riemannianEDistOf_ne_top (I := I3) (B.solution.base.metric s) z y
  have hymem : y ∈ riemannianClosedBallOf (I := I3) (B.solution.base.metric s) z rho :=
    (ENNReal.le_ofReal_iff_toReal_le hfin hrho).mpr hd
  have hzmem : z ∈ riemannianClosedBallOf (I := I3) (B.solution.base.metric s) z rho :=
    (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top (I := I3)
      (B.solution.base.metric s) z z) hrho).mpr (by rw [riemannianEDistOf_self]; simpa using hrho)
  have hmain := (crossModel_toReal_transfer (h := B.solution.base.metric s)
    (g := (X.term (L.subseq (B.subseq i))).S.base.metric s)
    (F := L.maps.partialDiffeomorph (B.subseq i)) z hR he₀.le (by linarith) hrho hK hsrc
    hequiv hroom z hzmem y hymem).2
  exact hmain.trans (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _))

theorem uniform_moving_slice_propagation_of_recenteredSourceBound_and_scalarTransfer
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsrc : RecenteredSourceBound.{u} kappa sigma Phi)
    (htr : TerminalSliceScalarTransfer.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ A D : ℝ, 0 ≤ D → ∃ C : ℝ,
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
          (J : RealTimeInterval) (B : BackwardExtension L J),
          ∀ s ∈ J.carrier, ∀ z y : L.space.M,
            B.solution.scalar s z ≤ A →
            metricDistance (B.solution.base.metric s) z y ≤ D →
              B.solution.scalar s y ≤ C := by
  obtain ⟨e₁, he₁, hsrc⟩ := hsrc
  obtain ⟨e₂, he₂, htr⟩ := htr
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun eps heps hle A D hD => ?_⟩
  have hle₁ : eps ≤ e₁ := le_trans hle (min_le_left _ _)
  have hle₂ : eps ≤ e₂ := le_trans hle (min_le_right _ _)
  obtain ⟨C₀, hC₀⟩ := hsrc eps heps hle₁ (A + 1) (D + 1) (by linarith)
  obtain ⟨eta, heta0, heta, htr⟩ := htr eps heps hle₂
  refine ⟨C₀ + 1, fun X L J B s hs z y hz hd => ?_⟩
  have he₀ : 0 < min (1 / 2 : ℝ) (1 / (D + 1) ^ 2) :=
    lt_min (by norm_num) (by positivity)
  have he₁' : min (1 / 2 : ℝ) (1 / (D + 1) ^ 2) ≤ 1 / 2 := min_le_left _ _
  have hsq : Real.sqrt (1 + min (1 / 2 : ℝ) (1 / (D + 1) ^ 2)) * D ≤ D + 1 := by
    have hle : min (1 / 2 : ℝ) (1 / (D + 1) ^ 2) ≤ 1 / (D + 1) ^ 2 := min_le_right _ _
    have hroot : Real.sqrt (1 + min (1 / 2 : ℝ) (1 / (D + 1) ^ 2)) ≤
        1 + 1 / (D + 1) ^ 2 := by
      have hs1 := Real.sq_sqrt
        (show (0 : ℝ) ≤ 1 + min (1 / 2 : ℝ) (1 / (D + 1) ^ 2) by positivity)
      nlinarith [Real.sqrt_nonneg (1 + min (1 / 2 : ℝ) (1 / (D + 1) ^ 2)), hle,
        sq_nonneg (1 / (D + 1) ^ 2)]
    have hpos : 0 < (D + 1) ^ 2 := by positivity
    have hkey : 1 / (D + 1) ^ 2 * D ≤ 1 := by
      have h1 : 1 / (D + 1) ^ 2 * D = D / (D + 1) ^ 2 := by ring
      rw [h1, div_le_one hpos]
      nlinarith
    calc Real.sqrt (1 + min (1 / 2 : ℝ) (1 / (D + 1) ^ 2)) * D
        ≤ (1 + 1 / (D + 1) ^ 2) * D := mul_le_mul_of_nonneg_right hroot hD
      _ = D + 1 / (D + 1) ^ 2 * D := by ring
      _ ≤ D + 1 := by linarith
  have hK : IsCompact ({z, y} : Set L.space.M) :=
    ((Set.finite_singleton y).insert z).isCompact
  have hdiag : Filter.Tendsto (fun i => L.subseq (B.subseq i)) Filter.atTop Filter.atTop :=
    L.strictMono.tendsto_atTop.comp B.strictMono.tendsto_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (((htr X L J B s hs {z, y} hK).and
        (metricDistance_slice_transfer B hs he₀ he₁' hD hd)).and
      ((hdiag.eventually (hC₀ X)).and (eventually_mem_backwardWindow B hs)))
  obtain ⟨⟨hscal, hdist⟩, hsrcAt, hwin⟩ := hN N le_rfl
  have hzK : z ∈ ({z, y} : Set L.space.M) := by simp
  have hyK : y ∈ ({z, y} : Set L.space.M) := by simp
  have hzabs := hscal z hzK
  have hyabs := hscal y hyK
  have hsrcz : (X.term (L.subseq (B.subseq N))).S.scalar s
      (L.maps.partialDiffeomorph (B.subseq N) z) ≤ A + 1 := by
    have h1 : (X.term (L.subseq (B.subseq N))).S.scalar s
        (L.maps.partialDiffeomorph (B.subseq N) z) ≤ B.solution.scalar s z + eta := by
      linarith [(abs_le.mp hzabs).1]
    linarith
  have hsrcd : metricDistance ((X.term (L.subseq (B.subseq N))).S.base.metric s)
      (L.maps.partialDiffeomorph (B.subseq N) z)
      (L.maps.partialDiffeomorph (B.subseq N) y) ≤ D + 1 :=
    le_trans hdist hsq
  have hbound := hsrcAt s hwin (L.maps.partialDiffeomorph (B.subseq N) z)
    (L.maps.partialDiffeomorph (B.subseq N) y) hsrcz hsrcd
  have hyup : B.solution.scalar s y ≤
      (X.term (L.subseq (B.subseq N))).S.scalar s
        (L.maps.partialDiffeomorph (B.subseq N) y) + eta := by
    linarith [(abs_le.mp hyabs).2]
  linarith

theorem uniform_moving_slice_propagation_of_canonical_beyondRadius_and_scalarTransfer
    {kappa sigma c : ℝ} {Phi : ℝ → ℝ}
    (hsigma : 0 < sigma) (hPhi : AdmissiblePinchingFunction Phi) (hc : 0 < c)
    (hlocal : TerminalLocalPropagationBound.{u} kappa c)
    (hfar : RecenteredScalarBoundBeyondRadius.{u} kappa sigma Phi 1)
    (htr : TerminalSliceScalarTransfer.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ A D : ℝ, 0 ≤ D → ∃ C : ℝ,
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
          (J : RealTimeInterval) (B : BackwardExtension L J),
          ∀ s ∈ J.carrier, ∀ z y : L.space.M,
            B.solution.scalar s z ≤ A →
            metricDistance (B.solution.base.metric s) z y ≤ D →
              B.solution.scalar s y ≤ C :=
  uniform_moving_slice_propagation_of_recenteredSourceBound_and_scalarTransfer
    (recentered_source_bound_of_canonical_beyondRadius hsigma hPhi hc hlocal hfar) htr


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/RecenteredScalarBoundReduction.lean ======
