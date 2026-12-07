-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/DistanceCurvatureEscape.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornBoundedCurvatureFrontier.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NormalizedLocalCompactness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornStructure
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalParabolicScalarBallProducer

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/DistanceCurvatureEscape.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem curvatureBoundedWithin_of_terminalParabolicScalarBallBoundAtSameTime
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    {start ρ : ℝ} (hstart : start ≤ 0) (hρ : 0 ≤ ρ)
    (h : TerminalParabolicScalarBallBoundAtSameTime X start ρ) :
    CurvatureBoundedWithin X ρ := by
  obtain ⟨C, _hC, hb⟩ := h
  refine ⟨C, fun i y hy => ?_⟩
  refine hb i 0 ⟨hstart, le_rfl⟩ y ?_
  have : PreconnectedSpace (X.term i).M := (X.connected i).toPreconnectedSpace
  refine (ENNReal.le_ofReal_iff_toReal_le
    (riemannianEDistOf_ne_top (I := I3) ((X.term i).S.base.metric 0)
      (X.term i).basepoint y) hρ).mpr ?_
  simpa only [metricDistance] using hy.le

theorem exists_pos_curvatureBoundedWithin_of_modelScale {kappa : ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} I3 kappa) :
    ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r := by
  obtain ⟨epsStar, r, _C, hepsStar, hr, _hC, hprop⟩ :=
    exists_terminalParabolicScalarBallBoundAtSameTime_baseScale (kappa := kappa) hmod
  exact ⟨epsStar, r, hepsStar, hr, fun eps heps hle sigma hsigma Phi hPhi X =>
    curvatureBoundedWithin_of_terminalParabolicScalarBallBoundAtSameTime X le_rfl hr.le
      (hprop eps heps hle sigma hsigma Phi hPhi X r hr le_rfl)⟩

theorem positiveDistanceCurvatureEscape_of_not_boundedAtDistance_of_modelScale
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} I3 kappa) :
    ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            ¬ BoundedAtDistance X → PositiveDistanceCurvatureEscape X := by
  obtain ⟨epsStar, r, hepsStar, hr, hbound⟩ :=
    exists_pos_curvatureBoundedWithin_of_modelScale (kappa := kappa) hmod
  exact ⟨epsStar, r, hepsStar, hr, fun eps heps hle sigma hsigma Phi hPhi X hfail =>
    positiveDistanceCurvatureEscape_of_curvatureBoundedWithin X hfail hr
      (hbound eps heps hle sigma hsigma Phi hPhi X)⟩

theorem not_boundedAtDistance_of_distanceCurvatureEscape {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (h : DistanceCurvatureEscape X) : ¬ BoundedAtDistance X := by
  obtain ⟨radius, hnonneg, _hbdd, hunbdd⟩ := h
  intro hb
  obtain ⟨C, hC⟩ := hb (radius + 1) (by linarith)
  obtain ⟨i, y, hy, hcy⟩ := hunbdd (radius + 1) (by linarith) C
  exact absurd (hC i y hy.le) (not_le.mpr hcy)

theorem distanceCurvatureEscape_iff_not_boundedAtDistance {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi) :
    DistanceCurvatureEscape X ↔ ¬ BoundedAtDistance X :=
  ⟨not_boundedAtDistance_of_distanceCurvatureEscape X,
    distanceCurvatureEscape_of_not_boundedAtDistance X⟩

theorem distanceCurvatureEscape_of_positiveDistanceCurvatureEscape {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} {X : NormalizedSequence.{u} eps kappa sigma Phi}
    (h : PositiveDistanceCurvatureEscape X) : DistanceCurvatureEscape X := by
  obtain ⟨radius, hpos, hinner, houter⟩ := h
  exact ⟨radius, hpos.le, hinner, houter⟩

theorem distanceCurvatureEscape_of_finiteControlledRadius {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} {X : NormalizedSequence.{u} eps kappa sigma Phi}
    (h : FiniteControlledRadius X) : DistanceCurvatureEscape X := by
  refine ⟨h.radius, h.radius_pos.le, fun r hr hlt => h.inner_bound r hr hlt, ?_⟩
  intro r hr C
  have hclose : ∀ᶠ i in Filter.atTop,
      metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint (h.points i) < r :=
    h.distance_limit.eventually (eventually_lt_nhds hr)
  have hlarge : ∀ᶠ i in Filter.atTop, C < (X.term i).S.scalar 0 (h.points i) :=
    h.curvature_limit.eventually_gt_atTop C
  obtain ⟨i, hi⟩ := (hclose.and hlarge).exists
  exact ⟨i, h.points i, hi.1, hi.2⟩

theorem realizedDistanceCurvatureEscape_of_finiteControlledRadius {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} {X : NormalizedSequence.{u} eps kappa sigma Phi}
    (h : FiniteControlledRadius X) : RealizedDistanceCurvatureEscape X :=
  ⟨h.radius, h.radius_pos, fun r hr hlt => h.inner_bound r hr hlt,
    h.points, h.distance_limit, h.curvature_limit⟩

theorem nonempty_finiteControlledRadius_iff_realizedDistanceCurvatureEscape {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi) :
    Nonempty (FiniteControlledRadius X) ↔ RealizedDistanceCurvatureEscape X :=
  ⟨fun h => realizedDistanceCurvatureEscape_of_finiteControlledRadius h.some,
    fun h => by
      obtain ⟨radius, hpos, hbdd, points, hdist, hcurv⟩ := h
      exact ⟨⟨radius, hpos, hbdd, points, hdist, hcurv⟩⟩⟩

theorem boundedAtDistance_of_coneFlowLimit_of_not_boundedAtDistance {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (h : ¬ BoundedAtDistance X → Nonempty (ConeFlowLimit X.toFlowSequence)) :
    BoundedAtDistance X := by
  by_contra hf
  exact coneFlowLimit_not_nonempty (h hf)

theorem coneFlowLimit_of_not_boundedAtDistance_of_boundedAtDistance {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (h : BoundedAtDistance X) :
    ¬ BoundedAtDistance X → Nonempty (ConeFlowLimit X.toFlowSequence) :=
  fun hf => absurd h hf

theorem boundedAtDistance_iff_coneFlowLimit_of_not_boundedAtDistance {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi) :
    BoundedAtDistance X ↔
      (¬ BoundedAtDistance X → Nonempty (ConeFlowLimit X.toFlowSequence)) :=
  ⟨coneFlowLimit_of_not_boundedAtDistance_of_boundedAtDistance X,
    boundedAtDistance_of_coneFlowLimit_of_not_boundedAtDistance X⟩

theorem boundedAtDistance_family_iff_coneFlowLimit_of_not_boundedAtDistance {kappa sigma : ℝ}
    {Phi : ℝ → ℝ} :
    (∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, BoundedAtDistance X) ↔
      (∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ¬ BoundedAtDistance X → Nonempty (ConeFlowLimit X.toFlowSequence)) := by
  constructor
  · rintro ⟨e, he, hb⟩
    exact ⟨e, he, fun eps hp hle X =>
      coneFlowLimit_of_not_boundedAtDistance_of_boundedAtDistance X (hb eps hp hle X)⟩
  · rintro ⟨e, he, hc⟩
    exact ⟨e, he, fun eps hp hle X =>
      boundedAtDistance_of_coneFlowLimit_of_not_boundedAtDistance X (hc eps hp hle X)⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/DistanceCurvatureEscape.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornBoundedCurvatureFrontier.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem subsequenceCurvatureEscape_of_not_boundedAtDistance_of_modelScale
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} I3 kappa) :
    ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            ¬ BoundedAtDistance X → SubsequenceCurvatureEscape X := by
  obtain ⟨epsStar, r, heps, hr, hmain⟩ :=
    positiveDistanceCurvatureEscape_of_not_boundedAtDistance_of_modelScale hmod
  exact ⟨epsStar, r, heps, hr, fun eps hp hle sigma hsigma Phi hPhi X hf =>
    subsequenceCurvatureEscape_of_positiveDistanceCurvatureEscape X
      (hmain eps hp hle sigma hsigma Phi hPhi X hf)⟩

theorem boundedAtDistance_iff_subsequenceCurvatureEscape_coneFlowLimit
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    {r : ℝ} (hr : 0 < r) (hb : CurvatureBoundedWithin X r) :
    BoundedAtDistance X ↔
      (SubsequenceCurvatureEscape X → Nonempty (ConeFlowLimit X.toFlowSequence)) := by
  constructor
  · intro hbdd hsub
    exact absurd hbdd (not_boundedAtDistance_of_subsequenceCurvatureEscape hsub)
  · intro h
    by_contra hf
    exact coneFlowLimit_not_nonempty (X := X.toFlowSequence)
      (h ((subsequenceCurvatureEscape_iff_not_boundedAtDistance_of_curvatureBoundedWithin
        X hr hb).mpr hf))

abbrev CurvatureEscapeRealization.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi,
      ¬ BoundedAtDistance X → Nonempty (FiniteControlledRadius X)

abbrev FiniteHornConeLimitProducer.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi,
      Nonempty (RealizedFiniteHorn X.toFlowSequence) →
        Nonempty (ConeFlowLimit X.toFlowSequence)

theorem boundedAtDistance_of_curvatureEscapeRealization_of_finiteHornConstruction_of_coneLimitProducer
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hesc : CurvatureEscapeRealization.{u} kappa sigma Phi)
    (hconstruction : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        Nonempty (FiniteControlledRadius X) → Nonempty (RealizedFiniteHorn X.toFlowSequence))
    (hcone : FiniteHornConeLimitProducer.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, BoundedAtDistance X := by
  obtain ⟨e₁, he₁, h₁⟩ := hesc
  obtain ⟨e₂, he₂, h₂⟩ := hconstruction
  obtain ⟨e₃, he₃, h₃⟩ := hcone
  refine ⟨min (min e₁ e₂) e₃, lt_min (lt_min he₁ he₂) he₃, fun eps hp hle X => ?_⟩
  have hle₁ : eps ≤ e₁ :=
    le_trans hle (le_trans (min_le_left (min e₁ e₂) e₃) (min_le_left e₁ e₂))
  have hle₂ : eps ≤ e₂ :=
    le_trans hle (le_trans (min_le_left (min e₁ e₂) e₃) (min_le_right e₁ e₂))
  have hle₃ : eps ≤ e₃ := le_trans hle (min_le_right (min e₁ e₂) e₃)
  by_contra hf
  obtain ⟨F⟩ := h₁ eps hp hle₁ X hf
  obtain ⟨H⟩ := h₂ eps hp hle₂ X ⟨F⟩
  exact coneFlowLimit_not_nonempty (X := X.toFlowSequence) (h₃ eps hp hle₃ X ⟨H⟩)

theorem curvatureEscapeRealization_of_boundedAtDistance
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, BoundedAtDistance X) :
    CurvatureEscapeRealization.{u} kappa sigma Phi := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun eps hp hle X hf => absurd (hb eps hp hle X) hf⟩


theorem FiniteControlledRadius.eventually_escape_window
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi}
    (h : FiniteControlledRadius X) {eta C : ℝ} (heta : 0 < eta) :
    ∀ᶠ i in Filter.atTop,
      |metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint (h.points i) - h.radius| < eta ∧
        C < (X.term i).S.scalar 0 (h.points i) := by
  have hdist : ∀ᶠ i in Filter.atTop,
      |metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint (h.points i) - h.radius| < eta := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp h.distance_limit) eta heta
  have hcurv : ∀ᶠ i in Filter.atTop,
      C < (X.term i).S.scalar 0 (h.points i) :=
    h.curvature_limit.eventually_gt_atTop C
  exact hdist.and hcurv

theorem FiniteControlledRadius.exists_source_index_after
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi}
    (h : FiniteControlledRadius X) {eta C : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
      |metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint (h.points i) - h.radius| < eta ∧
        C < (X.term i).S.scalar 0 (h.points i) := by
  exact Filter.eventually_atTop.mp (h.eventually_escape_window heta)


theorem FiniteControlledRadius.exists_strictMono_source_escape
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi}
    (h : FiniteControlledRadius X) :
    ∃ I : ℕ → ℕ, StrictMono I ∧ ∀ k : ℕ,
      |metricDistance ((X.term (I k)).S.base.metric 0) (X.term (I k)).basepoint (h.points (I k)) - h.radius| <
          1 / ((k : ℝ) + 1) ∧
        (k : ℝ) < (X.term (I k)).S.scalar 0 (h.points (I k)) := by
  let N : ℕ → ℕ := fun k => Classical.choose
    (h.exists_source_index_after (eta := 1 / ((k : ℝ) + 1)) (C := (k : ℝ)) (by positivity))
  have hN : ∀ k i, N k ≤ i →
      |metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint (h.points i) - h.radius| <
          1 / ((k : ℝ) + 1) ∧
        (k : ℝ) < (X.term i).S.scalar 0 (h.points i) := by
    intro k i hi
    exact Classical.choose_spec
      (h.exists_source_index_after (eta := 1 / ((k : ℝ) + 1)) (C := (k : ℝ)) (by positivity)) i hi
  let I : ℕ → ℕ := fun k => Nat.rec (N 0) (fun k prev => max (N (k + 1)) (prev + 1)) k
  have hstep : ∀ k, I k < I (k + 1) := by
    intro k
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (I k)) (Nat.le_max_right (N (k + 1)) (I k + 1))
  refine ⟨I, strictMono_nat_of_lt_succ hstep, ?_⟩
  intro k
  have hI : N k ≤ I k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      exact le_max_left _ _
  exact hN k (I k) hI


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornBoundedCurvatureFrontier.lean ======
