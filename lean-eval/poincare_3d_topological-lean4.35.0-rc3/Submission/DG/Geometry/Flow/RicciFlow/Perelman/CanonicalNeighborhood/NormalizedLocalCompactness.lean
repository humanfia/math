-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CurvatureEscape.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NormalizedCurvatureWindows.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NormalizedTerminalDerivatives.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NormalizedLocalCompactness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NormalizedReindexing
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalSliceNoncollapse
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalBall
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.EntropyBounds
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Compactness.LocalCurvatureInjectivity
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Local
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.LocalProperness

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CurvatureEscape.lean ======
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

structure FiniteControlledRadius {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) where
  radius : ℝ
  radius_pos : 0 < radius
  inner_bound : ∀ r : ℝ, 0 < r → r < radius → ∃ C : ℝ, ∀ i y,
    metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y < r →
      (X.term i).S.scalar 0 y ≤ C
  points : ∀ i, (X.term i).M
  distance_limit : Filter.Tendsto (fun i => metricDistance
    ((X.term i).S.base.metric 0) (X.term i).basepoint (points i)) Filter.atTop (nhds radius)
  curvature_limit : Filter.Tendsto (fun i => (X.term i).S.scalar 0 (points i))
    Filter.atTop Filter.atTop

def CurvatureBoundedWithin {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (r : ℝ) : Prop :=
  ∃ C : ℝ, ∀ i : ℕ, ∀ y : (X.term i).M,
    metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y < r →
      (X.term i).S.scalar 0 y ≤ C

def DistanceCurvatureEscape {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) : Prop :=
  ∃ radius : ℝ, 0 ≤ radius ∧
    (∀ r : ℝ, 0 < r → r < radius → CurvatureBoundedWithin X r) ∧
    (∀ r : ℝ, radius < r → ∀ C : ℝ, ∃ i : ℕ, ∃ y : (X.term i).M,
      metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y < r ∧
        C < (X.term i).S.scalar 0 y)

def PositiveDistanceCurvatureEscape {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) : Prop :=
  ∃ radius : ℝ, 0 < radius ∧
    (∀ r : ℝ, 0 < r → r < radius → CurvatureBoundedWithin X r) ∧
    (∀ r : ℝ, radius < r → ∀ C : ℝ, ∃ i : ℕ, ∃ y : (X.term i).M,
      metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y < r ∧
        C < (X.term i).S.scalar 0 y)

def RealizedDistanceCurvatureEscape {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) : Prop :=
  ∃ radius : ℝ, 0 < radius ∧
    (∀ r : ℝ, 0 < r → r < radius → CurvatureBoundedWithin X r) ∧
    ∃ points : ∀ i : ℕ, (X.term i).M,
      Filter.Tendsto (fun i : ℕ => metricDistance ((X.term i).S.base.metric 0)
          (X.term i).basepoint (points i)) Filter.atTop (nhds radius) ∧
      Filter.Tendsto (fun i : ℕ => (X.term i).S.scalar 0 (points i))
        Filter.atTop Filter.atTop

private theorem exists_escape_radius_core {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (h : ¬ BoundedAtDistance X) :
    ∃ radius : ℝ,
      (∀ r : ℝ, 0 < r → r < radius → CurvatureBoundedWithin X r) ∧
      (∀ r : ℝ, radius < r → ∀ C : ℝ, ∃ i : ℕ, ∃ y : (X.term i).M,
        metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y < r ∧
          C < (X.term i).S.scalar 0 y) := by
  classical
  simp only [BoundedAtDistance] at h
  push Not at h
  obtain ⟨rho, hrho, hfail⟩ := h
  have hfail' : ∀ C : ℝ, ∃ i : ℕ, ∃ y : (X.term i).M,
      metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y ≤ rho ∧
        C < (X.term i).S.scalar 0 y := by
    intro C
    obtain ⟨i, y, hd, hs⟩ := hfail C
    exact ⟨i, y, hd, hs⟩
  let S : Set ℝ := {r : ℝ | CurvatureBoundedWithin X r}
  have hS0 : (0 : ℝ) ∈ S := by
    refine ⟨0, fun i y hy => ?_⟩
    exact absurd hy (not_lt_of_ge ENNReal.toReal_nonneg)
  have hSne : S.Nonempty := ⟨0, hS0⟩
  have hSbdd : BddAbove S := by
    refine ⟨rho, fun r hr => le_of_not_gt fun hlt => ?_⟩
    obtain ⟨C, hC⟩ := hr
    obtain ⟨i, y, hd, hcs⟩ := hfail' C
    exact absurd (hC i y (lt_of_le_of_lt hd hlt)) (not_le.mpr hcs)
  refine ⟨sSup S, ?_, ?_⟩
  · intro r _ hlt
    obtain ⟨s, hs, hrs⟩ := (lt_csSup_iff hSbdd hSne).mp hlt
    obtain ⟨C, hC⟩ := hs
    exact ⟨C, fun i y hy => hC i y (lt_trans hy hrs)⟩
  · intro r hlt C
    by_contra hcon
    have hmem : r ∈ S := by
      refine ⟨C, fun i y hy => ?_⟩
      by_contra hgt
      exact hcon ⟨i, y, hy, lt_of_not_ge hgt⟩
    exact absurd (le_csSup hSbdd hmem) (not_le.mpr hlt)

private theorem nonneg_of_unbounded_beyond {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {radius : ℝ}
    (h : ∀ r : ℝ, radius < r → ∀ C : ℝ, ∃ i : ℕ, ∃ y : (X.term i).M,
      metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y < r ∧
        C < (X.term i).S.scalar 0 y) : 0 ≤ radius := by
  by_contra hcon
  have hlt : radius < 0 := lt_of_not_ge hcon
  obtain ⟨i, y, hy, _⟩ := h (radius / 2) (by linarith) 0
  have h0 : radius / 2 ≤ metricDistance ((X.term i).S.base.metric 0)
      (X.term i).basepoint y :=
    le_trans (by linarith) ENNReal.toReal_nonneg
  exact absurd hy (not_lt_of_ge h0)

theorem curvatureBoundedWithin_mono {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) {r r' : ℝ} (hr : r' ≤ r)
    (h : CurvatureBoundedWithin X r) : CurvatureBoundedWithin X r' := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun i y hy => hC i y (lt_of_lt_of_le hy hr)⟩

theorem boundedAtDistance_iff_forall_curvatureBoundedWithin {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi) :
    BoundedAtDistance X ↔ ∀ r : ℝ, 0 < r → CurvatureBoundedWithin X r := by
  constructor
  · intro h r hr
    obtain ⟨C, hC⟩ := h r hr
    exact ⟨C, fun i y hy => hC i y hy.le⟩
  · intro h rho hrho
    obtain ⟨C, hC⟩ := h (rho + 1) (by linarith)
    exact ⟨C, fun i y hy => hC i y (lt_of_le_of_lt hy (by linarith))⟩

theorem distanceCurvatureEscape_of_not_boundedAtDistance {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (h : ¬ BoundedAtDistance X) : DistanceCurvatureEscape X := by
  obtain ⟨radius, hinner, houter⟩ := exists_escape_radius_core X h
  exact ⟨radius, nonneg_of_unbounded_beyond houter, hinner, houter⟩

theorem positiveDistanceCurvatureEscape_of_curvatureBoundedWithin {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (h : ¬ BoundedAtDistance X) {r : ℝ} (hr : 0 < r) (hb : CurvatureBoundedWithin X r) :
    PositiveDistanceCurvatureEscape X := by
  obtain ⟨radius, hinner, houter⟩ := exists_escape_radius_core X h
  have hle : r ≤ radius := by
    by_contra hcon
    have hlt : radius < r := lt_of_not_ge hcon
    obtain ⟨C, hC⟩ := hb
    obtain ⟨i, y, hy, hcy⟩ := houter ((radius + r) / 2) (by linarith) C
    exact absurd (hC i y (lt_trans hy (by linarith))) (not_le.mpr hcy)
  exact ⟨radius, lt_of_lt_of_le hr hle, hinner, houter⟩

def SubsequenceCurvatureEscape {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) : Prop :=
  ∃ (radius : ℝ) (subseq : ℕ → ℕ),
    0 < radius ∧ StrictMono subseq ∧
    (∀ r : ℝ, 0 < r → r < radius → CurvatureBoundedWithin X r) ∧
    ∃ points : ∀ k : ℕ, (X.term (subseq k)).M,
      Filter.Tendsto (fun k : ℕ =>
          metricDistance ((X.term (subseq k)).S.base.metric 0)
            (X.term (subseq k)).basepoint (points k)) Filter.atTop (nhds radius) ∧
      Filter.Tendsto (fun k : ℕ => (X.term (subseq k)).S.scalar 0 (points k))
        Filter.atTop Filter.atTop

private theorem scalar_le_of_rmNormSqBounded {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ) {C : ℝ}
    (hC : PointedFlowRmNormSqBounded (X.term i) C) (y : (X.term i).M) :
    (X.term i).S.scalar 0 y ≤ (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt (max C 0) := by
  have h0 : (0 : ℝ) ∈ (X.interval i).carrier := by
    rw [X.carrier_eq i]
    exact ⟨by linarith [X.depth_pos i], le_rfl⟩
  have hrm : Tensor0SBundle.normSq0S (I := I3) ((X.term i).S.base.metric 0) y 4
      (metricRm04At (I := I3) ((X.term i).S.base.metric 0) y) ≤ max C 0 :=
    le_trans (hC 0 h0 y) (le_max_left _ _)
  have hscal := DifferentialGeometry.Geometry.Curvature.scalar_abs_le_rm
    (I := I3) ((X.term i).S.base.metric 0) y
  have hdim : Module.finrank ℝ (TangentSpace I3 y) = Module.finrank ℝ ThreeSpace := rfl
  rw [hdim] at hscal
  exact le_trans (le_abs_self _) (le_trans hscal
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrm) (by positivity)))

private theorem exists_scalar_le_prefix {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (N : ℕ) :
    ∃ C : ℝ, ∀ i : ℕ, i < N → ∀ y : (X.term i).M, (X.term i).S.scalar 0 y ≤ C := by
  induction N with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨C', hC'⟩ := X.source_bound N
    refine ⟨max C ((Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt (max C' 0)),
      fun i hi y => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact le_trans (hC i hlt y) (le_max_left _ _)
    · subst i
      exact le_trans (scalar_le_of_rmNormSqBounded X N hC' y) (le_max_right _ _)

private theorem abs_sub_lt_div_of_escapeRadii {R d : ℝ} {k : ℕ} (hR : 0 < R)
    (hlo : R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) ≤ d)
    (hhi : d < R * (((k : ℝ) + 2) / ((k : ℝ) + 1))) :
    |d - R| < R / ((k : ℝ) + 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hkey1 : R - R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) = R / ((k : ℝ) + 2) := by
    field_simp [hk2]
    ring
  have hkey2 : R * (((k : ℝ) + 2) / ((k : ℝ) + 1)) - R = R / ((k : ℝ) + 1) := by
    field_simp
    ring
  have h1 : R - d ≤ R / ((k : ℝ) + 2) := by linarith
  have h2 : d - R < R / ((k : ℝ) + 1) := by linarith
  have h3 : R / ((k : ℝ) + 2) < R / ((k : ℝ) + 1) :=
    div_lt_div_of_pos_left hR (by positivity) (by linarith)
  rw [abs_lt]
  constructor <;> linarith

theorem subsequenceCurvatureEscape_of_positiveDistanceCurvatureEscape
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (h : PositiveDistanceCurvatureEscape X) :
    SubsequenceCurvatureEscape X := by
  obtain ⟨R, hR, hinner, houter⟩ := h
  have hRin_pos : ∀ k : ℕ, 0 < R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) := by
    intro k
    have hk : 0 < ((k : ℝ) + 1) / ((k : ℝ) + 2) := by positivity
    positivity
  have hRin_lt : ∀ k : ℕ, R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) < R := by
    intro k
    have hk : ((k : ℝ) + 1) / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    nlinarith
  have hRout_gt : ∀ k : ℕ, R < R * (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
    intro k
    have hk : 1 < ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    nlinarith
  have hbound : ∀ k : ℕ, ∃ C : ℝ, ∀ i : ℕ, ∀ y : (X.term i).M,
      metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y <
        R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) →
      (X.term i).S.scalar 0 y ≤ C :=
    fun k => hinner _ (hRin_pos k) (hRin_lt k)
  let Cb : ℕ → ℝ := fun k => Classical.choose (hbound k)
  have hCb : ∀ (k : ℕ) (i : ℕ) (y : (X.term i).M),
      metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y <
        R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) →
      (X.term i).S.scalar 0 y ≤ Cb k :=
    fun k => Classical.choose_spec (hbound k)
  let T : ℕ → ℝ := fun k => max ((k : ℝ) + 1) (Cb k)
  have hgood : ∀ k N : ℕ, ∃ i : ℕ, N ≤ i ∧ ∃ y : (X.term i).M,
      R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) ≤
          metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y ∧
      metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y <
          R * (((k : ℝ) + 2) / ((k : ℝ) + 1)) ∧
      (k : ℝ) < (X.term i).S.scalar 0 y := by
    intro k N
    by_contra hcon
    have hcon' : ∀ i : ℕ, N ≤ i → ∀ y : (X.term i).M,
        metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y <
          R * (((k : ℝ) + 2) / ((k : ℝ) + 1)) →
        (X.term i).S.scalar 0 y ≤ T k := by
      intro i hi y hy
      by_cases hlo : R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) ≤
          metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y
      · by_contra hge
        have hgt : (k : ℝ) < (X.term i).S.scalar 0 y := by
          have hk : (k : ℝ) ≤ T k :=
            le_trans (by linarith) (le_max_left ((k : ℝ) + 1) (Cb k))
          linarith [lt_of_not_ge hge]
        exact hcon ⟨i, hi, ⟨y, hlo, hy, hgt⟩⟩
      · have hlt : metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y <
            R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) := lt_of_not_ge hlo
        exact le_trans (hCb k i y hlt) (le_max_right ((k : ℝ) + 1) (Cb k))
    obtain ⟨B, hB⟩ := exists_scalar_le_prefix X N
    have hbdd : ∀ (i : ℕ) (y : (X.term i).M),
        metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y <
          R * (((k : ℝ) + 2) / ((k : ℝ) + 1)) →
        (X.term i).S.scalar 0 y ≤ max B (T k) := by
      intro i y hy
      by_cases hi : i < N
      · exact le_trans (hB i hi y) (le_max_left B (T k))
      · exact le_trans (hcon' i (le_of_not_gt hi) y hy) (le_max_right B (T k))
    obtain ⟨i, y, hy, hcy⟩ :=
      houter (R * (((k : ℝ) + 2) / ((k : ℝ) + 1))) (hRout_gt k) (max B (T k))
    exact absurd (hbdd i y hy) (not_le.mpr hcy)
  let base : ℕ := Classical.choose (hgood 0 0)
  let step : ℕ → ℕ → ℕ := fun k prev => Classical.choose (hgood (k + 1) (prev + 1))
  let I : ℕ → ℕ := fun k => Nat.rec base step k
  have hI_lt : ∀ k : ℕ, I k < I (k + 1) := by
    intro k
    have h := (Classical.choose_spec (hgood (k + 1) (I k + 1))).1
    exact Nat.lt_of_succ_le h
  have hpoint : ∀ k : ℕ, ∃ y : (X.term (I k)).M,
      R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) ≤
          metricDistance ((X.term (I k)).S.base.metric 0) (X.term (I k)).basepoint y ∧
      metricDistance ((X.term (I k)).S.base.metric 0) (X.term (I k)).basepoint y <
          R * (((k : ℝ) + 2) / ((k : ℝ) + 1)) ∧
      (k : ℝ) < (X.term (I k)).S.scalar 0 y := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hgood 0 0)).2
    | succ k => exact (Classical.choose_spec (hgood (k + 1) (I k + 1))).2
  let pts : ∀ k : ℕ, (X.term (I k)).M := fun k => Classical.choose (hpoint k)
  have hpts : ∀ k : ℕ,
      R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) ≤
          metricDistance ((X.term (I k)).S.base.metric 0) (X.term (I k)).basepoint (pts k) ∧
      metricDistance ((X.term (I k)).S.base.metric 0) (X.term (I k)).basepoint (pts k) <
          R * (((k : ℝ) + 2) / ((k : ℝ) + 1)) ∧
      (k : ℝ) < (X.term (I k)).S.scalar 0 (pts k) :=
    fun k => Classical.choose_spec (hpoint k)
  have hpts_abs : ∀ k : ℕ,
      |metricDistance ((X.term (I k)).S.base.metric 0) (X.term (I k)).basepoint (pts k) - R| <
        R / ((k : ℝ) + 1) :=
    fun k => abs_sub_lt_div_of_escapeRadii hR (hpts k).1 (hpts k).2.1
  have hlim : Filter.Tendsto (fun k : ℕ => R / ((k : ℝ) + 1)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv, one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul R
  have habs : Filter.Tendsto (fun k : ℕ =>
      |metricDistance ((X.term (I k)).S.base.metric 0) (X.term (I k)).basepoint (pts k) - R|)
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun k => abs_nonneg _) (fun k => (hpts_abs k).le) hlim
  refine ⟨R, I, hR, strictMono_nat_of_lt_succ hI_lt, hinner, pts, ?_, ?_⟩
  · refine Metric.tendsto_nhds.mpr (fun eps heps => ?_)
    filter_upwards [habs.eventually (eventually_lt_nhds heps)] with k hk
    rwa [Real.dist_eq]
  · refine Filter.tendsto_atTop_atTop.mpr (fun b => ⟨Nat.ceil b, fun k hk => ?_⟩)
    exact le_trans (Nat.le_ceil b) (le_trans (by exact_mod_cast hk) (le_of_lt (hpts k).2.2))

theorem not_boundedAtDistance_of_subsequenceCurvatureEscape
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} {X : NormalizedSequence.{u} eps kappa sigma Phi}
    (h : SubsequenceCurvatureEscape X) : ¬ BoundedAtDistance X := by
  obtain ⟨R, sub, hR, _hmono, _hinner, pts, hdist, hscal⟩ := h
  intro hb
  obtain ⟨C, hC⟩ := hb (R + 1) (by linarith)
  have hd : ∀ᶠ k in Filter.atTop,
      metricDistance ((X.term (sub k)).S.base.metric 0) (X.term (sub k)).basepoint (pts k) <
        R + 1 :=
    hdist.eventually (eventually_lt_nhds (by linarith))
  have hs : ∀ᶠ k in Filter.atTop, C < (X.term (sub k)).S.scalar 0 (pts k) :=
    hscal.eventually (Filter.eventually_gt_atTop C)
  obtain ⟨k, hdk, hsk⟩ := (hd.and hs).exists
  exact absurd (hC (sub k) (pts k) hdk.le) (not_le.mpr hsk)

theorem subsequenceCurvatureEscape_iff_not_boundedAtDistance_of_curvatureBoundedWithin
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    {r : ℝ} (hr : 0 < r) (hb : CurvatureBoundedWithin X r) :
    SubsequenceCurvatureEscape X ↔ ¬ BoundedAtDistance X :=
  ⟨not_boundedAtDistance_of_subsequenceCurvatureEscape,
    fun h => subsequenceCurvatureEscape_of_positiveDistanceCurvatureEscape X
      (positiveDistanceCurvatureEscape_of_curvatureBoundedWithin X h hr hb)⟩

theorem curvatureBoundedWithin_reindex {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (k : ℕ → ℕ) (hk : StrictMono k) {r : ℝ}
    (h : CurvatureBoundedWithin X r) : CurvatureBoundedWithin (X.reindex k hk) r := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun i y hy => hC (k i) y hy⟩

theorem exists_reindex_not_boundedAtDistance_of_subsequenceCurvatureEscape
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} {X : NormalizedSequence.{u} eps kappa sigma Phi}
    (h : SubsequenceCurvatureEscape X) :
    ∃ k : ℕ → ℕ, ∃ hk : StrictMono k, ¬ BoundedAtDistance (X.reindex k hk) := by
  obtain ⟨radius, I, hradius, hI, _hinner, pts, hdist, hscal⟩ := h
  refine ⟨I, hI, fun hbdd => ?_⟩
  obtain ⟨C, hC⟩ := hbdd (radius + 1) (by linarith)
  have hd : ∀ᶠ i in Filter.atTop,
      metricDistance ((X.term (I i)).S.base.metric 0) (X.term (I i)).basepoint (pts i) <
        radius + 1 :=
    hdist.eventually (eventually_lt_nhds (by linarith))
  have hs : ∀ᶠ i in Filter.atTop, C < (X.term (I i)).S.scalar 0 (pts i) :=
    hscal.eventually_gt_atTop C
  obtain ⟨i, hdi, hsi⟩ := (hd.and hs).exists
  exact absurd (hC i (pts i) hdi.le) (not_le.mpr hsi)

theorem exists_reindex_nonempty_finiteControlledRadius_of_subsequenceCurvatureEscape
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} {X : NormalizedSequence.{u} eps kappa sigma Phi}
    (h : SubsequenceCurvatureEscape X) :
    ∃ k : ℕ → ℕ, ∃ hk : StrictMono k, Nonempty (FiniteControlledRadius (X.reindex k hk)) := by
  obtain ⟨radius, I, hradius, hI, hinner, pts, hdist, hscal⟩ := h
  refine ⟨I, hI, ⟨⟨radius, hradius, ?_, pts, hdist, hscal⟩⟩⟩
  intro r hr hrlt
  exact curvatureBoundedWithin_reindex X I hI (hinner r hr hrlt)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CurvatureEscape.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NormalizedCurvatureWindows.lean ======
section


noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem exists_parabolic_curvature_bound_at_terminal_scalar_scale {kappa : ℝ}
    (hkappa : 0 < kappa) :
    ∃ epsStar c C : ℝ, 0 < epsStar ∧ 0 < c ∧ 0 < C ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in atTop,
            ∀ Q : ℝ, 1 ≤ Q → ∀ p : (X.term i).M, (X.term i).S.scalar 0 p ≤ Q →
              Icc (-c / Q) 0 ⊆ (X.interval i).carrier ∧
                ∀ t ∈ Icc (-c / Q) 0,
                  ∀ y ∈ riemannianClosedBallOf ((X.term i).S.base.metric 0) p (c / Real.sqrt Q),
                    Real.sqrt (FlowMetricBall.rmNormSq (X.term i).S t y) ≤ C * Q := by
  obtain ⟨epsStar, c, C, hepsStar, hc, hC, hprop⟩ :=
    canonical_neighborhood_local_propagation.{u} hkappa
  refine ⟨epsStar, c / 3, 4 * C, hepsStar, by positivity, by positivity, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X
  obtain ⟨S0, hS0, hsmall⟩ :=
    exists_forall_rescalePinchingFunction_le (B := 12) hPhi (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hprop eps heps hle sigma hsigma Phi hPhi X,
    X.scale_tendsto.eventually_ge_atTop (max S0 (6 * Phi 0))] with i hlocal hscale
  intro Q hQ p hp
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hzero : (0 : ℝ) ∈ (X.interval i).carrier := by
    rw [X.carrier_eq i]
    exact ⟨by linarith [X.depth_pos i], le_rfl⟩
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hlow := neg_six_mul_phi_zero_le_scalar (hPhi.rescale (X.scale_pos i))
    (X.pinching i) hdim hzero p
  have hlow' : -1 ≤ (X.term i).S.scalar 0 p := by
    have hs : 6 * Phi 0 ≤ X.scale i := (le_max_right _ _).trans hscale
    have hratio : 6 * Phi 0 / X.scale i ≤ 1 := (div_le_one (X.scale_pos i)).mpr hs
    dsimp only [rescalePinchingFunction] at hlow
    simp only [mul_zero] at hlow
    rw [div_eq_mul_inv] at hratio
    nlinarith
  let L : ℝ := 1 + |(X.term i).S.scalar 0 p|
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith [abs_nonneg ((X.term i).S.scalar 0 p)]
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hLQ : L ≤ 3 * Q := by
    have habs : |(X.term i).S.scalar 0 p| ≤ Q := abs_le.mpr ⟨by linarith, hp⟩
    dsimp only [L]
    linarith
  have hscaleQ : S0 ≤ X.scale i * Q :=
    ((le_max_left _ _).trans hscale).trans (le_mul_of_one_le_right (X.scale_pos i).le hQ)
  have harg : 4 * L / Q ∈ Icc (0 : ℝ) 12 := by
    refine ⟨by positivity, (div_le_iff₀ hQpos).mpr ?_⟩
    linarith
  have hsmallL := hsmall (X.scale i * Q) hscaleQ (4 * L / Q) harg
  have hsmall0 := hsmall (X.scale i * Q) hscaleQ 0 (by norm_num)
  have herror : (Phi (4 * X.scale i * L) + Phi 0) / X.scale i ≤ Q := by
    have heq : (X.scale i * Q) * (4 * L / Q) = 4 * X.scale i * L := by field_simp
    simp only [rescalePinchingFunction, heq, mul_zero] at hsmallL hsmall0
    have hh : (Phi (4 * X.scale i * L) + Phi 0) / (X.scale i * Q) ≤ 1 := by
      rw [add_div, div_eq_mul_inv, div_eq_mul_inv]
      nlinarith
    have hm := (div_le_one (mul_pos (X.scale_pos i) hQpos)).mp hh
    exact (div_le_iff₀ (X.scale_pos i)).mpr (by nlinarith)
  have htime : c / 3 / Q ≤ c / L := by
    apply (div_le_div_iff₀ hQpos hL).mpr
    nlinarith [mul_le_mul_of_nonneg_left hLQ hc.le]
  have hrad : c / 3 / Real.sqrt Q ≤ c / Real.sqrt L := by
    have hsqrt : Real.sqrt L ≤ 3 * Real.sqrt Q := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by positivity, by nlinarith [Real.sq_sqrt hQpos.le]⟩
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hQpos) (Real.sqrt_pos.mpr hL)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsqrt hc.le]
  have hwin : Icc (-(c / 3) / Q) 0 ⊆ Icc (0 - c / L) 0 := by
    intro t ht
    have hleft : -(c / L) ≤ -(c / 3) / Q := by
      simpa only [neg_div] using neg_le_neg htime
    exact ⟨by simpa only [zero_sub] using hleft.trans ht.1, ht.2⟩
  have hprop' := hlocal 0 ⟨by linarith [X.depth_pos i], le_rfl⟩ p
  refine ⟨hwin.trans hprop'.1, ?_⟩
  intro t ht y hy
  have hmem : (y, t) ∈ frozenBackwardCylinder (X.term i).S p 0 c c L :=
    ⟨hy.trans (ENNReal.ofReal_le_ofReal hrad), hwin ht⟩
  have hb := (hprop'.2 y t hmem).2.2
  exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_left hLQ hC.le,
    mul_le_mul_of_nonneg_left herror hC.le])

theorem exists_curvDerivNorm_bound_at_terminal_scalar_scale {kappa : ℝ}
    (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in atTop,
            ∀ Q : ℝ, 1 ≤ Q → ∀ p : (X.term i).M, (X.term i).S.scalar 0 p ≤ Q →
              ∀ m : ℕ, curvDerivNorm (I := I3) m ((X.term i).S.base.metric 0) p ≤
                B m * Q * Real.sqrt Q ^ m := by
  obtain ⟨epsStar, c, C, hepsStar, hc, hC, hprop⟩ :=
    exists_parabolic_curvature_bound_at_terminal_scalar_scale.{u} hkappa
  let B : ℕ → ℝ := fun m =>
    shiLocalUniformBound 3 m (C * c) (c * Real.sqrt C / (4 * Real.exp (9 * C * c))) *
      C / Real.sqrt c ^ m
  have hB (m : ℕ) : 0 ≤ B m :=
    div_nonneg (mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hC.le)
      (pow_nonneg (Real.sqrt_nonneg _) _)
  refine ⟨epsStar, hepsStar, B, hB, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X
  filter_upwards [hprop eps heps hle sigma hsigma Phi hPhi X,
    X.depth_tendsto.eventually_ge_atTop c] with i hi hdepth
  intro Q hQ p hp m
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  obtain ⟨hcarrier, hcurv⟩ := hi Q hQ p hp
  have htime : c / Q ≤ X.depth i :=
    ((div_le_self hc.le hQ)).trans hdepth
  have hregular : Ico (-c / Q) 0 ⊆ (X.interval i).regular := by
    rw [X.regular_eq i]
    intro t ht
    rw [neg_div] at ht
    exact ⟨by linarith [ht.1, X.depth_pos i], ht.2⟩
  have hzero : (0 : ℝ) ∈ (X.interval i).carrier :=
    hcarrier ⟨div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hQpos.le, le_rfl⟩
  have hcompact : IsCompact (riemannianClosedBallOf ((X.term i).S.base.metric 0) p
      (c / Real.sqrt Q)) :=
    (show RiemannianMetricComplete ((X.term i).S.base.metric 0) from
      ⟨X.complete i 0 hzero⟩).closedEBall_isCompact p _
  have hb := shi_curvDerivNorm_terminal_of_terminal_ball (X.term i).S (X.term i).isSolution
    (a := -c / Q) (b := 0) (K := C * Q) (R := c / Real.sqrt Q)
    (by exact div_neg_of_neg_of_pos (neg_neg_of_pos hc) hQpos)
    (mul_pos hC hQpos) (div_pos hc (Real.sqrt_pos.mpr hQpos)) hcarrier hregular p hcompact
    (fun t ht y hy => (Real.sqrt_le_iff.mp (hcurv t ht y hy)).2) m
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have htime_eq : 0 - -c / Q = c / Q := by ring
  have hprod : C * Q * (c / Q) = C * c := by field_simp
  have hexp : 9 * (C * Q) * (c / Q) = 9 * C * c := by field_simp
  have hrad : c / Real.sqrt Q * Real.sqrt (C * Q) / (4 * Real.exp (9 * C * c)) =
      c * Real.sqrt C / (4 * Real.exp (9 * C * c)) := by
    rw [Real.sqrt_mul hC.le]
    field_simp
  simp only [hdim, Nat.cast_ofNat, show (3 : ℝ) ^ 2 = 9 by norm_num,
    htime_eq, hprod, hexp, hrad, Real.sqrt_div hc.le] at hb
  apply hb.trans_eq
  dsimp only [B]
  rw [div_pow]
  field_simp

theorem exists_curvDerivNorm_bound_on_terminal_cylinder {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar tau r : ℝ, 0 < epsStar ∧ 0 < tau ∧ 0 < r ∧
      ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in atTop,
            Icc (-(2 * tau)) 0 ⊆ (X.interval i).carrier ∧
            Ico (-(2 * tau)) 0 ⊆ (X.interval i).regular ∧
            ∀ m : ℕ, ∀ t ∈ Icc (-tau) 0,
              ∀ y ∈ riemannianClosedBallOf ((X.term i).S.base.metric 0) (X.term i).basepoint r,
                curvDerivNorm m ((X.term i).S.base.metric t) y ≤ B m := by
  obtain ⟨epsStar, c, C, hepsStar, hc, hC, hprop⟩ :=
    exists_parabolic_curvature_bound_at_terminal_scalar_scale.{u} hkappa
  let B : ℕ → ℝ := fun m =>
    shiLocalUniformBound 3 m (C * (c / 4))
      ((c / (4 * Real.exp (9 * C * c))) * Real.sqrt C /
        (4 * Real.exp (9 * C * (c / 4)))) * C / Real.sqrt (c / 4) ^ m
  have hB (m : ℕ) : 0 ≤ B m := by
    exact div_nonneg (mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hC.le)
      (pow_nonneg (Real.sqrt_nonneg _) _)
  refine ⟨epsStar, c / 2, c / 4, hepsStar, by positivity, by positivity, B, hB, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X
  filter_upwards [hprop eps heps hle sigma hsigma Phi hPhi X,
    X.depth_tendsto.eventually_ge_atTop c] with i hi hdepth
  have hbase : (X.term i).S.scalar 0 (X.term i).basepoint = 1 := X.base_one i
  obtain ⟨hcarrier, hcurv⟩ := hi 1 le_rfl (X.term i).basepoint hbase.le
  simp only [div_one, Real.sqrt_one, mul_one] at hcarrier hcurv
  have hreg : Ico (-c) 0 ⊆ (X.interval i).regular := by
    rw [X.regular_eq]
    intro t ht
    exact ⟨by linarith [ht.1, X.depth_pos i], ht.2⟩
  have hzero : (0 : ℝ) ∈ (X.interval i).carrier := hcarrier ⟨by linarith, le_rfl⟩
  have hcompact : IsCompact
      (riemannianClosedBallOf ((X.term i).S.base.metric 0) (X.term i).basepoint c) :=
    (show RiemannianMetricComplete ((X.term i).S.base.metric 0) from
      ⟨X.complete i 0 hzero⟩).closedEBall_isCompact _ _
  have hb := shi_curvDerivNorm_on_terminal_ball (X.term i).S (X.term i).isSolution
    (a := -c) (b := 0) (K := C) (R := c) (by linarith) hC hc hcarrier
    (Ioo_subset_Ico_self.trans hreg) (X.term i).basepoint hcompact
    (fun t ht y hy => (Real.sqrt_le_iff.mp (hcurv t ht y hy)).2)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [show 2 * (c / 2) = c by ring] using hcarrier
  · simpa only [show 2 * (c / 2) = c by ring] using hreg
  · simpa only [B, show Module.finrank ℝ ThreeSpace = 3 by simp [ThreeSpace],
      Nat.cast_ofNat, show (3 : ℝ) ^ 2 = 9 by norm_num, zero_sub, neg_neg,
      add_zero, neg_div] using hb


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NormalizedCurvatureWindows.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NormalizedTerminalDerivatives.lean ======
section


noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

private theorem exists_eventually_curvDerivNorm_le_on_scalar_sublevel
    {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ A : ℝ, ∀ m : ℕ,
            ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop, ∀ p : (X.term i).M,
              (X.term i).S.scalar 0 p ≤ A →
                curvDerivNorm (I := I3) m ((X.term i).S.base.metric 0) p ≤ B := by
  obtain ⟨epsStar, hepsStar, B, hB, hmain⟩ :=
    exists_curvDerivNorm_bound_at_terminal_scalar_scale.{u} hkappa
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X A m
  refine ⟨B m * max A 1 * Real.sqrt (max A 1) ^ m,
    mul_nonneg (mul_nonneg (hB m) (by positivity)) (by positivity), ?_⟩
  filter_upwards [hmain eps heps hle sigma hsigma Phi hPhi X] with i hi
  exact fun p hp => hi (max A 1) (le_max_right _ _) p (hp.trans (le_max_left _ _)) m

private theorem exists_source_curvDerivNorm_bound {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : (X.term i).M,
      curvDerivNorm (I := I3) m ((X.term i).S.base.metric 0) p ≤ B := by
  obtain ⟨C, hC⟩ := X.source_bound i
  let K : ℝ := max C 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK : 0 < K := zero_lt_one.trans_le hK1
  have hCK : C ≤ K ^ 2 := by
    have hCK : C ≤ K := le_max_left _ _
    nlinarith
  have hcarrier : Icc (-X.depth i) 0 ⊆ (X.interval i).carrier := by
    rw [X.carrier_eq i]
    intro t ht
    exact ⟨by linarith [ht.1, X.depth_pos i], ht.2⟩
  have hregular : Ico (-X.depth i) 0 ⊆ (X.interval i).regular := by
    rw [X.regular_eq i]
    intro t ht
    exact ⟨by linarith [ht.1, X.depth_pos i], ht.2⟩
  have hcomplete : RiemannianMetricComplete ((X.term i).S.base.metric 0) :=
    ⟨X.complete i 0 (hcarrier ⟨by linarith [X.depth_pos i], le_rfl⟩)⟩
  refine ⟨shiLocalUniformBound (Module.finrank ℝ ThreeSpace) m (K * (0 - -X.depth i))
      (Real.sqrt K / (4 * Real.exp
        ((Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * K * (0 - -X.depth i)))) *
      K / Real.sqrt (0 - -X.depth i) ^ m,
    div_nonneg (mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hK.le)
      (pow_nonneg (Real.sqrt_nonneg _) _), fun p => ?_⟩
  have hb := shi_curvDerivNorm_terminal_of_terminal_ball (X.term i).S (X.term i).isSolution
    (a := -X.depth i) (b := 0) (K := K) (R := 1) (by linarith [X.depth_pos i]) hK
    one_pos hcarrier hregular p (hcomplete.closedEBall_isCompact p 1) (by
      intro t ht y _
      exact (hC t (hcarrier ht) y).trans hCK) m
  simpa only [one_mul] using hb

private theorem exists_prefix_curvDerivNorm_bound {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (N m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, i < N → ∀ p : (X.term i).M,
      curvDerivNorm (I := I3) m ((X.term i).S.base.metric 0) p ≤ B := by
  induction N with
  | zero => exact ⟨0, le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    obtain ⟨B, hB, hb⟩ := ih
    obtain ⟨C, _, hc⟩ := exists_source_curvDerivNorm_bound X N m
    refine ⟨max B C, hB.trans (le_max_left _ _), fun i hi p => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact (hb i hlt p).trans (le_max_left _ _)
    · subst i
      exact (hc p).trans (le_max_right _ _)

theorem exists_curvDerivNorm_le_on_scalar_sublevel {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ A : ℝ, ∀ m : ℕ,
            ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ p : (X.term i).M,
              (X.term i).S.scalar 0 p ≤ A →
                curvDerivNorm (I := I3) m ((X.term i).S.base.metric 0) p ≤ B := by
  obtain ⟨epsStar, hepsStar, htail⟩ :=
    exists_eventually_curvDerivNorm_le_on_scalar_sublevel hkappa
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X A m
  obtain ⟨B, hB, hb⟩ := htail eps heps hle sigma hsigma Phi hPhi X A m
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
  obtain ⟨C, _, hc⟩ := exists_prefix_curvDerivNorm_bound X N m
  refine ⟨max B C, hB.trans (le_max_left _ _), fun i p hp => ?_⟩
  by_cases hi : i < N
  · exact (hc i hi p).trans (le_max_right _ _)
  · exact (hN i (le_of_not_gt hi) p hp).trans (le_max_left _ _)

theorem exists_terminalDerivativeBounds_of_boundedAtDistance {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            BoundedAtDistance X → TerminalDerivativeBounds X := by
  obtain ⟨epsStar, hepsStar, hbound⟩ := exists_curvDerivNorm_le_on_scalar_sublevel hkappa
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X hb rho hrho m
  obtain ⟨A, hA⟩ := hb rho hrho
  obtain ⟨B, _, hB⟩ := hbound eps heps hle sigma hsigma Phi hPhi X A m
  exact ⟨B, fun i p hp => hB i p (hA i p hp)⟩

theorem exists_curvDerivNorm_bound_on_terminal_ball {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar rho : ℝ, 0 < epsStar ∧ 0 < rho ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ m : ℕ,
            ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ y : (X.term i).M,
              metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y ≤ rho →
                curvDerivNorm (I := I3) m ((X.term i).S.base.metric 0) y ≤ B := by
  obtain ⟨e₁, he₁, hsublevel⟩ := exists_curvDerivNorm_le_on_scalar_sublevel hkappa
  obtain ⟨e₂, c, _, he₂, hc, _, hprop⟩ := canonical_neighborhood_local_propagation hkappa
  refine ⟨min e₁ e₂, c / Real.sqrt 2, lt_min he₁ he₂, by positivity, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X m
  obtain ⟨B, hB, hb⟩ := hsublevel eps heps (hle.trans (min_le_left _ _))
    sigma hsigma Phi hPhi X 8 m
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hprop eps heps (hle.trans (min_le_right _ _)) sigma hsigma Phi hPhi X)
  obtain ⟨C, _, hC⟩ := exists_prefix_curvDerivNorm_bound X N m
  refine ⟨max B C, hB.trans (le_max_left _ _), fun i y hy => ?_⟩
  by_cases hi : i < N
  · exact (hC i hi y).trans (le_max_right _ _)
  have hL : 1 + |(X.term i).S.scalar 0 (X.term i).basepoint| = 2 := by
    have hbase : (X.term i).S.scalar 0 (X.term i).basepoint = 1 := X.base_one i
    rw [hbase]
    norm_num
  have hmem : (y, (0 : ℝ)) ∈ frozenBackwardCylinder (X.term i).S (X.term i).basepoint 0 c c
      (1 + |(X.term i).S.scalar 0 (X.term i).basepoint|) := by
    rw [hL]
    have : PreconnectedSpace (X.term i).M := (X.connected i).toPreconnectedSpace
    refine ⟨?_, ⟨by linarith, le_rfl⟩⟩
    exact (ENNReal.le_ofReal_iff_toReal_le
      (riemannianEDistOf_ne_top ((X.term i).S.base.metric 0) (X.term i).basepoint y)
      (by positivity)).mpr hy
  have hs := (hN i (le_of_not_gt hi) 0
    ⟨by linarith [X.depth_pos i], le_rfl⟩ (X.term i).basepoint).2 y 0 hmem
  have hscalar : (X.term i).S.scalar 0 y ≤ 8 := by
    have hh := hs.2.1
    rw [hL] at hh
    norm_num at hh ⊢
    exact hh
  exact (hb i y hscalar).trans (le_max_left _ _)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NormalizedTerminalDerivatives.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NormalizedLocalCompactness.lean ======
section


noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff ENNReal
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Integral.Measure
universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem NormalizedSequence.eventually_hasInjRadiusAt_on_closed_ball_of_curvature_bound
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    {kappa' : ℝ} (hnc : X.TerminalSliceNoncollapsed kappa') {r R C : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hbound : ∀ᶠ i in atTop, ∀ y, metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y < R →
      curvDerivNorm 0 ((X.term i).S.base.metric 0) y ≤ C) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ᶠ i in atTop, ∀ y : (X.term i).M,
      riemannianEDistOf ((X.term i).S.base.metric 0) (X.term i).basepoint y ≤ ENNReal.ofReal r →
        HasInjRadiusAt ((X.term i).atTime 0) y eta := by
  obtain ⟨iota, hiota, hinj⟩ := local_metric_injectivity (I := I3) hnc.1
  let a : ℝ := min ((C ^ 2 + 1)⁻¹) (R - r)
  have ha : 0 < a := lt_min (by positivity) (sub_pos.mpr hrR)
  have haC : a ≤ (C ^ 2 + 1)⁻¹ := min_le_left _ _
  have habuffer : a ≤ R - r := min_le_right _ _
  have haone : a ≤ 1 := haC.trans
    ((inv_le_one₀ (by positivity : 0 < C ^ 2 + 1)).mpr (by nlinarith))
  have hac : a * C ^ 2 ≤ 1 := by
    calc
      _ ≤ (C ^ 2 + 1)⁻¹ * (C ^ 2 + 1) :=
        mul_le_mul haC (by linarith) (sq_nonneg _) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hascaled : a ^ 4 * C ^ 2 ≤ 1 := by
    calc
      _ = a ^ 3 * (a * C ^ 2) := by ring
      _ ≤ 1 ^ 3 * 1 := mul_le_mul (pow_le_pow_left₀ ha.le haone 3) hac
        (by positivity) (by norm_num)
      _ = 1 := by norm_num
  refine ⟨iota * a, mul_pos hiota ha, ?_⟩
  filter_upwards [hnc.2, hbound] with i hi hbi y hy
  have hzero : (0 : ℝ) ∈ (X.interval i).carrier := by
    rw [X.carrier_eq]
    exact ⟨by linarith [X.depth_pos i], le_rfl⟩
  have hcurv : ∀ z ∈ riemannianBallOf ((X.term i).S.base.metric 0) y a,
      a ^ 4 * Tensor0SBundle.normSq0S ((X.term i).S.base.metric 0) z 4
        (metricRm04At ((X.term i).S.base.metric 0) z) ≤ 1 := by
    intro z hz
    have hz' : metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint z < R := by
      have hd : riemannianEDistOf ((X.term i).S.base.metric 0) (X.term i).basepoint z <
          ENNReal.ofReal R := by
        calc
          _ ≤ riemannianEDistOf ((X.term i).S.base.metric 0) (X.term i).basepoint y +
              riemannianEDistOf ((X.term i).S.base.metric 0) y z :=
            riemannianEDistOf_triangle _ _ _ _
          _ < ENNReal.ofReal r + ENNReal.ofReal a :=
            ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy) hy hz
          _ = ENNReal.ofReal (r + a) := (ENNReal.ofReal_add hr ha.le).symm
          _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal (by linarith)
      exact (ENNReal.toReal_lt_toReal hd.ne_top ENNReal.ofReal_ne_top).mpr hd |>.trans_eq
        (ENNReal.toReal_ofReal (hr.trans hrR.le))
    have hj := hbi z hz'
    have hsq : Tensor0SBundle.normSq0S ((X.term i).S.base.metric 0) z 4
        (metricRm04At ((X.term i).S.base.metric 0) z) ≤ C ^ 2 := by
      apply le_sq_of_sqrt_le (Tensor0SBundle.normSq0S_nonneg _ _ _ _)
      change Real.sqrt (Tensor0SBundle.normSq0S ((X.term i).S.base.metric 0) z 4
        (metricRm04 ((X.term i).S.base.metric 0) z)) ≤ C at hj
      rwa [metricRm04_apply] at hj
    exact (mul_le_mul_of_nonneg_left hsq (pow_nonneg ha.le 4)).trans hascaled
  let B : FlowMetricBall (X.term i).S ⟨0, hzero⟩ := ⟨y, a, ha⟩
  have hvol := (hi _ rfl B haone hcurv).2
  have hvol' : ENNReal.ofReal (kappa' * a ^ Module.finrank ℝ ThreeSpace) ≤
      riemannianVolumeMeasure I3 (X.term i).M ((X.term i).S.base.metric 0)
        (riemannianBallOf ((X.term i).S.base.metric 0) y a) := by
    rw [ENNReal.ofReal_mul hnc.1.le, ENNReal.ofReal_pow ha.le]
    exact hvol
  exact hasInjRadiusAt_of_expMap_injOn ((X.term i).atTime 0) y (mul_pos hiota ha)
    (hinj _ _ ⟨X.complete i 0 hzero⟩ y a ha hcurv hvol')

theorem exists_terminal_bidirectional_pairwise_metric_approximation_within_radius
    {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            ∀ rho : ℝ, 0 < rho →
              (∀ r : ℝ, 0 < r → r < rho → CurvatureBoundedWithin X r) →
              ∃ f : ℕ → ℕ, StrictMono f ∧
                ∀ r : ℝ, 0 < r → r < rho → ∀ eta : ℝ, 0 < eta → eta < 1 → ∀ p : ℕ,
                  ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l →
                    ∃ Ψ : PartialDiffeomorph I3 I3 (X.term (f k)).M (X.term (f l)).M ∞,
                      Ψ (X.term (f k)).basepoint = (X.term (f l)).basepoint ∧
                      Nonempty (PartialDiffeomorphMetricApproximation
                        (riemannianClosedBallOf ((X.term (f k)).S.base.metric 0)
                          (X.term (f k)).basepoint r)
                        eta p Ψ ((X.term (f k)).S.base.metric 0)
                          ((X.term (f l)).S.base.metric 0)) ∧
                      Nonempty (PartialDiffeomorphMetricApproximation
                        (riemannianClosedBallOf ((X.term (f l)).S.base.metric 0)
                          (X.term (f l)).basepoint r)
                        eta p Ψ.symm ((X.term (f l)).S.base.metric 0)
                          ((X.term (f k)).S.base.metric 0)) := by
  obtain ⟨epsSub, hepsSub, hsublevel⟩ := exists_curvDerivNorm_le_on_scalar_sublevel hkappa
  obtain ⟨epsNC, hepsNC, hnc⟩ := exists_terminalSliceNoncollapsed.{u} hkappa
  refine ⟨min epsSub epsNC, lt_min hepsSub hepsNC, ?_⟩
  intro eps heps hle' sigma hsigma Phi hPhi X rho hrho hinner
  have hle : eps ≤ epsSub := hle'.trans (min_le_left _ _)
  obtain ⟨kappa', -, hncX⟩ := hnc Phi hPhi
  have hncX := hncX eps heps (hle'.trans (min_le_right _ _)) sigma X
  have hb : ∀ r : ℝ, 0 < r → r < rho → ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ i y, metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y < r →
        curvDerivNorm m ((X.term i).S.base.metric 0) y ≤ C := by
    intro r hr hrho m
    obtain ⟨A, hA⟩ := hinner r hr hrho
    obtain ⟨C, hC, hc⟩ := hsublevel eps heps hle sigma hsigma Phi hPhi X A m
    exact ⟨C, hC, fun i y hy => hc i y (hA i y hy)⟩
  let Y := X.toFlowSequence.atTime 0
  have hcomplete : SeqMetricComplete Y := by
    constructor
    intro i
    apply X.complete i 0
    rw [X.carrier_eq]
    exact ⟨by linarith [X.depth_pos i], le_rfl⟩
  apply exists_subsequence_bidirectional_pairwise_metric_approximation_within_radius
    Y hcomplete X.connected hrho
  · intro r hr hrrho m
    obtain ⟨C, hC, hc⟩ := hb ((r + rho) / 2) (by linarith) (by linarith) m
    refine ⟨C, hC, Filter.Eventually.of_forall fun i y hy => hc i y ?_⟩
    exact (ENNReal.toReal_le_of_le_ofReal hr.le hy).trans_lt (by linarith)
  · intro r hr hrrho
    obtain ⟨C, _, hc⟩ := hb ((r + rho) / 2) (by linarith) (by linarith) 0
    exact X.eventually_hasInjRadiusAt_on_closed_ball_of_curvature_bound
      hncX hr.le (by linarith) (Eventually.of_forall hc)

theorem exists_terminal_pairwise_metric_approximation_within_radius
    {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            ∀ rho : ℝ, 0 < rho →
              (∀ r : ℝ, 0 < r → r < rho → CurvatureBoundedWithin X r) →
              ∃ f : ℕ → ℕ, StrictMono f ∧
                ∀ r : ℝ, 0 < r → r < rho → ∀ eta : ℝ, 0 < eta → eta < 1 → ∀ p : ℕ,
                  ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l →
                    ∃ Ψ : PartialDiffeomorph I3 I3 (X.term (f k)).M (X.term (f l)).M ∞,
                      Ψ (X.term (f k)).basepoint = (X.term (f l)).basepoint ∧
                      Nonempty (PartialDiffeomorphMetricApproximation
                        (riemannianClosedBallOf ((X.term (f k)).S.base.metric 0)
                          (X.term (f k)).basepoint r)
                        eta p Ψ ((X.term (f k)).S.base.metric 0)
                          ((X.term (f l)).S.base.metric 0)) := by
  obtain ⟨epsStar, hepsStar, hcompare⟩ :=
    exists_terminal_bidirectional_pairwise_metric_approximation_within_radius hkappa
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X rho hrho hinner
  obtain ⟨f, hf, hpair⟩ := hcompare eps heps hle sigma hsigma Phi hPhi X rho hrho hinner
  refine ⟨f, hf, ?_⟩
  intro r hr hrrho eta heta heta1 p
  obtain ⟨N, hN⟩ := hpair r hr hrrho eta heta heta1 p
  refine ⟨N, fun k l hk hl => ?_⟩
  obtain ⟨Ψ, hbase, hfwd, _⟩ := hN k l hk hl
  exact ⟨Ψ, hbase, hfwd⟩

theorem exists_terminal_pairwise_metric_approximation_of_not_boundedAtDistance
    {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            ¬ BoundedAtDistance X → ∃ f : ℕ → ℕ, ∃ hf : StrictMono f,
              ∃ F : FiniteControlledRadius (X.reindex f hf),
                ∀ r : ℝ, 0 < r → r < F.radius → ∀ eta : ℝ, 0 < eta → eta < 1 → ∀ p : ℕ,
                  ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l →
                    ∃ Ψ : PartialDiffeomorph I3 I3 (X.term (f k)).M (X.term (f l)).M ∞,
                      Ψ (X.term (f k)).basepoint = (X.term (f l)).basepoint ∧
                      Nonempty (PartialDiffeomorphMetricApproximation
                        (riemannianClosedBallOf ((X.term (f k)).S.base.metric 0)
                          (X.term (f k)).basepoint r)
                        eta p Ψ ((X.term (f k)).S.base.metric 0)
                          ((X.term (f l)).S.base.metric 0)) := by
  obtain ⟨e₁, he₁, hpairs⟩ := exists_terminal_pairwise_metric_approximation_within_radius hkappa
  obtain ⟨e₂, r₀, he₂, hr₀, hsmall⟩ := exists_curvDerivNorm_bound_on_terminal_ball hkappa
  refine ⟨min e₁ e₂, lt_min he₁ he₂, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X hnot
  obtain ⟨C, _, hc⟩ := hsmall eps heps (hle.trans (min_le_right _ _))
    sigma hsigma Phi hPhi X 0
  have hbounded : CurvatureBoundedWithin X r₀ := by
    refine ⟨(Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * C, fun i y hy => ?_⟩
    have hj := hc i y hy.le
    change Real.sqrt (Tensor0SBundle.normSq0S ((X.term i).S.base.metric 0) y 4
      (metricRm04 ((X.term i).S.base.metric 0) y)) ≤ C at hj
    rw [metricRm04_apply] at hj
    exact (le_abs_self _).trans ((scalar_abs_le_rm (I := I3)
      ((X.term i).S.base.metric 0) y).trans
        (mul_le_mul_of_nonneg_left hj (by positivity)))
  obtain ⟨f, hf, ⟨F⟩⟩ := exists_reindex_nonempty_finiteControlledRadius_of_subsequenceCurvatureEscape
    (subsequenceCurvatureEscape_of_positiveDistanceCurvatureEscape X
      (positiveDistanceCurvatureEscape_of_curvatureBoundedWithin X hnot hr₀ hbounded))
  obtain ⟨g, hg, hp⟩ := hpairs eps heps (hle.trans (min_le_left _ _)) sigma hsigma Phi hPhi
    (X.reindex f hf) F.radius F.radius_pos F.inner_bound
  let F' : FiniteControlledRadius (X.reindex (f ∘ g) (hf.comp hg)) :=
    { radius := F.radius
      radius_pos := F.radius_pos
      inner_bound := fun r hr hrrho => by
        obtain ⟨A, hA⟩ := F.inner_bound r hr hrrho
        exact ⟨A, fun i y hy => hA (g i) y hy⟩
      points := fun i => F.points (g i)
      distance_limit := F.distance_limit.comp hg.tendsto_atTop
      curvature_limit := F.curvature_limit.comp hg.tendsto_atTop }
  exact ⟨f ∘ g, hf.comp hg, F', hp⟩

theorem exists_terminal_pointed_convergence_of_not_boundedAtDistance
    {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            ¬ BoundedAtDistance X → ∃ f : ℕ → ℕ, ∃ hf : StrictMono f,
              ∃ F : FiniteControlledRadius (X.reindex f hf), ∃ r : ℕ → ℝ,
                (∀ k, 0 < r k ∧ r k < F.radius) ∧ Tendsto r atTop (nhds F.radius) ∧
                ∃ L : PointedRiemannianManifold.{u, 0, 0} (I := I3),
                ∃ maps : PointedRiemannianConvergenceMaps (X.toFlowSequence.atTime 0) L f,
                  ∃ C : PointedRiemannianConverges (X.toFlowSequence.atTime 0) L f maps,
                  (∀ k, C.metrics.domain k = CanonicalMetricCompactness.canonicalSourceData maps k) ∧
                  (∀ k, maps.target k = riemannianBallOf ((X.term (f k)).S.base.metric 0)
                    (X.term (f k)).basepoint (r k)) ∧
                  (∀ eta : ℝ, 0 < eta → ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
                    ∀ x ∈ maps.source k, ∀ v : TangentSpace I3 x,
                      (1 - eta) * L.metric.inner x v v ≤
                        ((X.term (f k)).S.base.metric 0).inner (maps.partialDiffeomorph k x)
                          (mfderiv I3 I3 (maps.partialDiffeomorph k) x v)
                          (mfderiv I3 I3 (maps.partialDiffeomorph k) x v) ∧
                      ((X.term (f k)).S.base.metric 0).inner (maps.partialDiffeomorph k x)
                          (mfderiv I3 I3 (maps.partialDiffeomorph k) x v)
                          (mfderiv I3 I3 (maps.partialDiffeomorph k) x v) ≤
                        (1 + eta) * L.metric.inner x v v) ∧
                  (∀ R : ℝ, 0 ≤ R → R < F.radius →
                    IsCompact (riemannianClosedBallOf L.metric L.basepoint R)) ∧
                  metricScalarAt L.metric L.basepoint = 1 ∧
                  ∀ (x : L.M) (v w : TangentSpace I3 x),
                    0 ≤ metricRm04StandardAt L.metric x v w w v := by
  obtain ⟨epsStar, hepsStar, hpairs⟩ :=
    exists_terminal_pairwise_metric_approximation_of_not_boundedAtDistance hkappa
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X hnot
  obtain ⟨f, hf, F, hp⟩ := hpairs eps heps hle sigma hsigma Phi hPhi X hnot
  let Y := (X.toFlowSequence.atTime 0).subseq f
  have hcomplete : SeqMetricComplete Y := by
    constructor
    intro k
    apply X.complete (f k) 0
    rw [X.carrier_eq]
    exact ⟨by linarith [X.depth_pos (f k)], le_rfl⟩
  let P : ∀ k, ProperMetricOn (Y.obj k) := fun k =>
    properMetricOn (Y.obj k) (hcomplete.complete k) (X.connected (f k))
  obtain ⟨g, hg, r, hr, hrT, L, maps, C, hcanonical, htargets, hmetrics⟩ :=
    exists_pointed_convergence_within_radius (I := I3) P F.radius_pos (by
      intro r hr hrrho eta heta heta1 p
      obtain ⟨N, hN⟩ := hp r hr hrrho eta heta heta1 p
      refine ⟨N, fun k l hk hl => ?_⟩
      let : MetricSpace (X.term (f k)).M := (P k).ms
      let : MetricSpace (X.term (f l)).M := (P l).ms
      let : MetricSpace (Y.obj k).M := (P k).ms
      let : MetricSpace (Y.obj l).M := (P l).ms
      obtain ⟨Ψ, hbase, ⟨D⟩⟩ := hN k l hk hl
      refine ⟨Ψ, hbase, ⟨D.mono ?_ le_rfl heta1⟩⟩
      intro y hy
      change riemannianEDistOf ((Y.obj k).metric) (Y.obj k).basepoint y ≤ ENNReal.ofReal r
      have hreal : riemannianEDistOf (Y.obj k).metric (Y.obj k).basepoint y =
          ENNReal.ofReal (dist (Y.obj k).basepoint y) := (P k).realizes _ _
      rw [hreal]
      apply ENNReal.ofReal_le_ofReal
      change dist y (Y.obj k).basepoint ≤ r at hy
      with_unfolding_all exact (dist_comm (Y.obj k).basepoint y).le.trans hy)
  let F' : FiniteControlledRadius (X.reindex (f ∘ g) (hf.comp hg)) :=
    { radius := F.radius
      radius_pos := F.radius_pos
      inner_bound := fun r hr hrrho => by
        obtain ⟨A, hA⟩ := F.inner_bound r hr hrrho
        exact ⟨A, fun i y hy => hA (g i) y hy⟩
      points := fun i => F.points (g i)
      distance_limit := F.distance_limit.comp hg.tendsto_atTop
      curvature_limit := F.curvature_limit.comp hg.tendsto_atTop }
  refine ⟨f ∘ g, hf.comp hg, F', r, hr, hrT, L, maps.ofSeqSubseq f, C.ofSeqSubseq f, ?_, ?_, hmetrics, ?_, ?_, ?_⟩
  · intro k
    change (C.metrics.domain k).ofSeqSubseq f k = _
    rw [hcanonical k]
    rfl
  · intro k
    let : MetricSpace (Y.obj (g k)).M := (P (g k)).ms
    change maps.target k = riemannianBallOf (Y.obj (g k)).metric (Y.obj (g k)).basepoint (r k)
    rw [htargets k]
    ext y
    change dist y (Y.obj (g k)).basepoint < r k ↔
      riemannianEDistOf (Y.obj (g k)).metric (Y.obj (g k)).basepoint y < ENNReal.ofReal (r k)
    have hreal : riemannianEDistOf (Y.obj (g k)).metric (Y.obj (g k)).basepoint y =
        ENNReal.ofReal (dist (Y.obj (g k)).basepoint y) := (P (g k)).realizes _ _
    rw [hreal, ENNReal.ofReal_lt_ofReal_iff (hr k).1, dist_comm]
  · intro R hR hRrho
    apply maps.isCompact_closed_ball_of_target_coverage (fun k => P (g k))
      (rho := F.radius) ?_ ?_ hR hRrho
    · intro S hS hSrho
      filter_upwards [hrT.eventually_const_lt hSrho] with k hk
      let : MetricSpace (Y.obj (g k)).M := (P (g k)).ms
      rw [htargets k]
      intro y hy
      have hreal : riemannianEDistOf (Y.obj (g k)).metric (Y.obj (g k)).basepoint y =
          ENNReal.ofReal (dist (Y.obj (g k)).basepoint y) := (P (g k)).realizes _ _
      change riemannianEDistOf (Y.obj (g k)).metric (Y.obj (g k)).basepoint y ≤
        ENNReal.ofReal S at hy
      rw [hreal, ENNReal.ofReal_le_ofReal_iff hS.le] at hy
      change dist y (Y.obj (g k)).basepoint < r k
      rw [dist_comm]
      exact hy.trans_lt hk
    · intro eta heta
      obtain ⟨N, hN⟩ := hmetrics eta heta
      filter_upwards [eventually_ge_atTop N] with k hk
      exact fun x hx v => (hN k hk x hx v).2
  · apply KappaSolutions.pointedScalar_base_eq_of_metricCG_canonical_domains C.metrics hcanonical
    intro k
    exact X.base_one (f (g k))
  · apply sectional_nonnegative_of_pointed_admissible_pinching C.metrics hcanonical hPhi
      (fun i => X.scale (f i)) (fun i => X.scale_pos (f i))
      ((X.scale_tendsto.comp hf.tendsto_atTop).comp hg.tendsto_atTop)
    intro i y
    apply X.pinching (f i) 0 ?_ y
    rw [X.carrier_eq]
    exact ⟨by linarith [X.depth_pos (f i)], le_rfl⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NormalizedLocalCompactness.lean ======
