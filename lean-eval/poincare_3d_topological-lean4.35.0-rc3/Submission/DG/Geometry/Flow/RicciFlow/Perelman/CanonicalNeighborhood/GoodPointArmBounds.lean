-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Toponogov/CompactBallCompletion.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/MetricArmComparison.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NeckArmCrossing.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/AncientExtensionLimitInputs.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedSourceSectionalBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedArmComparison.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedArmCylinderLimit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedNeckCoordinates.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedArmCrossings.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/GoodPointArmBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.DistanceHessianLocal
import Submission.DG.Geometry.Comparison.Toponogov.LowerCurvatureShortening
import Submission.DG.Geometry.Comparison.Toponogov.CompleteMetricSegment
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransverseCrossingPath
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBall
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckArmNoReturn
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckHeightDistance
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AncientExtension.Defs
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ScalarPositive
import Mathlib.Analysis.SpecificLimits.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedSourceCurvature
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ComparisonSectionalCurvature
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalStrictBounds
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalCurvatureBounds
import Submission.DG.Geometry.Comparison.RadialHessianLowerBound
import Submission.DG.Geometry.Metric.Distance.Topology
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedArmConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedOrientation
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedShiTerminal
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SeparatedRayCylinderBranch
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientKappaFixedCompactness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ShrinkingCylinderNecks
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CylinderArmSides
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedNeckLimit
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckDiameter

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/CompactBallCompletion.lean ======
section


noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private theorem edist_le_two_radius (g : SmoothRiemannianMetric I M) {o x y : M}
    {R : ℝ} (hR : 0 ≤ R)
    (hx : riemannianEDistOf g o x ≤ ENNReal.ofReal R)
    (hy : riemannianEDistOf g o y ≤ ENNReal.ofReal R) :
    riemannianEDistOf g x y ≤ ENNReal.ofReal (2 * R) := by
  calc
    _ ≤ riemannianEDistOf g x o + riemannianEDistOf g o y := riemannianEDistOf_triangle g x o y
    _ ≤ ENNReal.ofReal R + ENNReal.ofReal R := by
      rw [riemannianEDistOf_comm g x o]
      exact add_le_add hx hy
    _ = ENNReal.ofReal (2 * R) := by rw [← ENNReal.ofReal_add hR hR]; congr 1; ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_complete_metric_preserving_closedBall_distances_and_lenses
    (g : SmoothRiemannianMetric I M) (o : M) {R : ℝ} (hR : 0 < R)
    (hcompact : IsCompact {z : M | riemannianEDistOf g o z ≤ ENNReal.ofReal (4 * R)}) :
    ∃ (g' : SmoothRiemannianMetric I M) (W : Set M),
      RiemannianMetricComplete g' ∧ IsOpen W ∧
      {z : M | riemannianEDistOf g o z ≤ ENNReal.ofReal (4 * R)} ⊆ W ∧
      (∀ z ∈ W, g'.inner z = g.inner z) ∧
      (∀ (z : M) (v : TangentSpace I z), g.inner z v v ≤ g'.inner z v v) ∧
      ∀ x : M, riemannianEDistOf g o x ≤ ENNReal.ofReal R →
        ∀ y : M, riemannianEDistOf g o y ≤ ENNReal.ofReal R →
          riemannianEDistOf g' x y = riemannianEDistOf g x y ∧
          ∀ z : M,
            riemannianEDistOf g' x z + riemannianEDistOf g' z y = riemannianEDistOf g' x y →
            riemannianEDistOf g x z + riemannianEDistOf g z y = riemannianEDistOf g x y ∧
              z ∈ W := by
  obtain ⟨g', W, hcomplete, hW, hballW, heq, hle⟩ :=
    exists_riemannianMetricComplete_eqOn_of_isCompact (I := I) g hcompact
  refine ⟨g', W, hcomplete, hW, hballW, heq, hle, ?_⟩
  intro x hx y hy
  have hxy := edist_le_two_radius g hR.le hx hy
  have hpatch : {z : M | riemannianEDistOf g x z ≤ ENNReal.ofReal (3 * R)} ⊆ W := by
    intro z hz
    apply hballW
    calc
      _ ≤ riemannianEDistOf g o x + riemannianEDistOf g x z := riemannianEDistOf_triangle g o x z
      _ ≤ ENNReal.ofReal R + ENNReal.ofReal (3 * R) := add_le_add hx hz
      _ = ENNReal.ofReal (4 * R) := by
        rw [← ENNReal.ofReal_add hR.le (by positivity)]; congr 1; ring
  have hxy3 : riemannianEDistOf g x y < ENNReal.ofReal (3 * R) :=
    hxy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  have hd : riemannianEDistOf g' x y = riemannianEDistOf g x y :=
    riemannianEDistOf_eq_of_eqOn_ball g g' hpatch heq hle hxy3
  refine ⟨hd, ?_⟩
  intro z hz
  have hsum := (add_le_add (edistOf_mono g g' hle x z)
    (edistOf_mono g g' hle z y)).trans_eq (hz.trans hd)
  have hz4 : riemannianEDistOf g o z ≤ ENNReal.ofReal (4 * R) := by
    have hxz : riemannianEDistOf g x z ≤ ENNReal.ofReal (2 * R) :=
      (le_add_right le_rfl).trans (hsum.trans hxy)
    calc
      _ ≤ riemannianEDistOf g o x + riemannianEDistOf g x z := riemannianEDistOf_triangle g o x z
      _ ≤ ENNReal.ofReal R + ENNReal.ofReal (2 * R) := add_le_add hx hxz
      _ = ENNReal.ofReal (3 * R) := by
        rw [← ENNReal.ofReal_add hR.le (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (4 * R) := ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨le_antisymm hsum (riemannianEDistOf_triangle g x z y), hballW hz4⟩

end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/CompactBallCompletion.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/MetricArmComparison.lean ======
section


noncomputable section
open Bundle Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
  (exists_intrinsicGeodesic_eq_metric_segment)

universe u



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem hyperbolic_comparison_of_complete_metric_segments
    {W : Type u} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
    [IsManifold I ∞ W] [SigmaCompactSpace W]
    (g : SmoothRiemannianMetric I W) (hcomplete : RiemannianMetricComplete g)
    (arm : Fin 2 → ℝ → W) (L : Fin 2 → ℝ) (k : ℝ) (hk : 0 < k) (hL : ∀ k, 0 < L k)
    (hstart : arm 0 0 = arm 1 0)
    (hmetric : ∀ k s, s ∈ Icc 0 (L k) → ∀ t ∈ Icc 0 (L k),
      riemannianEDistOf g (arm k s) (arm k t) = ENNReal.ofReal |s - t|)
    (hsec : ∀ s ∈ Icc 0 (L 0), ∀ t ∈ Icc 0 (L 1), ∀ y : W,
      riemannianEDistOf g (arm 0 s) y + riemannianEDistOf g y (arm 1 t) =
        riemannianEDistOf g (arm 0 s) (arm 1 t) →
      SectionalBoundedBelowAt (I := I) g y (-k ^ 2))
    (a1 a2 b1 b2 : ℝ) (ha1 : 0 < a1) (ha12 : a1 ≤ a2) (haL : a2 ≤ L 0)
    (hb1 : 0 < b1) (hb12 : b1 ≤ b2) (hbL : b2 ≤ L 1) :
    hyperbolicComparisonAngle k a2 b2 (riemannianEDistOf g (arm 0 a2) (arm 1 b2)).toReal ≤
      hyperbolicComparisonAngle k a1 b1 (riemannianEDistOf g (arm 0 a1) (arm 1 b1)).toReal := by
  let : IsManifold I 1 W := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : TopologicalSpace.MetrizableSpace W := Manifold.metrizableSpace I W
  let : T3Space W := inferInstance
  let : RiemannianBundle (fun x : W => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : W => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace W := EMetricSpace.ofRiemannianMetric I W
  let : CompleteSpace W := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  have hdistOf (x y : W) : riemannianEDistOf g x y = riemannianEDist I x y :=
    riemannianEDistOf_eq_riemannianEDist g hEnorm x y
  have hnmetric (k : Fin 2) (s t : Icc (0 : ℝ) (L k)) :
      riemannianEDist I (arm k s) (arm k t) = ENNReal.ofReal |(s : ℝ) - t| := by
    rw [← hdistOf]
    exact hmetric k s s.property t t.property
  obtain ⟨u, hu, huall⟩ := exists_intrinsicGeodesic_eq_metric_segment g hEnorm (hL 0)
    (fun s : Icc (0 : ℝ) (L 0) => arm 0 s) (hnmetric 0)
  obtain ⟨v, hv, hvall⟩ := exists_intrinsicGeodesic_eq_metric_segment g hEnorm (hL 1)
    (fun s : Icc (0 : ℝ) (L 1) => arm 1 s) (hnmetric 1)
  let o : W := arm 0 0
  let v₀ : TangentSpace I o := (v : E)
  have hv₀ : g.inner o v₀ v₀ = 1 :=
    (congrArg (fun p => g.inner p (v : E) (v : E)) hstart).trans hv
  have hgeo₀ (s : ℝ) (hs : s ∈ Icc 0 (L 0)) :
      arm 0 s = intrinsicGeodesic g hEnorm o u s := huall ⟨s, hs⟩
  have hgeo₁ (t : ℝ) (ht : t ∈ Icc 0 (L 1)) :
      arm 1 t = intrinsicGeodesic g hEnorm o v₀ t :=
    (hvall ⟨t, ht⟩).trans
      (congrArg (fun p => intrinsicGeodesic g hEnorm p (v : E) t) hstart.symm)
  have ha2 : 0 < a2 := ha1.trans_le ha12
  have hb2 : 0 < b2 := hb1.trans_le hb12
  have hminA : (riemannianEDist I o (intrinsicGeodesic g hEnorm o u a2)).toReal = a2 := by
    rw [← hgeo₀ a2 ⟨ha2.le, haL⟩]
    have h := congrArg ENNReal.toReal (hnmetric 0 ⟨0, ⟨le_rfl, (hL 0).le⟩⟩
      ⟨a2, ⟨ha2.le, haL⟩⟩)
    simpa only [zero_sub, abs_neg, abs_of_pos ha2, ENNReal.toReal_ofReal ha2.le] using h
  have hminB : (riemannianEDist I o (intrinsicGeodesic g hEnorm o v₀ b2)).toReal = b2 := by
    rw [← hgeo₁ b2 ⟨hb2.le, hbL⟩]
    have h := congrArg ENNReal.toReal (hnmetric 1 ⟨0, ⟨le_rfl, (hL 1).le⟩⟩
      ⟨b2, ⟨hb2.le, hbL⟩⟩)
    rw [← hstart] at h
    simpa only [zero_sub, abs_neg, abs_of_pos hb2, ENNReal.toReal_ofReal hb2.le] using h
  have h := hyperbolicComparisonAngle_shortening_of_sectional_lower_bound_on_minimizing_lenses
    g hEnorm o u v₀ k a1 a2 b1 b2 hk ha1 ha12 hb1 hb12 hu hv₀ hminA hminB (by
      intro s hs t ht y hy
      have hsL : s ∈ Icc 0 (L 0) := ⟨hs.1, hs.2.trans haL⟩
      have htL : t ∈ Icc 0 (L 1) := ⟨ht.1, ht.2.trans hbL⟩
      rw [← hgeo₀ s hsL, ← hgeo₁ t htL] at hy
      simp only [← hdistOf] at hy
      exact hsec s hsL t htL y hy)
  simpa only [← hgeo₀ a1 ⟨ha1.le, ha12.trans haL⟩, ← hgeo₀ a2 ⟨ha2.le, haL⟩,
    ← hgeo₁ b1 ⟨hb1.le, hb12.trans hbL⟩, ← hgeo₁ b2 ⟨hb2.le, hbL⟩,
    ← hdistOf] using h


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem hyperbolicComparisonAngle_shortening_of_isCompact_closedBall
    {W : Type u} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
    [IsManifold I ∞ W] [SigmaCompactSpace W]
    (g : SmoothRiemannianMetric I W) (o : W)
    (arm : Fin 2 → ℝ → W) (L : Fin 2 → ℝ) (k R : ℝ)
    (hk : 0 < k) (hR : 0 < R) (hL : ∀ j, 0 < L j) (hLR : ∀ j, L j ≤ R)
    (hstart : ∀ j, arm j 0 = o)
    (hmetric : ∀ j s, s ∈ Icc 0 (L j) → ∀ t ∈ Icc 0 (L j),
      riemannianEDistOf g (arm j s) (arm j t) = ENNReal.ofReal |s - t|)
    (hcompact : IsCompact {z : W | riemannianEDistOf g o z ≤ ENNReal.ofReal (4 * R)})
    (hsec : ∀ s ∈ Icc 0 (L 0), ∀ t ∈ Icc 0 (L 1), ∀ y : W,
      riemannianEDistOf g (arm 0 s) y + riemannianEDistOf g y (arm 1 t) =
        riemannianEDistOf g (arm 0 s) (arm 1 t) →
      SectionalBoundedBelowAt (I := I) g y (-k ^ 2))
    (a1 a2 b1 b2 : ℝ) (ha1 : 0 < a1) (ha12 : a1 ≤ a2) (haL : a2 ≤ L 0)
    (hb1 : 0 < b1) (hb12 : b1 ≤ b2) (hbL : b2 ≤ L 1) :
    hyperbolicComparisonAngle k a2 b2 (riemannianEDistOf g (arm 0 a2) (arm 1 b2)).toReal ≤
      hyperbolicComparisonAngle k a1 b1 (riemannianEDistOf g (arm 0 a1) (arm 1 b1)).toReal := by
  obtain ⟨g', U, hcomplete, hU, _hballU, heq, _hle, hpreserve⟩ :=
    exists_complete_metric_preserving_closedBall_distances_and_lenses g o hR hcompact
  have hmem (j : Fin 2) (s : ℝ) (hs : s ∈ Icc 0 (L j)) :
      riemannianEDistOf g o (arm j s) ≤ ENNReal.ofReal R := by
    rw [← hstart j, hmetric j 0 ⟨le_rfl, (hL j).le⟩ s hs, zero_sub, abs_neg,
      abs_of_nonneg hs.1]
    exact ENNReal.ofReal_le_ofReal (hs.2.trans (hLR j))
  have hmetric' (j : Fin 2) (s : ℝ) (hs : s ∈ Icc 0 (L j))
      (t : ℝ) (ht : t ∈ Icc 0 (L j)) :
      riemannianEDistOf g' (arm j s) (arm j t) = ENNReal.ofReal |s - t| := by
    rw [(hpreserve (arm j s) (hmem j s hs) (arm j t) (hmem j t ht)).1]
    exact hmetric j s hs t ht
  have hsec' (s : ℝ) (hs : s ∈ Icc 0 (L 0)) (t : ℝ) (ht : t ∈ Icc 0 (L 1))
      (y : W) (hy : riemannianEDistOf g' (arm 0 s) y + riemannianEDistOf g' y (arm 1 t) =
        riemannianEDistOf g' (arm 0 s) (arm 1 t)) :
      SectionalBoundedBelowAt (I := I) g' y (-k ^ 2) := by
    obtain ⟨hlens, hyU⟩ :=
      (hpreserve (arm 0 s) (hmem 0 s hs) (arm 1 t) (hmem 1 t ht)).2 y hy
    exact (sectionalBoundedBelowAt_congr_metric g g' hU heq hyU).2 (hsec s hs t ht y hlens)
  have h := hyperbolic_comparison_of_complete_metric_segments g' hcomplete arm L k hk hL
    ((hstart 0).trans (hstart 1).symm) hmetric' hsec' a1 a2 b1 b2 ha1 ha12 haL hb1 hb12 hbL
  rw [(hpreserve (arm 0 a2) (hmem 0 a2 ⟨(ha1.trans_le ha12).le, haL⟩)
    (arm 1 b2) (hmem 1 b2 ⟨(hb1.trans_le hb12).le, hbL⟩)).1,
    (hpreserve (arm 0 a1) (hmem 0 a1 ⟨ha1.le, ha12.trans haL⟩)
    (arm 1 b1) (hmem 1 b1 ⟨hb1.le, hb12.trans hbL⟩)).1] at h
  exact h


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem metric_arm_triangle_bounds
    {W : Type u} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
    (g : SmoothRiemannianMetric I W) (o : W) (arm : Fin 2 → ℝ → W) (L : Fin 2 → ℝ)
    (hL : ∀ j, 0 < L j) (hstart : ∀ j, arm j 0 = o)
    (hmetric : ∀ j s, s ∈ Icc 0 (L j) → ∀ t ∈ Icc 0 (L j),
      riemannianEDistOf g (arm j s) (arm j t) = ENNReal.ofReal |s - t|)
    (s t : ℝ) (hs : s ∈ Icc 0 (L 0)) (ht : t ∈ Icc 0 (L 1)) :
    |s - t| ≤ (riemannianEDistOf g (arm 0 s) (arm 1 t)).toReal ∧
      (riemannianEDistOf g (arm 0 s) (arm 1 t)).toReal ≤ s + t := by
  have ha : riemannianEDistOf g o (arm 0 s) = ENNReal.ofReal s := by
    rw [← hstart 0, hmetric 0 0 ⟨le_rfl, (hL 0).le⟩ s hs, zero_sub, abs_neg, abs_of_nonneg hs.1]
  have hb : riemannianEDistOf g o (arm 1 t) = ENNReal.ofReal t := by
    rw [← hstart 1, hmetric 1 0 ⟨le_rfl, (hL 1).le⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
  have hupper : riemannianEDistOf g (arm 0 s) (arm 1 t) ≤ ENNReal.ofReal (s + t) := by
    calc
      _ ≤ riemannianEDistOf g (arm 0 s) o + riemannianEDistOf g o (arm 1 t) :=
        riemannianEDistOf_triangle g _ o _
      _ = ENNReal.ofReal (s + t) := by
        rw [riemannianEDistOf_comm g (arm 0 s) o, ha, hb, ← ENNReal.ofReal_add hs.1 ht.1]
  have habfin : riemannianEDistOf g (arm 0 s) (arm 1 t) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
  have hab := riemannianEDistOf_toReal_triangle g o (arm 0 s) (arm 1 t)
    (by rw [ha]; exact ENNReal.ofReal_ne_top) habfin
  have hba := riemannianEDistOf_toReal_triangle g o (arm 1 t) (arm 0 s)
    (by rw [hb]; exact ENNReal.ofReal_ne_top)
    (by rw [riemannianEDistOf_comm]; exact habfin)
  rw [ha, hb, ENNReal.toReal_ofReal hs.1, ENNReal.toReal_ofReal ht.1] at hab hba
  rw [riemannianEDistOf_comm g (arm 1 t) (arm 0 s)] at hba
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg hs.1 ht.1) hupper

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem eventually_comparisonAngle_ge_half_of_sectional_lower_bound_on_minimizing_lenses
    {W : ℕ → Type u} [∀ i, TopologicalSpace (W i)] [∀ i, T2Space (W i)]
    [∀ i, ChartedSpace H (W i)] [∀ i, IsManifold I ∞ (W i)]
    [∀ i, SigmaCompactSpace (W i)]
    (g : ∀ i, SmoothRiemannianMetric I (W i)) (o : ∀ i, W i)
    (arm : ∀ i, Fin 2 → ℝ → W i) (L : ℕ → Fin 2 → ℝ) (k : ℕ → ℝ)
    (hk : ∀ i, 0 < k i) (hL : ∀ i j, 0 < L i j)
    (hstart : ∀ i j, arm i j 0 = o i)
    (hmetric : ∀ i j s, s ∈ Icc 0 (L i j) → ∀ t ∈ Icc 0 (L i j),
      riemannianEDistOf (g i) (arm i j s) (arm i j t) = ENNReal.ofReal |s - t|)
    (hcompact : ∀ i, IsCompact {z : W i |
      riemannianEDistOf (g i) (o i) z ≤ ENNReal.ofReal (4 * max (L i 0) (L i 1))})
    (hsec : ∀ i s, s ∈ Icc 0 (L i 0) → ∀ t, t ∈ Icc 0 (L i 1) → ∀ y : W i,
      riemannianEDistOf (g i) (arm i 0 s) y + riemannianEDistOf (g i) y (arm i 1 t) =
        riemannianEDistOf (g i) (arm i 0 s) (arm i 1 t) →
      SectionalBoundedBelowAt (I := I) (g i) y (-k i ^ 2))
    (hlength : ∀ j, Tendsto (fun i => L i j) atTop atTop)
    (hsmall : Tendsto (fun i => k i * max (L i 0) (L i 1)) atTop (𝓝 0))
    {theta : ℝ} (htheta : 0 < theta)
    (hangle : ∀ᶠ i in atTop, theta ≤ comparisonAngle (L i 0) (L i 1)
      (riemannianEDistOf (g i) (arm i 0 (L i 0)) (arm i 1 (L i 1))).toReal) :
    ∀ r : ℝ, 0 < r → ∀ᶠ i in atTop, theta / 2 ≤ comparisonAngle r r
      (riemannianEDistOf (g i) (arm i 0 r) (arm i 1 r)).toReal := by
  intro r hr
  have hlarge : ∀ᶠ i in atTop, r ≤ L i 0 ∧ r ≤ L i 1 :=
    ((hlength 0).eventually (eventually_ge_atTop r)).and
      ((hlength 1).eventually (eventually_ge_atTop r))
  have hgood : ∀ᶠ i in atTop,
      0 < k i ∧ 0 < L i 0 ∧ 0 < L i 1 ∧
      |L i 0 - L i 1| ≤
        (riemannianEDistOf (g i) (arm i 0 (L i 0)) (arm i 1 (L i 1))).toReal ∧
      (riemannianEDistOf (g i) (arm i 0 (L i 0)) (arm i 1 (L i 1))).toReal ≤ L i 0 + L i 1 := by
    apply Filter.Eventually.of_forall
    intro i
    exact ⟨hk i, hL i 0, hL i 1,
      metric_arm_triangle_bounds (g i) (o i) (arm i) (L i) (hL i) (hstart i) (hmetric i)
        (L i 0) (L i 1) ⟨(hL i 0).le, le_rfl⟩ ⟨(hL i 1).le, le_rfl⟩⟩
  have hgood' : ∀ᶠ i in atTop,
      0 < k i ∧ 0 < r ∧ 0 < r ∧
      |r - r| ≤ (riemannianEDistOf (g i) (arm i 0 r) (arm i 1 r)).toReal ∧
      (riemannianEDistOf (g i) (arm i 0 r) (arm i 1 r)).toReal ≤ r + r := by
    filter_upwards [hlarge] with i hi
    exact ⟨hk i, hr, hr,
      metric_arm_triangle_bounds (g i) (o i) (arm i) (L i) (hL i) (hstart i) (hmetric i)
        r r ⟨hr.le, hi.1⟩ ⟨hr.le, hi.2⟩⟩
  have hsmall' : Tendsto (fun i => k i * max r r) atTop (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun i => mul_nonneg (hk i).le (le_max_left r r |>.trans' hr.le))
      _ hsmall
    filter_upwards [hlarge] with i hi
    exact mul_le_mul_of_nonneg_left (max_le_max hi.1 hi.2) (hk i).le
  apply eventually_comparisonAngle_ge_half_of_hyperbolic_comparison htheta hgood hgood'
    hsmall hsmall' hangle
  filter_upwards [hlarge] with i hi
  have h := hyperbolicComparisonAngle_shortening_of_isCompact_closedBall (g i) (o i)
    (arm i) (L i) (k i) (max (L i 0) (L i 1)) (hk i)
    ((hL i 0).trans_le (le_max_left _ _)) (hL i)
    (fun j => by
      fin_cases j
      · exact le_max_left _ _
      · exact le_max_right _ _)
    (hstart i) (hmetric i) (hcompact i) (hsec i)
    r (L i 0) r (L i 1) hr hi.1 le_rfl hr hi.2 le_rfl
  exact h

end DifferentialGeometry.Geometry.Comparison.Toponogov
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/MetricArmComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NeckArmCrossing.lean ======
section


section
set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}
  {eps : ℝ} {x : M} {t : ℝ}

theorem StrongNeck.exists_arm_slice_crossing
    (neck : StrongNeck S eps x t) (a : MinimizingArm (S.base.metric t) x)
    {s h : ℝ} (hs : s ∈ Ioc 0 a.length) (hh : h ≠ 0)
    (himage : ∀ v ∈ Icc 0 s, a.point v ∈ neck.map.target)
    (hbetween : h ∈ uIcc 0 (neck.map.symm (a.point s)).2) :
    ∃ s' ∈ Ioc 0 s, ∃ p : Sphere 2, a.point s' = neck.map (p, h) := by
  have hgamma : ContinuousOn (fun v => (neck.map.symm (a.point v)).2) (Icc 0 s) :=
    continuous_snd.continuousOn.comp
      (neck.map.symm.contMDiffOn_toFun.continuousOn.comp
        (a.continuousOn_point.mono (Icc_subset_Icc le_rfl hs.2)) himage)
      (mapsTo_univ _ _)
  have hzero : (neck.map.symm (a.point 0)).2 = 0 := by
    have hcenter : (neck.center, (0 : ℝ)) ∈ neck.map.source :=
      neck.domain ⟨mem_univ _, by constructor <;> linarith [inv_pos.mpr neck.eps_pos]⟩
    have heq : a.point 0 = neck.map (neck.center, 0) := a.start.trans neck.center_eq.symm
    exact (congrArg (fun q => (neck.map.symm q).2) heq).trans
      (congrArg Prod.snd (neck.map.left_inv' hcenter))
  have hex : h ∈ (fun v => (neck.map.symm (a.point v)).2) '' Icc 0 s := by
    rcases le_total 0 (neck.map.symm (a.point s)).2 with he | he
    · apply intermediate_value_Icc hs.1.le hgamma
      rw [hzero]
      simpa only [uIcc_of_le he] using hbetween
    · apply intermediate_value_Icc' hs.1.le hgamma
      rw [hzero]
      simpa only [uIcc_of_ge he] using hbetween
  obtain ⟨s', hs', heq⟩ := hex
  have hs'pos : 0 < s' := by
    by_contra hnot
    have heq0 : s' = 0 := le_antisymm (le_of_not_gt hnot) hs'.1
    exact hh (heq.symm.trans (by simpa only [heq0] using hzero))
  refine ⟨s', ⟨hs'pos, hs'.2⟩, (neck.map.symm (a.point s')).1, ?_⟩
  have hpair : ((neck.map.symm (a.point s')).1, h) = neck.map.symm (a.point s') :=
    Prod.ext rfl heq.symm
  rw [hpair]
  exact (neck.map.right_inv' (himage s' hs')).symm



end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end

end

section
noncomputable section
open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M]

theorem MinimizingArm.not_mem_centralSphere_of_scaled_radius
    {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}
    {eps : ℝ} {x : M} {t : ℝ}
    (a : MinimizingArm (S.base.metric t) x) (nk : StrongNeck S eps x t)
    {s : ℝ} (hfar : 17 ≤ Real.sqrt (S.scalar t x) * s) :
    ∀ w ∈ Icc s a.length, a.point w ∉ nk.map '' (univ ×ˢ ({0} : Set ℝ)) := by
  have hQ : 0 < Real.sqrt (S.scalar t x) := Real.sqrt_pos.mpr nk.Q_pos
  have hs : 0 < s := (mul_pos_iff_of_pos_left hQ).mp (lt_of_lt_of_le (by norm_num) hfar)
  intro w hw hmem
  have hw0 : w ∈ Icc (0 : ℝ) a.length := ⟨hs.le.trans hw.1, hw.2⟩
  have hregion : a.point w ∈ nk.region := by
    obtain ⟨z, hz, hzw⟩ := hmem
    refine ⟨z, ⟨hz.1, ?_⟩, hzw⟩
    have hz0 : z.2 = 0 := hz.2
    rw [hz0]
    norm_num
  have hball := nk.region_subset_ball hregion
  change riemannianEDistOf (S.base.metric t) x (a.point w) <
    ENNReal.ofReal (17 / Real.sqrt (S.scalar t x)) at hball
  rw [a.edistOf_start hw0] at hball
  have hwlt : w < 17 / Real.sqrt (S.scalar t x) :=
    (ENNReal.ofReal_lt_ofReal_iff (div_pos (by norm_num) hQ)).mp hball
  have hh := (lt_div_iff₀ hQ).mp hwlt
  have hmono := mul_le_mul_of_nonneg_left hw.1 hQ.le
  nlinarith

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end

end

section
noncomputable section
open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]

theorem MinimizingArm.not_mem_centralSphere_of_height_reserve
    {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}
    {eps : ℝ} {x : M} {t : ℝ}
    (a : MinimizingArm (S.base.metric t) x) (nk : StrongNeck S eps x t)
    {R : ℝ} (hR : 0 < R) (hreserve : 17 ≤ Real.sqrt (1 - eps) * R)
    {s : ℝ} (hs : s ∈ Icc 0 a.length)
    {p : Sphere 2} {l : ℝ} (hpoint : a.point s = nk.map (p, l))
    (hheight : R < |l|) (hinside : |l| < eps⁻¹) :
    ∀ w ∈ Icc s a.length, a.point w ∉ nk.map '' (univ ×ˢ ({0} : Set ℝ)) := by
  have hlow := nk.sqrt_one_sub_mul_le_edistOf_of_height (q := p) hR hheight hinside
  rw [← hpoint, edistOf_rescaledMetric_zero, a.edistOf_start hs,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hlow
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlow
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) hR.le),
    ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) hs.1)] at hreal
  exact a.not_mem_centralSphere_of_scaled_radius nk (hreserve.trans hreal)

theorem exists_transversePath_of_opposite_slices_of_radial_reserve
    {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}
    {eps : ℝ} {x : M} {t : ℝ} (nk : StrongNeck S eps x t)
    {R H : ℝ} (hR : 0 < R) (hRH : R < H)
    (hreserve : 17 ≤ Real.sqrt (1 - eps) * R) (hinside : H < eps⁻¹)
    (a b : MinimizingArm (S.base.metric t) x) {s v : ℝ}
    (hs : s ∈ Icc 0 a.length) (hv : v ∈ Icc 0 b.length) {p q : Sphere 2}
    (hsides : (a.point s = nk.map (p, -H) ∧ b.point v = nk.map (q, H)) ∨
      (a.point s = nk.map (p, H) ∧ b.point v = nk.map (q, -H))) :
    (∀ w ∈ Icc s a.length, a.point w ∉ nk.map '' (univ ×ˢ ({0} : Set ℝ))) ∧
      (∀ w ∈ Icc v b.length, b.point w ∉ nk.map '' (univ ×ˢ ({0} : Set ℝ))) ∧
      ∃ path : TransversePath (a.point a.length) (b.point b.length)
          (nk.map '' (univ ×ˢ ({0} : Set ℝ))),
        path.intersection = 1 ∨ path.intersection = -1 := by
  have hH : 0 < H := hR.trans hRH
  have hp : |H| < eps⁻¹ := by simpa only [abs_of_pos hH] using hinside
  have hn : |-H| < eps⁻¹ := by simpa only [abs_neg] using hp
  have hpos : R < |H| := by simpa only [abs_of_pos hH] using hRH
  have hneg : R < |-H| := by simpa only [abs_neg] using hpos
  rcases hsides with hsides | hsides
  · have hano := a.not_mem_centralSphere_of_height_reserve nk hR hreserve hs hsides.1 hneg hn
    have hbno := b.not_mem_centralSphere_of_height_reserve nk hR hreserve hv hsides.2 hpos hp
    obtain ⟨path, hinter, _⟩ := exists_transversePath_of_opposite_arms nk a b hs hv
      hsides.1 hsides.2 (mul_neg_of_neg_of_pos (neg_neg_of_pos hH) hH) hn hp hano hbno
    exact ⟨hano, hbno, path, Or.inl (hinter hH)⟩
  · have hano := a.not_mem_centralSphere_of_height_reserve nk hR hreserve hs hsides.1 hpos hp
    have hbno := b.not_mem_centralSphere_of_height_reserve nk hR hreserve hv hsides.2 hneg hn
    obtain ⟨path, _, hinter⟩ := exists_transversePath_of_opposite_arms nk a b hs hv
      hsides.1 hsides.2 (mul_neg_of_pos_of_neg hH (neg_neg_of_pos hH)) hp hn hano hbno
    exact ⟨hano, hbno, path, Or.inr (hinter (neg_neg_of_pos hH))⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NeckArmCrossing.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/AncientExtensionLimitInputs.lean ======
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

theorem secLower_of_pointedFlowNonnegativeCurvatureOperator {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} I3 D) (t : ℝ)
    (h : PointedFlowNonnegativeCurvatureOperator (I := I3) F t) :
    SecLower (F.S.base.metric t) 0 Set.univ := by
  intro x _ V W
  have hquad := h x 1 (fun _ => (1 : ℝ)) (fun _ => V) (fun _ => W)
  have hvec : (fun i : Fin 4 => ![V, W, W, V] i) = vec4 (I := I3) V W W V := by
    funext i
    fin_cases i <;> rfl
  have hgoal : metricRm04At (I := I3) (F.S.base.metric t) x
        (fun i : Fin 4 => ![V, W, W, V] i) =
      metricRm04At (I := I3) (F.S.base.metric t) x (vec4 (I := I3) V W W V) := by
    rw [hvec]
  rw [hgoal]
  simpa only [Fin.sum_univ_one, SolutionFamily.rm04, metricRm04_apply, one_mul,
    zero_mul] using hquad

theorem metricComplete_slice_of_ancientKappaSolution {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hsol : IsSolutionOn ({ base := { metric := g } } :
      SolutionOn (I := I3) (M := L.space.M) ancientTimeInterval))
    (hanc : IsAncientKappaSolution (I := I3) kappa
      (flowOfMetric ancientTimeInterval L.space g hsol)) :
    ∀ t ∈ ancientTimeInterval.carrier,
      MetricComplete ({ L.space with metric := g t } :
        PointedRiemannianManifold.{u, 0, 0} I3) := by
  intro t ht
  have hc := hanc.complete t ht
  rwa [show (flowOfMetric ancientTimeInterval L.space g hsol).atTime t =
      ({ L.space with metric := g t } : PointedRiemannianManifold.{u, 0, 0} I3)
      from rfl] at hc

theorem secLower_slice_of_ancientKappaSolution {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hsol : IsSolutionOn ({ base := { metric := g } } :
      SolutionOn (I := I3) (M := L.space.M) ancientTimeInterval))
    (hanc : IsAncientKappaSolution (I := I3) kappa
      (flowOfMetric ancientTimeInterval L.space g hsol)) :
    ∀ t ∈ ancientTimeInterval.carrier, SecLower (g t) 0 Set.univ :=
  fun t ht => secLower_of_pointedFlowNonnegativeCurvatureOperator _ t
    (hanc.nonnegativeCurvatureOperator t ht)

theorem rmNormSq_le_of_ancientKappaSolution {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hsol : IsSolutionOn ({ base := { metric := g } } :
      SolutionOn (I := I3) (M := L.space.M) ancientTimeInterval))
    (hanc : IsAncientKappaSolution (I := I3) kappa
      (flowOfMetric ancientTimeInterval L.space g hsol)) :
    ∃ C : ℝ, ∀ t ∈ ancientTimeInterval.carrier, ∀ x : L.space.M,
      FlowMetricBall.rmNormSq ({ base := { metric := g } } :
        SolutionOn (I := I3) (M := L.space.M) ancientTimeInterval) t x ≤ C := by
  obtain ⟨C, _hscalar, hrm⟩ :=
    DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.ancientKappa_rmNormSqBounded
      (I := I3) (flowOfMetric ancientTimeInterval L.space g hsol) (by simp [ThreeSpace]) hanc
  exact ⟨(Real.sqrt 3 * C) ^ 2, fun t ht x => hrm t ht x⟩

theorem eventually_metricComparisonOn_of_halfLineExtension {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : RealTimeInterval} {B : BackwardExtension L J}
    {g : ℝ → SmoothRiemannianMetric I3 L.space.M} (hg : IsHalfLineExtension B g) :
    ∃ diagonal : ℕ → ℕ, StrictMono diagonal ∧
      ∀ K : Set L.space.M, IsCompact K → ∀ a b : ℝ, a ≤ b →
        Set.Icc a b ⊆ ancientTimeInterval.carrier → ∀ order : ℕ, ∀ eps : ℝ, 0 < eps →
          ∀ᶠ i in Filter.atTop,
            Nonempty (MetricComparisonOn (fun s => g s)
              (fun s => (X.term (L.subseq (B.subseq (diagonal i)))).S.base.metric s)
              (L.maps.partialDiffeomorph (B.subseq (diagonal i)))
              K (Set.Icc a b) order eps) := by
  obtain ⟨_hg0, _hagree, diagonal, hdiag, hconv⟩ := hg
  exact ⟨diagonal, hdiag, fun K hK a b hab hsub order eps heps => by
    filter_upwards [hconv K hK a b hab hsub order eps heps] with i hi
    simpa only [subsequenceMaps, Function.comp_apply] using hi.2.2⟩

def HalfLineAncientLimitFrontier {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : RealTimeInterval} (B : BackwardExtension L J) : Prop :=
  ∃ g : ℝ → SmoothRiemannianMetric I3 L.space.M, IsHalfLineExtension B g ∧
    ∃ hsol : IsSolutionOn ({ base := { metric := g } } :
        SolutionOn (I := I3) (M := L.space.M) ancientTimeInterval),
      IsAncientKappaSolution (I := I3) kappa (flowOfMetric ancientTimeInterval L.space g hsol)

theorem halfLineExtensionExists_of_halfLineAncientLimitFrontier {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : RealTimeInterval} {B : BackwardExtension L J}
    (h : HalfLineAncientLimitFrontier B) : HalfLineExtensionExists B := by
  obtain ⟨g, hg, _⟩ := h
  exact ⟨g, hg⟩

theorem halfLineAncientLimitFrontier_of_exists_ancient {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : RealTimeInterval} {B : BackwardExtension L J}
    (h : HalfLineExtensionExists B) (hancient : HalfLineExtensionAncient B) :
    HalfLineAncientLimitFrontier B := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, hg, hancient g hg⟩

theorem halfLineAncientLimitFrontier_of_halfLineAnalyticInputs {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : RealTimeInterval} {B : BackwardExtension L J} (h : HalfLineAnalyticInputs B) :
    HalfLineAncientLimitFrontier B := by
  obtain ⟨⟨g, hg⟩, _hgeom, _hrm, hancient⟩ := h
  exact ⟨g, hg, hancient g hg⟩

theorem ancientExtension_nonempty_of_halfLineAncientLimitFrontier {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : RealTimeInterval} (B : BackwardExtension L J)
    (h : HalfLineAncientLimitFrontier B) : Nonempty (AncientExtension B) := by
  obtain ⟨g, hlim, hsol, hanc⟩ := h
  obtain ⟨hg0, hagree, diagonal, hdiag, hconv⟩ := hlim
  have hnormalized : PointedFlowScalarAtBase
      (flowOfMetric ancientTimeInterval L.space g hsol) 1 :=
    pointedFlowScalarAtBase_flowOfMetric hg0 hsol
  have hcomplete := metricComplete_slice_of_ancientKappaSolution hsol hanc
  have hsec := secLower_slice_of_ancientKappaSolution hsol hanc
  obtain ⟨C, hC⟩ := rmNormSq_le_of_ancientKappaSolution hsol hanc
  refine ⟨{ extension :=
              { solution := ({ base := { metric := g } } :
                  SolutionOn (I := I3) (M := L.space.M) ancientTimeInterval)
                isSolution := hsol
                terminal := hg0
                subseq := B.subseq ∘ diagonal
                strictMono := B.strictMono.comp hdiag
                convergence := hconv
                complete := hcomplete
                nonnegative := hsec
                compact_time_bound := fun a b hab hsub =>
                  ⟨C, fun t ht x => hC t (hsub ht) x⟩ }
            agrees := hagree
            diagonal := diagonal
            strictMono := hdiag
            maps_agree := rfl
            ancient := hanc
            normalized := hnormalized
            global_rm := ⟨C, fun t ht x => hC t ht x⟩ }⟩

def HalfLineAncientExtensionFrontier (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
      (delta : ℝ) (hd : 0 < delta)
      (B : BackwardExtension L (RealTimeInterval.closed (-delta) 0 (by linarith))),
      HalfLineAncientLimitFrontier B

theorem halfLineAncientExtensionFrontier_of_halfLineAnalyticInputFrontier {kappa sigma : ℝ}
    {Phi : ℝ → ℝ}
    (h : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
        (delta : ℝ) (hd : 0 < delta)
        (B : BackwardExtension L (RealTimeInterval.closed (-delta) 0 (by linarith))),
        HalfLineAnalyticInputs B) :
    HalfLineAncientExtensionFrontier.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hpos, hmain⟩ := h
  exact ⟨epsStar, hpos, fun eps heps hle X L delta hd B =>
    halfLineAncientLimitFrontier_of_halfLineAnalyticInputs (hmain eps heps hle X L delta hd B)⟩

theorem ancient_extension_of_halfLineAncientLimitFrontier {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : HalfLineAncientExtensionFrontier.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
        (delta : ℝ) (hd : 0 < delta)
        (B : BackwardExtension L (RealTimeInterval.closed (-delta) 0 (by linarith))),
          Nonempty (AncientExtension B) := by
  obtain ⟨epsStar, hpos, hmain⟩ := h
  refine ⟨epsStar, hpos, fun eps heps hle X L delta hd B => ?_⟩
  exact ancientExtension_nonempty_of_halfLineAncientLimitFrontier B
    (hmain eps heps hle X L delta hd B)

theorem exists_slab_not_subset_closedInterval {delta : ℝ} (hd : 0 < delta) :
    ∃ a b : ℝ, a ≤ b ∧ Set.Icc a b ⊆ ancientTimeInterval.carrier ∧
      ¬ (Set.Icc a b ⊆ (RealTimeInterval.closed (-delta) 0 (by linarith)).carrier) := by
  refine ⟨-delta - 1, 0, by linarith, ?_, ?_⟩
  · intro s hs
    rw [ancientTimeInterval_carrier]
    exact Set.mem_Iic.mpr hs.2
  · intro hsub
    have hmem : -(delta + 1) ∈ Set.Icc (-delta) (0 : ℝ) :=
      hsub ⟨by linarith, by linarith⟩
    linarith [hmem.1]

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/AncientExtensionLimitInputs.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedSourceSectionalBounds.lean ======
section


section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}

private local instance sourceSectionalC1 : IsManifold I3 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

theorem WindowedModelWitness.source_closedBall_compact_secLower
    {eps kappa R r K : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness eps kappa S x t)
    (heps : eps ≤ 1 / 4) (hR : 0 < R) (hRfull : R + 1 ≤ modelRadius eps)
    (hr : r < Real.sqrt (1 - eps) * R) (hK : 0 ≤ K)
    (hrm : ∀ y ∈ riemannianClosedBallOf (W.model.S.base.metric 0)
      W.model.basepoint (R + 1), W.model.rmNormSq 0 y ≤ K ^ 2) :
    IsCompact (riemannianClosedBallOf
      (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) x r) ∧
      SecLower (rescaledMetric S t (S.scalar t x) W.scalar_pos 0)
        (-(4 * eps * (360 + K))) (riemannianClosedBallOf
          (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) x r) := by
  have ht : (0 : ℝ) ∈ Icc (-modelDepth eps) 0 :=
    ⟨neg_nonpos.mpr (inv_nonneg.mpr W.eps_pos.le), le_rfl⟩
  obtain ⟨hcompact, hcapture⟩ := W.source_closedBall_compact_subset hR
    (by linarith) hr ht
  let U : TopologicalSpace.Opens W.model.M :=
    ⟨riemannianBallOf (W.model.S.base.metric 0) W.model.basepoint (R + 1),
      isOpen_lt (continuous_riemannianEDist (W.model.S.base.metric 0) W.model.basepoint)
        continuous_const⟩
  have hUball : (U : Set W.model.M) ⊆ riemannianClosedBallOf (W.model.S.base.metric 0)
      W.model.basepoint (R + 1) := by
    intro y hy
    change riemannianEDistOf (W.model.S.base.metric 0) W.model.basepoint y <
      ENNReal.ofReal (R + 1) at hy
    exact hy.le
  have hUA : (U : Set W.model.M) ⊆ riemannianClosedBallOf (W.model.S.base.metric 0)
      W.model.basepoint (modelRadius eps) :=
    hUball.trans (riemannianClosedBallOf_mono _ _ hRfull)
  have hUsource : (U : Set W.model.M) ⊆ W.embedding.source :=
    hUA.trans ((riemannianClosedBallOf_mono _ _ (le_add_of_nonneg_right zero_le_one)).trans
      W.buffered_ball)
  have hnonnegative := secLower_of_pointedFlowNonnegativeCurvatureOperator W.model 0
    (W.model_ancient.nonnegativeCurvatureOperator 0
      (by change (0 : ℝ) ≤ 0; exact le_rfl))
  have hsec := W.comparison.secLower_image U hUsource hUA ht (by linarith)
    (show 2 ≤ modelOrder eps from (by have hh := five_le_modelOrder W.eps_pos heps; omega))
    (show (0 : ℝ) ≤ 0 from le_rfl) hK (fun y _ => hnonnegative y (mem_univ _))
    (fun y hy => hrm y (hUball hy))
  refine ⟨hcompact, ?_⟩
  intro z hz v w
  obtain ⟨y, hy, rfl⟩ := hcapture hz
  have hyU : y ∈ (U : Set W.model.M) := by
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < R + 1)).mpr
      (by linarith))
  have hh := hsec (W.embedding y) ⟨y, hyU, rfl⟩ v w
  simpa only [zero_add, zero_sub] using hh

theorem exists_source_closedBall_compact_secLower_tolerance
    {r eta K : ℝ} (hr : 0 ≤ r) (heta : 0 < eta) (hK : 0 ≤ K) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M]
        (D : RealTimeInterval) (S : SolutionOn (I := I3) (M := M) D)
        (eps kappa : ℝ) (x : M) (t : ℝ) (W : WindowedModelWitness eps kappa S x t),
        eps ≤ delta →
        (∀ y ∈ riemannianClosedBallOf (W.model.S.base.metric 0)
          W.model.basepoint (2 * r + 2), W.model.rmNormSq 0 y ≤ K ^ 2) →
        IsCompact (riemannianClosedBallOf
          (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) x r) ∧
          SecLower (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) (-eta)
            (riemannianClosedBallOf (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) x r) := by
  let R := 2 * r + 2
  have hR : 0 < R := by dsimp only [R]; linarith
  let delta := min (1 / 4 : ℝ) (min (R⁻¹ ^ 2) (eta / (4 * (360 + K))))
  have hd : 0 < delta := lt_min (by norm_num)
    (lt_min (sq_pos_of_pos (inv_pos.mpr hR)) (div_pos heta (by positivity)))
  refine ⟨delta, hd, ?_⟩
  intro M _ _ _ _ D S eps kappa x t W heps hrm
  have heps4 : eps ≤ 1 / 4 := heps.trans (min_le_left _ _)
  have hepsR : eps ≤ R⁻¹ ^ 2 := heps.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hepsK : eps ≤ eta / (4 * (360 + K)) :=
    heps.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hRfull : R ≤ modelRadius eps := by
    have hh := modelRadius_anti W.eps_pos hepsR
    rwa [modelRadius, Real.sqrt_sq (inv_nonneg.mpr hR.le), inv_inv] at hh
  have hsqrt : (1 / 2 : ℝ) < Real.sqrt (1 - eps) := by
    apply (Real.lt_sqrt (by norm_num)).mpr
    linarith
  have hmodel : ∀ y ∈ riemannianClosedBallOf (W.model.S.base.metric 0)
      W.model.basepoint ((2 * r + 1) + 1), W.model.rmNormSq 0 y ≤ K ^ 2 := by
    simpa only [add_assoc, one_add_one_eq_two] using hrm
  obtain ⟨hc, hs⟩ := W.source_closedBall_compact_secLower heps4
    (show 0 < 2 * r + 1 by linarith)
    (by simpa only [R, add_assoc, one_add_one_eq_two] using hRfull)
    (show r < Real.sqrt (1 - eps) * (2 * r + 1) by nlinarith) hK hmodel
  refine ⟨hc, hs.mono ?_⟩
  have hh := (le_div_iff₀ (by positivity : 0 < 4 * (360 + K))).mp hepsK
  nlinarith

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end

end

section
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem exists_uniform_source_closedBall_compact_secLower_tolerance
    {r eta : ℝ} (hr : 0 ≤ r) (heta : 0 < eta) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M]
        (D : RealTimeInterval) (S : SolutionOn (I := I3) (M := M) D)
        (eps kappa : ℝ) (x : M) (t : ℝ) (W : WindowedModelWitness eps kappa S x t),
        eps ≤ delta →
        IsCompact (riemannianClosedBallOf
          (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) x r) ∧
          SecLower (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) (-eta)
            (riemannianClosedBallOf (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) x r) := by
  obtain ⟨C, hC, hbound⟩ := KappaSolutions.exists_universal_normalized_ancient_curvature_bounds.{u}
  let K := Real.sqrt (C (2 * r + 2))
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  obtain ⟨delta, hdelta, hsource⟩ := exists_source_closedBall_compact_secLower_tolerance hr heta hK
  refine ⟨delta, hdelta, ?_⟩
  intro M _ _ _ _ D S eps kappa x t W heps
  apply hsource M D S eps kappa x t W heps
  intro y hy
  have hh := hbound kappa W.model W.model_ancient W.model_scalar_base (2 * r + 2) y hy 0 le_rfl
  have heq : K ^ 2 = C (2 * r + 2) := Real.sq_sqrt (hC _).le
  rwa [heq]

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end

end

section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem exists_uniform_windowed_tolerances_for_growing_source_balls :
    ∃ delta : ℕ → ℝ, (∀ i, 0 < delta i) ∧ Tendsto delta atTop (𝓝 0) ∧
      ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
        [∀ i, ChartedSpace ThreeSpace (M i)] [∀ i, IsManifold I3 ∞ (M i)]
        [∀ i, T2Space (M i)] (D : ℕ → RealTimeInterval)
        (S : ∀ i, SolutionOn (I := I3) (M := M i) (D i)) (kappa : ℝ)
        (x : ∀ i, M i) (t eps : ℕ → ℝ)
        (W : ∀ i, WindowedModelWitness (eps i) kappa (S i) (x i) (t i)),
        (∀ i, eps i ≤ delta i) → Tendsto eps atTop (𝓝 0) ∧
          ∀ i, IsCompact (riemannianClosedBallOf
              (rescaledMetric (S i) (t i) ((S i).scalar (t i) (x i)) (W i).scalar_pos 0)
              (x i) (8 * ((i : ℝ) + 1))) ∧
            SecLower (rescaledMetric (S i) (t i) ((S i).scalar (t i) (x i)) (W i).scalar_pos 0)
              (-(((i : ℝ) + 1)⁻¹ ^ 4)) (riemannianClosedBallOf
                (rescaledMetric (S i) (t i) ((S i).scalar (t i) (x i)) (W i).scalar_pos 0)
                (x i) (8 * ((i : ℝ) + 1))) := by
  have hn (i : ℕ) : 0 < (i : ℝ) + 1 := by positivity
  have htol (i : ℕ) := exists_uniform_source_closedBall_compact_secLower_tolerance
    (r := 8 * ((i : ℝ) + 1)) (eta := ((i : ℝ) + 1)⁻¹ ^ 4)
    (by positivity) (pow_pos (inv_pos.mpr (hn i)) _)
  choose d hd hspec using htol
  let delta := fun i => min (d i) (((i : ℝ) + 1)⁻¹)
  have hdelta (i : ℕ) : 0 < delta i := lt_min (hd i) (inv_pos.mpr (hn i))
  have hinv : Tendsto (fun i : ℕ => ((i : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 1)) atTop (𝓝 0))
  have hzero : Tendsto delta atTop (𝓝 0) := squeeze_zero (fun i => (hdelta i).le)
    (fun i => min_le_right _ _) hinv
  refine ⟨delta, hdelta, hzero, ?_⟩
  intro M _ _ _ _ D S kappa x t eps W heps
  refine ⟨squeeze_zero (fun i => (W i).eps_pos.le) heps hzero, ?_⟩
  intro i
  exact hspec i (M i) (D i) (S i) (eps i) kappa (x i) (t i) (W i)
    ((heps i).trans (min_le_left _ _))

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedSourceSectionalBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedArmComparison.lean ======
section


section
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]

noncomputable def MinimizingArm.scaleMetric
    {g : SmoothRiemannianMetric I3 M} {x : M} (a : MinimizingArm g x)
    (Q : ℝ) (hQ : 0 < Q) : MinimizingArm (DifferentialGeometry.scaleMetric Q hQ g) x where
  length := Real.sqrt Q * a.length
  length_pos := mul_pos (Real.sqrt_pos.mpr hQ) a.length_pos
  point := fun s => a.point (s / Real.sqrt Q)
  start := by rw [zero_div, a.start]
  minimizing := by
    intro s hs t ht
    have hq := Real.sqrt_pos.mpr hQ
    have hs' : s / Real.sqrt Q ∈ Icc 0 a.length :=
      ⟨div_nonneg hs.1 hq.le, (div_le_iff₀ hq).mpr (by simpa only [mul_comm] using hs.2)⟩
    have ht' : t / Real.sqrt Q ∈ Icc 0 a.length :=
      ⟨div_nonneg ht.1 hq.le, (div_le_iff₀ hq).mpr (by simpa only [mul_comm] using ht.2)⟩
    change (riemannianEDistOf (DifferentialGeometry.scaleMetric _ _ _) _ _).toReal = _
    rw [edistOf_scale, a.edistOf_eq hs' ht', ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal (abs_nonneg _),
      ← sub_div, abs_div, abs_of_pos hq, mul_div_cancel₀ _ hq.ne']

theorem MinimizingArm.mem_closedBall_of_distance_add
    {g : SmoothRiemannianMetric I3 M} {x : M} (a b : MinimizingArm g x)
    {s t A : ℝ} (hs : s ∈ Icc 0 a.length) (ht : t ∈ Icc 0 b.length)
    (hsA : s ≤ A) (htA : t ≤ A) {y : M}
    (hlens : riemannianEDistOf g (a.point s) y + riemannianEDistOf g y (b.point t) =
      riemannianEDistOf g (a.point s) (b.point t)) :
    y ∈ riemannianClosedBallOf g x (3 * A) := by
  have hA : 0 ≤ A := hs.1.trans hsA
  have hpair : riemannianEDistOf g (a.point s) (b.point t) ≤ ENNReal.ofReal (s + t) := by
    have hh := riemannianEDistOf_triangle g (a.point s) x (b.point t)
    rw [riemannianEDistOf_comm g (a.point s) x, a.edistOf_start hs, b.edistOf_start ht,
      ← ENNReal.ofReal_add hs.1 ht.1] at hh
    exact hh
  have hleg : riemannianEDistOf g (a.point s) y ≤ ENNReal.ofReal (s + t) := by
    calc
      _ ≤ riemannianEDistOf g (a.point s) y + riemannianEDistOf g y (b.point t) := le_self_add
      _ = _ := hlens
      _ ≤ _ := hpair
  change riemannianEDistOf g x y ≤ ENNReal.ofReal (3 * A)
  calc
    _ ≤ riemannianEDistOf g x (a.point s) + riemannianEDistOf g (a.point s) y :=
      riemannianEDistOf_triangle g x (a.point s) y
    _ ≤ ENNReal.ofReal s + ENNReal.ofReal (s + t) := by
      rw [a.edistOf_start hs]
      exact add_le_add_right hleg _
    _ = ENNReal.ofReal (s + (s + t)) := (ENNReal.ofReal_add hs.1 (add_nonneg hs.1 ht.1)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

theorem SecLower.sectionalBoundedBelowAt_of_minimizingArm_distance_add
    {g : SmoothRiemannianMetric I3 M} {x : M} {c A : ℝ}
    (hsec : SecLower g c (riemannianClosedBallOf g x (3 * A)))
    (a b : MinimizingArm g x) {s t : ℝ}
    (hs : s ∈ Icc 0 a.length) (ht : t ∈ Icc 0 b.length) (hsA : s ≤ A) (htA : t ≤ A)
    {y : M} (hlens : riemannianEDistOf g (a.point s) y + riemannianEDistOf g y (b.point t) =
      riemannianEDistOf g (a.point s) (b.point t)) : SectionalBoundedBelowAt g y c := by
  have hball := a.mem_closedBall_of_distance_add b hs ht hsA htA hlens
  intro v w
  exact hsec y hball v w

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end

end

section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

private theorem tendsto_inverse_sq_mul_max_of_linear_length_bound
    (L : ℕ → Fin 2 → ℝ)
    (hL : ∀ (i : ℕ) (j : Fin 2), L i j ∈ Icc ((i : ℝ) + 1) (2 * ((i : ℝ) + 1))) :
    (∀ j, Tendsto (fun i => L i j) atTop atTop) ∧
      Tendsto (fun i : ℕ => (((i : ℝ) + 1)⁻¹ ^ 2) * max (L i 0) (L i 1)) atTop (𝓝 0) := by
  have hn (i : ℕ) : 0 < (i : ℝ) + 1 := by positivity
  have hnat : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun i : ℕ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  refine ⟨fun j => tendsto_atTop_mono (fun i => (hL i j).1) hnat, ?_⟩
  have hinv : Tendsto (fun i : ℕ => ((i : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 1)) atTop (𝓝 0))
  have hbound (i : ℕ) : ((i : ℝ) + 1)⁻¹ ^ 2 * max (L i 0) (L i 1) ≤
      2 * ((i : ℝ) + 1)⁻¹ := by
    calc
      _ ≤ ((i : ℝ) + 1)⁻¹ ^ 2 * (2 * ((i : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (max_le (hL i 0).2 (hL i 1).2) (sq_nonneg _)
      _ = _ := by field_simp [(hn i).ne']
  have hh := squeeze_zero (fun i => mul_nonneg (sq_nonneg _)
    ((hn i).le.trans ((hL i 0).1.trans (le_max_left _ _)))) hbound (by simpa only [mul_zero] using hinv.const_mul 2)
  simpa only [mul_zero] using hh

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end

end

section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem exists_windowed_tolerances_for_original_arm_lenses :
    ∃ delta : ℕ → ℝ, (∀ i, 0 < delta i) ∧ Tendsto delta atTop (𝓝 0) ∧
      ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
        [∀ i, ChartedSpace ThreeSpace (M i)] [∀ i, IsManifold I3 ∞ (M i)]
        [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] (D : ℕ → RealTimeInterval)
        (S : ∀ i, SolutionOn (I := I3) (M := M i) (D i)) (kappa : ℝ)
        (x : ∀ i, M i) (t eps : ℕ → ℝ)
        (W : ∀ i, WindowedModelWitness (eps i) kappa (S i) (x i) (t i)),
        (∀ i, eps i ≤ delta i) →
        ∀ (arms : ∀ i, Fin 2 → MinimizingArm ((S i).base.metric (t i)) (x i))
          (ell : ℕ → Fin 2 → ℝ),
          (∀ i j, ell i j ∈ Ioc 0 (arms i j).length) →
          (∀ (i : ℕ) j, Real.sqrt ((S i).scalar (t i) (x i)) * ell i j ∈
            Icc ((i : ℝ) + 1) (2 * ((i : ℝ) + 1))) →
          let Q := fun i => (S i).scalar (t i) (x i)
          let g := fun i => scaleMetric (Q i) (W i).scalar_pos ((S i).base.metric (t i))
          let normalized := fun i j => (arms i j).scaleMetric (Q i) (W i).scalar_pos
          let L := fun i j => Real.sqrt (Q i) * ell i j
          Tendsto eps atTop (𝓝 0) ∧
            (∀ i, IsCompact {z : M i |
              riemannianEDistOf (g i) (x i) z ≤ ENNReal.ofReal (4 * max (L i 0) (L i 1))}) ∧
            (∀ i s, s ∈ Icc 0 (L i 0) → ∀ v, v ∈ Icc 0 (L i 1) → ∀ y : M i,
              riemannianEDistOf (g i) ((normalized i 0).point s) y +
                riemannianEDistOf (g i) y ((normalized i 1).point v) =
                riemannianEDistOf (g i) ((normalized i 0).point s) ((normalized i 1).point v) →
              SectionalBoundedBelowAt (g i) y (-(((i : ℝ) + 1)⁻¹ ^ 2) ^ 2)) ∧
            (∀ j, Tendsto (fun i => L i j) atTop atTop) ∧
            Tendsto (fun i : ℕ => ((i : ℝ) + 1)⁻¹ ^ 2 * max (L i 0) (L i 1)) atTop (𝓝 0) := by
  obtain ⟨delta, hdelta, hzero, hsource⟩ := exists_uniform_windowed_tolerances_for_growing_source_balls.{u}
  refine ⟨delta, hdelta, hzero, ?_⟩
  intro M _ _ _ _ _ D S kappa x t eps W heps arms ell hell hlength
  dsimp only
  obtain ⟨hepsZero, hballs⟩ := hsource M D S kappa x t eps W heps
  let Q := fun i => (S i).scalar (t i) (x i)
  let g := fun i => scaleMetric (Q i) (W i).scalar_pos ((S i).base.metric (t i))
  let normalized := fun i j => (arms i j).scaleMetric (Q i) (W i).scalar_pos
  let L := fun i j => Real.sqrt (Q i) * ell i j
  have hL : ∀ (i : ℕ) j, L i j ∈ Icc ((i : ℝ) + 1) (2 * ((i : ℝ) + 1)) := hlength
  have hmax (i : ℕ) : max (L i 0) (L i 1) ≤ 2 * ((i : ℝ) + 1) :=
    max_le (hL i 0).2 (hL i 1).2
  have hball (i : ℕ) : IsCompact (riemannianClosedBallOf (g i) (x i) (8 * ((i : ℝ) + 1))) ∧
      SecLower (g i) (-(((i : ℝ) + 1)⁻¹ ^ 4))
        (riemannianClosedBallOf (g i) (x i) (8 * ((i : ℝ) + 1))) := by
    simpa only [g, Q, rescaledMetric_zero] using hballs i
  obtain ⟨hlong, hsmall⟩ := tendsto_inverse_sq_mul_max_of_linear_length_bound L hL
  refine ⟨hepsZero, ?_, ?_, hlong, hsmall⟩
  · intro i
    exact (hball i).1.of_isClosed_subset
      (isClosed_le (continuous_riemannianEDist (g i) (x i)) continuous_const)
      (riemannianClosedBallOf_mono _ _ (by linarith [hmax i]))
  · intro i s hs v hv y hlens
    have hLlength (j : Fin 2) : L i j ≤ (normalized i j).length :=
      mul_le_mul_of_nonneg_left (hell i j).2 (Real.sqrt_nonneg _)
    have hs' : s ∈ Icc 0 (normalized i 0).length := ⟨hs.1, hs.2.trans (hLlength 0)⟩
    have hv' : v ∈ Icc 0 (normalized i 1).length := ⟨hv.1, hv.2.trans (hLlength 1)⟩
    have hsec' : SecLower (g i) (-(((i : ℝ) + 1)⁻¹ ^ 2) ^ 2)
        (riemannianClosedBallOf (g i) (x i) (3 * max (L i 0) (L i 1))) := by
      have hp : (((i : ℝ) + 1)⁻¹ ^ 2) ^ 2 = ((i : ℝ) + 1)⁻¹ ^ 4 := by ring
      rw [hp]
      intro z hz
      exact (hball i).2 z (riemannianClosedBallOf_mono (g i) (x i)
        (show 3 * max (L i 0) (L i 1) ≤ 8 * ((i : ℝ) + 1) by
          nlinarith [hmax i, (show (0 : ℝ) ≤ (i : ℝ) from Nat.cast_nonneg i)]) hz)
    exact hsec'.sectionalBoundedBelowAt_of_minimizingArm_distance_add
      (normalized i 0) (normalized i 1) hs' hv'
      (hs.2.trans (le_max_left _ _)) (hv.2.trans (le_max_right _ _)) hlens

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end

end

section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem exists_windowed_tolerances_for_original_arm_comparisonAngles :
    ∃ delta : ℕ → ℝ, (∀ i, 0 < delta i) ∧ Tendsto delta atTop (𝓝 0) ∧
      ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
        [∀ i, ChartedSpace ThreeSpace (M i)] [∀ i, IsManifold I3 ∞ (M i)]
        [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] (D : ℕ → RealTimeInterval)
        (S : ∀ i, SolutionOn (I := I3) (M := M i) (D i)) (kappa : ℝ)
        (x : ∀ i, M i) (t eps : ℕ → ℝ)
        (W : ∀ i, WindowedModelWitness (eps i) kappa (S i) (x i) (t i)),
        (∀ i, eps i ≤ delta i) →
        ∀ (arms : ∀ i, Fin 2 → MinimizingArm ((S i).base.metric (t i)) (x i))
          (ell : ℕ → Fin 2 → ℝ),
          (∀ i j, ell i j ∈ Ioc 0 (arms i j).length) →
          (∀ (i : ℕ) j, Real.sqrt ((S i).scalar (t i) (x i)) * ell i j ∈
            Icc ((i : ℝ) + 1) (2 * ((i : ℝ) + 1))) →
          ∀ theta : ℝ, 0 < theta →
            (∀ᶠ i in atTop, theta ≤ comparisonAngle (ell i 0) (ell i 1)
              (metricDistance ((S i).base.metric (t i))
                ((arms i 0).point (ell i 0)) ((arms i 1).point (ell i 1)))) →
            ∀ r : ℝ, 0 < r → ∀ᶠ i in atTop,
              theta / 2 ≤ comparisonAngle r r
                (metricDistance
                  (rescaledMetric (S i) (t i) ((S i).scalar (t i) (x i)) (W i).scalar_pos 0)
                  ((arms i 0).point (r / Real.sqrt ((S i).scalar (t i) (x i))))
                  ((arms i 1).point (r / Real.sqrt ((S i).scalar (t i) (x i))))) := by
  obtain ⟨delta, hdelta, hzero, hinput⟩ := exists_windowed_tolerances_for_original_arm_lenses.{u}
  refine ⟨delta, hdelta, hzero, ?_⟩
  intro M _ _ _ _ _ D S kappa x t eps W heps arms ell hell hlength theta htheta hangle
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let Q := fun i => (S i).scalar (t i) (x i)
  let g := fun i => scaleMetric (Q i) (W i).scalar_pos ((S i).base.metric (t i))
  let normalized := fun i j => (arms i j).scaleMetric (Q i) (W i).scalar_pos
  let L := fun i j => Real.sqrt (Q i) * ell i j
  obtain ⟨_hepsZero, hcompact, hsec, hlong, hsmall⟩ :=
    hinput M D S kappa x t eps W heps arms ell hell hlength
  have hLpos (i : ℕ) (j : Fin 2) : 0 < L i j :=
    mul_pos (Real.sqrt_pos.mpr (W i).scalar_pos) (hell i j).1
  have hLlength (i : ℕ) (j : Fin 2) : L i j ≤ (normalized i j).length :=
    mul_le_mul_of_nonneg_left (hell i j).2 (Real.sqrt_nonneg _)
  have hmetric (i : ℕ) (j : Fin 2) (s : ℝ) (hs : s ∈ Icc 0 (L i j))
      (v : ℝ) (hv : v ∈ Icc 0 (L i j)) :
      riemannianEDistOf (g i) ((normalized i j).point s) ((normalized i j).point v) =
        ENNReal.ofReal |s - v| :=
    (normalized i j).edistOf_eq ⟨hs.1, hs.2.trans (hLlength i j)⟩
      ⟨hv.1, hv.2.trans (hLlength i j)⟩
  have hend (i : ℕ) (j : Fin 2) : (normalized i j).point (L i j) = (arms i j).point (ell i j) := by
    change (arms i j).point ((Real.sqrt (Q i) * ell i j) / Real.sqrt (Q i)) = _
    rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (W i).scalar_pos).ne']
  have hdist (i : ℕ) (y z : M i) : metricDistance (g i) y z =
      Real.sqrt (Q i) * metricDistance ((S i).base.metric (t i)) y z := by
    simp only [g, metricDistance, edistOf_scale, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hangleNorm : ∀ᶠ i in atTop, theta ≤ comparisonAngle (L i 0) (L i 1)
      (riemannianEDistOf (g i) ((normalized i 0).point (L i 0))
        ((normalized i 1).point (L i 1))).toReal := by
    filter_upwards [hangle] with i hi
    change theta ≤ comparisonAngle (L i 0) (L i 1)
      (metricDistance (g i) ((normalized i 0).point (L i 0)) ((normalized i 1).point (L i 1)))
    rw [hend, hend, hdist]
    dsimp only [L]
    rw [comparisonAngle_scale _ _ _ (Real.sqrt_pos.mpr (W i).scalar_pos)]
    exact hi
  have hh := eventually_comparisonAngle_ge_half_of_sectional_lower_bound_on_minimizing_lenses
    (I := I3) g x (fun i j => (normalized i j).point) L
    (fun i : ℕ => ((i : ℝ) + 1)⁻¹ ^ 2) (fun i => by positivity) hLpos
    (fun i j => (normalized i j).start) hmetric hcompact hsec hlong hsmall htheta hangleNorm
  intro r hr
  simpa only [normalized, MinimizingArm.scaleMetric, g, Q, rescaledMetric_zero, metricDistance] using hh r hr

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedArmComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedArmCylinderLimit.lean ======
section


noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

theorem exists_windowed_tolerances_for_original_arm_cylinder_limit :
    ∃ delta : ℕ → ℝ, (∀ i, 0 < delta i) ∧ Tendsto delta atTop (𝓝 0) ∧
      ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
        [∀ i, ChartedSpace ThreeSpace (M i)] [∀ i, IsManifold I3 ∞ (M i)]
        [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
        (D : ℕ → RealTimeInterval) (S : ∀ i, SolutionOn (I := I3) (M := M i) (D i)),
        (∀ i, IsSolutionOn (S i)) →
        (∀ i, TangentOrientationSection (M i)) → ∀ (kappa : ℝ)
          (x : ∀ i, M i) (t eps : ℕ → ℝ)
          (W : ∀ i, WindowedModelWitness (eps i) kappa (S i) (x i) (t i)),
          (∀ i, eps i ≤ delta i) →
          (∀ i, Ioo (t i - (eps i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular) →
          ∀ (arms : ∀ i, Fin 2 → MinimizingArm ((S i).base.metric (t i)) (x i))
            (ell : ℕ → Fin 2 → ℝ),
            (∀ i j, ell i j ∈ Ioc 0 (arms i j).length) →
            (∀ (i : ℕ) j, Real.sqrt ((S i).scalar (t i) (x i)) * ell i j ∈
              Icc ((i : ℝ) + 1) (2 * ((i : ℝ) + 1))) →
            ∀ theta : ℝ, 0 < theta →
              (∀ᶠ i in atTop, theta ≤ comparisonAngle (ell i 0) (ell i 1)
                (metricDistance ((S i).base.metric (t i))
                  ((arms i 0).point (ell i 0)) ((arms i 1).point (ell i 1)))) →
              ∃ (L : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) (phi : ℕ → ℕ),
                StrictMono phi ∧ IsAncientKappaSolution kappa L ∧ PointedFlowScalarAtBase L 1 ∧
                ∃ F : PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩ (L.atTime 0) phi,
                  (∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
                    ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
                      Nonempty (MetricComparisonOn L.S.base.metric (W (phi i)).model.S.base.metric
                        (F.map i) K (Icc (-A) 0) order eta)) ∧
                  ∃ (p : Sphere 2) (e : Diffeomorph IC I3 Cylinder L.M ∞),
                    e (p, 0) = L.basepoint ∧
                    (∀ s : ℝ, s ≤ 0 → Diffeomorph.pullbackMetricCross (L.S.base.metric s) e =
                      cylinderReferenceMetric s) ∧
                    (∀ beta : ℝ, 0 < beta → beta < 1 / 11 →
                      ∃ nk : StrongNeck L.S beta L.basepoint 0,
                        nk.map = e.toPartialDiffeomorph ∧ nk.center = p) ∧
                    ∃ rays : Fin 2 × ℝ≥0 → L.M,
                      MapClusterPt rays atTop (fun i z =>
                        (partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding).symm
                          ((arms (phi i) z.1).point
                            ((z.2 : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))) ∧
                      (∀ j, rays (j, 0) = L.basepoint) ∧
                      (∀ j s v, metricDistance (L.S.base.metric 0) (rays (j, s)) (rays (j, v)) =
                        |(s : ℝ) - v|) ∧
                      ∀ r : ℝ≥0, 0 < r → theta / 4 ≤ comparisonAngle r r
                        (metricDistance (L.S.base.metric 0) (rays (0, r)) (rays (1, r))) := by
  obtain ⟨delta, hdelta, hzero, hangleSource⟩ := exists_windowed_tolerances_for_original_arm_comparisonAngles.{u}
  refine ⟨delta, hdelta, hzero, ?_⟩
  intro M _ _ _ _ _ D S hS o kappa x t eps W heps hregular arms ell hell hlength theta htheta hangle
  have hepsZero : Tendsto eps atTop (𝓝 0) := squeeze_zero (fun i => (W i).eps_pos.le) heps hzero
  have hsourceAngles := hangleSource M D S kappa x t eps W heps arms ell hell hlength theta htheta hangle
  let models := fun i => (W i).model
  obtain ⟨L, phi, hphi, Phi, hL, hbase, _hK, _hconv, hcmp⟩ :=
    KappaSolutions.exists_ancientKappa_fixed_kappa_compactness models
      (fun i => (W i).model_ancient) (fun i => (W i).model_scalar_base)
  let _ : ConnectedSpace L.M := hL.connected
  have hcomplete : MetricComplete (L.atTime 0) := hL.complete 0 (by simp)
  let F : PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩ (L.atTime 0) phi :=
    Phi.atTime (X := KappaSolutions.ancientPointedFlowSeq models) (L := L) 0
  have hcmp' : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn L.S.base.metric (W (phi i)).model.S.base.metric
          (F.map i) K (Icc (-A) 0) order eta) :=
    fun K hK A hA order eta heta => hcmp (-A) 0 (by linarith) le_rfl K hK order eta heta
  have hreg : ∀ i s, s ∈ Ioo (-modelDepth (eps i)) 0 →
      parabolicTime (t i) ((S i).scalar (t i) (x i)) s ∈ (D i).regular :=
    fun i s hs => ((W i).normalized_window (hregular i)).2 hs
  have hlong : ∀ j, Tendsto (fun i => Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) *
      (arms (phi i) j).length) atTop atTop := by
    intro j
    have hnat : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun i : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have hl : ∀ i : ℕ, (i : ℝ) + 1 ≤ Real.sqrt ((S i).scalar (t i) (x i)) * (arms i j).length :=
      fun i => (hlength i j).1.trans (mul_le_mul_of_nonneg_left (hell i j).2 (Real.sqrt_nonneg _))
    exact (tendsto_atTop_mono hl hnat).comp hphi.tendsto_atTop
  obtain ⟨rays, hcluster, hraybase, hraymetric, hrayangle⟩ :=
    WindowedModelWitness.exists_composed_original_arm_rays hS W hepsZero hreg L hcomplete
      hphi.tendsto_atTop F hcmp' (fun i => arms (phi i)) hlong (half_pos htheta)
      (fun r hr => hphi.tendsto_atTop.eventually (hsourceAngles r hr))
  obtain ⟨O⟩ := WindowedModelWitness.orientable_limit_of_orientable_sources
    hS W hepsZero hreg L hL o hphi.tendsto_atTop F hcmp'
  have hangleEventually : ∀ᶠ r : ℝ≥0 in atTop, (theta / 2) / 2 ≤ comparisonAngle r r
      (metricDistance (L.S.base.metric 0) (rays (0, r)) (rays (1, r))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with r hr
    exact hrayangle r hr
  obtain ⟨C, htrivial⟩ := KappaSolutions.exists_trivial_shrinkingCylinderCover_of_rays_comparisonAngle_lower
    L hL hbase O (fun r => rays (0, r)) (fun r => rays (1, r))
    (fun s v => hraymetric 0 s v) (fun s v => hraymetric 1 s v)
    (hraybase 0) (hraybase 1) (half_pos (half_pos htheta)) hangleEventually
  obtain ⟨p, e, hmark, hmetric, hnecks⟩ :=
    exists_strongNeck_of_shrinkingCylinderCover_trivialModel L C htrivial hbase
  refine ⟨L, phi, hphi, hL, hbase, F, hcmp', p, e, hmark, hmetric, hnecks,
    rays, hcluster, hraybase, hraymetric, ?_⟩
  intro r hr
  simpa only [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hrayangle r hr

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedArmCylinderLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedNeckCoordinates.lean ======
section


noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace ThreeSpace (M i)] [∀ i, IsManifold I3 ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem exists_frequently_original_arm_opposite_neck_coordinates
    {D : ℕ → RealTimeInterval} {S : ∀ i, SolutionOn (I := I3) (M := M i) (D i)}
    (hS : ∀ i, IsSolutionOn (S i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩ (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn L.S.base.metric (W (phi i)).model.S.base.metric
          (F.map i) K (Icc (-A) 0) order eta))
    (arms : ∀ i, Fin 2 → MinimizingArm ((S (phi i)).base.metric (t (phi i))) (x (phi i)))
    (hlength : ∀ j, Tendsto (fun i => Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) *
      (arms i j).length) atTop atTop)
    (e : Diffeomorph IC I3 Cylinder L.M ∞) (p : Sphere 2) (hmark : e (p, 0) = L.basepoint)
    (hmetric : Diffeomorph.pullbackMetricCross (L.S.base.metric 0) e = cylinderReferenceMetric 0)
    (hnecks : ∀ beta : ℝ, 0 < beta → beta < 1 / 11 →
      ∃ nk : StrongNeck L.S beta L.basepoint 0, nk.map = e.toPartialDiffeomorph ∧ nk.center = p)
    (rays : Fin 2 × ℝ≥0 → L.M)
    (hradial : ∀ j r, metricDistance (L.S.base.metric 0) L.basepoint (rays (j, r)) = r)
    (hcluster : MapClusterPt rays atTop (fun i z =>
      (partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding).symm
        ((arms i z.1).point ((z.2 : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))))
    {theta : ℝ} (htheta : 0 < theta)
    (hangle : ∀ r : ℝ≥0, 0 < r → theta ≤ comparisonAngle r r
      (metricDistance (L.S.base.metric 0) (rays (0, r)) (rays (1, r))))
    {alpha : ℝ} (halpha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11) (H : ℝ) :
    ∃ r : ℝ≥0, 0 < r ∧ ∃ᶠ i in atTop,
      ∃ nk : StrongNeck (S (phi i)) (2 * alpha) (x (phi i)) (t (phi i)),
        nk.map = partialDiffeomorphTransMixed e.toPartialDiffeomorph
          (partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) ∧
        (∀ j : Fin 2, (r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) ∈
          Ioo 0 (arms i j).length) ∧
        (∀ j : Fin 2, ∀ s ∈ Icc 0 ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))),
          (arms i j).point s ∈ nk.map.target) ∧
        (((nk.map.symm ((arms i 0).point ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))).2 < -H ∧
          H < (nk.map.symm ((arms i 1).point ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))).2) ∨
        ((nk.map.symm ((arms i 1).point ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))).2 < -H ∧
          H < (nk.map.symm ((arms i 0).point ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))).2)) := by
  let Psi := fun i => partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
  let Q := fun i => (S (phi i)).scalar (t (phi i)) (x (phi i))
  have hQ (i : ℕ) : 0 < Q i := (W (phi i)).scalar_pos
  obtain ⟨r, hr, hsides⟩ := exists_strict_original_inverse_arm_endpoint_sides L
    (fun i => (S (phi i)).base.metric (t (phi i))) (fun i => x (phi i)) Psi Q hQ
    arms hlength e p hmark hmetric rays hradial hcluster htheta hangle H
  have heps : 0 < neckModelTolerance alpha / 2 := half_pos (neckModelTolerance_pos halpha)
  have hepslt : neckModelTolerance alpha / 2 < neckModelTolerance alpha :=
    half_lt_self (neckModelTolerance_pos halpha)
  have hepssmall : neckModelTolerance alpha / 2 < 1 / 11 :=
    hepslt.trans ((neckModelTolerance_le alpha).trans_lt (by linarith))
  obtain ⟨modelNeck, hmodelMap, _hmodelCenter⟩ := hnecks _ heps hepssmall
  have htransport := modelNeck.eventually_transport_of_windowed_models hS W hdelta hreg L hcomplete
    hphi F hcmp halpha hsmall hepslt
  have hsourceNecks : ∀ᶠ i in atTop,
      ∃ nk : StrongNeck (S (phi i)) (2 * alpha) (x (phi i)) (t (phi i)),
        nk.map = partialDiffeomorphTransMixed e.toPartialDiffeomorph (Psi i) := by
    filter_upwards [htransport] with i hi
    have hbase : (W (phi i)).embedding (F.map i L.basepoint) = x (phi i) := by
      rw [show F.map i L.basepoint = (W (phi i)).model.basepoint from F.basepoint_map i]
      exact (W (phi i)).base_map
    rw [hbase] at hi
    obtain ⟨nk, hn⟩ := hi
    refine ⟨nk, ?_⟩
    rw [hn, hmodelMap]
    rfl
  have hcapture := (WindowedModelWitness.eventually_composed_minimizingArm_prefix_capture
    hS W hdelta (fun i s hs => ((W i).normalized_window (hreg i)).2 hs) L hcomplete
    hphi F hcmp (r : ℝ) r.coe_nonneg).2
  have hfreq : ∃ᶠ i in atTop,
      ((r : ℝ) / Real.sqrt (Q i) ∈ Ioo 0 (arms i 0).length ∧
        (r : ℝ) / Real.sqrt (Q i) ∈ Ioo 0 (arms i 1).length) ∧
      (((e.symm ((Psi i).symm ((arms i 0).point ((r : ℝ) / Real.sqrt (Q i))))).2 < -H ∧
          H < (e.symm ((Psi i).symm ((arms i 1).point ((r : ℝ) / Real.sqrt (Q i))))).2) ∨
        ((e.symm ((Psi i).symm ((arms i 1).point ((r : ℝ) / Real.sqrt (Q i))))).2 < -H ∧
          H < (e.symm ((Psi i).symm ((arms i 0).point ((r : ℝ) / Real.sqrt (Q i))))).2)) := by
    rcases hsides with hsides | hsides
    · exact hsides.mono fun _ hi => ⟨⟨hi.1, hi.2.1⟩, Or.inl hi.2.2⟩
    · exact hsides.mono fun _ hi => ⟨⟨hi.1, hi.2.1⟩, Or.inr hi.2.2⟩
  refine ⟨r, hr, ((hfreq.and_eventually hsourceNecks).and_eventually hcapture).mono ?_⟩
  intro i hi
  obtain ⟨nk, hmap⟩ := hi.1.2
  have hmem (j : Fin 2) : (r : ℝ) / Real.sqrt (Q i) ∈ Ioo 0 (arms i j).length := by
    fin_cases j
    · exact hi.1.1.1.1
    · exact hi.1.1.1.2
  have htarget (j : Fin 2) (s : ℝ) (hs : s ∈ Icc 0 ((r : ℝ) / Real.sqrt (Q i))) :
      (arms i j).point s ∈ nk.map.target := by
    have hc := hi.2.2.2 (arms i j) ((r : ℝ) / Real.sqrt (Q i))
      ⟨(hmem j).1.le, (hmem j).2.le⟩
      (by rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hQ i)).ne'])
    have hy := (hc.2.2 s hs).1
    rw [hmap]
    exact ⟨hy, mem_univ _⟩
  have hinv (y : M (phi i)) : nk.map.symm y = e.symm ((Psi i).symm y) := by
    rw [hmap]
    rfl
  refine ⟨nk, hmap, hmem, htarget, ?_⟩
  simpa only [hinv] using hi.1.1.2

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedNeckCoordinates.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedArmCrossings.lean ======
section


section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

theorem exists_windowed_tolerances_for_original_arm_neck_positions :
    ∃ delta : ℕ → ℝ, (∀ i, 0 < delta i) ∧ Tendsto delta atTop (𝓝 0) ∧
      ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
        [∀ i, ChartedSpace ThreeSpace (M i)] [∀ i, IsManifold I3 ∞ (M i)]
        [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
        (D : ℕ → RealTimeInterval) (S : ∀ i, SolutionOn (I := I3) (M := M i) (D i)),
        (∀ i, IsSolutionOn (S i)) →
        (∀ i, TangentOrientationSection (M i)) → ∀ (kappa : ℝ)
          (x : ∀ i, M i) (t eps : ℕ → ℝ)
          (W : ∀ i, WindowedModelWitness (eps i) kappa (S i) (x i) (t i)),
          (∀ i, eps i ≤ delta i) →
          (∀ i, Ioo (t i - (eps i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular) →
          ∀ (arms : ∀ i, Fin 2 → MinimizingArm ((S i).base.metric (t i)) (x i))
            (ell : ℕ → Fin 2 → ℝ),
            (∀ i j, ell i j ∈ Ioc 0 (arms i j).length) →
            (∀ (i : ℕ) j, Real.sqrt ((S i).scalar (t i) (x i)) * ell i j ∈
              Icc ((i : ℝ) + 1) (2 * ((i : ℝ) + 1))) →
            ∀ theta : ℝ, 0 < theta →
              (∀ᶠ i in atTop, theta ≤ comparisonAngle (ell i 0) (ell i 1)
                (metricDistance ((S i).base.metric (t i))
                  ((arms i 0).point (ell i 0)) ((arms i 1).point (ell i 1)))) →
              ∀ alpha : ℝ, 0 < alpha → 2 * alpha < 1 / 11 → ∀ H : ℝ,
                ∃ phi : ℕ → ℕ, StrictMono phi ∧ ∃ r : ℝ≥0, 0 < r ∧ ∃ᶠ i in atTop,
                  ∃ (modelMap : PartialDiffeomorph IC I3 Cylinder (W (phi i)).model.M ∞)
                    (nk : StrongNeck (S (phi i)) (2 * alpha) (x (phi i)) (t (phi i))),
                    nk.map = partialDiffeomorphTransMixed modelMap (W (phi i)).embedding ∧
                    (∀ j : Fin 2, (r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) ∈
                      Ioo 0 (arms (phi i) j).length) ∧
                    (∀ j : Fin 2, ∀ s ∈ Icc 0 ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))),
                      (arms (phi i) j).point s ∈ nk.map.target) ∧
                    (((nk.map.symm ((arms (phi i) 0).point
                        ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))).2 < -H ∧
                      H < (nk.map.symm ((arms (phi i) 1).point
                        ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))).2) ∨
                    ((nk.map.symm ((arms (phi i) 1).point
                        ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))).2 < -H ∧
                      H < (nk.map.symm ((arms (phi i) 0).point
                        ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))).2)) := by
  obtain ⟨delta, hdelta, hzero, hlimit⟩ := exists_windowed_tolerances_for_original_arm_cylinder_limit.{u}
  refine ⟨delta, hdelta, hzero, ?_⟩
  intro M _ _ _ _ _ D S hS o kappa x t eps W heps hregular arms ell hell hlength theta htheta hangle alpha halpha hsmall H
  obtain ⟨L, phi, hphi, hL, _hbase, F, hcmp, p, e, hmark, hmetric, hnecks,
      rays, hcluster, hraybase, hraymetric, hrayangle⟩ :=
    hlimit M D S hS o kappa x t eps W heps hregular arms ell hell hlength theta htheta hangle
  let _ : ConnectedSpace L.M := hL.connected
  have hcomplete : MetricComplete (L.atTime 0) := hL.complete 0 (by simp)
  have hepsZero : Tendsto eps atTop (𝓝 0) := squeeze_zero (fun i => (W i).eps_pos.le) heps hzero
  have hlong : ∀ j, Tendsto (fun i => Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) *
      (arms (phi i) j).length) atTop atTop := by
    intro j
    have hnat : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun i : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have hl : ∀ i : ℕ, (i : ℝ) + 1 ≤ Real.sqrt ((S i).scalar (t i) (x i)) * (arms i j).length :=
      fun i => (hlength i j).1.trans (mul_le_mul_of_nonneg_left (hell i j).2 (Real.sqrt_nonneg _))
    exact (tendsto_atTop_mono hl hnat).comp hphi.tendsto_atTop
  have hradial (j : Fin 2) (r : ℝ≥0) :
      metricDistance (L.S.base.metric 0) L.basepoint (rays (j, r)) = r := by
    rw [← hraybase j]
    simpa only [NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg r.coe_nonneg] using hraymetric j 0 r
  obtain ⟨r, hr, hpositions⟩ := exists_frequently_original_arm_opposite_neck_coordinates
    hS W hepsZero hregular L hcomplete hphi.tendsto_atTop F hcmp (fun i => arms (phi i))
    hlong e p hmark (hmetric 0 le_rfl) hnecks rays hradial hcluster
    (div_pos htheta (by norm_num : (0 : ℝ) < 4)) hrayangle halpha hsmall H
  refine ⟨phi, hphi, r, hr, hpositions.mono ?_⟩
  intro i hi
  obtain ⟨nk, hmap, hmem, htarget, hsides⟩ := hi
  refine ⟨partialDiffeomorphTransMixed e.toPartialDiffeomorph (F.partialDiffeomorph i),
    nk, ?_, hmem, htarget, hsides⟩
  rw [hmap]
  apply (show Function.Injective (fun f : PartialDiffeomorph IC I3 Cylinder (M (phi i)) ∞ =>
      f.toPartialEquiv) from by
    intro f g h
    cases f
    cases g
    cases h
    rfl)
  exact (PartialEquiv.trans_assoc e.toPartialDiffeomorph.toPartialEquiv
    (F.partialDiffeomorph i).toPartialEquiv (W (phi i)).embedding.toPartialEquiv).symm

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end

end

section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

theorem exists_windowed_tolerances_for_original_arm_opposite_slices :
    ∃ delta : ℕ → ℝ, (∀ i, 0 < delta i) ∧ Tendsto delta atTop (𝓝 0) ∧
      ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
        [∀ i, ChartedSpace ThreeSpace (M i)] [∀ i, IsManifold I3 ∞ (M i)]
        [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
        (D : ℕ → RealTimeInterval) (S : ∀ i, SolutionOn (I := I3) (M := M i) (D i)),
        (∀ i, IsSolutionOn (S i)) →
        (∀ i, TangentOrientationSection (M i)) → ∀ (kappa : ℝ)
          (x : ∀ i, M i) (t eps : ℕ → ℝ)
          (W : ∀ i, WindowedModelWitness (eps i) kappa (S i) (x i) (t i)),
          (∀ i, eps i ≤ delta i) →
          (∀ i, Ioo (t i - (eps i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular) →
          ∀ (arms : ∀ i, Fin 2 → MinimizingArm ((S i).base.metric (t i)) (x i))
            (ell : ℕ → Fin 2 → ℝ),
            (∀ i j, ell i j ∈ Ioc 0 (arms i j).length) →
            (∀ (i : ℕ) j, Real.sqrt ((S i).scalar (t i) (x i)) * ell i j ∈
              Icc ((i : ℝ) + 1) (2 * ((i : ℝ) + 1))) →
            ∀ theta : ℝ, 0 < theta →
              (∀ᶠ i in atTop, theta ≤ comparisonAngle (ell i 0) (ell i 1)
                (metricDistance ((S i).base.metric (t i))
                  ((arms i 0).point (ell i 0)) ((arms i 1).point (ell i 1)))) →
              ∀ alpha : ℝ, 0 < alpha → 2 * alpha < 1 / 11 → ∀ H : ℝ, 0 < H →
                ∃ phi : ℕ → ℕ, StrictMono phi ∧ ∃ r : ℝ≥0, 0 < r ∧ ∃ᶠ i in atTop,
                  ∃ (modelMap : PartialDiffeomorph IC I3 Cylinder (W (phi i)).model.M ∞)
                    (nk : StrongNeck (S (phi i)) (2 * alpha) (x (phi i)) (t (phi i))),
                    nk.map = partialDiffeomorphTransMixed modelMap (W (phi i)).embedding ∧
                    (∀ j : Fin 2, (r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) ∈
                      Ioo 0 (arms (phi i) j).length) ∧
                    (∀ j : Fin 2, ∀ s ∈ Icc 0 ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))),
                      (arms (phi i) j).point s ∈ nk.map.target) ∧
                    ∃ sa sb : ℝ, sa ∈ Ioc 0 ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))) ∧
                      sb ∈ Ioc 0 ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))) ∧
                      ∃ pa pb : Sphere 2,
                        (((arms (phi i) 0).point sa = nk.map (pa, -H) ∧
                          (arms (phi i) 1).point sb = nk.map (pb, H)) ∨
                        ((arms (phi i) 0).point sa = nk.map (pa, H) ∧
                          (arms (phi i) 1).point sb = nk.map (pb, -H))) := by
  obtain ⟨delta, hdelta, hzero, hpositions⟩ := exists_windowed_tolerances_for_original_arm_neck_positions.{u}
  refine ⟨delta, hdelta, hzero, ?_⟩
  intro M _ _ _ _ _ D S hS o kappa x t eps W heps hregular arms ell hell hlength theta htheta hangle alpha halpha hsmall H hH
  obtain ⟨phi, hphi, r, hr, hfreq⟩ := hpositions M D S hS o kappa x t eps W heps hregular
    arms ell hell hlength theta htheta hangle alpha halpha hsmall H
  refine ⟨phi, hphi, r, hr, hfreq.mono ?_⟩
  intro i hi
  obtain ⟨modelMap, nk, hmap, hmem, htarget, hsides⟩ := hi
  have hcross (j : Fin 2) (h : ℝ) (hh : h ≠ 0)
      (hbetween : h ∈ uIcc 0
        (nk.map.symm ((arms (phi i) j).point
          ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))).2) :
      ∃ s' ∈ Ioc 0 ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))),
        ∃ p : Sphere 2, (arms (phi i) j).point s' = nk.map (p, h) :=
    nk.exists_arm_slice_crossing (arms (phi i) j) ⟨(hmem j).1, (hmem j).2.le⟩
      hh (htarget j) hbetween
  refine ⟨modelMap, nk, hmap, hmem, htarget, ?_⟩
  rcases hsides with hsides | hsides
  · obtain ⟨sa, hsa, pa, hpa⟩ := hcross 0 (-H) (neg_ne_zero.mpr hH.ne') (by
      rw [uIcc_of_ge (by linarith [hsides.1])]
      exact ⟨hsides.1.le, by linarith⟩)
    obtain ⟨sb, hsb, pb, hpb⟩ := hcross 1 H hH.ne' (by
      rw [uIcc_of_le (by linarith [hsides.2])]
      exact ⟨hH.le, hsides.2.le⟩)
    exact ⟨sa, sb, hsa, hsb, pa, pb, Or.inl ⟨hpa, hpb⟩⟩
  · obtain ⟨sa, hsa, pa, hpa⟩ := hcross 0 H hH.ne' (by
      rw [uIcc_of_le (by linarith [hsides.2])]
      exact ⟨hH.le, hsides.2.le⟩)
    obtain ⟨sb, hsb, pb, hpb⟩ := hcross 1 (-H) (neg_ne_zero.mpr hH.ne') (by
      rw [uIcc_of_ge (by linarith [hsides.1])]
      exact ⟨hsides.1.le, by linarith⟩)
    exact ⟨sa, sb, hsa, hsb, pa, pb, Or.inr ⟨hpa, hpb⟩⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedArmCrossings.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/GoodPointArmBounds.lean ======
section


noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

theorem exists_good_point_neck_arm_bounds
    (kappa : ℝ) {alpha theta : ℝ} (halpha : 0 < alpha) (hsmall : alpha < 1 / 44)
    (htheta : 0 < theta) :
    ∃ Lmin Lmax epsStar C : ℝ,
      0 < Lmin ∧ Lmin < Lmax ∧ 0 < epsStar ∧ epsStar < alpha ∧ 1 ≤ C ∧
      ∀ (D : RealTimeInterval) (P : PointedFlowData.{u, 0, 0} I3 D),
        TangentOrientationSection P.M → ∀ (eps : ℝ) (x : P.M) (t : ℝ),
          WindowedModelWitness eps kappa P.S x t → eps ≤ epsStar →
          Ioo (t - (eps * P.S.scalar t x)⁻¹) t ⊆ D.regular →
          ∀ (a b : MinimizingArm (P.S.base.metric t) x) (s v : ℝ),
            s ∈ Ioc 0 a.length → v ∈ Ioc 0 b.length →
            Real.sqrt (P.S.scalar t x) * s ∈ Icc Lmin Lmax →
            Real.sqrt (P.S.scalar t x) * v ∈ Icc Lmin Lmax →
            theta ≤ comparisonAngle s v (metricDistance (P.S.base.metric t) (a.point s) (b.point v)) →
            ∃ (neck : StrongNeck P.S (2 * alpha) x t)
              (path : TransversePath (a.point a.length) (b.point b.length)
                (neck.map '' (univ ×ˢ ({0} : Set ℝ)))),
              (path.intersection = 1 ∨ path.intersection = -1) ∧
              (∀ w ∈ Icc s a.length, a.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) ∧
              (∀ w ∈ Icc v b.length, b.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) ∧
              ∀ y ∈ neck.map '' (univ ×ˢ Icc (-10 : ℝ) 10),
                ∀ z ∈ neck.map '' (univ ×ˢ Icc (-10 : ℝ) 10),
                  metricDistance (P.S.base.metric t) y z ≤ C / Real.sqrt (P.S.scalar t x) := by
  classical
  obtain ⟨C, hC, hdiam⟩ := metricDistance_core_le_of_neckCoreDiameterBound neckCoreDiameterBound_holds.{u}
  let C' := max 1 C
  have hC' : 1 ≤ C' := le_max_left _ _
  suffices hresult : ∃ Lmin Lmax epsStar : ℝ,
      0 < Lmin ∧ Lmin < Lmax ∧ 0 < epsStar ∧ epsStar < alpha ∧
      ∀ (D : RealTimeInterval) (P : PointedFlowData.{u, 0, 0} I3 D),
        TangentOrientationSection P.M → ∀ (eps : ℝ) (x : P.M) (t : ℝ),
          WindowedModelWitness eps kappa P.S x t → eps ≤ epsStar →
          Ioo (t - (eps * P.S.scalar t x)⁻¹) t ⊆ D.regular →
          ∀ (a b : MinimizingArm (P.S.base.metric t) x) (s v : ℝ),
            s ∈ Ioc 0 a.length → v ∈ Ioc 0 b.length →
            Real.sqrt (P.S.scalar t x) * s ∈ Icc Lmin Lmax →
            Real.sqrt (P.S.scalar t x) * v ∈ Icc Lmin Lmax →
            theta ≤ comparisonAngle s v (metricDistance (P.S.base.metric t) (a.point s) (b.point v)) →
            ∃ (neck : StrongNeck P.S (2 * alpha) x t)
              (path : TransversePath (a.point a.length) (b.point b.length)
                (neck.map '' (univ ×ˢ ({0} : Set ℝ)))),
              (path.intersection = 1 ∨ path.intersection = -1) ∧
              (∀ w ∈ Icc s a.length, a.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) ∧
              (∀ w ∈ Icc v b.length, b.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) by
    obtain ⟨Lmin, Lmax, epsStar, hLmin, hLmax, heps, hepsAlpha, hbody⟩ := hresult
    refine ⟨Lmin, Lmax, epsStar, C', hLmin, hLmax, heps, hepsAlpha, hC', ?_⟩
    intro D P o eps x t W heps' hreg a b s v hs hv hsa hvb hang
    obtain ⟨nk, path, hinter, hano, hbno⟩ := hbody D P o eps x t W heps' hreg a b s v hs hv hsa hvb hang
    refine ⟨nk, path, hinter, hano, hbno, ?_⟩
    intro y hy z hz
    exact (hdiam P.M D P.S (2 * alpha) x t nk y hy z hz).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  obtain ⟨delta, hdelta, _hdeltaZero, hcrossings⟩ := exists_windowed_tolerances_for_original_arm_opposite_slices.{u}
  by_contra! h
  have hbad (n : ℕ) := h ((n : ℝ) + 1) (2 * ((n : ℝ) + 1))
    (min (delta n) (alpha / 2)) (by positivity) (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n])
    (lt_min (hdelta n) (half_pos halpha)) ((min_le_right _ _).trans_lt (half_lt_self halpha))
  choose D P o eps x t W heps hreg a b s v hs hv hsa hvb hangle hnone using hbad
  let arms := fun i => ![a i, b i]
  let ell := fun i => ![s i, v i]
  have hell (i : ℕ) (j : Fin 2) : ell i j ∈ Ioc 0 (arms i j).length := by
    fin_cases j
    · exact hs i
    · exact hv i
  have hlength (i : ℕ) (j : Fin 2) : Real.sqrt ((P i).S.scalar (t i) (x i)) * ell i j ∈
      Icc ((i : ℝ) + 1) (2 * ((i : ℝ) + 1)) := by
    fin_cases j
    · exact hsa i
    · exact hvb i
  obtain ⟨phi, hphi, r, _hr, hfreq⟩ := hcrossings (fun i => (P i).M) D (fun i => (P i).S)
    (fun i => (P i).isSolution) o kappa x t eps W
    (fun i => (heps i).trans (min_le_left _ _)) hreg arms ell hell hlength
    theta htheta (Eventually.of_forall hangle) alpha halpha (by linarith) 20 (by norm_num)
  have hafter : ∀ᶠ i in atTop, ∀ j : Fin 2,
      (r : ℝ) / Real.sqrt ((P (phi i)).S.scalar (t (phi i)) (x (phi i))) ≤ ell (phi i) j := by
    have hnat : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun i : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    filter_upwards [(hnat.comp hphi.tendsto_atTop).eventually_ge_atTop (r : ℝ)] with i hi
    intro j
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (W (phi i)).scalar_pos)).mpr
    simpa only [mul_comm] using hi.trans (hlength (phi i) j).1
  obtain ⟨i, hcross, hafteri⟩ := (hfreq.and_eventually hafter).exists
  obtain ⟨_modelMap, nk, _hmap, hmem, _htarget, sa, sb, hsa', hsb', pa, pb, hsides⟩ := hcross
  have hasa : sa ∈ Icc 0 (a (phi i)).length := ⟨hsa'.1.le, hsa'.2.trans (hmem 0).2.le⟩
  have hbsb : sb ∈ Icc 0 (b (phi i)).length := ⟨hsb'.1.le, hsb'.2.trans (hmem 1).2.le⟩
  have hreserve : 17 ≤ Real.sqrt (1 - 2 * alpha) * 19 := by
    have hh : (18 : ℝ) / 19 < Real.sqrt (1 - 2 * alpha) := by
      apply (Real.lt_sqrt (by norm_num)).mpr
      nlinarith
    nlinarith
  have hins : (20 : ℝ) < (2 * alpha)⁻¹ :=
    (lt_inv_comm₀ (by norm_num) (by positivity)).mpr (by linarith)
  obtain ⟨hano, hbno, path, hinter⟩ := exists_transversePath_of_opposite_slices_of_radial_reserve
    nk (R := 19) (H := 20) (by norm_num) (by norm_num) hreserve hins
    (a (phi i)) (b (phi i)) hasa hbsb hsides
  obtain ⟨w, hw, hwin⟩ := hnone (phi i) nk path hinter
    (fun w hw => hano w ⟨hsa'.2.trans ((hafteri 0).trans hw.1), hw.2⟩)
  exact hbno w ⟨hsb'.2.trans ((hafteri 1).trans hw.1), hw.2⟩ hwin


theorem good_point_neck_arm_bounds
    (kappa : ℝ) {alpha theta : ℝ} (halpha : 0 < alpha) (hsmall : alpha < 1 / 44)
    (htheta : 0 < theta) :
    ∃ Lmin Lmax epsStar C : ℝ,
      0 < Lmin ∧ Lmin < Lmax ∧ 0 < epsStar ∧ epsStar < alpha ∧ 1 ≤ C ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
        (D : RealTimeInterval) (S : SolutionOn (I := I3) (M := M) D),
        IsSolutionOn S → ∀ (o : TangentOrientationSection M) (x : M) (t : ℝ),
          Ioo (t - (epsStar * S.scalar t x)⁻¹) t ⊆ D.regular →
          OrientedWitness S o epsStar kappa x t →
          ∀ (a b : MinimizingArm (S.base.metric t) x) (s v : ℝ),
            s ∈ Ioc 0 a.length → v ∈ Ioc 0 b.length →
            Real.sqrt (S.scalar t x) * s ∈ Icc Lmin Lmax →
            Real.sqrt (S.scalar t x) * v ∈ Icc Lmin Lmax →
            theta ≤ comparisonAngle s v (metricDistance (S.base.metric t) (a.point s) (b.point v)) →
            ∃ (neck : StrongNeck S (2 * alpha) x t)
              (path : TransversePath (a.point a.length) (b.point b.length)
                (neck.map '' (univ ×ˢ ({0} : Set ℝ)))),
              (path.intersection = 1 ∨ path.intersection = -1) ∧
              (∀ w ∈ Icc s a.length, a.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) ∧
              (∀ w ∈ Icc v b.length, b.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) ∧
              ∀ y ∈ neck.map '' (univ ×ˢ Icc (-10 : ℝ) 10),
                ∀ z ∈ neck.map '' (univ ×ˢ Icc (-10 : ℝ) 10),
                  metricDistance (S.base.metric t) y z ≤ C / Real.sqrt (S.scalar t x) := by
  obtain ⟨Lmin, Lmax, epsStar, C, hLmin, hLmax, heps, hepsAlpha, hC, hbody⟩ :=
    exists_good_point_neck_arm_bounds kappa halpha hsmall htheta
  refine ⟨Lmin, Lmax, epsStar, C, hLmin, hLmax, heps, hepsAlpha, hC, ?_⟩
  intro M _ _ _ _ _ D S hS o x t hreg hW
  let P : PointedFlowData.{u, 0, 0} I3 D := { M := M, basepoint := x, S := S, isSolution := hS }
  exact hbody D P o epsStar x t hW.choose le_rfl hreg

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/GoodPointArmBounds.lean ======
