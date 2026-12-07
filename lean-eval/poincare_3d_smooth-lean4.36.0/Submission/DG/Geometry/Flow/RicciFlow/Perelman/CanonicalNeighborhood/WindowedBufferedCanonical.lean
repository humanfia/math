-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CompactNonroundLimitTopology.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedNonroundBufferedLimit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/UniformNonroundWindowedBuffer.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedBufferedCanonical.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CompactAncientTopology
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Compact
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalAlternativeTransport
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCapCollar
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedNoncompactOrientedBuffered
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedPositiveBufferedLimit
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalPrecompactness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalToleranceMonotone
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientKappaFixedCompactness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AncientExtensionBufferedCanonical
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedRoundCanonical

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CompactNonroundLimitTopology.lean ======
section


section
set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem nonempty_positiveComponent_of_compact_nonround_pointed_limit
    (X : ℕ → PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
    {kappa : ℕ → ℝ} (hX : ∀ i, IsAncientKappaSolution (kappa i) (X i))
    (hnotround : ∀ i, ¬ IsShrinkingSphericalSpaceFormFlow (X i))
    (orient : ∀ i, TangentOrientationSection (X i).M)
    (L : PointedRiemannianManifold.{u, 0, 0} I3) [CompactSpace L.M]
    {phi : ℕ → ℕ} (Phi : PointedRiemannianConvergenceMaps ⟨fun i => (X i).atTime 0⟩ L phi) :
    Nonempty (PositiveComponent (univ : Set L.M)) := by
  obtain ⟨N, hN⟩ := compactLimit_eventually_globalizes Phi (inferInstance : CompactSpace L.M)
    (fun i => (hX (phi i)).connected)
  obtain ⟨_hsrc, _htgt, e, _he, _hei, _hbase, hcompact⟩ := hN N le_rfl
  let _ : CompactSpace (X (phi N)).M := hcompact
  obtain ⟨data⟩ := nonempty_positiveComponent_of_compact_nonround_ancientKappa
    (X (phi N)) (hX (phi N)) (hnotround (phi N)) (orient (phi N))
  obtain ⟨data'⟩ := positiveComponent_transport_of_partialDiffeomorph data e.symm.toPartialDiffeomorph (subset_univ _)
  have himage : e.symm.toPartialDiffeomorph '' (univ : Set ((X (phi N)).atTime 0).M) = univ := by
    change e.symm '' (univ : Set ((X (phi N)).atTime 0).M) = univ
    rw [image_univ]
    exact e.symm.surjective.range_eq
  exact ⟨himage ▸ data'⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CompactNonroundLimitTopology.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedNonroundBufferedLimit.lean ======
section


section
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold I3 ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem exists_eventually_buffered_with_cap_neck_charts_of_nonround_oriented_windowed_models
    {D : ℕ → RealTimeInterval} {S : ∀ i, SolutionOn (I := I3) (M := M i) (D i)}
    (hS : ∀ i, IsSolutionOn (S i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn L.S.base.metric (W (phi i)).model.S.base.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {kappaL : ℝ} (hL : IsAncientKappaSolution kappaL L) (hscalar : L.S.scalar 0 L.basepoint = 1)
    (hnotround : ∀ i, ¬ KappaSolutions.IsShrinkingSphericalSpaceFormFlow (W i).model)
    (orient : ∀ i, TangentOrientationSection (W i).model.M)
    {alpha : ℝ} (ha : 0 < alpha) (hasmall : alpha < 1 / 11) (H : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop,
      ∃ B : BufferedCanonical (S (phi i)) alpha C H (x (phi i)) (t (phi i)),
        B.witness.capTubeHasNeckChart alpha := by
  by_cases hc : CompactSpace L.M
  · let _ : CompactSpace L.M := hc
    let _ : CompactSpace (L.atTime 0).M := hc
    obtain ⟨data⟩ := nonempty_positiveComponent_of_compact_nonround_pointed_limit
      (fun i => (W i).model) (fun i => (W i).model_ancient) hnotround orient (L.atTime 0) F
    obtain ⟨C, hC, hbuffer⟩ := exists_eventually_buffered_with_cap_tube_neck_chart_of_windowed_models_of_compact_positive_limit
      hS W hdelta hreg L hL hphi F hcmp hscalar data
    exact ⟨C, hC, hbuffer.mono fun i hi => hi alpha ha H⟩
  · have hnc : NoncompactSpace L.M := not_compactSpace_iff.mp hc
    exact exists_eventually_buffered_with_cap_neck_charts_of_windowed_models_of_noncompact_oriented_limit
      hS W hdelta hreg L hphi F hcmp hL hnc hscalar orient ha hasmall H

theorem exists_eventually_buffered_of_nonround_oriented_windowed_models
    {D : ℕ → RealTimeInterval} {S : ∀ i, SolutionOn (I := I3) (M := M i) (D i)}
    (hS : ∀ i, IsSolutionOn (S i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn L.S.base.metric (W (phi i)).model.S.base.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {kappaL : ℝ} (hL : IsAncientKappaSolution kappaL L) (hscalar : L.S.scalar 0 L.basepoint = 1)
    (hnotround : ∀ i, ¬ KappaSolutions.IsShrinkingSphericalSpaceFormFlow (W i).model)
    (orient : ∀ i, TangentOrientationSection (W i).model.M)
    {alpha : ℝ} (ha : 0 < alpha) (hasmall : alpha < 1 / 11) (H : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop,
      Nonempty (BufferedCanonical (S (phi i)) alpha C H (x (phi i)) (t (phi i))) := by
  obtain ⟨C, hC, hB⟩ := exists_eventually_buffered_with_cap_neck_charts_of_nonround_oriented_windowed_models
    hS W hdelta hreg L hphi F hcmp hL hscalar hnotround orient ha hasmall H
  exact ⟨C, hC, hB.mono (fun _ ⟨B, _⟩ => ⟨B⟩)⟩


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedNonroundBufferedLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/UniformNonroundWindowedBuffer.lean ======
section


section
set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

theorem exists_universal_nonround_windowed_buffer_constant_with_cap_neck_charts
    {alpha : ℝ} (ha : 0 < alpha) (hasmall : alpha < 1 / 11) (H : ℝ) :
    ∃ C delta0 : ℝ, 1 ≤ C ∧ 0 < delta0 ∧ delta0 < 1 ∧
      ∀ (kappa : ℝ) (D : RealTimeInterval) (P : PointedFlowData.{u, 0, 0} I3 D)
        (delta t : ℝ) (W : WindowedModelWitness delta kappa P.S P.basepoint t),
        delta ≤ delta0 → Ioo (t - (delta * P.S.scalar t P.basepoint)⁻¹) t ⊆ D.regular →
        (¬ IsShrinkingSphericalSpaceFormFlow W.model) → TangentOrientationSection W.model.M →
        ∃ B : BufferedCanonical P.S alpha C H P.basepoint t,
          B.witness.capTubeHasNeckChart alpha := by
  classical
  by_contra hnone
  have hbad (n : ℕ) : ∃ (kappa : ℝ) (D : RealTimeInterval) (P : PointedFlowData.{u, 0, 0} I3 D)
      (delta t : ℝ) (W : WindowedModelWitness delta kappa P.S P.basepoint t),
      delta ≤ 1 / ((n : ℝ) + 2) ∧ Ioo (t - (delta * P.S.scalar t P.basepoint)⁻¹) t ⊆ D.regular ∧
      (¬ IsShrinkingSphericalSpaceFormFlow W.model) ∧ Nonempty (TangentOrientationSection W.model.M) ∧
      ¬ ∃ B : BufferedCanonical P.S alpha ((n : ℝ) + 1) H P.basepoint t,
        B.witness.capTubeHasNeckChart alpha := by
    by_contra hn
    push Not at hn
    apply hnone
    refine ⟨(n : ℝ) + 1, 1 / ((n : ℝ) + 2), by linarith [Nat.cast_nonneg (α := ℝ) n], by positivity, ?_, ?_⟩
    · apply (div_lt_one (by positivity : 0 < (n : ℝ) + 2)).mpr
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · intro kappa D P delta t W hd hreg hnc o
      exact hn kappa D P delta t W hd hreg hnc ⟨o⟩
  choose kappa D P delta t W hdelta hregular hnotround horient hfail using hbad
  let W0 (i : ℕ) : WindowedModelWitness (delta i) universalKappaConstant (P i).S (P i).basepoint (t i) :=
    { W i with model_ancient := ((ancientKappaThree_universal_kappa_gap (W i).model (W i).model_ancient (by simp [ThreeSpace])).resolve_left (hnotround i)) }
  have hzero : Tendsto delta atTop (𝓝 0) := by
    have hbound : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hnat
    exact squeeze_zero (fun i => (W i).eps_pos.le) hdelta hbound
  let models := fun i => (W0 i).model
  obtain ⟨L, phi, hphi, Phi, hL, hLbase, _hKL, _hconv, hcmp⟩ :=
    exists_ancientKappa_fixed_kappa_compactness models (fun i => (W0 i).model_ancient)
      (fun i => (W0 i).model_scalar_base)
  let F : PointedRiemannianConvergenceMaps ⟨fun i => (W0 i).model.atTime 0⟩ (L.atTime 0) phi :=
    Phi.atTime (X := ancientPointedFlowSeq models) (L := L) 0
  have hcmp' : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn L.S.base.metric (W0 (phi i)).model.S.base.metric
          (F.map i) K (Icc (-A) 0) order eta) :=
    fun K hK A hA order eta heta => hcmp (-A) 0 (by linarith) le_rfl K hK order eta heta
  obtain ⟨C, _hC, hbuffer⟩ := exists_eventually_buffered_with_cap_neck_charts_of_nonround_oriented_windowed_models
    (fun i => (P i).isSolution) W0 hzero hregular L hphi.tendsto_atTop F hcmp' hL hLbase hnotround
    (fun i => Classical.choice (horient i)) ha hasmall H
  have hlarge : ∀ᶠ i in atTop, C < (phi i : ℝ) + 1 :=
    ((tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).comp hphi.tendsto_atTop).eventually_gt_atTop C
  obtain ⟨i, hi, hCi⟩ := (hbuffer.and hlarge).exists
  obtain ⟨B, hB⟩ := hi
  apply hfail (phi i)
  refine ⟨B.enlargeConstants hCi, ?_⟩
  change (B.witness.enlargeConstants hCi.le hCi.le).capTubeHasNeckChart alpha
  exact hB.enlarge_constants hCi.le hCi.le

theorem exists_universal_nonround_windowed_buffer_constant
    {alpha : ℝ} (ha : 0 < alpha) (hasmall : alpha < 1 / 11) (H : ℝ) :
    ∃ C delta0 : ℝ, 1 ≤ C ∧ 0 < delta0 ∧ delta0 < 1 ∧
      ∀ (kappa : ℝ) (D : RealTimeInterval) (P : PointedFlowData.{u, 0, 0} I3 D)
        (delta t : ℝ) (W : WindowedModelWitness delta kappa P.S P.basepoint t),
        delta ≤ delta0 → Ioo (t - (delta * P.S.scalar t P.basepoint)⁻¹) t ⊆ D.regular →
        (¬ IsShrinkingSphericalSpaceFormFlow W.model) → TangentOrientationSection W.model.M →
        Nonempty (BufferedCanonical P.S alpha C H P.basepoint t) := by
  obtain ⟨C, delta0, hC, hd, hd1, hmain⟩ :=
    exists_universal_nonround_windowed_buffer_constant_with_cap_neck_charts.{u} ha hasmall H
  refine ⟨C, delta0, hC, hd, hd1, ?_⟩
  intro kappa D P delta t W hdelta hreg hnc orient
  obtain ⟨B, _⟩ := hmain kappa D P delta t W hdelta hreg hnc orient
  exact ⟨B⟩

theorem exists_universal_nonround_windowed_bufferedCanonical_with_cap_neck_charts
    {alpha : ℝ} (ha : 0 < alpha) (hasmall : alpha < 1 / 11) (H : ℝ) :
    ∃ C delta0 : ℝ, 1 ≤ C ∧ 0 < delta0 ∧ delta0 < 1 ∧
      ∀ (kappa : ℝ) (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
        (D : RealTimeInterval) (S : SolutionOn (I := I3) (M := M) D),
        IsSolutionOn S → ∀ (delta : ℝ) (x : M) (t : ℝ)
          (W : WindowedModelWitness delta kappa S x t),
          delta ≤ delta0 → Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
          (¬ IsShrinkingSphericalSpaceFormFlow W.model) → TangentOrientationSection W.model.M →
          ∃ B : BufferedCanonical S alpha C H x t, B.witness.capTubeHasNeckChart alpha := by
  obtain ⟨C, delta0, hC, hd, hd1, hmain⟩ := exists_universal_nonround_windowed_buffer_constant_with_cap_neck_charts.{u} ha hasmall H
  refine ⟨C, delta0, hC, hd, hd1, ?_⟩
  intro kappa M _ _ _ _ _ D S hS delta x t W hdelta hreg hnc orient
  let P : PointedFlowData.{u, 0, 0} I3 D := { M := M, basepoint := x, S := S, isSolution := hS }
  exact hmain kappa D P delta t W hdelta hreg hnc orient

theorem exists_universal_nonround_windowed_bufferedCanonical
    {alpha : ℝ} (ha : 0 < alpha) (hasmall : alpha < 1 / 11) (H : ℝ) :
    ∃ C delta0 : ℝ, 1 ≤ C ∧ 0 < delta0 ∧ delta0 < 1 ∧
      ∀ (kappa : ℝ) (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
        (D : RealTimeInterval) (S : SolutionOn (I := I3) (M := M) D),
        IsSolutionOn S → ∀ (delta : ℝ) (x : M) (t : ℝ)
          (W : WindowedModelWitness delta kappa S x t),
          delta ≤ delta0 → Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
          (¬ IsShrinkingSphericalSpaceFormFlow W.model) → TangentOrientationSection W.model.M →
          Nonempty (BufferedCanonical S alpha C H x t) := by
  obtain ⟨C, delta0, hC, hd, hd1, hmain⟩ :=
    exists_universal_nonround_windowed_bufferedCanonical_with_cap_neck_charts.{u} ha hasmall H
  refine ⟨C, delta0, hC, hd, hd1, ?_⟩
  intro kappa M _ _ _ _ _ D S hS delta x t W hdelta hreg hnc orient
  obtain ⟨B, _⟩ := hmain kappa M D S hS delta x t W hdelta hreg hnc orient
  exact ⟨B⟩

theorem exists_universal_nonround_windowed_canonicalWitness
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11) :
    ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧ ∀ kappa : ℝ,
      ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
          (D : RealTimeInterval) (S : SolutionOn (I := I3) (M := M) D),
          IsSolutionOn S → ∀ (x : M) (t : ℝ) (W : WindowedModelWitness delta kappa S x t),
          Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
          (¬ IsShrinkingSphericalSpaceFormFlow W.model) → TangentOrientationSection W.model.M →
          Nonempty (CanonicalWitness S eps C1 C2 x t) := by
  obtain ⟨C, delta, hC, hd, hd1, hmain⟩ := exists_universal_nonround_windowed_bufferedCanonical.{u} heps hsmall 1
  refine ⟨C, C, hC, hC, fun kappa => ⟨delta, hd, hd1, ?_⟩⟩
  intro M _ _ _ _ _ D S hS x t W hreg hnc orient
  obtain ⟨B⟩ := hmain kappa M D S hS delta x t W le_rfl hreg hnc orient
  exact ⟨B.canonicalWitnessMono B.tolerance_lt.le hsmall⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/UniformNonroundWindowedBuffer.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedBufferedCanonical.lean ======
section


noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem exists_uniform_windowed_bufferedCanonical_with_cap_neck_charts
    {alpha : ℝ} (ha : 0 < alpha) (hsmall : alpha < 1 / 11) (H : ℝ) :
    ∃ C delta0 : ℝ, 1 ≤ C ∧ 0 < delta0 ∧ delta0 < 1 ∧
      ∀ (kappa : ℝ) (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
        (D : RealTimeInterval) (S : SolutionOn (I := I3) (M := M) D),
        IsSolutionOn S → ∀ (delta : ℝ) (o : TangentOrientationSection M) (x : M) (t : ℝ),
          delta ≤ delta0 → Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
          OrientedWitness S o delta kappa x t →
            ∃ B : BufferedCanonical S alpha C H x t, B.witness.capTubeHasNeckChart alpha := by
  obtain ⟨Cn, dn, hCn, hdn, hdn1, hnonround⟩ :=
    exists_universal_nonround_windowed_bufferedCanonical_with_cap_neck_charts.{u} ha hsmall H
  obtain ⟨Cr, dr, hCr, hdr, hround⟩ := exists_windowed_bufferedCanonical_with_cap_neck_charts_of_round_model ha hsmall H
  refine ⟨max Cn Cr + 1, min dn dr, by linarith [le_max_left Cn Cr], lt_min hdn hdr,
    (min_le_left _ _).trans_lt hdn1, ?_⟩
  intro kappa M _ _ _ _ _ D S hS delta o x t hd hreg hw
  obtain ⟨W, orient, _⟩ := hw
  by_cases hr : IsShrinkingSphericalSpaceFormFlow W.model
  · obtain ⟨B, hB⟩ := hround W (hd.trans (min_le_right _ _)) hS hreg hr
    refine ⟨B.enlargeConstants (by linarith [le_max_right Cn Cr]), ?_⟩
    exact hB.enlarge_constants (by linarith [le_max_right Cn Cr])
      (by linarith [le_max_right Cn Cr])
  · obtain ⟨B, hB⟩ := hnonround kappa M D S hS delta x t W
      (hd.trans (min_le_left _ _)) hreg hr orient
    refine ⟨B.enlargeConstants (by linarith [le_max_left Cn Cr]), ?_⟩
    exact hB.enlarge_constants (by linarith [le_max_left Cn Cr])
      (by linarith [le_max_left Cn Cr])


theorem exists_uniform_windowed_bufferedCanonical
    {alpha : ℝ} (ha : 0 < alpha) (hsmall : alpha < 1 / 11) (H : ℝ) :
    ∃ C delta0 : ℝ, 1 ≤ C ∧ 0 < delta0 ∧ delta0 < 1 ∧
      ∀ (kappa : ℝ) (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
        (D : RealTimeInterval) (S : SolutionOn (I := I3) (M := M) D),
        IsSolutionOn S → ∀ (delta : ℝ) (o : TangentOrientationSection M) (x : M) (t : ℝ),
          delta ≤ delta0 → Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
          OrientedWitness S o delta kappa x t → Nonempty (BufferedCanonical S alpha C H x t) := by
  obtain ⟨C, delta0, hC, hd, hd1, hmain⟩ :=
    exists_uniform_windowed_bufferedCanonical_with_cap_neck_charts.{u} ha hsmall H
  refine ⟨C, delta0, hC, hd, hd1, ?_⟩
  intro kappa M _ _ _ _ _ D S hS delta o x t hd hreg hw
  obtain ⟨B, _⟩ := hmain kappa M D S hS delta o x t hd hreg hw
  exact ⟨B⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedBufferedCanonical.lean ======
