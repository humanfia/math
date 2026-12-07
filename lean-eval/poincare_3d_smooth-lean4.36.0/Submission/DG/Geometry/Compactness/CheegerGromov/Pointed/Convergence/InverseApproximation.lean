-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Inverse.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/InverseApproximation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Relative
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Composition
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Continuity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Inverse.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.CheegerGromovCompactness

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M N : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H N] [T2Space N]
  [IsManifold I ∞ N] [SigmaCompactSpace N]

theorem exists_inverse_map_metric_approximation_of_pullback_bound
    (Φ : PartialDiffeomorph I I M N ∞)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (hU : (U : Set M) ⊆ Φ.source)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (G : SmoothRiemannianMetric I U)
    (hG : ∀ (z : U) (v w : TangentSpace I z),
      G.inner z v w = h.inner (Φ z)
        (mfderiv I I (Φ : M → N) (z : M) v)
        (mfderiv I I (Φ : M → N) (z : M) w))
    {u : Set U} (hu : IsOpen u)
    {p : ℕ} {δ eps : ℝ} (heps : 0 < eps) (heps1 : eps < 1)
    (hδ : 0 ≤ δ)
    (hδdim : (Module.finrank ℝ E : ℝ) * δ ≤ 1 / 2)
    (hδbudget : metricReferenceChangeFactor (E := E) p * δ ≤ eps)
    (hclose : ∀ z ∈ u, ∀ a ≤ p,
      metricDerivNorm a G (g.restrictOpen U) (g.restrictOpen U) z ≤ δ)
    {K K' : Set N} (hK' : IsCompact K') (hKK' : K ⊆ interior K')
    (htarget : K' ⊆ Φ.target) (hcapture : K ⊆ (fun z : U => Φ z) '' u) :
    Nonempty (MapMetricApproximationOn K eps p (Φ.symm : N → M) h g) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hδ1 : δ ≤ 1 := by
    have hfour := mul_le_mul_of_nonneg_right
      (four_le_metric_reference_change_factor (E := E) p) hδ
    linarith
  have hbound : ∀ a ≤ p, ∀ z ∈ u,
      metricDerivNorm a (g.restrictOpen U) G G z ≤ eps := by
    intro a ha z hz
    exact metric_deriv_norm_reference_change_le hu (g.restrictOpen U) G
      (g.restrictOpen U) p hδ hδ1 hδdim hδbudget
      (fun y _hy q _hq => by simpa only [metricDerivNorm_self] using hδ)
      hclose z hz a ha
  let Ψ := DifferentialGeometry.PartialDiffeomorph.refl (I := I) M
  have hid : ∀ (z : U) (v w : TangentSpace I z),
      (g.restrictOpen U).inner z v w = g.inner
        ((Ψ : M → M) z)
        (mfderiv I I (Ψ : M → M) (z : M) v)
        (mfderiv I I (Ψ : M → M) (z : M) w) := by
    intro z v w
    change g.inner z v w = g.inner z (mfderiv I I id (z : M) v)
      (mfderiv I I id (z : M) w)
    rw [mfderiv_id]
    rfl
  have hsource :
      K' ⊆ (Φ.symm.trans Ψ).source := by
    intro y hy
    exact ⟨htarget hy, mem_univ _⟩
  have happrox := exists_relative_map_metric_approximation_of_pullback_bound
    Φ Ψ U hU (fun _ _ => mem_univ _)
    h g G (g.restrictOpen U) hG hid hK' hKK' hsource hcapture heps heps1 hbound
  exact happrox

theorem exists_inverse_map_metric_approximation_tolerance
    (p : ℕ) {eps : ℝ} (heps : 0 < eps) (heps1 : eps < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Φ : PartialDiffeomorph I I M N ∞)
      (U : TopologicalSpace.Opens M) [SigmaCompactSpace U],
      (U : Set M) ⊆ Φ.source →
      ∀ (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
        (G : SmoothRiemannianMetric I U),
      (∀ (z : U) (v w : TangentSpace I z),
        G.inner z v w = h.inner (Φ z)
          (mfderiv I I (Φ : M → N) (z : M) v)
          (mfderiv I I (Φ : M → N) (z : M) w)) →
      ∀ (u : Set U), IsOpen u →
      (∀ z ∈ u, ∀ a ≤ p,
        metricDerivNorm a G (g.restrictOpen U) (g.restrictOpen U) z ≤ δ) →
      ∀ K K' : Set N, IsCompact K' → K ⊆ interior K' →
        K' ⊆ Φ.target → K ⊆ (fun z : U => Φ z) '' u →
        Nonempty (MapMetricApproximationOn K eps p (Φ.symm : N → M) h g) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨δ, hδ, _hδ1, hδdim, hδbudget⟩ :=
    exists_metric_reference_change_delta (E := E) p heps
  refine ⟨δ, hδ, ?_⟩
  intro Φ U hσ hU g h G hG u hu hclose K K' hK' hKK' htarget hcapture
  exact exists_inverse_map_metric_approximation_of_pullback_bound Φ U hU g h G hG hu
    heps heps1 hδ.le hδdim hδbudget hclose hK' hKK' htarget hcapture

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Inverse.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/InverseApproximation.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Set Filter
open scoped Manifold ContDiff Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  {Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq}

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

theorem MetricConvergenceData.eventually_inverse_map_metric_approximation
    (C : MetricConvergenceData (I := I) Phi)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Phi k)
    (K : Set L.M) (hK : IsCompact K) (p : ℕ)
    {eps : ℝ} (heps : 0 < eps) (heps1 : eps < 1) :
    ∀ᶠ k in atTop, K ⊆ Phi.source k ∧
      ∀ A : Set L.M, A ⊆ interior K →
        Nonempty (MapMetricApproximationOn (I := I) (Phi.map k '' A) eps p
          ((Phi.partialDiffeomorph k).symm : (X.obj (subseq k)).M → L.M)
          (X.obj (subseq k)).metric L.metric) := by
  obtain ⟨δ, hδ, _hδ1, hδdim, hδbudget⟩ :=
    exists_metric_reference_change_delta (E := E) p heps
  obtain ⟨k0, hk0⟩ := C.converges K hK p δ hδ
  refine eventually_atTop.2 ⟨k0, ?_⟩
  intro k hk
  obtain ⟨hsource, hsup⟩ := hk0 k hk
  rw [hcanonical k] at hsup
  let U := metricSourceOpenSubset (I := I) Phi k
  let _ : SigmaCompactSpace U :=
    metric_source_domain_sigma_compact Phi k (Phi.isSigmaCompact_source k)
  let G : SmoothRiemannianMetric I U := Diffeomorph.pullbackMetric (I := I)
    ((X.obj (subseq k)).metric.restrictOpen (I := I) (metricTargetOpenSubset Phi k))
    (metricSourceTargetDiffeomorph Phi k)
  have hG : ∀ (z : U) (v w : TangentSpace I z),
      G.inner z v w = (X.obj (subseq k)).metric.inner
        ((Phi.partialDiffeomorph k) z)
        (mfderiv I I (Phi.partialDiffeomorph k : L.M → (X.obj (subseq k)).M)
          (z : L.M) v)
        (mfderiv I I (Phi.partialDiffeomorph k : L.M → (X.obj (subseq k)).M)
          (z : L.M) w) := by
    intro z v w
    dsimp only [G]
    erw [Diffeomorph.pullbackMetric_inner]
    change (X.obj (subseq k)).metric.inner _ _ _ = _
    erw [metric_source_target_diffeomorph_mfderiv,
      metric_source_target_diffeomorph_mfderiv]
    rfl
  have hcompact : IsCompact (metricSourceCompactSet (I := I) Phi k K) :=
    metric_source_compact_set_is_compact (I := I) Phi k hK hsource
  change metricDerivNormSupOn (I := I)
    (metricSourceCompactSet (I := I) Phi k K) p G
      (L.metric.restrictOpen U) (L.metric.restrictOpen U) < δ at hsup
  let u : Set U := (Subtype.val : U → L.M) ⁻¹' interior K
  have hu : IsOpen u := isOpen_interior.preimage continuous_subtype_val
  have hclose : ∀ z ∈ u, ∀ a ≤ p,
      metricDerivNorm (I := I) a G (L.metric.restrictOpen U)
        (L.metric.restrictOpen U) z ≤ δ := by
    intro z hz a ha
    have hzK : z ∈ metricSourceCompactSet (I := I) Phi k K := by
      change (z : L.M) ∈ K
      exact interior_subset (show (z : L.M) ∈ interior K from hz)
    exact (derivNorm_le_sup (I := I) hcompact ha G
      (L.metric.restrictOpen U) (L.metric.restrictOpen U) hzK).trans hsup.le
  have hKimage : IsCompact (Phi.map k '' K) :=
    hK.image_of_continuousOn
      ((Phi.partialDiffeomorph k).contMDiffOn_toFun.continuousOn.mono hsource)
  have htarget : Phi.map k '' K ⊆ (Phi.partialDiffeomorph k).target := by
    rintro y ⟨x, hx, rfl⟩
    exact (Phi.partialDiffeomorph k).map_source (hsource hx)
  have hinterior : Phi.map k '' interior K ⊆ interior (Phi.map k '' K) :=
    interior_maximal (image_mono interior_subset)
      ((Phi.partialDiffeomorph k).toOpenPartialHomeomorph.isOpen_image_of_subset_source
        isOpen_interior (interior_subset.trans hsource))
  refine ⟨hsource, ?_⟩
  intro A hA
  have hcapture : Phi.map k '' A ⊆
      (fun z : U => (Phi.partialDiffeomorph k) z) '' u := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨⟨x, hsource (interior_subset (hA hx))⟩, hA hx, rfl⟩
  exact exists_inverse_map_metric_approximation_of_pullback_bound
    (Phi.partialDiffeomorph k) U (fun _ hx => hx)
    L.metric (X.obj (subseq k)).metric G hG hu heps heps1
    hδ.le hδdim hδbudget hclose hKimage
    ((image_mono hA).trans hinterior) htarget hcapture

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/InverseApproximation.lean ======
