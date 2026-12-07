-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/Comparison/IsometricBalls.lean, DifferentialGeometry/Geometry/Metric/Distance/LocalPullCompactness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.BallCapture
import Submission.DG.Geometry.Metric.Comparison.PartialDiffeomorphDistance
import Submission.DG.Geometry.Metric.Pullback.Local
import Submission.DG.Topology.Manifold.OpenEmbedding
import Submission.DG.Topology.Manifold.OpenSubtypeDiffeomorph
import Submission.DG.Geometry.Metric.DistancePullback
import Submission.DG.Geometry.Metric.Distance.Ball
import Submission.DG.Geometry.Comparison.Distance.Continuity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/Comparison/IsometricBalls.lean ======
section


noncomputable section

open Set Manifold
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PartialDiffeomorph

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M N : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

theorem image_riemannianClosedBall_eq_of_isometric_on_compact_ball
    (h : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric I M)
    (F : PartialDiffeomorph I I N M ∞) (p : N)
    {R r : ℝ} (hr : 0 ≤ r) (hbuffer : r < R)
    (hcpt : IsCompact (riemannianClosedBallOf h p R))
    (hsource : riemannianClosedBallOf h p R ⊆ F.source)
    (hmetric : ∀ x ∈ riemannianClosedBallOf h p R, ∀ v : TangentSpace I x,
      g.inner (F x) (mfderiv I I (F : N → M) x v)
        (mfderiv I I (F : N → M) x v) = h.inner x v v) :
    (F : N → M) '' riemannianClosedBallOf h p r = riemannianClosedBallOf g (F p) r := by
  have hR : 0 < R := hr.trans_lt hbuffer
  have hlower : ∀ x ∈ riemannianClosedBallOf h p R, ∀ v : TangentSpace I x,
      h.inner x v v ≤ (1 : ℝ) ^ 2 *
        g.inner (F x) (mfderiv I I (F : N → M) x v)
          (mfderiv I I (F : N → M) x v) := by
    intro x hx v
    rw [one_pow, one_mul, hmetric x hx v]
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    have hxR : riemannianEDistOf h p x < ENNReal.ofReal R :=
      lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hbuffer)
    have hle :=
      DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.edistOf_map_le_of_metric_upper_on_ball
        h g F p x hR (show (0 : ℝ) < 1 by norm_num) hsource
        (fun z hz v => by rw [one_pow, one_mul, hmetric z hz v]) hxR
    change riemannianEDistOf g (F p) (F x) ≤ ENNReal.ofReal r
    have hle' : riemannianEDistOf g (F p) (F x) ≤ riemannianEDistOf h p x := by
      simpa only [ENNReal.ofReal_one, one_mul] using hle
    exact hle'.trans hx
  · intro y hy
    obtain ⟨hyt, hx⟩ := symm_mem_riemannianClosedBall_of_metric_lower h g F p hr
      (show (0 : ℝ) < 1 by norm_num) (by simpa using hbuffer) hcpt hsource hlower y hy
    exact ⟨F.symm y, by simpa only [one_mul] using hx, F.right_inv' hyt⟩

theorem image_riemannianBall_eq_of_isometric_on_compact_ball
    (h : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric I M)
    (F : PartialDiffeomorph I I N M ∞) (p : N)
    {R r : ℝ} (hr : 0 < r) (hbuffer : r < R)
    (hcpt : IsCompact (riemannianClosedBallOf h p R))
    (hsource : riemannianClosedBallOf h p R ⊆ F.source)
    (hmetric : ∀ x ∈ riemannianClosedBallOf h p R, ∀ v : TangentSpace I x,
      g.inner (F x) (mfderiv I I (F : N → M) x v)
        (mfderiv I I (F : N → M) x v) = h.inner x v v) :
    (F : N → M) '' riemannianBallOf h p r = riemannianBallOf g (F p) r := by
  have hR : 0 < R := hr.trans hbuffer
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    have hxR := hx.trans ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hbuffer)
    have hle :=
      DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.edistOf_map_le_of_metric_upper_on_ball
        h g F p x hR (show (0 : ℝ) < 1 by norm_num) hsource
        (fun z hz v => by rw [one_pow, one_mul, hmetric z hz v]) hxR
    exact lt_of_le_of_lt (by simpa only [ENNReal.ofReal_one, one_mul] using hle) hx
  · intro y hy
    have hfin : riemannianEDistOf g (F p) y ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy.le
    let d := (riemannianEDistOf g (F p) y).toReal
    have hd : 0 ≤ d := ENNReal.toReal_nonneg
    have hdr : d < r := (ENNReal.toReal_lt_of_lt_ofReal hy)
    have hdeq : ENNReal.ofReal d = riemannianEDistOf g (F p) y := ENNReal.ofReal_toReal hfin
    have hmem : y ∈ riemannianClosedBallOf g (F p) d := by
      change riemannianEDistOf g (F p) y ≤ ENNReal.ofReal d
      rw [hdeq]
    rw [← image_riemannianClosedBall_eq_of_isometric_on_compact_ball h g F p
      hd (hdr.trans hbuffer) hcpt hsource hmetric] at hmem
    obtain ⟨x, hx, hxy⟩ := hmem
    refine ⟨x, ?_, hxy⟩
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hdr)

end DifferentialGeometry.PartialDiffeomorph

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Comparison/IsometricBalls.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Distance/LocalPullCompactness.lean ======
section


noncomputable section

open Set Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

theorem isCompact_riemannianClosedBallOf_localPullMetric
    (g : SmoothRiemannianMetric J N) (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Function.Injective f)
    (p : M) (r : ℝ)
    (hcompact : IsCompact (riemannianClosedBallOf g (f p) r))
    (hball : riemannianClosedBallOf g (f p) r ⊆ range f) :
    IsCompact (riemannianClosedBallOf (localPullMetric g f hf) p r) := by
  have hemb : _root_.Topology.IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap hf.contMDiff.continuous hinj hf.isOpenMap
  have hK : IsCompact (f ⁻¹' riemannianClosedBallOf g (f p) r) :=
    hemb.isEmbedding.isInducing.isCompact_preimage' hcompact hball
  have hclosed : IsClosed (riemannianClosedBallOf (localPullMetric g f hf) p r) :=
    isClosed_le (by
      unfold riemannianEDistOf
      exact Riemannian.continuous_riemannianEDist _ p) continuous_const
  apply hK.of_isClosed_subset hclosed
  intro x hx
  have hambient := edistOf_le_of_quad_of_localDiffeomorph
    (localPullMetric g f hf) g f hf (c := 1) zero_lt_one
    (fun z v => by rw [localPullMetric_inner, one_mul]) p x
  simp only [Real.sqrt_one, ENNReal.ofReal_one, one_mul] at hambient
  exact hambient.trans hx

variable [FiniteDimensional ℝ F] [T2Space N]

theorem exists_lift_isCompact_riemannianClosedBallOf_localPullMetric
    (g : SmoothRiemannianMetric J N) (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Function.Injective f)
    (x : N) {R : ℝ} (hR : 0 < R)
    (hcompact : IsCompact (riemannianClosedBallOf g x R))
    (hball : riemannianBallOf g x R ⊆ range f) :
    ∃ p : M, f p = x ∧ ∀ r : ℝ, r < R →
      IsCompact (riemannianClosedBallOf (localPullMetric g f hf) p r) := by
  have hx : x ∈ riemannianBallOf g x R := by
    change riemannianEDistOf g x x < ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hR
  obtain ⟨p, hp⟩ := hball hx
  refine ⟨p, hp, ?_⟩
  intro r hr
  have hinner : riemannianClosedBallOf g x r ⊆ riemannianBallOf g x R := by
    intro y hy
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hr)
  have hclosed : IsClosed (riemannianClosedBallOf g x r) :=
    isClosed_le (by
      unfold riemannianEDistOf
      exact Riemannian.continuous_riemannianEDist g x) continuous_const
  apply isCompact_riemannianClosedBallOf_localPullMetric g f hf hinj p r
  · rw [hp]
    exact hcompact.of_isClosed_subset hclosed (riemannianClosedBallOf_mono g x hr.le)
  · rw [hp]
    exact hinner.trans hball

end DifferentialGeometry.Geometry.Metric

end

noncomputable section

open Set Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Metric

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M N : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

theorem image_riemannianBallOf_localPullMetric
    (g : SmoothRiemannianMetric I N) (f : M → N)
    (hf : IsLocalDiffeomorph I I ∞ f) (hinj : Function.Injective f)
    (p : M) {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hcpt : IsCompact (riemannianClosedBallOf (localPullMetric g f hf) p R)) :
    f '' riemannianBallOf (localPullMetric g f hf) p r = riemannianBallOf g (f p) r := by
  let V := hf.image
  let e : M ≃ₘ⟮I, I⟯ V := DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage f hf hinj
  let iV := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph I V ⟨e p⟩
  let Φ : PartialDiffeomorph I I M N ∞ := e.toPartialDiffeomorph.trans iV
  have hsource : Φ.source = univ := by
    ext x
    change (x ∈ (univ : Set M) ∧ e x ∈ (univ : Set V)) ↔ x ∈ (univ : Set M)
    simp only [mem_univ, and_self]
  exact DifferentialGeometry.PartialDiffeomorph.image_riemannianBall_eq_of_isometric_on_compact_ball
    (localPullMetric g f hf) g Φ p hr hrR hcpt
    (by rw [hsource]; exact subset_univ _)
    (fun x _ v => (localPullMetric_inner g f hf x v v).symm)

theorem image_riemannianClosedBallOf_localPullMetric
    (g : SmoothRiemannianMetric I N) (f : M → N)
    (hf : IsLocalDiffeomorph I I ∞ f) (hinj : Function.Injective f)
    (p : M) {R r : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hcpt : IsCompact (riemannianClosedBallOf (localPullMetric g f hf) p R)) :
    f '' riemannianClosedBallOf (localPullMetric g f hf) p r = riemannianClosedBallOf g (f p) r := by
  let V := hf.image
  let e : M ≃ₘ⟮I, I⟯ V := DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage f hf hinj
  let iV := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph I V ⟨e p⟩
  let Φ : PartialDiffeomorph I I M N ∞ := e.toPartialDiffeomorph.trans iV
  have hsource : Φ.source = univ := by
    ext x
    change (x ∈ (univ : Set M) ∧ e x ∈ (univ : Set V)) ↔ x ∈ (univ : Set M)
    simp only [mem_univ, and_self]
  exact DifferentialGeometry.PartialDiffeomorph.image_riemannianClosedBall_eq_of_isometric_on_compact_ball
    (localPullMetric g f hf) g Φ p hr hrR hcpt
    (by rw [hsource]; exact subset_univ _)
    (fun x _ v => (localPullMetric_inner g f hf x v v).symm)

end DifferentialGeometry.Geometry.Metric
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Distance/LocalPullCompactness.lean ======
