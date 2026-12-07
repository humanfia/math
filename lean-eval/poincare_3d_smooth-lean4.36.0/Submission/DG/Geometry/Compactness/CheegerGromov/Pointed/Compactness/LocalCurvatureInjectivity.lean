-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/PairwiseApproximation/CapturedSets.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/PairwiseApproximation/LocalCurvatureInjectivity.lean, DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/Inverse.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/PairwiseApproximation/PartialDiffeomorphs.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/PairwiseApproximation/PrescribedRadii.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Compactness/CanonicalLimit.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Compactness/LocalCurvatureInjectivity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Separation.Regular
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Relative
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Quotient.MetricConvergence
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Opens
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.PairwiseApproximation.Basic
import Submission.DG.Geometry.Metric.Distance.Ball
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.PairwiseApproximation.Diagonal
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/PairwiseApproximation/CapturedSets.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness

universe u uQ uE uF uH uH'
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type uH'} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {Q : Type uQ} [TopologicalSpace Q] [ChartedSpace H Q] [T2Space Q]
  [IsManifold I ∞ Q] [LocallyCompactSpace Q]
  {Y : ℕ → Type u} [∀ k, TopologicalSpace (Y k)] [∀ k, ChartedSpace H' (Y k)]
  [∀ k, T2Space (Y k)] [∀ k, IsManifold J ∞ (Y k)] [∀ k, SigmaCompactSpace (Y k)]

theorem eventually_pairwise_approximation_and_symm_on_captured_sets
    (V U : TopologicalSpace.Opens Q) [SigmaCompactSpace U]
    (hV : IsCompact (closure (V : Set Q))) (hVU : closure (V : Set Q) ⊆ U)
    (q : Q) (hq : q ∈ V) (b : ∀ k, Y k)
    (g : ∀ k, SmoothRiemannianMetric J (Y k)) (gInf : SmoothRiemannianMetric I U)
    (G : ℕ → SmoothRiemannianMetric I U) (f : ∀ k, Q → Y k) (K : ∀ k, Set (Y k))
    (hG : ∀ᶠ k in atTop, ∀ (x : U) (v w : TangentSpace I x),
      (G k).inner x v w = (g k).inner (f k x)
        (mfderiv I J (f k) (x : Q) v) (mfderiv I J (f k) (x : Q) w))
    (hconv : MetricCInfConvergenceOnCompacts G gInf gInf)
    (hPhi : ∀ᶠ k in atTop, ∃ Φ : PartialDiffeomorph I J Q (Y k) ∞,
      (U : Set Q) ⊆ Φ.source ∧ EqOn Φ (f k) (U : Set Q) ∧
      Φ q = b k ∧ K k ⊆ Φ '' closure (V : Set Q)) :
    ∀ eps : ℝ, 0 < eps → eps < 1 → ∀ p : ℕ,
      ∃ n₀ : ℕ, ∀ k l : ℕ, n₀ ≤ k → n₀ ≤ l →
        ∃ R : PartialDiffeomorph J J (Y k) (Y l) ∞,
          R (b k) = b l ∧
          Nonempty (PartialDiffeomorphMetricApproximation (K k) eps p R (g k) (g l)) ∧
          Nonempty (PartialDiffeomorphMetricApproximation (K l) eps p R.symm (g l) (g k)) := by
  let L : Set U := Subtype.val ⁻¹' closure (V : Set Q)
  have hL : IsCompact L :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hV (by
      intro x hx
      exact ⟨⟨x, hVU hx⟩, rfl⟩)
  obtain ⟨T, hT, hVT, hTU⟩ := exists_compact_between hV U.isOpen hVU
  intro eps heps heps1 p
  obtain ⟨n₀, hn₀⟩ := hconv.eventually_relative_partial_diffeomorph_metric_approximation
    U G gInf g hL p heps heps1
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (hG.and hPhi)
  refine ⟨max n₀ n₁, ?_⟩
  intro k l hk hl
  have hk₀ : n₀ ≤ k := (Nat.le_max_left n₀ n₁).trans hk
  have hl₀ : n₀ ≤ l := (Nat.le_max_left n₀ n₁).trans hl
  have hk₁ : n₁ ≤ k := (Nat.le_max_right n₀ n₁).trans hk
  have hl₁ : n₁ ≤ l := (Nat.le_max_right n₀ n₁).trans hl
  obtain ⟨hGk, Φ, hUΦ, hΦf, hΦq, hcapΦ⟩ := hn₁ k hk₁
  obtain ⟨hGl, Ψ, hUΨ, hΨf, hΨq, hcapΨ⟩ := hn₁ l hl₁
  have hGΦ : ∀ (z : U) (v w : TangentSpace I z),
      (G k).inner z v w = (g k).inner (Φ z)
        (mfderiv I J (Φ : Q → Y k) (z : Q) v) (mfderiv I J (Φ : Q → Y k) (z : Q) w) := by
    intro z v w
    have heq : (Φ : Q → Y k) =ᶠ[𝓝 (z : Q)] f k :=
      Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds z.property) hΦf
    rw [heq.eq_of_nhds, heq.mfderiv_eq]
    exact hGk z v w
  have hGΨ : ∀ (z : U) (v w : TangentSpace I z),
      (G l).inner z v w = (g l).inner (Ψ z)
        (mfderiv I J (Ψ : Q → Y l) (z : Q) v) (mfderiv I J (Ψ : Q → Y l) (z : Q) w) := by
    intro z v w
    have heq : (Ψ : Q → Y l) =ᶠ[𝓝 (z : Q)] f l :=
      Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds z.property) hΨf
    rw [heq.eq_of_nhds, heq.mfderiv_eq]
    exact hGl z v w
  have hcomparison : ∀ (a b : ℕ), n₀ ≤ a → n₀ ≤ b →
      ∀ (α : PartialDiffeomorph I J Q (Y a) ∞)
        (β : PartialDiffeomorph I J Q (Y b) ∞),
      (U : Set Q) ⊆ α.source → (U : Set Q) ⊆ β.source →
      (∀ (z : U) (v w : TangentSpace I z),
        (G a).inner z v w = (g a).inner (α z)
          (mfderiv I J (α : Q → Y a) (z : Q) v)
          (mfderiv I J (α : Q → Y a) (z : Q) w)) →
      (∀ (z : U) (v w : TangentSpace I z),
        (G b).inner z v w = (g b).inner (β z)
          (mfderiv I J (β : Q → Y b) (z : Q) v)
          (mfderiv I J (β : Q → Y b) (z : Q) w)) →
      K a ⊆ α '' closure (V : Set Q) →
      Nonempty (PartialDiffeomorphMetricApproximation (K a) eps p
        (α.symm.trans β) (g a) (g b)) := by
    intro a b ha hb α β hUα hUβ hGα hGβ hcapα
    have hK' : IsCompact ((α : Q → Y a) '' T) :=
      hT.image_of_continuousOn (α.contMDiffOn.continuousOn.mono (hTU.trans hUα))
    have hKK' : K a ⊆ interior ((α : Q → Y a) '' T) :=
      hcapα.trans ((image_mono hVT).trans
        (interior_maximal (image_mono interior_subset)
          (α.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_interior
            (interior_subset.trans (hTU.trans hUα)))))
    have hsrc : (α : Q → Y a) '' T ⊆ (α.symm.trans β).source := by
      rintro y ⟨x, hx, rfl⟩
      change α x ∈ α.target ∧ α.symm (α x) ∈ β.source
      refine ⟨α.map_source (hUα (hTU hx)), ?_⟩
      rw [_root_.PartialDiffeomorph.symm_apply_apply α (hUα (hTU hx))]
      exact hUβ (hTU hx)
    have hcapture : K a ⊆ (fun z : U => (α : Q → Y a) z) '' L := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := hcapα hy
      exact ⟨⟨z, hVU hz⟩, hz, rfl⟩
    exact hn₀ a ha b hb α β hUα hUβ hGα hGβ
      (K a) ((α : Q → Y a) '' T) hK' hKK' hsrc hcapture
  refine ⟨Φ.symm.trans Ψ, ?_,
    hcomparison k l hk₀ hl₀ Φ Ψ hUΦ hUΨ hGΦ hGΨ hcapΦ, ?_⟩
  · rw [← hΦq, _root_.PartialDiffeomorph.trans_apply,
      _root_.PartialDiffeomorph.symm_apply_apply Φ (hUΦ (hVU (subset_closure hq))), hΨq]
  · exact hcomparison l k hl₀ hk₀ Ψ Φ hUΨ hUΦ hGΨ hGΦ hcapΨ


theorem eventually_pairwise_approximation_on_captured_sets
    (V U : TopologicalSpace.Opens Q) [SigmaCompactSpace U]
    (hV : IsCompact (closure (V : Set Q))) (hVU : closure (V : Set Q) ⊆ U)
    (q : Q) (hq : q ∈ V) (b : ∀ k, Y k)
    (g : ∀ k, SmoothRiemannianMetric J (Y k)) (gInf : SmoothRiemannianMetric I U)
    (G : ℕ → SmoothRiemannianMetric I U) (f : ∀ k, Q → Y k) (K : ∀ k, Set (Y k))
    (hG : ∀ᶠ k in atTop, ∀ (x : U) (v w : TangentSpace I x),
      (G k).inner x v w = (g k).inner (f k x)
        (mfderiv I J (f k) (x : Q) v) (mfderiv I J (f k) (x : Q) w))
    (hconv : MetricCInfConvergenceOnCompacts G gInf gInf)
    (hPhi : ∀ᶠ k in atTop, ∃ Φ : PartialDiffeomorph I J Q (Y k) ∞,
      closure (U : Set Q) ⊆ Φ.source ∧ EqOn Φ (f k) Φ.source ∧
      Φ q = b k ∧ K k ⊆ Φ '' closure (V : Set Q)) :
    ∀ eps : ℝ, 0 < eps → eps < 1 → ∀ p : ℕ,
      ∃ n₀ : ℕ, ∀ k l : ℕ, n₀ ≤ k → n₀ ≤ l →
        ∃ R : PartialDiffeomorph J J (Y k) (Y l) ∞,
          R (b k) = b l ∧
          Nonempty (PartialDiffeomorphMetricApproximation (K k) eps p R (g k) (g l)) := by
  intro eps heps heps1 p
  obtain ⟨n₀, hn₀⟩ := eventually_pairwise_approximation_and_symm_on_captured_sets
    V U hV hVU q hq b g gInf G f K hG hconv
      (hPhi.mono fun k ⟨Φ, hsource, hEq, hbase, hcapture⟩ =>
        ⟨Φ, subset_closure.trans hsource,
          hEq.mono (subset_closure.trans hsource), hbase, hcapture⟩) eps heps heps1 p
  refine ⟨n₀, ?_⟩
  intro k l hk hl
  obtain ⟨R, hbase, hfwd, _⟩ := hn₀ k l hk hl
  exact ⟨R, hbase, hfwd⟩

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/PairwiseApproximation/CapturedSets.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/PairwiseApproximation/LocalCurvatureInjectivity.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_subsequence_bidirectional_pairwise_metric_approximation_of_local_curvature_injectivity
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k, ConnectedSpace (X.obj k).M)
    {R r η : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hη : 0 < η)
    (hjets : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, HasLocalCurvDerivBound (I := I)
        (X.obj k) (X.obj k).basepoint R p C)
    (hinj : ∀ᶠ k in atTop, ∀ x : (X.obj k).M,
      riemannianEDistOf (I := I) (X.obj k).metric (X.obj k).basepoint x ≤
        ENNReal.ofReal r → HasInjRadiusAt (I := I) (X.obj k) x η) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∀ eps : ℝ, 0 < eps → eps < 1 → ∀ p : ℕ,
        ∃ n₀ : ℕ, ∀ k l : ℕ, n₀ ≤ k → n₀ ≤ l →
          ∃ Ψ : PartialDiffeomorph I I (X.obj (phi k)).M (X.obj (phi l)).M ∞,
            Ψ (X.obj (phi k)).basepoint = (X.obj (phi l)).basepoint ∧
            Nonempty (PartialDiffeomorphMetricApproximation
              {y : (X.obj (phi k)).M | riemannianEDistOf (X.obj (phi k)).metric
                (X.obj (phi k)).basepoint y ≤ ENNReal.ofReal r}
              eps p Ψ (X.obj (phi k)).metric (X.obj (phi l)).metric) ∧
            Nonempty (PartialDiffeomorphMetricApproximation
              {y : (X.obj (phi l)).M | riemannianEDistOf (X.obj (phi l)).metric
                (X.obj (phi l)).basepoint y ≤ ENNReal.ofReal r}
              eps p Ψ.symm (X.obj (phi l)).metric (X.obj (phi k)).metric) := by
  obtain ⟨phi, hphi, Q, top, C, hman, hT2, hsecond, gQ, V, U, q, f, G,
    hV, hVU, hq, hG, hconv, hPhi⟩ :=
      exists_finite_pointed_metric_comparison_of_local_curvature_injectivity
        X hcomplete hconn hr hrR hη hjets hinj
  let := top
  let := C
  let := hman
  let := hT2
  let := hsecond
  let : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace E Q
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let : SigmaCompactSpace U := sigmaCompactSpace_of_locallyCompact_secondCountable
  refine ⟨phi, hphi, ?_⟩
  exact eventually_pairwise_approximation_and_symm_on_captured_sets V U hV hVU q hq
    (fun k => (X.obj (phi k)).basepoint) (fun k => (X.obj (phi k)).metric)
    (gQ.restrictOpen U) G f
    (fun k => {y : (X.obj (phi k)).M | riemannianEDistOf (X.obj (phi k)).metric
      (X.obj (phi k)).basepoint y ≤ ENNReal.ofReal r}) hG hconv
    (hPhi.mono fun k ⟨Φ, hsource, hEq, hbase, hcapture, _⟩ =>
      ⟨Φ, subset_closure.trans hsource, hEq.mono (subset_closure.trans hsource), hbase, fun y hy =>
        (image_mono subset_closure) (hcapture y hy)⟩)

theorem exists_subsequence_pairwise_metric_approximation_of_local_curvature_injectivity
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k, ConnectedSpace (X.obj k).M)
    {R r η : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hη : 0 < η)
    (hjets : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, HasLocalCurvDerivBound (I := I)
        (X.obj k) (X.obj k).basepoint R p C)
    (hinj : ∀ᶠ k in atTop, ∀ x : (X.obj k).M,
      riemannianEDistOf (I := I) (X.obj k).metric (X.obj k).basepoint x ≤
        ENNReal.ofReal r → HasInjRadiusAt (I := I) (X.obj k) x η) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∀ eps : ℝ, 0 < eps → eps < 1 → ∀ p : ℕ,
        ∃ n₀ : ℕ, ∀ k l : ℕ, n₀ ≤ k → n₀ ≤ l →
          ∃ Ψ : PartialDiffeomorph I I (X.obj (phi k)).M (X.obj (phi l)).M ∞,
            Ψ (X.obj (phi k)).basepoint = (X.obj (phi l)).basepoint ∧
            Nonempty (PartialDiffeomorphMetricApproximation
              {y : (X.obj (phi k)).M | riemannianEDistOf (I := I) (X.obj (phi k)).metric
                (X.obj (phi k)).basepoint y ≤ ENNReal.ofReal r}
              eps p Ψ (X.obj (phi k)).metric (X.obj (phi l)).metric) := by
  obtain ⟨phi, hphi, hcompare⟩ :=
    exists_subsequence_bidirectional_pairwise_metric_approximation_of_local_curvature_injectivity
      X hcomplete hconn hr hrR hη hjets hinj
  refine ⟨phi, hphi, ?_⟩
  intro eps heps heps1 p
  obtain ⟨n₀, hn₀⟩ := hcompare eps heps heps1 p
  refine ⟨n₀, ?_⟩
  intro k l hk hl
  obtain ⟨Ψ, hbase, hfwd, _⟩ := hn₀ k l hk hl
  exact ⟨Ψ, hbase, hfwd⟩

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/PairwiseApproximation/LocalCurvatureInjectivity.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/Inverse.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry

open Set TopologicalSpace
open scoped Manifold ContDiff

universe u v uE uF uH uH'

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {H' : Type uH'} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable {N : Type v} [TopologicalSpace N] [ChartedSpace H' N]
variable {n : WithTop ℕ∞}

namespace PartialDiffeomorph

theorem invFunOn_eqOn_symm
    [Nonempty M] (Ψ : PartialDiffeomorph I J M N n)
    {U : Set M} (hU : U ⊆ Ψ.source) :
    EqOn (Function.invFunOn (Ψ : M → N) U) (Ψ.symm : N → M) ((Ψ : M → N) '' U) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ((Ψ.toPartialEquiv.injOn.mono hU).leftInvOn_invFunOn hx).trans
    (Ψ.left_inv' (hU hx)).symm

theorem invFunOn_eventuallyEq_symm_on_image
    [Nonempty M] (Ψ : PartialDiffeomorph I J M N n)
    {U : Opens M} (hU : (U : Set M) ⊆ Ψ.source) :
    ∀ y ∈ (Ψ : M → N) '' (U : Set M),
      Function.invFunOn (Ψ : M → N) (U : Set M) =ᶠ[nhds y] (Ψ.symm : N → M) := by
  intro y hy
  refine Filter.eventuallyEq_of_mem ((image_opens_isOpen Ψ hU).mem_nhds hy) ?_
  intro z hz
  exact invFunOn_eqOn_symm Ψ hU hz


theorem invFunOn_eqOn_of_eqOn
    [Nonempty M] (Φ : PartialDiffeomorph I J M N n)
    {U : Set M} (hU : U ⊆ Φ.source) {F : M → N}
    (hEq : EqOn (Φ : M → N) F U) :
    EqOn (Function.invFunOn F U) (Φ.symm : N → M) (F '' U) := by
  have hF_inj : Set.InjOn F U := by
    intro x hx y hy hxy
    apply Φ.toPartialEquiv.injOn (hU hx) (hU hy)
    calc
      Φ x = F x := hEq hx
      _ = F y := hxy
      _ = Φ y := (hEq hy).symm
  rintro _ ⟨x, hx, rfl⟩
  calc
    Function.invFunOn F U (F x) = x := hF_inj.leftInvOn_invFunOn hx
    _ = Φ.symm (Φ x) := (Φ.left_inv' (hU hx)).symm
    _ = Φ.symm (F x) := congrArg Φ.symm (hEq hx)

end PartialDiffeomorph
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/Inverse.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/PairwiseApproximation/PartialDiffeomorphs.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.CheegerGromovCompactness

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

private theorem closedBall_subset_riemannianClosedBallOf
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (P : ProperMetricOn Y) {r s : ℝ} (hrs : r ≤ s) :
    letI := P.ms
    Metric.closedBall Y.basepoint r ⊆ riemannianClosedBallOf Y.metric Y.basepoint s := by
  intro x hx
  change riemannianEDistOf Y.metric Y.basepoint x ≤ ENNReal.ofReal s
  have hreal : riemannianEDistOf Y.metric Y.basepoint x =
      ENNReal.ofReal (@dist Y.M P.ms.toDist Y.basepoint x) := P.realizes Y.basepoint x
  rw [hreal]
  have hd : @dist Y.M P.ms.toDist Y.basepoint x ≤ r := by
    simpa only [Metric.mem_closedBall, dist_comm] using hx
  exact ENNReal.ofReal_le_ofReal (hd.trans hrs)

theorem HasPairwiseApproximateIsometries.of_partial_metric_approximations
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (P : ∀ k : ℕ, ProperMetricOn (X.obj k))
    (hpartial : ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ p : ℕ,
      ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l →
        ∃ Ψ : PartialDiffeomorph I I (X.obj k).M (X.obj l).M ∞,
          Ψ (X.obj k).basepoint = (X.obj l).basepoint ∧
          Nonempty (PartialDiffeomorphMetricApproximation
            (riemannianClosedBallOf (X.obj k).metric (X.obj k).basepoint s)
            ε p Ψ (X.obj k).metric (X.obj l).metric)) :
    HasPairwiseApproximateIsometries (X := X) P := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ⟨?_⟩
  intro r hr ε hε hε1 p
  obtain ⟨N, hN⟩ := hpartial (r + 1) (by linarith) ε hε hε1 p
  refine ⟨N, fun k l hk hl => ?_⟩
  let : MetricSpace (X.obj k).M := (P k).ms
  let : MetricSpace (X.obj l).M := (P l).ms
  let : Nonempty (X.obj k).M := ⟨(X.obj k).basepoint⟩
  obtain ⟨Ψ, hbase, ⟨D⟩⟩ := hN k l hk hl
  let R := r + 1 / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hRs : R ≤ r + 1 := by dsimp [R]; linarith
  have hsmall : Metric.closedBall (X.obj k).basepoint r ⊆
      riemannianClosedBallOf (X.obj k).metric (X.obj k).basepoint (r + 1) :=
    closedBall_subset_riemannianClosedBallOf (X.obj k) (P k) (by linarith)
  have hsource : Metric.ball (X.obj k).basepoint R ⊆ Ψ.source :=
    ((Metric.ball_subset_closedBall.trans
      (closedBall_subset_riemannianClosedBallOf (X.obj k) (P k) hRs)).trans D.source_sub)
  have hU : IsOpen (Metric.ball (X.obj k).basepoint R) := by
    have hb := Metric.isOpen_ball (x := (X.obj k).basepoint) (ε := R)
    rwa [ProperMetricOn.top_eq (X.obj k) (P k)] at hb
  let U : TopologicalSpace.Opens (X.obj k).M := ⟨Metric.ball (X.obj k).basepoint R, hU⟩
  have Dsmall := D.mono hsmall le_rfl hε1
  refine ⟨R, hrR, Ψ, ?_, Ψ.toPartialEquiv.injOn.mono hsource, hbase, ⟨Dsmall.forward⟩, ?_⟩
  · intro z
    exact Ψ.isLocalDiffeomorphAt I I ∞ (hsource z.property)
  · refine ⟨Dsmall.reverse.congr (fun y hy => ?_)⟩
    exact DifferentialGeometry.PartialDiffeomorph.invFunOn_eventuallyEq_symm_on_image
      Ψ (U := U) hsource y ((image_mono (Metric.closedBall_subset_ball hrR)) hy)

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/PairwiseApproximation/PartialDiffeomorphs.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/PairwiseApproximation/PrescribedRadii.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

open private pairwiseApproximationAtRadius pairwiseApproximationAtRadius_subseq
  pairwiseApproximationAtRadius_of_tail from Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.PairwiseApproximation.Diagonal

namespace DifferentialGeometry.CheegerGromovCompactness

open Filter
open scoped _root_.Topology

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_subsequence_bidirectional_pairwise_metric_approximation_on_radii
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k, ConnectedSpace (X.obj k).M)
    (r R : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hrR : ∀ n, r n < R n)
    (hjets : ∀ n p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, HasLocalCurvDerivBound (I := I)
        (X.obj k) (X.obj k).basepoint (R n) p C)
    (hinj : ∀ n, ∃ η : ℝ, 0 < η ∧
      ∀ᶠ k in atTop, ∀ x : (X.obj k).M,
        riemannianEDistOf (I := I) (X.obj k).metric (X.obj k).basepoint x ≤
          ENNReal.ofReal (r n) → HasInjRadiusAt (I := I) (X.obj k) x η) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ p : ℕ,
        ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l →
          ∃ Ψ : PartialDiffeomorph I I (X.obj (phi k)).M (X.obj (phi l)).M ∞,
            Ψ (X.obj (phi k)).basepoint = (X.obj (phi l)).basepoint ∧
            Nonempty (PartialDiffeomorphMetricApproximation
              (riemannianClosedBallOf (X.obj (phi k)).metric (X.obj (phi k)).basepoint (r n))
              ε p Ψ (X.obj (phi k)).metric (X.obj (phi l)).metric) ∧
            Nonempty (PartialDiffeomorphMetricApproximation
              (riemannianClosedBallOf (X.obj (phi l)).metric (X.obj (phi l)).basepoint (r n))
              ε p Ψ.symm (X.obj (phi l)).metric (X.obj (phi k)).metric) := by
  let A : ℕ → ℝ → ℕ → ℕ → ℕ → Prop := fun n ε p k l =>
    ∃ Ψ : PartialDiffeomorph I I (X.obj k).M (X.obj l).M ∞,
      Ψ (X.obj k).basepoint = (X.obj l).basepoint ∧
      Nonempty (PartialDiffeomorphMetricApproximation
        (riemannianClosedBallOf (X.obj k).metric (X.obj k).basepoint (r n))
        ε p Ψ (X.obj k).metric (X.obj l).metric) ∧
      Nonempty (PartialDiffeomorphMetricApproximation
        (riemannianClosedBallOf (X.obj l).metric (X.obj l).basepoint (r n))
        ε p Ψ.symm (X.obj l).metric (X.obj k).metric)
  let P : ℕ → (ℕ → ℕ) → Prop := fun n phi =>
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ p : ℕ,
      ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l → A n ε p (phi k) (phi l)
  apply exists_diag_subseq P
  · intro n phi hphi
    obtain ⟨η, hη, hηbound⟩ := hinj n
    have hsubjets : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ k in atTop, HasLocalCurvDerivBound (I := I)
          ((X.subseq phi).obj k) ((X.subseq phi).obj k).basepoint (R n) p C := by
      intro p
      obtain ⟨C, hC, hbound⟩ := hjets n p
      exact ⟨C, hC, hphi.tendsto_atTop.eventually hbound⟩
    exact exists_subsequence_bidirectional_pairwise_metric_approximation_of_local_curvature_injectivity
      (X.subseq phi) (hcomplete.subseq phi) (fun k => hconn (phi k))
      (hr n) (hrR n) hη hsubjets (hphi.tendsto_atTop.eventually hηbound)
  · intro n phi psi hpsi h ε hε hε1 p
    obtain ⟨N, hN⟩ := h ε hε hε1 p
    exact ⟨N, fun k l hk hl =>
      hN (psi k) (psi l) (hk.trans hpsi.le_apply) (hl.trans hpsi.le_apply)⟩
  · intro n phi m h ε hε hε1 p
    obtain ⟨N, hN⟩ := h ε hε hε1 p
    refine ⟨N + m, fun k l hk hl => ?_⟩
    have hmK : m ≤ k := by omega
    have hmL : m ≤ l := by omega
    have h := hN (k - m) (l - m) (by omega) (by omega)
    change A n ε p (phi (k - m + m)) (phi (l - m + m)) at h
    simpa only [Nat.sub_add_cancel hmK, Nat.sub_add_cancel hmL] using h

theorem exists_subsequence_pairwise_metric_approximation_on_radii
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k, ConnectedSpace (X.obj k).M)
    (r R : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hrR : ∀ n, r n < R n)
    (hjets : ∀ n p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, HasLocalCurvDerivBound (I := I)
        (X.obj k) (X.obj k).basepoint (R n) p C)
    (hinj : ∀ n, ∃ η : ℝ, 0 < η ∧
      ∀ᶠ k in atTop, ∀ x : (X.obj k).M,
        riemannianEDistOf (I := I) (X.obj k).metric (X.obj k).basepoint x ≤
          ENNReal.ofReal (r n) → HasInjRadiusAt (I := I) (X.obj k) x η) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ p : ℕ,
        ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l →
          ∃ Ψ : PartialDiffeomorph I I (X.obj (phi k)).M (X.obj (phi l)).M ∞,
            Ψ (X.obj (phi k)).basepoint = (X.obj (phi l)).basepoint ∧
            Nonempty (PartialDiffeomorphMetricApproximation
              (riemannianClosedBallOf (X.obj (phi k)).metric (X.obj (phi k)).basepoint (r n))
              ε p Ψ (X.obj (phi k)).metric (X.obj (phi l)).metric) := by
  obtain ⟨phi, hphi, hcompare⟩ :=
    exists_subsequence_bidirectional_pairwise_metric_approximation_on_radii
      X hcomplete hconn r R hr hrR hjets hinj
  refine ⟨phi, hphi, ?_⟩
  intro n ε hε hε1 p
  obtain ⟨N, hN⟩ := hcompare n ε hε hε1 p
  refine ⟨N, fun k l hk hl => ?_⟩
  obtain ⟨Ψ, hbase, hfwd, _⟩ := hN k l hk hl
  exact ⟨Ψ, hbase, hfwd⟩

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/PairwiseApproximation/PrescribedRadii.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Compactness/CanonicalLimit.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter
open scoped Manifold ContDiff Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E] [NeZero (Module.finrank Real E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners Real E H} [I.Boundaryless]

theorem exists_canonical_metric_compact_limit_with_source_geometry_of_hasSubsequencePairwiseApproximateIsometries
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconnected : forall i : Nat,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (hsub : HasSubsequencePairwiseApproximateIsometries (I := I) X
      (fun k => properMetricOn (I := I) (X.obj k) (hcomplete.complete k) (hconnected k))) :
    exists P : MetricCompactLimit (I := I) X,
      (forall k : Nat, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) ∧
      (forall k : Nat,
        let D := P.convergence.metrics.domain k
        let _ : TopologicalSpace (MetricSourceDomain (I := I) P.maps k) := D.topology
        let _ : ChartedSpace H (MetricSourceDomain (I := I) P.maps k) := D.charted
        let _ : IsManifold I ∞ (MetricSourceDomain (I := I) P.maps k) := D.smooth
        D.referenceMetric = D.limitMetric) ∧
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M ∧
       (∀ n, IsCompact (closure (P.maps.source n))) ∧
       (∀ n, IsConnected (P.maps.source n)) ∧
       ∀ n, closure (P.maps.source n) ⊆ P.maps.source (n + 1)) := by
  obtain ⟨C⟩ :=
    exists_connectedCanonicalMetricCompactness_of_hasSubsequencePairwiseApproximateIsometries
      (I := I) X hcomplete hconnected hsub
  exact ⟨C.canonical.compactness, C.canonical.domain_eq_canonical,
    C.canonical.reference_eq_limit, C.connected,
    C.source_precompact, C.source_connected, C.source_closure_subset⟩

theorem exists_canonicalMetricCompactLimit_of_hasSubsequencePairwiseApproximateIsometries
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconnected : forall i : Nat,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (hsub : HasSubsequencePairwiseApproximateIsometries (I := I) X
      (fun k => properMetricOn (I := I) (X.obj k) (hcomplete.complete k) (hconnected k))) :
    exists P : MetricCompactLimit (I := I) X,
      (forall k : Nat, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) ∧
      (forall k : Nat,
        let D := P.convergence.metrics.domain k
        let _ : TopologicalSpace (MetricSourceDomain (I := I) P.maps k) := D.topology
        let _ : ChartedSpace H (MetricSourceDomain (I := I) P.maps k) := D.charted
        let _ : IsManifold I ∞ (MetricSourceDomain (I := I) P.maps k) := D.smooth
        D.referenceMetric = D.limitMetric) ∧
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) := by
  obtain ⟨P, hdomain, hreference, hconnected, _hprecompact, _hsourceConnected, _hnested⟩ :=
    exists_canonical_metric_compact_limit_with_source_geometry_of_hasSubsequencePairwiseApproximateIsometries
      X hcomplete hconnected hsub
  exact ⟨P, hdomain, hreference, hconnected⟩

end CheegerGromovCompactness
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Compactness/CanonicalLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Compactness/LocalCurvatureInjectivity.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_subsequence_bidirectional_pairwise_metric_approximation_within_radius
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k, ConnectedSpace (X.obj k).M)
    {rho : ℝ} (hrho : 0 < rho)
    (hjets : ∀ R : ℝ, 0 < R → R < rho → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, HasLocalCurvDerivBound (I := I)
        (X.obj k) (X.obj k).basepoint R p C)
    (hinj : ∀ r : ℝ, 0 < r → r < rho → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ k in atTop, ∀ x : (X.obj k).M,
        riemannianEDistOf (I := I) (X.obj k).metric (X.obj k).basepoint x ≤
          ENNReal.ofReal r → HasInjRadiusAt (I := I) (X.obj k) x η) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∀ r : ℝ, 0 < r → r < rho → ∀ eps : ℝ, 0 < eps → eps < 1 → ∀ p : ℕ,
        ∃ n₀ : ℕ, ∀ k l : ℕ, n₀ ≤ k → n₀ ≤ l →
          ∃ Ψ : PartialDiffeomorph I I (X.obj (phi k)).M (X.obj (phi l)).M ∞,
            Ψ (X.obj (phi k)).basepoint = (X.obj (phi l)).basepoint ∧
            Nonempty (PartialDiffeomorphMetricApproximation
              (riemannianClosedBallOf (X.obj (phi k)).metric (X.obj (phi k)).basepoint r)
              eps p Ψ (X.obj (phi k)).metric (X.obj (phi l)).metric) ∧
            Nonempty (PartialDiffeomorphMetricApproximation
              (riemannianClosedBallOf (X.obj (phi l)).metric (X.obj (phi l)).basepoint r)
              eps p Ψ.symm (X.obj (phi l)).metric (X.obj (phi k)).metric) := by
  let radii : ℕ → ℝ := fun n => rho - rho / ((n : ℝ) + 2)
  have hpos : ∀ n, 0 < radii n := by
    intro n
    have h := div_lt_self hrho (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < (n : ℝ) + 2)
    exact sub_pos.mpr h
  have hlt : ∀ n, radii n < rho := fun n => sub_lt_self _ (by positivity)
  have hlim : Filter.Tendsto radii atTop (nhds rho) := by
    have hden : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      Filter.tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num))
        tendsto_natCast_atTop_atTop
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop hden)
  obtain ⟨phi, hphi, hp⟩ :=
    exists_subsequence_bidirectional_pairwise_metric_approximation_on_radii X hcomplete hconn radii
      (fun n => (radii n + rho) / 2) (fun n => (hpos n).le)
      (fun n => by linarith [hlt n])
      (fun n p => hjets ((radii n + rho) / 2)
        (by linarith [hpos n]) (by linarith [hlt n]) p)
      (fun n => hinj (radii n) (hpos n) (hlt n))
  refine ⟨phi, hphi, fun r _ hr eps heps heps1 p => ?_⟩
  obtain ⟨q, hq⟩ := (hlim.eventually (eventually_gt_nhds hr)).exists
  obtain ⟨N, hN⟩ := hp q eps heps heps1 p
  refine ⟨N, fun k l hk hl => ?_⟩
  obtain ⟨Ψ, hbase, ⟨hforward⟩, ⟨hreverse⟩⟩ := hN k l hk hl
  exact ⟨Ψ, hbase, ⟨hforward.mono
    (riemannianClosedBallOf_mono _ _ hq.le) le_rfl heps1⟩,
    ⟨hreverse.mono (riemannianClosedBallOf_mono _ _ hq.le) le_rfl heps1⟩⟩

theorem exists_subsequence_pairwise_metric_approximation_within_radius
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k, ConnectedSpace (X.obj k).M)
    {rho : ℝ} (hrho : 0 < rho)
    (hjets : ∀ R : ℝ, 0 < R → R < rho → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, HasLocalCurvDerivBound (I := I)
        (X.obj k) (X.obj k).basepoint R p C)
    (hinj : ∀ r : ℝ, 0 < r → r < rho → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ k in atTop, ∀ x : (X.obj k).M,
        riemannianEDistOf (I := I) (X.obj k).metric (X.obj k).basepoint x ≤
          ENNReal.ofReal r → HasInjRadiusAt (I := I) (X.obj k) x η) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∀ r : ℝ, 0 < r → r < rho → ∀ eps : ℝ, 0 < eps → eps < 1 → ∀ p : ℕ,
        ∃ n₀ : ℕ, ∀ k l : ℕ, n₀ ≤ k → n₀ ≤ l →
          ∃ Ψ : PartialDiffeomorph I I (X.obj (phi k)).M (X.obj (phi l)).M ∞,
            Ψ (X.obj (phi k)).basepoint = (X.obj (phi l)).basepoint ∧
            Nonempty (PartialDiffeomorphMetricApproximation
              (riemannianClosedBallOf (X.obj (phi k)).metric (X.obj (phi k)).basepoint r)
              eps p Ψ (X.obj (phi k)).metric (X.obj (phi l)).metric) := by
  obtain ⟨phi, hphi, hcompare⟩ :=
    exists_subsequence_bidirectional_pairwise_metric_approximation_within_radius
      X hcomplete hconn hrho hjets hinj
  refine ⟨phi, hphi, ?_⟩
  intro r hr hrho eps heps heps1 p
  obtain ⟨N, hN⟩ := hcompare r hr hrho eps heps heps1 p
  refine ⟨N, fun k l hk hl => ?_⟩
  obtain ⟨Ψ, hbase, hfwd, _⟩ := hN k l hk hl
  exact ⟨Ψ, hbase, hfwd⟩

theorem exists_subsequence_pairwise_metric_approximation_of_local_curvature_injectivity_on_balls
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k, ConnectedSpace (X.obj k).M)
    (hjets : ∀ R : ℝ, 0 < R → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, HasLocalCurvDerivBound (I := I)
        (X.obj k) (X.obj k).basepoint R p C)
    (hinj : ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ k in atTop, ∀ x : (X.obj k).M,
        riemannianEDistOf (I := I) (X.obj k).metric (X.obj k).basepoint x ≤
          ENNReal.ofReal r → HasInjRadiusAt (I := I) (X.obj k) x η) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∀ r : ℝ, 0 < r → ∀ eps : ℝ, 0 < eps → eps < 1 → ∀ p : ℕ,
        ∃ n₀ : ℕ, ∀ k l : ℕ, n₀ ≤ k → n₀ ≤ l →
          ∃ Ψ : PartialDiffeomorph I I (X.obj (phi k)).M (X.obj (phi l)).M ∞,
            Ψ (X.obj (phi k)).basepoint = (X.obj (phi l)).basepoint ∧
            Nonempty (PartialDiffeomorphMetricApproximation
              (riemannianClosedBallOf (X.obj (phi k)).metric (X.obj (phi k)).basepoint r)
              eps p Ψ (X.obj (phi k)).metric (X.obj (phi l)).metric) := by
  apply exists_subsequence_pairwise_partialDiffeomorph_metric_approximation X
  intro q phi hphi
  obtain ⟨η, hη, hηbound⟩ := hinj ((q : ℝ) + 1) (by positivity)
  have hsubjets : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, HasLocalCurvDerivBound (I := I)
        ((X.subseq phi).obj k) ((X.subseq phi).obj k).basepoint ((q : ℝ) + 2) p C := by
    intro p
    obtain ⟨C, hC, hbound⟩ := hjets ((q : ℝ) + 2) (by positivity) p
    exact ⟨C, hC, hphi.tendsto_atTop.eventually hbound⟩
  exact exists_subsequence_pairwise_metric_approximation_of_local_curvature_injectivity
    (X.subseq phi) (hcomplete.subseq phi) (fun k => hconn (phi k))
    (by positivity : (0 : ℝ) ≤ (q : ℝ) + 1) (by linarith : (q : ℝ) + 1 < (q : ℝ) + 2)
    hη hsubjets (hphi.tendsto_atTop.eventually hηbound)

end DifferentialGeometry.CheegerGromovCompactness

end

set_option autoImplicit false
noncomputable section
open Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_canonical_metric_compact_limit_with_source_geometry_of_local_curvature_injectivity
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k, ConnectedSpace (X.obj k).M)
    (hjets : ∀ R : ℝ, 0 < R → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, HasLocalCurvDerivBound (I := I)
        (X.obj k) (X.obj k).basepoint R p C)
    (hinj : ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ k in atTop, ∀ x : (X.obj k).M,
        riemannianEDistOf (I := I) (X.obj k).metric (X.obj k).basepoint x ≤
          ENNReal.ofReal r → HasInjRadiusAt (I := I) (X.obj k) x η) :
    ∃ P : MetricCompactLimit (I := I) X,
      (∀ k : ℕ, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) ∧
      (∀ k : ℕ,
        let D := P.convergence.metrics.domain k
        letI : TopologicalSpace (MetricSourceDomain (I := I) P.maps k) := D.topology
        letI : ChartedSpace H (MetricSourceDomain (I := I) P.maps k) := D.charted
        letI : IsManifold I ∞ (MetricSourceDomain (I := I) P.maps k) := D.smooth
        D.referenceMetric = D.limitMetric) ∧
      (letI : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M ∧
       (∀ n, IsCompact (closure (P.maps.source n))) ∧
       (∀ n, IsConnected (P.maps.source n)) ∧
       ∀ n, closure (P.maps.source n) ⊆ P.maps.source (n + 1)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨phi, hphi, hpair⟩ :=
    exists_subsequence_pairwise_metric_approximation_of_local_curvature_injectivity_on_balls X hcomplete hconn hjets hinj
  apply exists_canonical_metric_compact_limit_with_source_geometry_of_hasSubsequencePairwiseApproximateIsometries
    X hcomplete hconn
  refine ⟨phi, hphi, ?_⟩
  exact HasPairwiseApproximateIsometries.of_partial_metric_approximations (X.subseq phi)
    (fun k => properMetricOn (X.obj (phi k)) (hcomplete.complete (phi k)) (hconn (phi k))) hpair

theorem exists_canonical_metric_compact_limit_of_local_curvature_injectivity
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k, ConnectedSpace (X.obj k).M)
    (hjets : ∀ R : ℝ, 0 < R → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, HasLocalCurvDerivBound (I := I)
        (X.obj k) (X.obj k).basepoint R p C)
    (hinj : ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ k in atTop, ∀ x : (X.obj k).M,
        riemannianEDistOf (I := I) (X.obj k).metric (X.obj k).basepoint x ≤
          ENNReal.ofReal r → HasInjRadiusAt (I := I) (X.obj k) x η) :
    ∃ P : MetricCompactLimit (I := I) X,
      (∀ k : ℕ, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) ∧
      (∀ k : ℕ,
        let D := P.convergence.metrics.domain k
        letI : TopologicalSpace (MetricSourceDomain (I := I) P.maps k) := D.topology
        letI : ChartedSpace H (MetricSourceDomain (I := I) P.maps k) := D.charted
        letI : IsManifold I ∞ (MetricSourceDomain (I := I) P.maps k) := D.smooth
        D.referenceMetric = D.limitMetric) ∧
      (letI : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) := by
  obtain ⟨P, hdomain, hreference, hconnected, _hprecompact, _hsourceConnected, _hnested⟩ :=
    exists_canonical_metric_compact_limit_with_source_geometry_of_local_curvature_injectivity
      X hcomplete hconn hjets hinj
  exact ⟨P, hdomain, hreference, hconnected⟩

end DifferentialGeometry.CheegerGromovCompactness

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Compactness/LocalCurvatureInjectivity.lean ======
