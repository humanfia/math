-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/Construction/CompleteExtension.lean, DifferentialGeometry/Geometry/Exponential/NormalCoordinates/InverseConvergence.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/ChartConvergence.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Phase/ChartEndpoint.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DiagonalInverse/ChartExistence.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DiagonalInverse/ChartConvergence.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DiagonalInverse/IntrinsicConvergence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Submission.DG.Geometry.Metric.Construction.BumpExtension
import Submission.DG.Geometry.Metric.Euclidean
import Submission.DG.Geometry.Metric.Construction.OpenCoefficients
import Submission.DG.Analysis.FiniteDimensional.Coercivity
import Submission.DG.Geometry.Exponential.NormalCoordinates.Convergence
import Submission.DG.Analysis.Calculus.Inverse.MovingInverse
import Submission.DG.Geometry.Exponential.NormalBall.Chart
import Submission.DG.Analysis.Calculus.MapConvergence.DerivativeBounds
import Submission.DG.Analysis.Calculus.MapConvergence.Composition
import Submission.DG.Geometry.Exponential.NormalBall.Recenter
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.Endpoint
import Submission.DG.Geometry.Exponential.NormalBall.MetricBounds
import Submission.DG.Geometry.Metric.Completeness
import Submission.DG.Geometry.Exponential.Intrinsic.Framed.BallChartMetric

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/Construction/CompleteExtension.lean ======
section


noncomputable section

open Bundle Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_complete_metric_extension_of_lower_bound
    (U : Opens E) (gU : SmoothRiemannianMetric 𝓘(ℝ, E) U)
    {B r c : ℝ} (hB : 0 < B) (hBr : B < r) (hc : 0 < c)
    (hball : Metric.closedBall (0 : E) r ⊆ (U : Set E))
    (hlower : ∀ z : U, ∀ v : E, c * ‖v‖ ^ 2 ≤ gU.inner z v v) :
    ∃ gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E,
      RiemannianMetricComplete gExt ∧
      (∀ z : E, ∀ v : E, min c 1 * ‖v‖ ^ 2 ≤ gExt.inner z v v) ∧
      ∀ z : E, ∀ hz : ‖z‖ ≤ B, ∀ v w : E,
        gExt.inner z v w = gU.inner
          ⟨z, hball (Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hz.trans hBr.le))⟩
          v w := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let : SigmaCompactSpace U := inferInstance
  let χ : ContDiffBump (0 : E) := ⟨B, r, hB, hBr⟩
  have hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ := contMDiff_iff_contDiff.mpr χ.contDiff
  have hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun _ => ⟨χ.nonneg, χ.le_one⟩
  have hχsupp : tsupport χ ⊆ (U : Set E) := by
    rw [χ.tsupport_eq]
    exact hball
  let gExt := (euclideanMetric (E := E)).bumpExtendOpen U gU χ hχ hχ01 hχsupp
  have heuc (z v : E) : (euclideanMetric (E := E)).inner z v v = ‖v‖ ^ 2 := by
    change inner ℝ v v = ‖v‖ ^ 2
    exact real_inner_self_eq_norm_sq v
  have hlow : ∀ z : E, ∀ v : E, min c 1 * ‖v‖ ^ 2 ≤ gExt.inner z v v := by
    intro z v
    by_cases hz : z ∈ U
    · rw [show gExt.inner z v v = _ from bumpExtendOpen_inner_of_mem
        euclideanMetric U gU χ hχ hχ01 hχsupp z hz v v]
      rw [heuc]
      simp only [smul_eq_mul]
      have hpart := mul_le_mul_of_nonneg_left (hlower ⟨z, hz⟩ v) (χ.nonneg (x := z))
      have hminc : min c 1 * ‖v‖ ^ 2 ≤ c * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      have hminone : min c 1 * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        exact (mul_le_mul_of_nonneg_right (min_le_right c 1) (sq_nonneg ‖v‖)).trans_eq
          (one_mul _)
      have hm0 := mul_le_mul_of_nonneg_left hminc (χ.nonneg (x := z))
      have hm1 := mul_le_mul_of_nonneg_left hminone (sub_nonneg.mpr (χ.le_one (x := z)))
      nlinarith
    · have hns : z ∉ tsupport χ := fun h => hz (hχsupp h)
      rw [show gExt.inner z v v = _ from bumpExtendOpen_inner_of_notMem_tsupport
        euclideanMetric U gU χ hχ hχ01 hχsupp z hns v v]
      rw [heuc]
      exact (mul_le_mul_of_nonneg_right (min_le_right c 1) (sq_nonneg ‖v‖)).trans_eq
        (one_mul _)
  refine ⟨gExt, ?_, hlow, ?_⟩
  · apply RiemannianMetricComplete.of_lower euclideanMetric_complete (lt_min hc zero_lt_one)
    intro z v
    change min c 1 * (euclideanMetric (E := E)).inner z (show E from v) (show E from v) ≤
      gExt.inner z (show E from v) (show E from v)
    rw [heuc]
    exact hlow z v
  · intro z hz v w
    have hzU : z ∈ U := hball (Metric.mem_closedBall.mpr
      (by simpa only [dist_zero_right] using hz.trans hBr.le))
    have hzχ : χ z = 1 := χ.one_of_mem_closedBall
      (Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hz))
    rw [show gExt.inner z v w = _ from bumpExtendOpen_inner_of_mem
      euclideanMetric U gU χ hχ hχ01 hχsupp z hzU v w, hzχ]
    simp only [one_smul, sub_self, zero_smul, add_zero]

end DifferentialGeometry

end

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_complete_metric_extension_of_contDiffOn_bilinearField
    (U : Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ x ∈ U, ∀ v w, B x v w = B x w v)
    (hpos : ∀ x, x ∈ U → ∀ v, v ≠ 0 → 0 < B x v v)
    (hB : ContDiffOn ℝ ∞ B U)
    {R r c : ℝ} (hR : 0 < R) (hRr : R < r) (hc : 0 < c)
    (hball : Metric.closedBall (0 : E) r ⊆ (U : Set E))
    (hlower : ∀ z ∈ U, ∀ v : E, c * ‖v‖ ^ 2 ≤ B z v v) :
    ∃ gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E,
      RiemannianMetricComplete gExt ∧
      (∀ z : E, ∀ v : E, min c 1 * ‖v‖ ^ 2 ≤ gExt.inner z v v) ∧
      ∀ z : E, ∀ _hz : ‖z‖ ≤ R, ∀ v w : E,
        gExt.inner z v w = B z v w := by
  obtain ⟨gU, hgU⟩ := exists_smoothMetric_of_contDiffOn_bilinearField U B hsymm hpos hB
  obtain ⟨gExt, hcomplete, hglobal, heq⟩ :=
    DifferentialGeometry.exists_complete_metric_extension_of_lower_bound U gU hR hRr hc hball
      (fun z v => by simpa [hgU z v v] using hlower z z.property v)
  refine ⟨gExt, hcomplete, hglobal, ?_⟩
  intro z hz v w
  rw [heq z hz v w]
  exact hgU _ _ _

end DifferentialGeometry.Geometry

end

section

open Set TopologicalSpace
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_complete_metric_extension_of_contDiffOn_bilinearField_on_closedBall
    (U : Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ x ∈ U, ∀ v w, B x v w = B x w v)
    (hpos : ∀ x, x ∈ U → ∀ v, v ≠ 0 → 0 < B x v v)
    (hB : ContDiffOn ℝ ∞ B U)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hball : Metric.closedBall (0 : E) R ⊆ (U : Set E)) :
    ∃ gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E,
      RiemannianMetricComplete gExt ∧
      (∃ c : ℝ, 0 < c ∧ ∀ z v : E, c * ‖v‖ ^ 2 ≤ gExt.inner z v v) ∧
      ∀ z : E, ‖z‖ ≤ r → ∀ v w : E, gExt.inner z v w = B z v w := by
  obtain ⟨C, hC, hb⟩ := (hB.continuousOn.mono hball).exists_uniform_bilin_quadratic_bounds
    (isCompact_closedBall (0 : E) R) (fun z hz => hpos z (hball hz))
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  let V : Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  have hVU : (V : Set E) ⊆ (U : Set E) := fun _ hz => hball (Metric.ball_subset_closedBall hz)
  have hcut : r < (r + R) / 2 := by linarith
  have hcutR : (r + R) / 2 < R := by linarith
  obtain ⟨gExt, hcomplete, hglobal, heq⟩ :=
    exists_complete_metric_extension_of_contDiffOn_bilinearField V B
      (fun z hz => hsymm z (hVU hz)) (fun z hz => hpos z (hVU hz)) (hB.mono hVU)
      hr hcut (inv_pos.mpr hCpos)
      (Metric.closedBall_subset_ball hcutR)
      (fun z hz v => (hb z (Metric.ball_subset_closedBall hz) v).1)
  exact ⟨gExt, hcomplete, ⟨min C⁻¹ 1, lt_min (inv_pos.mpr hCpos) zero_lt_one, hglobal⟩, heq⟩

theorem exists_complete_metric_extension_of_contDiffOn_bilinearField_on_ball
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hsymm : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w, B x v w = B x w v)
    (hpos : ∀ x ∈ Metric.ball (0 : E) R, ∀ v, v ≠ 0 → 0 < B x v v)
    (hB : ContDiffOn ℝ ∞ B (Metric.ball (0 : E) R)) :
    ∃ gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E,
      RiemannianMetricComplete gExt ∧
      (∃ c : ℝ, 0 < c ∧ ∀ z v : E, c * ‖v‖ ^ 2 ≤ gExt.inner z v v) ∧
      ∀ z : E, ‖z‖ ≤ r → ∀ v w : E, gExt.inner z v w = B z v w := by
  exact exists_complete_metric_extension_of_contDiffOn_bilinearField_on_closedBall
    ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ B hsymm hpos hB hr
    (show r < (r + R) / 2 by linarith)
    (Metric.closedBall_subset_ball (show (r + R) / 2 < R by linarith))

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Construction/CompleteExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/NormalCoordinates/InverseConvergence.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

theorem exists_metricSpray_diagonal_inverse_convergence
    {U : Set E} (hU : IsOpen U)
    {B : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ} {BInf : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ n, ContDiffOn ℝ ∞ (B n) U) (hBInf : ContDiffOn ℝ ∞ BInf U)
    (hco : ∀ n z, z ∈ U → IsCoercive (B n z))
    (hcoInf : ∀ z, z ∈ U → IsCoercive (BInf z))
    (hconv : MapCInfConvergenceOnCompacts U B BInf)
    {qStage qInf δStage δInf : ℝ} (hqInf : 0 < qInf) (hq : qInf < qStage)
    (hδStage : 0 < δStage) (hδInf : 0 < δInf)
    {Φ : ℕ → (E × E) → ℝ → E × E} {ΦInf : (E × E) → ℝ → E × E}
    {e : ℕ → OpenPartialHomeomorph (E × E) (E × E)}
    {eInf : OpenPartialHomeomorph (E × E) (E × E)}
    (hΦ : ∀ n z, z ∈ Metric.ball (0 : E × E) qInf →
      Φ n z 0 = z ∧ IsIntegralCurveOn (Φ n z)
        (fun _ => MetricKoszul.metricSpray (B n)) (Icc 0 1))
    (hΦInf : ∀ z, z ∈ Metric.ball (0 : E × E) qInf →
      ΦInf z 0 = z ∧ IsIntegralCurveOn (ΦInf z)
        (fun _ => MetricKoszul.metricSpray BInf) (Icc 0 1))
    (hstay : ∀ n z, z ∈ Metric.ball (0 : E × E) qInf →
      ∀ t ∈ Icc (0 : ℝ) 1, (Φ n z t).1 ∈ U)
    (hstayInf : ∀ z, z ∈ Metric.ball (0 : E × E) qInf →
      ∀ t ∈ Icc (0 : ℝ) 1, (ΦInf z t).1 ∈ U)
    (he : ∀ n, (e n : E × E → E × E) = fun z => (z.1, (Φ n z 1).1))
    (heInf : (eInf : E × E → E × E) = fun z => (z.1, (ΦInf z 1).1))
    (hsource : ∀ n, (e n).source = Metric.ball (0 : E × E) qStage)
    (hInfSource : eInf.source = Metric.ball (0 : E × E) qInf)
    (hInfZero : eInf 0 = 0)
    (hsmooth : ∀ n, ContDiffOn ℝ ∞ (e n : E × E → E × E) (e n).source)
    (hInfSmooth : ContDiffOn ℝ ∞ (eInf : E × E → E × E) eInf.source)
    (hInfSymmSmooth : ContDiffOn ℝ ∞ eInf.symm eInf.target)
    (htarget : ∀ n, Metric.closedBall (0 : E × E) δStage ⊆ (e n).target)
    (hInfTarget : Metric.closedBall (0 : E × E) δInf ⊆ eInf.target) :
    MapCInfConvergenceOnCompacts (Metric.ball (0 : E × E) qInf)
        (fun n => (e n : E × E → E × E)) eInf ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < min δStage δInf ∧
        eInf.symm '' Metric.closedBall (0 : E × E) δ ⊆ Metric.ball 0 qInf ∧
        (∀ᶠ n in atTop, MapsTo (e n).symm (Metric.closedBall 0 δ) (Metric.ball 0 qInf)) ∧
        MapCInfConvergenceOnCompacts (Metric.ball (0 : E × E) δ)
          (fun n => ((e n).symm : E × E → E × E)) eInf.symm := by
  have hforwardFormula := normalDiag_end_convergence hU Metric.isOpen_ball hB hBInf hco hcoInf
    hconv hΦ hΦInf hstay hstayInf
  have hforward : MapCInfConvergenceOnCompacts (Metric.ball (0 : E × E) qInf)
      (fun n => (e n : E × E → E × E)) eInf :=
    hforwardFormula.congr Metric.isOpen_ball
      (fun n z _ => congrFun (he n) z) (fun z _ => congrFun heInf z)
  have hclosure : closure (Metric.ball (0 : E × E) qInf) ⊆ Metric.ball 0 qStage := by
    exact (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball hq)
  have hstage : ∀ᶠ n in atTop,
      closure (Metric.ball (0 : E × E) qInf) ⊆ (e n).source := by
    exact Eventually.of_forall fun n => by rw [hsource n]; exact hclosure
  have hstageSmooth : ∀ n, ContDiffOn ℝ ∞ (e n : E × E → E × E)
      (Metric.ball (0 : E × E) qInf) := by
    intro n
    apply (hsmooth n).mono
    rw [hsource n]
    exact Metric.ball_subset_ball hq.le
  have htargetMin : ∀ n, Metric.closedBall (0 : E × E) (min δStage δInf) ⊆ (e n).target :=
    fun n => (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans (htarget n)
  have hInfTargetMin : Metric.closedBall (0 : E × E) (min δStage δInf) ⊆ eInf.target :=
    (Metric.closedBall_subset_closedBall (min_le_right _ _)).trans hInfTarget
  have hzeroSource : (0 : E × E) ∈ eInf.source := by
    rw [hInfSource]
    simpa only [Metric.mem_ball, dist_self] using hqInf
  have hzero : eInf.symm 0 = 0 := by
    simpa only [hInfZero] using eInf.left_inv hzeroSource
  have hbase : eInf.symm 0 ∈ Metric.ball (0 : E × E) qInf := by
    rw [hzero]
    simpa only [Metric.mem_ball, dist_self] using hqInf
  refine ⟨hforward, ?_⟩
  exact Analysis.OpenPartialHomeomorph.exists_symm_convergenceOn_ball Metric.isOpen_ball
    hforward hstage hstageSmooth (lt_min hδStage hδInf) htargetMin hInfTargetMin
    (hInfSmooth.mono interior_subset)
    (hInfSymmSmooth.mono (Metric.ball_subset_closedBall.trans hInfTargetMin)) hbase

end DifferentialGeometry.CheegerGromovCompactness

end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/NormalCoordinates/InverseConvergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/ChartConvergence.lean ======
section


set_option autoImplicit false

noncomputable section

open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem exists_metricBounds_of_convergence
    (g : ∀ k, SmoothRiemannianMetric I (M k)) {p : ∀ k, M k}
    (c : ∀ k, NormalBallChart (I := I) (p k))
    {r r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀r : r₀ < r)
    (hrr : ∀ k, r ≤ (c k).radius)
    (hell : ∀ k, (c k).MetricEquivOn (g k) (Metric.ball (0 : E) r))
    {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B (Metric.ball (0 : E) r))
    (hconv : CheegerGromovCompactness.MapCInfConvergenceOnCompacts (Metric.ball (0 : E) r)
      (fun k => (c k).metric (g k)) B) :
    ∃ (C : ℕ → ℝ) (mb : ∀ k, (c k).MetricBounds (g k)),
      ∀ k, (mb k).radius = r₀ ∧ (mb k).C = C := by
  have hsmooth : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) ((c k).metric (g k)) (Metric.ball (0 : E) r) :=
    fun k => ((c k).metric_cont_diff_on (g k) Metric.isOpen_ball (c k).smooth_to).mono
      (Metric.ball_subset_ball (hrr k))
  obtain ⟨C, hC, hbound⟩ :=
    CheegerGromovCompactness.MapCInfConvergenceOnCompacts.exists_iteratedFDeriv_bound
      Metric.isOpen_ball hsmooth hB hconv (isCompact_closedBall (0 : E) r₀)
      (Metric.closedBall_subset_ball hr₀r)
  let mb : ∀ k, (c k).MetricBounds (g k) := fun k =>
    { C := C
      C_nonneg := hC
      radius := r₀
      radius_pos := hr₀
      equiv := fun z hz => hell k z (Metric.ball_subset_ball hr₀r.le hz)
      deriv := fun q z hz => hbound q k z (Metric.ball_subset_closedBall hz) }
  exact ⟨C, mb, fun _ => ⟨rfl, rfl⟩⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

end

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart
open DifferentialGeometry.CheegerGromovCompactness
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)] [∀ k, IsManifold I ∞ (M k)]

theorem metric_limit_symmetric_and_bounds
    (g : ∀ k, SmoothRiemannianMetric I (M k)) {p : ∀ k, M k}
    (c : ∀ k, NormalBallChart (I := I) (p k)) {U : Set E}
    (hell : ∀ k, (c k).MetricEquivOn (g k) U)
    {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hconv : MapCInfConvergenceOnCompacts U (fun k => (c k).metric (g k)) B) :
    (∀ z ∈ U, ∀ v w : E, B z v w = B z w v) ∧
    ∀ z ∈ U, ∀ v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ B z v v ∧ B z v v ≤ 2 * ‖v‖ ^ 2 := by
  have htend : ∀ z ∈ U, ∀ v w : E,
      Tendsto (fun k => (c k).metric (g k) z v w) atTop (𝓝 (B z v w)) := by
    intro z hz v w
    have hc : Continuous (fun A : E →L[ℝ] E →L[ℝ] ℝ => A v w) := by fun_prop
    exact (hc.tendsto _).comp (tendsto_of_cInf hconv hz)
  constructor
  · intro z hz v w
    apply tendsto_nhds_unique (htend z hz v w)
    convert htend z hz w v using 1
    funext k
    simp only [metric_apply]
    exact (g k).symm _ _ _
  · intro z hz v
    exact ⟨ge_of_tendsto (htend z hz v v) (Eventually.of_forall fun k => (hell k z hz v).1),
      le_of_tendsto (htend z hz v v) (Eventually.of_forall fun k => (hell k z hz v).2)⟩
end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

end

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart
open DifferentialGeometry.CheegerGromovCompactness

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

theorem metric_recenter_convergence
    (g : ∀ k, SmoothRiemannianMetric I (M k)) {p : ∀ k, M k}
    (c : ∀ k, NormalBallChart (I := I) (p k)) (a : E) {r R : ℝ}
    (hr : 0 < r) (hball : ∀ k, Metric.ball a r ⊆ Metric.ball (0 : E) (c k).radius)
    (hchart : ∀ k, R ≤ (c k).radius)
    (htranslate : Metric.ball a r ⊆ Metric.ball (0 : E) R)
    {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ContDiffOn ℝ ∞ B (Metric.ball (0 : E) R))
    (hconv : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) R)
      (fun k => (c k).metric (g k)) B) :
    MapCInfConvergenceOnCompacts (Metric.ball (0 : E) r)
      (fun k => ((c k).recenter a hr (hball k)).metric (g k)) (fun z => B (a + z)) := by
  have hsmooth : ∀ k, ContDiffOn ℝ ∞ ((c k).metric (g k)) (Metric.ball (0 : E) R) := by
    intro k
    exact ((c k).metric_cont_diff_on (g k) Metric.isOpen_ball (c k).smooth_to).mono
      (Metric.ball_subset_ball (hchart k))
  have hmap : MapsTo (fun z : E => a + z) (Metric.ball (0 : E) r) (Metric.ball (0 : E) R) := by
    intro z hz
    apply htranslate
    simpa only [Metric.mem_ball, dist_zero_right, dist_add_left, dist_self_add_left] using hz
  have htransC : ContDiff ℝ ∞ (fun z : E => a + z) := contDiff_const.add contDiff_id
  have hcomp := (mapCInfConvergence_const (fun z : E => a + z)).comp_of_finiteDimensional
    Metric.isOpen_ball Metric.isOpen_ball hconv
    (fun _ => htransC.contDiffOn) htransC.contDiffOn hsmooth hB hmap (fun _ => hmap)
  exact hcomp.congr Metric.isOpen_ball
    (fun k z hz => metric_recenter (g k) (c k) a hr (hball k) hz)
    (fun _ _ => rfl)

omit [FiniteDimensional ℝ E] in
theorem metricEquivOn_recenter
    (g : ∀ k, SmoothRiemannianMetric I (M k)) {p : ∀ k, M k}
    (c : ∀ k, NormalBallChart (I := I) (p k)) (a : E) {r R : ℝ}
    (hr : 0 < r) (hball : ∀ k, Metric.ball a r ⊆ Metric.ball (0 : E) (c k).radius)
    (htranslate : Metric.ball a r ⊆ Metric.ball (0 : E) R)
    (hell : ∀ k, (c k).MetricEquivOn (g k) (Metric.ball (0 : E) R)) :
    ∀ k, ((c k).recenter a hr (hball k)).MetricEquivOn (g k) (Metric.ball (0 : E) r) := by
  intro k
  exact MetricEquivOn.recenter (g k) a hr (hball k)
    (fun z hz => hell k z (htranslate hz))

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/ChartConvergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Phase/ChartEndpoint.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Set Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.CheegerGromovCompactness
open Geometry.Riemannian Geometry.Riemannian.NormalCoordinates Geometry.Riemannian.Exponential

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [T2Space (TangentBundle I M)] in
theorem _root_.DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart.phase_endpoint_eq_expMapIntrinsic
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {p : M} (c : NormalBallChart (I := I) p)
    {r : ℝ} {R : NNReal} {Z : ℝ → E × E}
    (hrQuarter : Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) (c.radius / 4))
    (hZcont : ContinuousOn Z (Icc (-1) 1))
    (hZwithin : ∀ t ∈ Icc (-1) 1, HasDerivWithinAt Z
      (PhaseFlow.phaseField (c.accel g) (Z t)) (Icc (-1) 1) t)
    (hZmem : ∀ t ∈ Icc (-1) 1, Z t ∈ normalPhaseBox r R) :
    c.hom (Z 1).1 = expMapIntrinsic g hEnorm (c.hom (Z 0).1)
      (mfderiv 𝓘(ℝ, E) I c.hom (Z 0).1 (Z 0).2) := by
  let gamma : ℝ → E := fun t => (Z t).1
  let Gamma : ℝ → M := fun t => c.hom (gamma t)
  have hright : ∀ t ∈ Ico (-1) 1, HasDerivWithinAt Z
      (PhaseFlow.phaseField (c.accel g) (Z t)) (Ici t) t := by
    intro t ht
    exact Analysis.ODE.Flow.hasDerivWithinAt_Ici_of_Icc
      (hZwithin t ⟨ht.1, ht.2.le⟩) ht
  have hZsmooth : ContDiffOn ℝ ∞ Z (Ioo (-1) 1) :=
    chartFlow_contDiff g c (by norm_num) hZcont hright
  have hgamma : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ gamma (Ioo (-1) 1) := by
    rw [contMDiffOn_iff_contDiffOn]
    exact hZsmooth.fst
  have hZat : ∀ t ∈ Ioo (-1) 1, HasDerivAt Z
      (PhaseFlow.phaseField (c.accel g) (Z t)) t := by
    intro t ht
    exact (hZwithin t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hgeo : Geodesic.IsGeodesicOn (I := 𝓘(ℝ, E))
      (c.totalMetric g) gamma (Ioo (-1) 1) := by
    exact chartGeoOn_of_phase g c isOpen_Ioo hZat
  have hmem : ∀ t ∈ Ioo (-1) 1, gamma t ∈ (c.inner : Set E) := by
    intro t ht
    exact hrQuarter (hZmem t (Ioo_subset_Icc_self ht)).1
  have hGammaGeo : Geodesic.IsGeodesicOn g Gamma (Ioo (-1) 1) :=
    c.geo_map g gamma (Ioo (-1) 1) isOpen_Ioo hmem hgamma hgeo
  have hGammaCont : ContinuousOn Gamma (Icc (-1) 1) := by
    apply c.smooth_to.continuousOn.comp hZcont.fst
    intro t ht
    exact c.inner_subset (hrQuarter (hZmem t ht).1)
  have hv : (mfderiv 𝓘(ℝ, ℝ) I Gamma 0 (1 : ℝ) : E) =
      (mfderiv 𝓘(ℝ, E) I c.hom (Z 0).1 (Z 0).2 : E) := by
    have hp : (Z 0).1 ∈ Metric.ball (0 : E) c.radius :=
      c.inner_subset (hrQuarter (hZmem 0 (by norm_num)).1)
    have hgammaDeriv : HasDerivAt gamma (Z 0).2 0 := by
      have hfst := ((hZat 0 (by norm_num)).hasFDerivAt.fst).hasDerivAt
      simpa only [gamma, PhaseFlow.phaseField, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.toSpanSingleton_apply,
        one_smul] using hfst
    have hgammaMd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) gamma 0 := by
      rw [mdifferentiableAt_iff_differentiableAt]
      exact hgammaDeriv.differentiableAt
    have hcMd := ((c.smooth_to (Z 0).1 hp).contMDiffAt
      (Metric.isOpen_ball.mem_nhds hp)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (I'' := I)
      (g := c.hom) (f := gamma) (x := (0 : ℝ)) hcMd hgammaMd (1 : ℝ)
    have hgammaMfd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) gamma 0 1 = (Z 0).2 := by
      rw [mfderiv_eq_fderiv]
      exact (fderiv_apply_one_eq_deriv (f := gamma) (x := (0 : ℝ))).trans hgammaDeriv.deriv
    change mfderiv 𝓘(ℝ, ℝ) I Gamma 0 1 =
      mfderiv 𝓘(ℝ, E) I c.hom (Z 0).1 (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) gamma 0 1) at hcomp
    exact hcomp.trans (congrArg (fun v : E => mfderiv 𝓘(ℝ, E) I c.hom (Z 0).1 v) hgammaMfd)
  exact geo_end_eq_intr g hEnorm (Gamma 0)
    (mfderiv 𝓘(ℝ, E) I c.hom (Z 0).1 (Z 0).2) hGammaCont hGammaGeo rfl hv

end DifferentialGeometry.CheegerGromovCompactness

end

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart
open DifferentialGeometry.CheegerGromovCompactness
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem isIntegralCurveOn_metricSpray_of_phase
    (g : SmoothRiemannianMetric I M) {p : M} (c : NormalBallChart (I := I) p)
    (b : c.MetricBounds g) {r : ℝ} {R : NNReal} {Z : ℝ → E × E}
    (hrMetric : Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) b.radius)
    (hrQuarter : Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) (c.radius / 4))
    (hZwithin : ∀ t ∈ Icc (-1) 1, HasDerivWithinAt Z
      (PhaseFlow.phaseField (c.accel g) (Z t)) (Icc (-1) 1) t)
    (hZmem : ∀ t ∈ Icc (-1) 1, Z t ∈ normalPhaseBox r R) :
    IsIntegralCurveOn Z (fun _ => MetricKoszul.metricSpray (c.metric g)) (Icc 0 1) := by
  have hsmall : Icc (0 : ℝ) 1 ⊆ Icc (-1) 1 := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  intro t ht
  have hder := (hZwithin t (hsmall ht)).mono hsmall
  have hpos := (hZmem t (hsmall ht)).1
  have hco : IsCoercive (c.metric g (Z t).1) := b.equiv.coercive g (hrMetric hpos)
  have hfield : PhaseFlow.phaseField (c.accel g) (Z t) =
      MetricKoszul.metricSpray (c.metric g) (Z t) := by
    rw [MetricKoszul.metricSpray_eq _ _ hco]
    apply Prod.ext
    · rfl
    · exact c.accel_eq g (Z t) (hrQuarter hpos) hco
  rwa [hfield] at hder

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Phase/ChartEndpoint.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DiagonalInverse/ChartExistence.lean ======
section


noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.CheegerGromovCompactness
open Geometry.Riemannian Geometry.Riemannian.NormalCoordinates Geometry.Riemannian.Exponential

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [T2Space (TangentBundle I M)] in
theorem exists_chart_diagonal_inverse_with_radius
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {p : M} (c : NormalBallChart (I := I) p) (b : c.MetricBounds g) {r : ℝ}
    (hrMetric : Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) b.radius)
    (hrQuarter : Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) (c.radius / 4))
    (q : NNReal) (hq : 0 < q) (hqWide : 6 * (q : ℝ) < r)
    (hqAccel : 3 * b.C 1 * (2 * (q : ℝ)) ^ 2 ≤ (2 / 3 : ℝ) * (q : ℝ))
    (herr : PhaseFlow.phaseErr (chartPhaseK g b (2 * q)) <
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm : (E × E) →L[ℝ] (E × E))‖₊⁻¹) :
    ∃ (Φ : (E × E) → ℝ → E × E) (δ : ℝ)
        (e : OpenPartialHomeomorph (E × E) (E × E)),
      0 < δ ∧
      δ = ((‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[ℝ] (E × E))‖₊⁻¹ -
          PhaseFlow.phaseErr (chartPhaseK g b (2 * q)) : NNReal) : ℝ) * ((q : ℝ) / 2) ∧
      e.source = Metric.ball (0 : E × E) q ∧
      (e : E × E → E × E) = (fun z => (z.1, (Φ z 1).1)) ∧
      e 0 = 0 ∧
      Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
      ContDiffOn ℝ ∞ (e : E × E → E × E) e.source ∧
      ContDiffOn ℝ ∞ (e.symm : E × E → E × E) e.target ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q,
        c.pair (e z) = diagExp g hEnorm (c.tangent z)) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q,
        z.1 ∈ Metric.ball (0 : E) c.radius ∧
        (e z).1 ∈ Metric.ball (0 : E) c.radius ∧
        (e z).2 ∈ Metric.ball (0 : E) c.radius) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, Φ z 0 = z) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q,
        ContinuousOn (Φ z) (Icc (-1) 1)) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (-1) 1,
        HasDerivWithinAt (Φ z) (PhaseFlow.phaseField (c.accel g) (Φ z t)) (Icc (-1) 1) t) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (-1) 1,
        Φ z t ∈ normalPhaseBox r (2 * q)) ∧
      ApproximatesLinearOn (e.symm : E × E → E × E)
        ((PhaseFlow.freeDiagCLE (E := E)).symm : (E × E) →L[ℝ] (E × E)) e.target
        (‖((PhaseFlow.freeDiagCLE (E := E)).symm : (E × E) →L[ℝ] (E × E))‖₊ *
          (‖((PhaseFlow.freeDiagCLE (E := E)).symm : (E × E) →L[ℝ] (E × E))‖₊⁻¹ -
            PhaseFlow.phaseErr (chartPhaseK g b (2 * q)))⁻¹ *
          PhaseFlow.phaseErr (chartPhaseK g b (2 * q))) := by
  obtain ⟨Φ, hΦ0, hΦcont, hΦwithin, _, hΦbox, hΦzero, happrox, hΦsmooth⟩ :=
    exists_chartBiflow g c b hrMetric hrQuarter q hq hqWide hqAccel
  obtain ⟨e, δ, hδ, hsource, hcoe, htarget, hdeltaEq, hinvApprox⟩ :=
    PhaseFlow.exists_quant_inv_bi hq happrox herr
  have happroxOpen : ApproximatesLinearOn (fun z => (z.1, (Φ z 1).1))
      (PhaseFlow.freeDiagCLE (E := E) : (E × E) →L[ℝ] (E × E))
      (Metric.ball (0 : E × E) q) (PhaseFlow.phaseErr (chartPhaseK g b (2 * q))) := by
    simpa only [PhaseFlow.freeDiagCLE_coe] using happrox.mono_set Metric.ball_subset_closedBall
  have hinvSmooth : ContDiffOn ℝ ∞ e.symm e.target :=
    PhaseFlow.inv_smooth_of_approx happroxOpen (Or.inr herr) Metric.isOpen_ball hΦsmooth e hsource hcoe
  have heZero : e 0 = 0 := by
    rw [hcoe]
    simp only [Prod.fst_zero, hΦzero]
    rfl
  have heSmooth : ContDiffOn ℝ ∞ (e : E × E → E × E) e.source := by
    rw [hsource, hcoe]
    exact hΦsmooth
  have htarget' : Metric.closedBall (0 : E × E) δ ⊆ e.target := by
    have htargetE : Metric.closedBall (e 0) δ ⊆ e.target := by
      simpa only [hcoe] using htarget
    simpa only [heZero] using htargetE
  have hdiag : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      c.pair (e z) = diagExp g hEnorm (c.tangent z) := by
    intro z hz
    have hend := c.phase_endpoint_eq_expMapIntrinsic g hEnorm hrQuarter
      (hΦcont z hz) (hΦwithin z hz) (hΦbox z hz)
    rw [hΦ0 z hz] at hend
    rw [hcoe]
    exact Prod.ext rfl hend
  have hrChart : Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) c.radius := by
    intro z hz
    exact Metric.ball_subset_ball (by nlinarith [c.radius_pos]) (hrQuarter hz)
  have hfence : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      z.1 ∈ Metric.ball (0 : E) c.radius ∧
      (e z).1 ∈ Metric.ball (0 : E) c.radius ∧
      (e z).2 ∈ Metric.ball (0 : E) c.radius := by
    intro z hz
    have hzNorm : ‖z‖ ≤ (q : ℝ) := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    have hqr : (q : ℝ) < r := by nlinarith [hqWide]
    have hzFirst : z.1 ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (norm_fst_le z).trans_lt (hzNorm.trans_lt hqr)
    have hzEnd : (Φ z 1).1 ∈ Metric.ball (0 : E) r := (hΦbox z hz 1 (by norm_num)).1
    rw [hcoe]
    exact ⟨hrChart hzFirst, hrChart hzFirst, hrChart hzEnd⟩
  exact ⟨Φ, δ, e, hδ, hdeltaEq, hsource, hcoe, heZero, htarget', heSmooth, hinvSmooth,
    hdiag, hfence, hΦ0, hΦcont, hΦwithin, hΦbox, hinvApprox⟩

end DifferentialGeometry.CheegerGromovCompactness

end

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.CheegerGromovCompactness
open Geometry.Riemannian Geometry.Riemannian.NormalCoordinates Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, SigmaCompactSpace (M k)]
  [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, PseudoEMetricSpace (M k)] [∀ k, IsRiemannianManifold I (M k)]
  [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]

theorem exists_uniform_chart_diagonal_inverse
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k, IsMetricNorm (I := I) (g k))
    {p : ∀ k, M k} (c : ∀ k, NormalBallChart (I := I) (p k))
    (b : ∀ k, (c k).MetricBounds (g k))
    (hC : ∀ k, (b k).C = (b 0).C)
    {r : ℝ} (hr : 0 < r)
    (hrMetric : ∀ k, Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) (b k).radius)
    (hrQuarter : ∀ k, Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) ((c k).radius / 4)) :
    ∃ (q : NNReal) (δ : ℝ) (η : NNReal)
        (Φ : ℕ → (E × E) → ℝ → E × E)
        (e : ℕ → OpenPartialHomeomorph (E × E) (E × E)),
      0 < q ∧ 6 * (q : ℝ) < r ∧ 0 < δ ∧ η < 1 / 24 ∧
      ∀ k,
        (e k).source = Metric.ball (0 : E × E) q ∧
        (e k : E × E → E × E) = (fun z => (z.1, (Φ k z 1).1)) ∧
        e k 0 = 0 ∧
        Metric.closedBall (0 : E × E) δ ⊆ (e k).target ∧
        ContDiffOn ℝ ∞ (e k : E × E → E × E) (e k).source ∧
        ContDiffOn ℝ ∞ ((e k).symm : E × E → E × E) (e k).target ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q,
          (c k).pair (e k z) = diagExp (g k) (hEnorm k) ((c k).tangent z)) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q,
          z.1 ∈ Metric.ball (0 : E) (c k).radius ∧
          (e k z).1 ∈ Metric.ball (0 : E) (c k).radius ∧
          (e k z).2 ∈ Metric.ball (0 : E) (c k).radius) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q, Φ k z 0 = z) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q,
          IsIntegralCurveOn (Φ k z) (fun _ => MetricKoszul.metricSpray ((c k).metric (g k)))
            (Icc 0 1)) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (0 : ℝ) 1,
          (Φ k z t).1 ∈ Metric.ball (0 : E) r) ∧
        ApproximatesLinearOn ((e k).symm : E × E → E × E)
          ((PhaseFlow.freeDiagCLE (E := E)).symm : (E × E) →L[ℝ] (E × E))
          (e k).target η := by
  classical
  obtain ⟨q, hq, hqWide, hqAccel, herr, hinvErr⟩ := exists_chart_biq_inv (g 0) (b 0) hr
  have hphase : ∀ k R, chartPhaseK (g k) (b k) R = chartPhaseK (g 0) (b 0) R := by
    intro k R
    apply NNReal.eq
    simp only [chartPhaseK, hC k]
  have haccel : ∀ k, 3 * (b k).C 1 * (2 * (q : ℝ)) ^ 2 ≤ (2 / 3 : ℝ) * (q : ℝ) := by
    intro k
    simpa only [hC k] using hqAccel
  have herrStage : ∀ k, PhaseFlow.phaseErr (chartPhaseK (g k) (b k) (2 * q)) <
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm : (E × E) →L[ℝ] (E × E))‖₊⁻¹ := by
    intro k
    simpa only [hphase k] using herr
  choose Φ delta e hdelta hdeltaEq hsource he hzero htarget hsmooth hinvSmooth hdiag hfence
      hinit hcont hwithin hbox happrox using fun k =>
    exists_chart_diagonal_inverse_with_radius (g k) (hEnorm k) (c k) (b k)
      (hrMetric k) (hrQuarter k) q hq hqWide (haccel k) (herrStage k)
  let δ := delta 0
  let η : NNReal := ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
      (E × E) →L[ℝ] (E × E))‖₊ *
      (‖((PhaseFlow.freeDiagCLE (E := E)).symm : (E × E) →L[ℝ] (E × E))‖₊⁻¹ -
        PhaseFlow.phaseErr (chartPhaseK (g 0) (b 0) (2 * q)))⁻¹ *
      PhaseFlow.phaseErr (chartPhaseK (g 0) (b 0) (2 * q))
  have hdEq : ∀ k, delta k = δ := by
    intro k
    dsimp only [δ]
    rw [hdeltaEq k, hdeltaEq 0, hphase k]
  refine ⟨q, δ, η, Φ, e, hq, hqWide, hdelta 0, hinvErr, ?_⟩
  intro k
  refine ⟨hsource k, he k, hzero k, ?_, hsmooth k, hinvSmooth k,
    hdiag k, hfence k, hinit k, ?_, ?_, ?_⟩
  · simpa only [hdEq k] using htarget k
  · intro z hz
    exact (c k).isIntegralCurveOn_metricSpray_of_phase (g k) (b k)
      (hrMetric k) (hrQuarter k) (hwithin k z hz) (hbox k z hz)
  · intro z hz t ht
    exact (hbox k z hz t ⟨by linarith [ht.1], ht.2⟩).1
  · simpa only [η, hphase k] using happrox k

end DifferentialGeometry.CheegerGromovCompactness

end

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness
open Geometry.Riemannian Geometry.Riemannian.NormalCoordinates Geometry.Riemannian.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem chart_diagonal_inverse_zero_section
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {p : M} (c : NormalBallChart (I := I) p)
    (e : OpenPartialHomeomorph (E × E) (E × E)) {q : ℝ}
    (hsource : e.source = Metric.ball (0 : E × E) q)
    (hdiag : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      c.pair (e z) = diagExp g hEnorm (c.tangent z))
    (hfence : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      z.1 ∈ Metric.ball (0 : E) c.radius ∧
      (e z).1 ∈ Metric.ball (0 : E) c.radius ∧ (e z).2 ∈ Metric.ball (0 : E) c.radius)
    {x : E} (hx : x ∈ Metric.ball (0 : E) q) :
    (x, x) ∈ e.target ∧ e.symm (x, x) = (x, 0) := by
  have hx0 : (x, (0 : E)) ∈ Metric.ball (0 : E × E) q := by
    simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg x)] using hx
  have hxClosed := Metric.ball_subset_closedBall hx0
  have hf := hfence (x, 0) hxClosed
  have hd := hdiag (x, 0) hxClosed
  have hp : c.pair (e (x, 0)) = (c.hom x, c.hom x) := by
    have hvel : mfderiv 𝓘(ℝ, E) I (fun u : E => c.hom u) x (0 : E) =
        (0 : TangentSpace I (c.hom x)) := map_zero _
    simpa only [NormalBallChart.tangent, diagExp, hvel, expMapIntrinsic_zero] using hd
  have he : e (x, 0) = (x, x) := by
    apply Prod.ext
    · exact c.hom.injOn (c.ball_subset hf.2.1) (c.ball_subset hf.1) (congrArg Prod.fst hp)
    · exact c.hom.injOn (c.ball_subset hf.2.2) (c.ball_subset hf.1) (congrArg Prod.snd hp)
  have hsrc : (x, (0 : E)) ∈ e.source := by rwa [hsource]
  exact ⟨he ▸ e.map_source hsrc, by simpa only [he] using e.left_inv hsrc⟩

end DifferentialGeometry.CheegerGromovCompactness

end

noncomputable section
open Set Bundle Manifold
open scoped ContDiff Manifold Topology ENNReal NNReal
namespace DifferentialGeometry.CheegerGromovCompactness
open Geometry.Riemannian Geometry.Riemannian.NormalCoordinates Geometry.Riemannian.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]

theorem exists_metric_diagonal_inverse_lt
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (hg : RiemannianMetricComplete g)
    {r R qStage : ℝ} (hr : 0 < r) (hrR : r < R) (hqStage : 0 < qStage)
    (hbound : ∀ z ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g.inner z v v ∧ g.inner z v v ≤ 2 * ‖v‖ ^ 2) :
    ∃ (q : NNReal) (δ : ℝ) (η : NNReal)
        (Φ : (E × E) → ℝ → E × E)
        (e : OpenPartialHomeomorph (E × E) (E × E)),
      0 < q ∧ (q : ℝ) < qStage ∧ 6 * (q : ℝ) < r ∧ 0 < δ ∧ η < 1 / 24 ∧
      e.source = Metric.ball (0 : E × E) q ∧
      (e : E × E → E × E) = (fun z => (z.1, (Φ z 1).1)) ∧
      e 0 = 0 ∧ Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
      ContDiffOn ℝ ∞ (e : E × E → E × E) e.source ∧
      ContDiffOn ℝ ∞ (e.symm : E × E → E × E) e.target ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, Φ z 0 = z) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q,
        IsIntegralCurveOn (Φ z) (fun _ => MetricKoszul.metricSpray (fun z => g.inner z))
          (Icc 0 1)) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (0 : ℝ) 1,
        (Φ z t).1 ∈ Metric.ball (0 : E) r) ∧
      (∀ x ∈ Metric.ball (0 : E) q,
        (x, x) ∈ e.target ∧ e.symm (x, x) = (x, 0)) ∧
      ApproximatesLinearOn (e.symm : E × E → E × E)
        ((PhaseFlow.freeDiagCLE (E := E)).symm : (E × E) →L[ℝ] (E × E)) e.target η := by
  let : RiemannianBundle (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let metricSpace : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : PseudoEMetricSpace E := metricSpace.toPseudoEMetricSpace
  let : @CompleteSpace E metricSpace.toUniformSpace := hg.complete
  have hnorm : IsMetricNorm (I := 𝓘(ℝ, E)) g :=
    isMetricNorm_of_riemannianBundle g
  let rChart := max R (4 * r)
  have hChart : 0 < rChart := (hr.trans hrR).trans_le (le_max_left _ _)
  let c := NormalBallChart.identity (E := E) hChart
  obtain ⟨b, hb⟩ := NormalBallChart.exists_metricBounds_identity_of_inner_bounds
    g hChart hr hrR (le_max_left _ _) hbound
  have hrMetric : Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) b.radius := by rw [hb]
  have hrQuarter : Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) (c.radius / 4) := by
    apply Metric.ball_subset_ball
    change r ≤ max R (4 * r) / 4
    linarith [le_max_right R (4 * r)]
  have hsmall : 0 < min r (6 * qStage) := lt_min hr (mul_pos (by norm_num) hqStage)
  obtain ⟨q, hq, hqWideSmall, hqAccel, herr, hinvErr⟩ := exists_chart_biq_inv g b hsmall
  have hqWide : 6 * (q : ℝ) < r := hqWideSmall.trans_le (min_le_left _ _)
  have hqLt : (q : ℝ) < qStage := by
    have h := hqWideSmall.trans_le (min_le_right _ _)
    linarith
  obtain ⟨Φ, δ, e, hδ, _, hsource, hcoe, hzero, htarget, hsmooth, hinv,
      hdiag, hfence, hinit, _, hwithin, hbox, happrox⟩ :=
    exists_chart_diagonal_inverse_with_radius g hnorm c b hrMetric hrQuarter q hq hqWide hqAccel herr
  let η : NNReal := ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
      (E × E) →L[ℝ] (E × E))‖₊ *
      (‖((PhaseFlow.freeDiagCLE (E := E)).symm : (E × E) →L[ℝ] (E × E))‖₊⁻¹ -
        PhaseFlow.phaseErr (chartPhaseK g b (2 * q)))⁻¹ *
      PhaseFlow.phaseErr (chartPhaseK g b (2 * q))
  refine ⟨q, δ, η, Φ, e, hq, hqLt, hqWide, hδ, hinvErr, hsource, hcoe, hzero, htarget,
    hsmooth, hinv, hinit, ?_, ?_, ?_, happrox⟩
  · intro z hz
    have hcurve := c.isIntegralCurveOn_metricSpray_of_phase g b hrMetric hrQuarter
      (hwithin z hz) (hbox z hz)
    simpa only [c, NormalBallChart.metric_identity] using hcurve
  · intro z hz t ht
    exact (hbox z hz t ⟨by linarith [ht.1], ht.2⟩).1
  · intro x hx
    exact chart_diagonal_inverse_zero_section g hnorm c e hsource hdiag hfence hx

end DifferentialGeometry.CheegerGromovCompactness

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DiagonalInverse/ChartExistence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DiagonalInverse/ChartConvergence.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.CheegerGromovCompactness
open Geometry.Riemannian Geometry.Riemannian.NormalCoordinates Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, SigmaCompactSpace (M k)]
  [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, PseudoEMetricSpace (M k)] [∀ k, IsRiemannianManifold I (M k)]
  [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]

theorem exists_uniform_chart_diagonal_inverse_of_metric_convergence
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k, IsMetricNorm (I := I) (g k))
    {p : ∀ k, M k} (c : ∀ k, NormalBallChart (I := I) (p k))
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hRadius : ∀ k, R ≤ (c k).radius)
    (hell : ∀ k, (c k).MetricEquivOn (g k) (Metric.ball (0 : E) R))
    (hrQuarter : ∀ k, Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) ((c k).radius / 4))
    {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ContDiffOn ℝ ∞ B (Metric.ball (0 : E) R))
    (hconv : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) R)
      (fun k => (c k).metric (g k)) B) :
    ∃ (q : NNReal) (δ : ℝ) (η : NNReal)
        (Φ : ℕ → (E × E) → ℝ → E × E)
        (e : ℕ → OpenPartialHomeomorph (E × E) (E × E)),
      0 < q ∧ 6 * (q : ℝ) < r ∧ 0 < δ ∧ η < 1 / 24 ∧
      ∀ k,
        (e k).source = Metric.ball (0 : E × E) q ∧
        (e k : E × E → E × E) = (fun z => (z.1, (Φ k z 1).1)) ∧
        e k 0 = 0 ∧
        Metric.closedBall (0 : E × E) δ ⊆ (e k).target ∧
        ContDiffOn ℝ ∞ (e k : E × E → E × E) (e k).source ∧
        ContDiffOn ℝ ∞ ((e k).symm : E × E → E × E) (e k).target ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q,
          (c k).pair (e k z) = diagExp (g k) (hEnorm k) ((c k).tangent z)) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q,
          z.1 ∈ Metric.ball (0 : E) (c k).radius ∧
          (e k z).1 ∈ Metric.ball (0 : E) (c k).radius ∧
          (e k z).2 ∈ Metric.ball (0 : E) (c k).radius) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q, Φ k z 0 = z) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q,
          IsIntegralCurveOn (Φ k z) (fun _ => MetricKoszul.metricSpray ((c k).metric (g k)))
            (Icc 0 1)) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (0 : ℝ) 1,
          (Φ k z t).1 ∈ Metric.ball (0 : E) r) ∧
        ApproximatesLinearOn ((e k).symm : E × E → E × E)
          ((PhaseFlow.freeDiagCLE (E := E)).symm : (E × E) →L[ℝ] (E × E))
          (e k).target η := by
  obtain ⟨C, b, hb⟩ := NormalBallChart.exists_metricBounds_of_convergence
    g c hr hrR hRadius hell hB hconv
  apply exists_uniform_chart_diagonal_inverse g hEnorm c b
    (fun k => (hb k).2.trans (hb 0).2.symm) hr
  · intro k
    rw [(hb k).1]
  · exact hrQuarter

end DifferentialGeometry.CheegerGromovCompactness

end

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold Filter
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.CheegerGromovCompactness
open Geometry.Riemannian Geometry.Riemannian.NormalCoordinates Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, SigmaCompactSpace (M k)]
  [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, PseudoEMetricSpace (M k)] [∀ k, IsRiemannianManifold I (M k)]
  [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]

theorem exists_chart_diagonal_inverse_convergence_of_metric_convergence
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k, IsMetricNorm (I := I) (g k))
    {p : ∀ k, M k} (c : ∀ k, NormalBallChart (I := I) (p k))
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hRadius : ∀ k, R ≤ (c k).radius)
    (hell : ∀ k, (c k).MetricEquivOn (g k) (Metric.ball (0 : E) R))
    (hrQuarter : ∀ k, Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) ((c k).radius / 4))
    {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ContDiffOn ℝ ∞ B (Metric.ball (0 : E) R))
    (hBsymm : ∀ z ∈ Metric.ball (0 : E) R, ∀ v w : E, B z v w = B z w v)
    (hBell : ∀ z ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ B z v v ∧ B z v v ≤ 2 * ‖v‖ ^ 2)
    (hconv : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) R)
      (fun k => (c k).metric (g k)) B) :
    ∃ (q : NNReal) (δ : ℝ) (η : NNReal)
        (Φ : ℕ → (E × E) → ℝ → E × E)
        (e : ℕ → OpenPartialHomeomorph (E × E) (E × E))
        (qInf : NNReal) (δInf : ℝ) (etaInf : NNReal)
        (eInf : OpenPartialHomeomorph (E × E) (E × E)),
      0 < q ∧ 6 * (q : ℝ) < r ∧ 0 < δ ∧ η < 1 / 24 ∧
      (∀ k,
        (e k).source = Metric.ball (0 : E × E) q ∧
        (e k : E × E → E × E) = (fun z => (z.1, (Φ k z 1).1)) ∧
        e k 0 = 0 ∧
        Metric.closedBall (0 : E × E) δ ⊆ (e k).target ∧
        ContDiffOn ℝ ∞ (e k : E × E → E × E) (e k).source ∧
        ContDiffOn ℝ ∞ ((e k).symm : E × E → E × E) (e k).target ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q,
          (c k).pair (e k z) = diagExp (g k) (hEnorm k) ((c k).tangent z)) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q,
          z.1 ∈ Metric.ball (0 : E) (c k).radius ∧
          (e k z).1 ∈ Metric.ball (0 : E) (c k).radius ∧
          (e k z).2 ∈ Metric.ball (0 : E) (c k).radius) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q, Φ k z 0 = z) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q,
          IsIntegralCurveOn (Φ k z) (fun _ => MetricKoszul.metricSpray ((c k).metric (g k)))
            (Icc 0 1)) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (0 : ℝ) 1,
          (Φ k z t).1 ∈ Metric.ball (0 : E) r) ∧
        ApproximatesLinearOn ((e k).symm : E × E → E × E)
          ((PhaseFlow.freeDiagCLE (E := E)).symm : (E × E) →L[ℝ] (E × E))
          (e k).target η) ∧
      0 < qInf ∧ qInf < q ∧ 0 < δInf ∧ etaInf < 1 / 24 ∧
      eInf.source = Metric.ball (0 : E × E) qInf ∧
      Metric.closedBall (0 : E × E) δInf ⊆ eInf.target ∧
      ContDiffOn ℝ ∞ (eInf : E × E → E × E) eInf.source ∧
      ContDiffOn ℝ ∞ (eInf.symm : E × E → E × E) eInf.target ∧
      (∀ x ∈ Metric.ball (0 : E) qInf,
        (x, x) ∈ eInf.target ∧ eInf.symm (x, x) = (x, 0)) ∧
      ApproximatesLinearOn (eInf.symm : E × E → E × E)
        ((PhaseFlow.freeDiagCLE (E := E)).symm : (E × E) →L[ℝ] (E × E)) eInf.target etaInf ∧
      MapCInfConvergenceOnCompacts (Metric.ball (0 : E × E) qInf)
        (fun k => (e k : E × E → E × E)) eInf ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < min δ δInf ∧
        eInf.symm '' Metric.closedBall (0 : E × E) ε ⊆ Metric.ball 0 qInf ∧
        (∀ᶠ k in Filter.atTop, MapsTo (e k).symm (Metric.closedBall 0 ε) (Metric.ball 0 qInf)) ∧
        MapCInfConvergenceOnCompacts (Metric.ball (0 : E × E) ε)
          (fun k => ((e k).symm : E × E → E × E)) eInf.symm := by
  obtain ⟨q, δ, η, Φ, e, hq, hqWide, hδ, hη, hstage⟩ :=
    exists_uniform_chart_diagonal_inverse_of_metric_convergence g hEnorm c hr hrR
      hRadius hell hrQuarter hB hconv
  let Rmid := (r + R) / 2
  have hrMid : r < Rmid := by dsimp only [Rmid]; linarith
  have hmidR : Rmid < R := by dsimp only [Rmid]; linarith
  have hBpos : ∀ z ∈ Metric.ball (0 : E) R, ∀ v : E, v ≠ 0 → 0 < B z v v := by
    intro z hz v hv
    exact (mul_pos (by norm_num) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))).trans_le
      (hBell z hz v).1
  obtain ⟨gInf, hgInf, _, hinner⟩ :=
    Geometry.exists_complete_metric_extension_of_contDiffOn_bilinearField_on_ball
      B (hr.trans hrMid) hmidR hBsymm hBpos hB
  let BInf : E → E →L[ℝ] E →L[ℝ] ℝ := fun z => gInf.inner z
  have hinnerR : ∀ z ∈ Metric.ball (0 : E) Rmid, BInf z = B z := by
    intro z hz
    ext v w
    exact hinner z ((by exact le_of_lt (show ‖z‖ < Rmid by simpa only [Metric.mem_ball, dist_zero_right] using hz))) v w
  have hInfBound : ∀ z ∈ Metric.ball (0 : E) Rmid, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ gInf.inner z v v ∧ gInf.inner z v v ≤ 2 * ‖v‖ ^ 2 := by
    intro z hz v
    change (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ BInf z v v ∧ BInf z v v ≤ 2 * ‖v‖ ^ 2
    rw [hinnerR z hz]
    exact hBell z (Metric.ball_subset_ball hmidR.le hz) v
  obtain ⟨qInf, δInf, etaInf, ΦInf, eInf, hqInf, hqInfLt, _, hδInf, hEtaInf,
      hsourceInf, heInf, hzeroInf, htargetInf, hInfC, hInvC, hinitInf, hcurveInf,
      hstayInf, hdiagInf, happroxInf⟩ :=
    exists_metric_diagonal_inverse_lt gInf hgInf hr hrMid
      (show (0 : ℝ) < q from hq) hInfBound
  have hsmooth : ∀ k, ContDiffOn ℝ ∞ ((c k).metric (g k)) (Metric.ball (0 : E) r) := by
    intro k
    exact ((c k).metric_cont_diff_on (g k) Metric.isOpen_ball (c k).smooth_to).mono
      (Metric.ball_subset_ball (hrR.le.trans (hRadius k)))
  have hUsub : Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) R := Metric.ball_subset_ball hrR.le
  have hUrMid : Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) Rmid := Metric.ball_subset_ball hrMid.le
  have hinnerU : EqOn BInf B (Metric.ball (0 : E) r) :=
    fun z hz => hinnerR z (hUrMid hz)
  have hBInfC : ContDiffOn ℝ ∞ BInf (Metric.ball (0 : E) r) :=
    (hB.mono hUsub).congr (fun z hz => hinnerU hz)
  have hconvSmall : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) r)
      (fun k => (c k).metric (g k)) B := fun K hK hKU => hconv K hK (hKU.trans hUsub)
  have hconvInner : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) r)
      (fun k => (c k).metric (g k)) BInf :=
    hconvSmall.congr Metric.isOpen_ball (fun _ _ _ => rfl) hinnerU
  have hco : ∀ k z, z ∈ Metric.ball (0 : E) r → IsCoercive ((c k).metric (g k) z) :=
    fun k z hz => (hell k).coercive (g k) (hUsub hz)
  have hcoInf : ∀ z, z ∈ Metric.ball (0 : E) r → IsCoercive (BInf z) := by
    intro z hz
    rw [hinnerU hz]
    refine ⟨1 / 2, by norm_num, ?_⟩
    intro v
    simpa only [pow_two, mul_assoc] using (hBell z (hUsub hz) v).1
  have hqSubset : Metric.ball (0 : E × E) qInf ⊆ Metric.closedBall 0 q :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hqInfLt.le)
  have hqInfSubset : Metric.ball (0 : E × E) qInf ⊆ Metric.closedBall 0 qInf :=
    Metric.ball_subset_closedBall
  obtain ⟨hforward, ε, hε, hεlt, hInfMap, hstageMap, hinvConv⟩ :=
    exists_metricSpray_diagonal_inverse_convergence Metric.isOpen_ball hsmooth hBInfC hco hcoInf
      hconvInner (show (0 : ℝ) < qInf from hqInf) hqInfLt hδ hδInf
      (fun k z hz => ⟨(hstage k).2.2.2.2.2.2.2.2.1 z (hqSubset hz),
        (hstage k).2.2.2.2.2.2.2.2.2.1 z (hqSubset hz)⟩)
      (fun z hz => ⟨hinitInf z (hqInfSubset hz), hcurveInf z (hqInfSubset hz)⟩)
      (fun k z hz t ht => (hstage k).2.2.2.2.2.2.2.2.2.2.1 z (hqSubset hz) t ht)
      (fun z hz t ht => hstayInf z (hqInfSubset hz) t ht)
      (fun k => (hstage k).2.1) heInf (fun k => (hstage k).1) hsourceInf hzeroInf
      (fun k => (hstage k).2.2.2.2.1) hInfC hInvC
      (fun k => (hstage k).2.2.2.1) htargetInf
  exact ⟨q, δ, η, Φ, e, qInf, δInf, etaInf, eInf, hq, hqWide, hδ, hη, hstage,
    hqInf, hqInfLt, hδInf, hEtaInf, hsourceInf, htargetInf, hInfC, hInvC,
    hdiagInf, happroxInf, hforward, ε, hε, hεlt, hInfMap, hstageMap, hinvConv⟩

end DifferentialGeometry.CheegerGromovCompactness

end

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold Filter
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.CheegerGromovCompactness
open Geometry.Riemannian Geometry.Riemannian.NormalCoordinates Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, SigmaCompactSpace (M k)]
  [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, PseudoEMetricSpace (M k)] [∀ k, IsRiemannianManifold I (M k)]
  [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]

theorem exists_recentered_chart_diagonal_inverse_convergence
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k, IsMetricNorm (I := I) (g k))
    {p : ∀ k, M k} (c : ∀ k, NormalBallChart (I := I) (p k))
    (a : E) {r R : ℝ} (hr : 0 < r)
    (hchart : ∀ k, R ≤ (c k).radius)
    (htranslate : Metric.ball a (8 * r) ⊆ Metric.ball (0 : E) R)
    (hell : ∀ k, (c k).MetricEquivOn (g k) (Metric.ball (0 : E) R))
    {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ContDiffOn ℝ ∞ B (Metric.ball (0 : E) R))
    (hBsymm : ∀ z ∈ Metric.ball (0 : E) R, ∀ v w : E, B z v w = B z w v)
    (hBell : ∀ z ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ B z v v ∧ B z v v ≤ 2 * ‖v‖ ^ 2)
    (hconv : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) R)
      (fun k => (c k).metric (g k)) B) :
    let hr8 : 0 < 8 * r := by positivity
    let hball : ∀ k, Metric.ball a (8 * r) ⊆ Metric.ball (0 : E) (c k).radius :=
      fun k => htranslate.trans (Metric.ball_subset_ball (hchart k))
    let cc := fun k => (c k).recenter a hr8 (hball k)
    ∃ (q : NNReal) (δ : ℝ) (η : NNReal)
        (Φ : ℕ → (E × E) → ℝ → E × E)
        (e : ℕ → OpenPartialHomeomorph (E × E) (E × E))
        (qInf : NNReal) (δInf : ℝ) (etaInf : NNReal)
        (eInf : OpenPartialHomeomorph (E × E) (E × E)),
      0 < q ∧ 6 * (q : ℝ) < r ∧ 0 < δ ∧ η < 1 / 24 ∧
      (∀ k,
        (e k).source = Metric.ball (0 : E × E) q ∧
        (e k : E × E → E × E) = (fun z => (z.1, (Φ k z 1).1)) ∧
        e k 0 = 0 ∧
        Metric.closedBall (0 : E × E) δ ⊆ (e k).target ∧
        ContDiffOn ℝ ∞ (e k : E × E → E × E) (e k).source ∧
        ContDiffOn ℝ ∞ ((e k).symm : E × E → E × E) (e k).target ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q,
          (cc k).pair (e k z) = diagExp (g k) (hEnorm k) ((cc k).tangent z)) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q,
          z.1 ∈ Metric.ball (0 : E) (cc k).radius ∧
          (e k z).1 ∈ Metric.ball (0 : E) (cc k).radius ∧
          (e k z).2 ∈ Metric.ball (0 : E) (cc k).radius) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q, Φ k z 0 = z) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q,
          IsIntegralCurveOn (Φ k z) (fun _ => MetricKoszul.metricSpray ((cc k).metric (g k)))
            (Icc 0 1)) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (0 : ℝ) 1,
          (Φ k z t).1 ∈ Metric.ball (0 : E) r) ∧
        ApproximatesLinearOn ((e k).symm : E × E → E × E)
          ((PhaseFlow.freeDiagCLE (E := E)).symm : (E × E) →L[ℝ] (E × E))
          (e k).target η) ∧
      0 < qInf ∧ qInf < q ∧ 0 < δInf ∧ etaInf < 1 / 24 ∧
      eInf.source = Metric.ball (0 : E × E) qInf ∧
      Metric.closedBall (0 : E × E) δInf ⊆ eInf.target ∧
      ContDiffOn ℝ ∞ (eInf : E × E → E × E) eInf.source ∧
      ContDiffOn ℝ ∞ (eInf.symm : E × E → E × E) eInf.target ∧
      (∀ x ∈ Metric.ball (0 : E) qInf,
        (x, x) ∈ eInf.target ∧ eInf.symm (x, x) = (x, 0)) ∧
      ApproximatesLinearOn (eInf.symm : E × E → E × E)
        ((PhaseFlow.freeDiagCLE (E := E)).symm : (E × E) →L[ℝ] (E × E)) eInf.target etaInf ∧
      MapCInfConvergenceOnCompacts (Metric.ball (0 : E × E) qInf)
        (fun k => (e k : E × E → E × E)) eInf ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < min δ δInf ∧
        eInf.symm '' Metric.closedBall (0 : E × E) ε ⊆ Metric.ball 0 qInf ∧
        (∀ᶠ k in Filter.atTop, MapsTo (e k).symm (Metric.closedBall 0 ε) (Metric.ball 0 qInf)) ∧
        MapCInfConvergenceOnCompacts (Metric.ball (0 : E × E) ε)
          (fun k => ((e k).symm : E × E → E × E)) eInf.symm := by
  intro hr8 hball cc
  have hccconv := NormalBallChart.metric_recenter_convergence g c a hr8 hball hchart
    htranslate hB hconv
  have hccequiv := NormalBallChart.metricEquivOn_recenter g c a hr8 hball htranslate hell
  have hmap : MapsTo (fun z : E => a + z) (Metric.ball (0 : E) (8 * r))
      (Metric.ball (0 : E) R) := by
    intro z hz
    apply htranslate
    simpa only [Metric.mem_ball, dist_zero_right, dist_add_left, dist_self_add_left] using hz
  have hBC : ContDiffOn ℝ ∞ (fun z => B (a + z)) (Metric.ball (0 : E) (8 * r)) :=
    hB.comp (contDiff_const.add contDiff_id).contDiffOn hmap
  exact exists_chart_diagonal_inverse_convergence_of_metric_convergence g hEnorm cc
    hr (by linarith : r < 8 * r) (fun _ => le_rfl) hccequiv
    (fun k => Metric.ball_subset_ball (by change r ≤ (8 * r) / 4; linarith)) hBC
    (fun z hz => hBsymm (a + z) (hmap hz))
    (fun z hz => hBell (a + z) (hmap hz)) hccconv

end DifferentialGeometry.CheegerGromovCompactness

end

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold Filter
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.CheegerGromovCompactness
open Geometry.Riemannian Geometry.Riemannian.NormalCoordinates Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, SigmaCompactSpace (M k)]
  [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, PseudoEMetricSpace (M k)] [∀ k, IsRiemannianManifold I (M k)]
  [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]

theorem exists_recentered_diagonal_inverse_convergence_of_metric_convergence
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k, IsMetricNorm (I := I) (g k))
    {p : ∀ k, M k} (c : ∀ k, NormalBallChart (I := I) (p k))
    (a : E) {r R : ℝ} (hr : 0 < r)
    (hchart : ∀ k, R ≤ (c k).radius)
    (htranslate : Metric.ball a (8 * r) ⊆ Metric.ball (0 : E) R)
    (hell : ∀ k, (c k).MetricEquivOn (g k) (Metric.ball (0 : E) R))
    {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ContDiffOn ℝ ∞ B (Metric.ball (0 : E) R))
    (hconv : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) R)
      (fun k => (c k).metric (g k)) B) :
    let hr8 : 0 < 8 * r := by positivity
    let hball : ∀ k, Metric.ball a (8 * r) ⊆ Metric.ball (0 : E) (c k).radius :=
      fun k => htranslate.trans (Metric.ball_subset_ball (hchart k))
    let cc := fun k => (c k).recenter a hr8 (hball k)
    ∃ (q : NNReal) (δ : ℝ) (η : NNReal)
        (Φ : ℕ → (E × E) → ℝ → E × E)
        (e : ℕ → OpenPartialHomeomorph (E × E) (E × E))
        (qInf : NNReal) (δInf : ℝ) (etaInf : NNReal)
        (eInf : OpenPartialHomeomorph (E × E) (E × E)),
      0 < q ∧ 6 * (q : ℝ) < r ∧ 0 < δ ∧ η < 1 / 24 ∧
      (∀ k,
        (e k).source = Metric.ball (0 : E × E) q ∧
        (e k : E × E → E × E) = (fun z => (z.1, (Φ k z 1).1)) ∧
        e k 0 = 0 ∧
        Metric.closedBall (0 : E × E) δ ⊆ (e k).target ∧
        ContDiffOn ℝ ∞ (e k : E × E → E × E) (e k).source ∧
        ContDiffOn ℝ ∞ ((e k).symm : E × E → E × E) (e k).target ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q,
          (cc k).pair (e k z) = diagExp (g k) (hEnorm k) ((cc k).tangent z)) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q,
          z.1 ∈ Metric.ball (0 : E) (cc k).radius ∧
          (e k z).1 ∈ Metric.ball (0 : E) (cc k).radius ∧
          (e k z).2 ∈ Metric.ball (0 : E) (cc k).radius) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q, Φ k z 0 = z) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q,
          IsIntegralCurveOn (Φ k z) (fun _ => MetricKoszul.metricSpray ((cc k).metric (g k)))
            (Icc 0 1)) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (0 : ℝ) 1,
          (Φ k z t).1 ∈ Metric.ball (0 : E) r) ∧
        ApproximatesLinearOn ((e k).symm : E × E → E × E)
          ((PhaseFlow.freeDiagCLE (E := E)).symm : (E × E) →L[ℝ] (E × E))
          (e k).target η) ∧
      0 < qInf ∧ qInf < q ∧ 0 < δInf ∧ etaInf < 1 / 24 ∧
      eInf.source = Metric.ball (0 : E × E) qInf ∧
      Metric.closedBall (0 : E × E) δInf ⊆ eInf.target ∧
      ContDiffOn ℝ ∞ (eInf : E × E → E × E) eInf.source ∧
      ContDiffOn ℝ ∞ (eInf.symm : E × E → E × E) eInf.target ∧
      (∀ x ∈ Metric.ball (0 : E) qInf,
        (x, x) ∈ eInf.target ∧ eInf.symm (x, x) = (x, 0)) ∧
      ApproximatesLinearOn (eInf.symm : E × E → E × E)
        ((PhaseFlow.freeDiagCLE (E := E)).symm : (E × E) →L[ℝ] (E × E)) eInf.target etaInf ∧
      MapCInfConvergenceOnCompacts (Metric.ball (0 : E × E) qInf)
        (fun k => (e k : E × E → E × E)) eInf ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < min δ δInf ∧
        eInf.symm '' Metric.closedBall (0 : E × E) ε ⊆ Metric.ball 0 qInf ∧
        (∀ᶠ k in Filter.atTop, MapsTo (e k).symm (Metric.closedBall 0 ε) (Metric.ball 0 qInf)) ∧
        MapCInfConvergenceOnCompacts (Metric.ball (0 : E × E) ε)
          (fun k => ((e k).symm : E × E → E × E)) eInf.symm := by
  obtain ⟨hBsymm, hBell⟩ := NormalBallChart.metric_limit_symmetric_and_bounds g c hell hconv
  exact exists_recentered_chart_diagonal_inverse_convergence g hEnorm c a hr hchart htranslate
    hell hB hBsymm hBell hconv

end DifferentialGeometry.CheegerGromovCompactness

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DiagonalInverse/ChartConvergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DiagonalInverse/IntrinsicConvergence.lean ======
section


set_option autoImplicit false

noncomputable section
open Set Bundle Manifold Filter
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, SigmaCompactSpace (M k)]
  [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, PseudoEMetricSpace (M k)] [∀ k, IsRiemannianManifold I (M k)]
  [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]

theorem IntrinsicBallChart.exists_recentered_diagonal_inverse_convergence
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k, IsMetricNorm (I := I) (g k))
    {p : ∀ k, M k} {ρ : ℝ} (hρ : 0 < ρ)
    (c : ∀ k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (p k) ρ)
    {a : E} (ha : a ∈ Metric.ball (0 : E) (ρ / 8))
    (hell : ∀ k z, z ∈ Metric.ball (0 : E) ρ → ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ intrinsicFrameMetric (I := I) (g k) (hEnorm k) (p k) z v v ∧
      intrinsicFrameMetric (I := I) (g k) (hEnorm k) (p k) z v v ≤ 2 * ‖v‖ ^ 2)
    {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ContDiffOn ℝ ∞ B (Metric.ball (0 : E) ρ))
    (hconv : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) ρ)
      (fun k => intrinsicFrameMetric (I := I) (g k) (hEnorm k) (p k)) B) :
    let nc := fun k => (c k).toNormalBallChart (g k) (hEnorm k) (p k) hρ
    let hr8 : 0 < 8 * (ρ / 32) := by positivity
    let hball : ∀ k, Metric.ball a (8 * (ρ / 32)) ⊆ Metric.ball (0 : E) (nc k).radius := by
      intro k z hz
      change dist z 0 < ρ
      have ha' : dist a 0 < ρ / 8 := ha
      have hz' : dist z a < 8 * (ρ / 32) := hz
      have htri := dist_triangle z a 0
      linarith
    let cc := fun k => (nc k).recenter a hr8 (hball k)
    ∃ (q : NNReal) (δ : ℝ) (η : NNReal)
        (Φ : ℕ → (E × E) → ℝ → E × E)
        (e : ℕ → OpenPartialHomeomorph (E × E) (E × E))
        (qInf : NNReal) (δInf : ℝ) (etaInf : NNReal)
        (eInf : OpenPartialHomeomorph (E × E) (E × E)),
      0 < q ∧ 6 * (q : ℝ) < ρ / 32 ∧ 0 < δ ∧ η < 1 / 24 ∧
      (∀ k,
        (e k).source = Metric.ball (0 : E × E) q ∧
        (e k : E × E → E × E) = (fun z => (z.1, (Φ k z 1).1)) ∧
        e k 0 = 0 ∧
        Metric.closedBall (0 : E × E) δ ⊆ (e k).target ∧
        ContDiffOn ℝ ∞ (e k : E × E → E × E) (e k).source ∧
        ContDiffOn ℝ ∞ ((e k).symm : E × E → E × E) (e k).target ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q,
          (cc k).pair (e k z) = diagExp (g k) (hEnorm k) ((cc k).tangent z)) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q,
          z.1 ∈ Metric.ball (0 : E) (cc k).radius ∧
          (e k z).1 ∈ Metric.ball (0 : E) (cc k).radius ∧
          (e k z).2 ∈ Metric.ball (0 : E) (cc k).radius) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q, Φ k z 0 = z) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q,
          IsIntegralCurveOn (Φ k z) (fun _ => MetricKoszul.metricSpray ((cc k).metric (g k)))
            (Icc 0 1)) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (0 : ℝ) 1,
          (Φ k z t).1 ∈ Metric.ball (0 : E) (ρ / 32)) ∧
        ApproximatesLinearOn ((e k).symm : E × E → E × E)
          ((PhaseFlow.freeDiagCLE (E := E)).symm : (E × E) →L[ℝ] (E × E))
          (e k).target η) ∧
      0 < qInf ∧ qInf < q ∧ 0 < δInf ∧ etaInf < 1 / 24 ∧
      eInf.source = Metric.ball (0 : E × E) qInf ∧
      Metric.closedBall (0 : E × E) δInf ⊆ eInf.target ∧
      ContDiffOn ℝ ∞ (eInf : E × E → E × E) eInf.source ∧
      ContDiffOn ℝ ∞ (eInf.symm : E × E → E × E) eInf.target ∧
      (∀ x ∈ Metric.ball (0 : E) qInf,
        (x, x) ∈ eInf.target ∧ eInf.symm (x, x) = (x, 0)) ∧
      ApproximatesLinearOn (eInf.symm : E × E → E × E)
        ((PhaseFlow.freeDiagCLE (E := E)).symm : (E × E) →L[ℝ] (E × E)) eInf.target etaInf ∧
      MapCInfConvergenceOnCompacts (Metric.ball (0 : E × E) qInf)
        (fun k => (e k : E × E → E × E)) eInf ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < min δ δInf ∧
        eInf.symm '' Metric.closedBall (0 : E × E) ε ⊆ Metric.ball 0 qInf ∧
        (∀ᶠ k in Filter.atTop, MapsTo (e k).symm (Metric.closedBall 0 ε) (Metric.ball 0 qInf)) ∧
        MapCInfConvergenceOnCompacts (Metric.ball (0 : E × E) ε)
          (fun k => ((e k).symm : E × E → E × E)) eInf.symm := by
  intro nc hr8 hball cc
  have hnormal : ∀ k, (nc k).MetricEquivOn (g k) (Metric.ball (0 : E) ρ) := by
    intro k
    exact (c k).metricEquivOn_of_intrinsicFrameMetric (g k) (hEnorm k) (p k) hρ (hell k)
  have hnormalConv : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) ρ)
      (fun k => (nc k).metric (g k)) B :=
    hconv.congr Metric.isOpen_ball
      (fun k z hz => (c k).metric_eq_intrinsicFrameMetric (g k) (hEnorm k) (p k) hρ hz)
      (fun _ _ => rfl)
  exact exists_recentered_diagonal_inverse_convergence_of_metric_convergence g hEnorm nc a
    (by positivity : 0 < ρ / 32) (fun _ => le_rfl) (hball 0) hnormal hB hnormalConv

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DiagonalInverse/IntrinsicConvergence.lean ======
