-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/MapConvergence/MovingInputs.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/RecenterConvergence.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/IntrinsicDistance.lean, DifferentialGeometry/Geometry/Exponential/NormalBall/TangentCoordinates.lean, DifferentialGeometry/Geometry/Exponential/NormalBall/DiagonalInverseBranch.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/ReceivingCoordinates.lean, DifferentialGeometry/Geometry/Exponential/DiagonalExponential/FiberComparison.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/NormalCoordinates/RootCompatibility.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/SourceRootCompatibility.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Calculus.MapConvergence.Basic
import Submission.DG.Topology.UniformConvergence
import Submission.DG.Geometry.Exponential.NormalBall.Recenter
import Submission.DG.Analysis.Calculus.MapConvergence.Algebra
import Submission.DG.Analysis.Calculus.MapConvergence.Derivative
import Mathlib.Topology.MetricSpace.Thickening
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Transition.IntrinsicOverlap
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.IntrinsicLipschitz
import Submission.DG.Geometry.Exponential.DiagonalExponential.InverseCoordinates
import Submission.DG.Geometry.Exponential.DiagonalExponential.InverseBranch
import Submission.DG.Analysis.Calculus.MapConvergence.Composition
import Submission.DG.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.Hessian
import Submission.DG.Geometry.Exponential.Intrinsic.Framed.BallChartMetric

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/MapConvergence/MovingInputs.lean ======
section


open Filter Set

namespace DifferentialGeometry.CheegerGromovCompactness

theorem MapCInfConvergenceOnCompacts.eventually_dist_comp_lt
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U K : Set E} {V L : Set F}
    {A : ℕ → F → G} {Ainf : F → G} {B : ℕ → E → F} {Binf : E → F}
    (hA : MapCInfConvergenceOnCompacts V A Ainf)
    (hB : MapCInfConvergenceOnCompacts U B Binf)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hL : IsCompact L) (hLV : L ⊆ V)
    (hAinf : ContinuousOn Ainf L)
    (hmap : ∀ᶠ k in atTop, MapsTo (B k) K L)
    (hmapInf : MapsTo Binf K L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ K, dist (A k (B k x)) (Ainf (Binf x)) < ε := by
  have hAu := tendstoUniformlyOn_of_cPConvergence (hA.cPConvergenceOn hL hLV 0)
  have hBu := tendstoUniformlyOn_of_cPConvergence (hB.cPConvergenceOn hK hKU 0)
  have hcomp := hAu.comp_of_eventually_mapsTo
    (hL.uniformContinuousOn_of_continuous hAinf) hBu hmap hmapInf
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hcomp) ε hε] with k hk x hx
  simpa only [dist_comm] using hk x hx

end DifferentialGeometry.CheegerGromovCompactness
end
-- ====== end DifferentialGeometry/Analysis/Calculus/MapConvergence/MovingInputs.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/RecenterConvergence.lean ======
section


noncomputable section
open Set Filter
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

open DifferentialGeometry.CheegerGromovCompactness

variable {E P H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  {p : ∀ k, M k} (c : ∀ k, NormalBallChart (I := I) (p k))

theorem mapCInfConvergence_inv_of_recenter (a : E) {r : ℝ} (hr : 0 < r)
    (hball : ∀ k, Metric.ball a r ⊆ Metric.ball (0 : E) (c k).radius)
    {U : Set P} {F : ∀ k, P → M k} {PhiInf : P → E}
    (hconv : MapCInfConvergenceOnCompacts U
      (fun k z => ((c k).recenter a hr (hball k)).inv (F k z)) PhiInf) :
    MapCInfConvergenceOnCompacts U (fun k z => (c k).inv (F k z))
      (fun z => a + PhiInf z) := by
  simpa only [recenter_inv, add_neg_cancel_left] using hconv.const_add a

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem mapCInfConvergence_inv_id_of_recenter (a : E) {r : ℝ} (hr : 0 < r)
    (hball : ∀ k, Metric.ball a r ⊆ Metric.ball (0 : E) (c k).radius)
    {U : Set E} {F : ∀ k, E → M k}
    (hconv : MapCInfConvergenceOnCompacts U
      (fun k z => ((c k).recenter a hr (hball k)).inv (F k z)) (fun z => z - a)) :
    MapCInfConvergenceOnCompacts U (fun k z => (c k).inv (F k z)) id := by
  have hid : (fun z : E => a + (z - a)) = id := by
    funext z
    dsimp
    abel
  simpa only [hid] using mapCInfConvergence_inv_of_recenter c a hr hball hconv

theorem mapCInfConvergence_inv_recenter_hom (a : E) {r : ℝ} (hr : 0 < r)
    (hball : ∀ k, Metric.ball a r ⊆ Metric.ball (0 : E) (c k).radius)
    {U : Set P} (hU : IsOpen U) {Phi : ℕ → P → E} {PhiInf : P → E}
    (hconv : MapCInfConvergenceOnCompacts U Phi PhiInf)
    (hmap : ∀ᶠ k in atTop, MapsTo (Phi k) U (Metric.ball (0 : E) r)) :
    MapCInfConvergenceOnCompacts U
      (fun k z => (c k).inv (((c k).recenter a hr (hball k)).hom (Phi k z)))
      (fun z => a + PhiInf z) := by
  apply (hconv.const_add a).congr_eventually hU
  · filter_upwards [hmap] with k hk z hz
    exact (c k).inv_recenter_hom a hr (hball k) (hk hz)
  · exact Set.eqOn_refl _ _

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem eventually_recenter_hom_mem_target (a : E) {r : ℝ} (hr : 0 < r)
    (hball : ∀ k, Metric.ball a r ⊆ Metric.ball (0 : E) (c k).radius)
    {K : Set P} {Phi : ℕ → P → E}
    (hmap : ∀ᶠ k in atTop, MapsTo (Phi k) K (Metric.ball (0 : E) r)) :
    ∀ᶠ k in atTop, ∀ z ∈ K,
      ((c k).recenter a hr (hball k)).hom (Phi k z) ∈ (c k).restrictBall.target ∧
      (c k).inv (((c k).recenter a hr (hball k)).hom (Phi k z)) = a + Phi k z := by
  filter_upwards [hmap] with k hk z hz
  refine ⟨(c k).recenter_restrict_ball_target_subset a hr (hball k) ?_,
    (c k).inv_recenter_hom a hr (hball k) (hk hz)⟩
  exact ((c k).recenter a hr (hball k)).restrictBall.map_source (hk hz)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/RecenterConvergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/IntrinsicDistance.lean ======
section


noncomputable section
open Set Bundle Manifold
open scoped ContDiff Manifold Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem IntrinsicBallChart.lipschitzOnWith_of_metric_bound
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) {R s : ℝ} (c : IntrinsicBallChart (I := I) g hEnorm p R)
    (hsR : s < R) {C : ℝ≥0}
    (hmetric : ∀ z ∈ Metric.ball (0 : E) R, ∀ v : E,
      intrinsicFrameMetric (I := I) g hEnorm p z v v ≤ (C : ℝ) ^ 2 * ‖v‖ ^ 2) :
    LipschitzOnWith C c.hom (Metric.closedBall (0 : E) s) := by
  have hsub : Metric.closedBall (0 : E) s ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hsR
  have hexp := lipschitzOnWith_intrinsicFramedExp_of_metric_bound g hEnorm p
    (r := s) (C := C) (fun z hz v => by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨mul_nonneg C.coe_nonneg (norm_nonneg v), ?_⟩
      simpa only [mul_pow] using hmetric z (hsub hz) v)
  intro x hx y hy
  rw [c.hom_eq (hsub hx), c.hom_eq (hsub hy)]
  exact hexp hx hy

theorem IntrinsicBallChart.riemannianEDist_lt_of_dist_lt
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) {R s r : ℝ} (c : IntrinsicBallChart (I := I) g hEnorm p R)
    (hsR : s < R) {C : ℝ≥0}
    (hmetric : ∀ z ∈ Metric.ball (0 : E) R, ∀ v : E,
      intrinsicFrameMetric (I := I) g hEnorm p z v v ≤ (C : ℝ) ^ 2 * ‖v‖ ^ 2)
    {x y : E} (hx : x ∈ Metric.closedBall 0 s) (hy : y ∈ Metric.closedBall 0 s)
    (hxy : (C : ℝ) * dist x y < r) :
    riemannianEDist I (c.hom x) (c.hom y) < ENNReal.ofReal r := by
  have hh := c.lipschitzOnWith_of_metric_bound g hEnorm p hsR hmetric hx hy
  rw [← IsRiemannianManifold.out (I := I)]
  apply hh.trans_lt
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt
    (mul_nonneg C.coe_nonneg dist_nonneg) hxy) |>.mpr hxy

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Manifold Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

variable {E P H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace P] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, SigmaCompactSpace (M k)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [∀ k, PseudoEMetricSpace (M k)]
  [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, IsRiemannianManifold I (M k)] [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]

theorem IntrinsicBallChart.eventually_riemannianEDist_lt_of_tendstoUniformlyOn
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k, IsMetricNorm (I := I) (M := M k) (g k))
    (p : ∀ k, M k) {R s : ℝ}
    (c : ∀ k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (p k) R)
    (hsR : s < R) {C : ℝ≥0}
    (hmetric : ∀ᶠ k in atTop, ∀ z ∈ Metric.ball (0 : E) R, ∀ v : E,
      intrinsicFrameMetric (I := I) (g k) (hEnorm k) (p k) z v v ≤
        (C : ℝ) ^ 2 * ‖v‖ ^ 2)
    {ι : Type*} [Finite ι] {K : Set P}
    {Phi : ℕ → P → E} {xi : ℕ → P → ι → E} {center : P → E}
    (hPhi : TendstoUniformlyOn Phi center atTop K)
    (hxi : ∀ i, TendstoUniformlyOn (fun k z => xi k z i) center atTop K)
    (hK : IsCompact K) (hcenter : ContinuousOn center K)
    (hmap : MapsTo center K (Metric.ball 0 s)) {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ k in atTop, ∀ z ∈ K, ∀ i,
      riemannianEDist I ((c k).hom (Phi k z)) ((c k).hom (xi k z i)) <
        ENNReal.ofReal eps := by
  obtain ⟨delta, hdelta, hthick⟩ := (hK.image_of_continuousOn hcenter).exists_thickening_subset_open Metric.isOpen_ball (image_subset_iff.mpr hmap)
  let eta := min delta (eps / (2 * ((C : ℝ) + 1)))
  have hden : 0 < 2 * ((C : ℝ) + 1) := by positivity
  have heta : 0 < eta := lt_min hdelta (div_pos heps hden)
  have heta_delta : eta ≤ delta := min_le_left _ _
  have heta_eps : (2 * ((C : ℝ) + 1)) * eta ≤ eps := by
    have hh : eta * (2 * ((C : ℝ) + 1)) ≤ eps :=
      (le_div_iff₀ hden).mp (min_le_right _ _)
    nlinarith
  have hxiall : ∀ᶠ k in atTop, ∀ i, ∀ z ∈ K, dist (center z) (xi k z i) < eta :=
    Filter.eventually_all.mpr fun i => (Metric.tendstoUniformlyOn_iff.mp (hxi i)) eta heta
  filter_upwards [hmetric, (Metric.tendstoUniformlyOn_iff.mp hPhi) eta heta, hxiall]
    with k hk hpk hxk z hz i
  have hPhiBall : Phi k z ∈ Metric.ball (0 : E) s := by
    apply hthick
    rw [Metric.mem_thickening_iff]
    exact ⟨center z, mem_image_of_mem center hz,
      by simpa only [dist_comm] using (hpk z hz).trans_le heta_delta⟩
  have hxiBall : xi k z i ∈ Metric.ball (0 : E) s := by
    apply hthick
    rw [Metric.mem_thickening_iff]
    exact ⟨center z, mem_image_of_mem center hz,
      by simpa only [dist_comm] using (hxk i z hz).trans_le heta_delta⟩
  apply (c k).riemannianEDist_lt_of_dist_lt (g k) (hEnorm k) (p k) hsR hk
    (Metric.ball_subset_closedBall hPhiBall) (Metric.ball_subset_closedBall hxiBall)
  have hdist : dist (Phi k z) (xi k z i) < eta + eta :=
    (dist_triangle (Phi k z) (center z) (xi k z i)).trans_lt
      (add_lt_add (by simpa only [dist_comm] using hpk z hz) (hxk i z hz))
  nlinarith [C.coe_nonneg, dist_nonneg (x := Phi k z) (y := xi k z i)]

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Manifold Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open DifferentialGeometry.CheegerGromovCompactness

variable {E P H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, SigmaCompactSpace (M k)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [∀ k, PseudoEMetricSpace (M k)]
  [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, IsRiemannianManifold I (M k)] [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]

theorem IntrinsicBallChart.eventually_riemannianEDist_lt_of_configuration_convergence
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k, IsMetricNorm (I := I) (M := M k) (g k))
    (p : ∀ k, M k) {R s : ℝ}
    (c : ∀ k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (p k) R)
    (hsR : s < R) {C : ℝ≥0}
    (hmetric : ∀ᶠ k in atTop, ∀ z ∈ Metric.ball (0 : E) R, ∀ v : E,
      intrinsicFrameMetric (I := I) (g k) (hEnorm k) (p k) z v v ≤
        (C : ℝ) ^ 2 * ‖v‖ ^ 2)
    {ι : Type*} [Fintype ι] {U K : Set P}
    {Phi : ℕ → P → E} {configuration : ℕ → P → (ι → ℝ) × (ι → E)}
    {mu : P → ι → ℝ} {center : P → E}
    (hPhi : MapCInfConvergenceOnCompacts U Phi center)
    (hcfg : MapCInfConvergenceOnCompacts U configuration
      (fun z => (mu z, fun _ => center z)))
    (hK : IsCompact K) (hKU : K ⊆ U) (hcenter : ContinuousOn center K)
    (a : E) (hmap : MapsTo (fun z => a + center z) K (Metric.ball 0 s))
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ k in atTop, ∀ z ∈ K, ∀ i,
      riemannianEDist I ((c k).hom (a + Phi k z))
        ((c k).hom (a + (configuration k z).2 i)) < ENNReal.ofReal eps := by
  have hPhiU : TendstoUniformlyOn (fun k z => a + Phi k z)
      (fun z => a + center z) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro delta hdelta
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_of_cPConvergence (hPhi K hK hKU 0))) delta hdelta]
      with k hk z hz
    simpa only [dist_add_left] using hk z hz
  have hxiU : ∀ i, TendstoUniformlyOn
      (fun k z => a + (configuration k z).2 i) (fun z => a + center z) atTop K := by
    intro i
    rw [Metric.tendstoUniformlyOn_iff]
    intro delta hdelta
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_of_cPConvergence (hcfg K hK hKU 0))) delta hdelta]
      with k hk z hz
    rw [dist_add_left]
    have hi : dist (center z) ((configuration k z).2 i) ≤
        dist (fun _ : ι => center z) (configuration k z).2 :=
      dist_le_pi_dist (fun _ : ι => center z) (configuration k z).2 i
    have hp : dist (fun _ : ι => center z) (configuration k z).2 ≤
        dist (mu z, fun _ : ι => center z) (configuration k z) := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    exact (hi.trans hp).trans_lt (hk z hz)
  exact IntrinsicBallChart.eventually_riemannianEDist_lt_of_tendstoUniformlyOn
    g hEnorm p c hsR hmetric hPhiU hxiU hK (continuousOn_const.add hcenter) hmap heps

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/IntrinsicDistance.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/NormalBall/TangentCoordinates.lean ======
section


noncomputable section
open scoped ContDiff Manifold
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

theorem mfderiv_injective {p : M} (c : NormalBallChart (I := I) p)
    {y : M} (hy : y ∈ c.restrictBall.target) :
    Function.Injective (mfderiv 𝓘(ℝ, E) I (fun z : E => c.hom z) (c.inv y)) := by
  have hs : c.inv y ∈ c.restrictBall.source := c.restrictBall.map_target hy
  have hd := PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ c.restrictBall hs
  exact (hd.mfderivToContinuousLinearEquiv (by simp)).injective

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart
end

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

theorem norm_mfderiv_inv_le_of_metric_lower_bound {p : M} (g : SmoothRiemannianMetric I M)
    (c : NormalBallChart (I := I) p) {y : M}
    (hy : y ∈ c.restrictBall.target)
    (hlower : ∀ w : E, (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ c.metric g (c.inv y) w w)
    (v : TangentSpace I y) :
    ‖mfderiv I (modelWithCornersSelf ℝ E) c.inv y v‖ ≤
      2 * Real.sqrt (g.inner y v v) := by
  let w : E := mfderiv I (modelWithCornersSelf ℝ E) c.inv y v
  change ‖w‖ ≤ 2 * Real.sqrt (g.inner y v v)
  have htarg : (⟨y, v⟩ : TangentBundle I M) ∈ c.tangentHome.target := by
    rw [tangentHome_target]
    exact hy
  have hright := c.tangentHome.right_inv htarg
  have hsymm : c.tangentHome.symm (⟨y, v⟩ : TangentBundle I M) = (c.inv y, w) :=
    c.tangentHome_symm_apply hy v
  have hcomp : c.tangentHome (c.inv y, w) =
      (⟨y, v⟩ : TangentBundle I M) := by
    rw [← hsymm]
    exact hright
  have hx : c.inv y ∈ Metric.ball (0 : E) c.radius := by
    exact c.restrictBall.map_target hy
  rw [c.tangentHome_apply (c.inv y, w) hx] at hcomp
  have hmetric : c.metric g (c.inv y) w w = g.inner y v v := by
    have heq := congrArg (fun z : TangentBundle I M => g.inner z.proj z.2 z.2) hcomp
    exact heq
  have hbound := hlower w
  rw [hmetric] at hbound
  have hnonneg : 0 ≤ g.inner y v v := metric_inner_self_nonneg g y v
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  nlinarith [Real.sq_sqrt hnonneg]

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart
end

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold TopologicalSpace
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem tangentHome_trans_pairHome_symm_apply
    {p : M} (c : NormalBallChart (I := I) p)
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    {a b : E} (ha : a ∈ Metric.ball (0 : E) c.radius)
    (hb : b ∈ Metric.ball (0 : E) c.radius)
    (hfst : (e.symm (a, b)).1 = a) :
    (c.tangentHome.symm.trans (e.trans c.pairHome)).symm
        (c.hom a, c.hom b) =
      (⟨c.hom a,
        mfderiv (modelWithCornersSelf ℝ E) I c.hom a
          (e.symm (a, b)).2⟩ : TangentBundle I M) := by
  have htan : (e.symm (a, b)).1 ∈ Metric.ball (0 : E) c.radius := by
    rwa [hfst]
  have hpairs : (a, b) ∈ c.pairHome.source := by
    rw [c.pairHome_source]
    exact ⟨ha, hb⟩
  have heq : c.pairHome.symm (c.hom a, c.hom b) = (a, b) := by
    exact c.pairHome.left_inv hpairs
  have hinner : (e.trans c.pairHome).symm (c.hom a, c.hom b) = e.symm (a, b) := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
    change e.symm (c.pairHome.symm (c.hom a, c.hom b)) = _
    rw [heq]
  have hcomp : (c.tangentHome.symm.trans (e.trans c.pairHome)).symm
      (c.hom a, c.hom b) =
      c.tangentHome (e.symm (a, b)) := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
    change c.tangentHome ((e.trans c.pairHome).symm (c.hom a, c.hom b)) = _
    rw [hinner]
  rw [hcomp, c.tangentHome_apply (e.symm (a, b)) htan]
  change c.tangent (e.symm (a, b)) = _
  unfold NormalBallChart.tangent
  change (⟨c.hom (e.symm (a, b)).1,
      mfderiv (modelWithCornersSelf ℝ E) I c.hom (e.symm (a, b)).1
        (e.symm (a, b)).2⟩ : TangentBundle I M) = _
  rw [hfst]
end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart
end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/NormalBall/TangentCoordinates.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/NormalBall/DiagonalInverseBranch.lean ======
section


noncomputable section
open Set Bundle
open scoped ContDiff Manifold
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

open Exponential

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

def diagonalInverseBranch
    {g : SmoothRiemannianMetric I M}
    {hEnorm : IsMetricNorm (I := I) (M := M) g}
    {p : M} (c : NormalBallChart (I := I) p)
    (e : OpenPartialHomeomorph (E × E) (E × E))
    (hzero : (0 : E × E) ∈ e.source) (hezero : e 0 = 0)
    (hinv : ContDiffOn ℝ ∞ (e.symm : E × E → E × E) e.target)
    (hdiag : ∀ z ∈ e.source, c.pair (e z) = diagExp (I := I) g hEnorm (c.tangent z)) :
    DiagonalInverseBranch (I := I) g hEnorm p := by
  let A := c.tangentHome
  let P := c.pairHome
  let D := A.symm.trans (e.trans P)
  let u0 : TangentBundle I M := ⟨p, 0⟩
  have hz : (0 : E) ∈ Metric.ball 0 c.radius := Metric.mem_ball_self c.radius_pos
  have hAsource : (0 : E × E) ∈ A.source := by
    rw [tangentHome_source]
    exact hz
  have hAzero : A 0 = u0 := by
    rw [tangentHome_apply c 0 hz]
    exact c.tangent_zero
  have hPsource : (0 : E × E) ∈ P.source := by
    rw [pairHome_source]
    exact ⟨hz, hz⟩
  refine { hom := D, zero_mem := ?_, hom_eq := ?_, inv_contMDiffOn := ?_ }
  · change u0 ∈ A.target ∩ A.symm ⁻¹' (e.trans P).source
    have hAtarget : u0 ∈ A.target := hAzero ▸ A.map_source hAsource
    have hAinv : A.symm u0 = 0 := by rw [← hAzero]; exact A.left_inv hAsource
    refine ⟨hAtarget, ?_⟩
    change A.symm u0 ∈ e.source ∩ e ⁻¹' P.source
    rw [hAinv]
    exact ⟨hzero, by change e 0 ∈ P.source; rw [hezero]; exact hPsource⟩
  · intro u hu
    change u ∈ A.target ∩ A.symm ⁻¹' (e.source ∩ e ⁻¹' P.source) at hu
    have hzA := A.map_target hu.1
    have htan : c.tangent (A.symm u) = u := by
      rw [← c.tangentHome_apply (A.symm u) (by
        simpa only [A, tangentHome_source, mem_preimage] using hzA)]
      exact A.right_inv hu.1
    change c.pair (e (A.symm u)) = diagExp (I := I) g hEnorm u
    rw [hdiag (A.symm u) hu.2.1, htan]
  · let B := e.trans P
    have heInv : ContMDiffOn 𝓘(ℝ, E × E) 𝓘(ℝ, E × E) ∞ e.symm e.target :=
      hinv.contMDiffOn
    have hBInv : ContMDiffOn (I.prod I) 𝓘(ℝ, E × E) ∞ B.symm B.target := by
      change ContMDiffOn (I.prod I) 𝓘(ℝ, E × E) ∞
        ((e.symm : E × E → E × E) ∘ (P.symm : M × M → E × E))
        (P.target ∩ (P.symm : M × M → E × E) ⁻¹' e.target)
      exact heInv.comp' c.pairHome_symm_contMDiffOn
    change ContMDiffOn (I.prod I) I.tangent ∞
      ((A : E × E → TangentBundle I M) ∘ (B.symm : M × M → E × E))
      (B.target ∩ (B.symm : M × M → E × E) ⁻¹' A.source)
    exact c.tangentHome_contMDiffOn.comp' hBInv

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart
end

noncomputable section
open Set Bundle
open scoped ContDiff Manifold
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

open Exponential

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm (I := I) (M := M) g}
  {p : M} (c : NormalBallChart (I := I) p)
  (e : OpenPartialHomeomorph (E × E) (E × E))
  (hzero : (0 : E × E) ∈ e.source) (hezero : e 0 = 0)
  (hinv : ContDiffOn ℝ ∞ (e.symm : E × E → E × E) e.target)
  (hdiag : ∀ z ∈ e.source, c.pair (e z) = diagExp (I := I) g hEnorm (c.tangent z))

theorem diagonalInverseBranch_mem_source_iff {y : M} (v : TangentSpace I y)
    (hy : y ∈ c.restrictBall.target) :
    (⟨y, v⟩ : TangentBundle I M) ∈
        (c.diagonalInverseBranch e hzero hezero hinv hdiag).hom.source ↔
      (c.inv y, mfderiv I 𝓘(ℝ, E) c.inv y v) ∈ e.source ∧
      e (c.inv y, mfderiv I 𝓘(ℝ, E) c.inv y v) ∈ c.pairHome.source := by
  change (⟨y, v⟩ : TangentBundle I M) ∈ c.tangentHome.target ∩
    c.tangentHome.symm ⁻¹' (e.source ∩ e ⁻¹' c.pairHome.source) ↔ _
  have hyt : (⟨y, v⟩ : TangentBundle I M) ∈ c.tangentHome.target := by
    rw [tangentHome_target]
    exact hy
  simp only [mem_inter_iff, mem_preimage, hyt, true_and,
    c.tangentHome_symm_apply hy v]
  rfl

theorem diagonalInverseBranch_fiber_ball_subset
    {q r C : ℝ} (hC : 0 < C) (hrq : C * r ≤ q)
    (hsource : Metric.ball (0 : E × E) q ⊆ e.source)
    (hfence : MapsTo e (Metric.ball (0 : E × E) q) c.pairHome.source)
    {y : M} (hy : y ∈ c.restrictBall.target) (hyq : ‖c.inv y‖ < q)
    (hread : ∀ v : TangentSpace I y,
      ‖(tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) (c.inv y) (mfderiv I 𝓘(ℝ, E) c.inv y v))‖ ≤ C * Real.sqrt (g.inner y v v)) :
    ∀ v : TangentSpace I y, Real.sqrt (g.inner y v v) < r →
      (⟨y, v⟩ : TangentBundle I M) ∈
        (c.diagonalInverseBranch e hzero hezero hinv hdiag).hom.source := by
  intro v hv
  apply (c.diagonalInverseBranch_mem_source_iff e hzero hezero hinv hdiag v hy).2
  have hnorm : ‖(tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) (c.inv y) (mfderiv I 𝓘(ℝ, E) c.inv y v))‖ < q :=
    (hread v).trans_lt ((mul_lt_mul_of_pos_left hv hC).trans_le hrq)
  have hpair : (c.inv y, tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) (c.inv y)
      (mfderiv I 𝓘(ℝ, E) c.inv y v)) ∈ Metric.ball (0 : E × E) q := by
    simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨hyq, hnorm⟩
  exact ⟨hsource hpair, hfence hpair⟩

theorem diagonalInverseBranch_fiber_ball_subset_of_metric_lower_bound
    {q : ℝ}
    (hsource : Metric.ball (0 : E × E) q ⊆ e.source)
    (hfence : MapsTo e (Metric.ball (0 : E × E) q) c.pairHome.source)
    {y : M} (hy : y ∈ c.restrictBall.target) (hyq : ‖c.inv y‖ < q)
    (hlower : ∀ w : E, (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ c.metric g (c.inv y) w w) :
    ∀ v : TangentSpace I y, Real.sqrt (g.inner y v v) < q / 2 →
      (⟨y, v⟩ : TangentBundle I M) ∈
        (c.diagonalInverseBranch e hzero hezero hinv hdiag).hom.source := by
  apply c.diagonalInverseBranch_fiber_ball_subset e hzero hezero hinv hdiag
    (by norm_num : (0 : ℝ) < 2) (by linarith : 2 * (q / 2) ≤ q)
    hsource hfence hy hyq
  intro v
  exact c.norm_mfderiv_inv_le_of_metric_lower_bound g hy hlower v

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart
end

noncomputable section
open Set Bundle
open scoped ContDiff Manifold
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

open Exponential

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

variable {g : SmoothRiemannianMetric I M}
  {hEnorm : IsMetricNorm (I := I) (M := M) g}
  {p : M} (c : NormalBallChart (I := I) p)
  (e : OpenPartialHomeomorph (E × E) (E × E))
  (hdiag : ∀ z ∈ e.source, c.pair (e z) = diagExp (I := I) g hEnorm (c.tangent z))
  (hfence : ∀ z ∈ e.source,
    z.1 ∈ Metric.ball (0 : E) c.radius ∧
    (e z).1 ∈ Metric.ball (0 : E) c.radius ∧ (e z).2 ∈ Metric.ball (0 : E) c.radius)

include hdiag hfence in
theorem diagonal_inverse_fst {z : E × E} (hz : z ∈ e.target) :
    (e.symm z).1 = z.1 := by
  have hsrc := e.map_target hz
  have hd := congrArg Prod.fst (hdiag (e.symm z) hsrc)
  have hf := hfence (e.symm z) hsrc
  have hid : c.hom (e (e.symm z)).1 = c.hom (e.symm z).1 := hd
  have hfst := c.hom.injOn (c.ball_subset hf.2.1) (c.ball_subset hf.1) hid
  simpa only [e.right_inv hz] using hfst.symm

include hdiag hfence in
theorem diagonal_inverse_norm_lt {z : E × E} (hz : z ∈ e.target)
    {q : ℝ} (hmem : e.symm z ∈ Metric.ball (0 : E × E) q) : ‖z.1‖ < q := by
  have hfst := c.diagonal_inverse_fst e hdiag hfence hz
  have hnorm : ‖(e.symm z).1‖ < q := by
    exact lt_of_le_of_lt (norm_fst_le (e.symm z)) (by simpa only [Metric.mem_ball, dist_zero_right] using hmem)
  simpa only [hfst] using hnorm

include hfence in
theorem diagonalInverseBranch_inv_apply
    (hzero : (0 : E × E) ∈ e.source) (hezero : e 0 = 0)
    (hinv : ContDiffOn ℝ ∞ (e.symm : E × E → E × E) e.target)
    {a b : E} (ha : a ∈ Metric.ball (0 : E) c.radius)
    (hb : b ∈ Metric.ball (0 : E) c.radius) (hab : (a, b) ∈ e.target) :
    (c.diagonalInverseBranch e hzero hezero hinv hdiag).inv (c.hom a, c.hom b) =
      (⟨c.hom a, mfderiv (modelWithCornersSelf ℝ E) I c.hom a
        (e.symm (a, b)).2⟩ : TangentBundle I M) := by
  exact c.tangentHome_trans_pairHome_symm_apply ha hb
    (c.diagonal_inverse_fst e hdiag hfence hab)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart
end

noncomputable section
open Set Bundle
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

open Exponential

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

variable {g : SmoothRiemannianMetric I M}
  {hEnorm : IsMetricNorm (I := I) (M := M) g} {p : M}

theorem mem_recenter_target_of_inverse_pair_mem
    (c : NormalBallChart (I := I) p) (a : E) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball a r ⊆ Metric.ball (0 : E) c.radius)
    (e : OpenPartialHomeomorph (E × E) (E × E))
    (hdiag : ∀ z ∈ e.source,
      (c.recenter a hr hball).pair (e z) = diagExp (I := I) g hEnorm
        ((c.recenter a hr hball).tangent z))
    (hfence : ∀ z ∈ e.source,
      z.1 ∈ Metric.ball (0 : E) (c.recenter a hr hball).radius ∧
      (e z).1 ∈ Metric.ball (0 : E) (c.recenter a hr hball).radius ∧
      (e z).2 ∈ Metric.ball (0 : E) (c.recenter a hr hball).radius)
    {y : M} (hy : y ∈ c.hom.target) {ξ : E}
    (hpair : ((c.recenter a hr hball).inv y, ξ) ∈ e.target) :
    y ∈ (c.recenter a hr hball).restrictBall.target := by
  have hcoord := (hfence (e.symm ((c.recenter a hr hball).inv y, ξ))
    (e.map_target hpair)).1
  rw [(c.recenter a hr hball).diagonal_inverse_fst e hdiag hfence hpair] at hcoord
  exact (c.recenter_apply_inv_of_mem_target a hr hball hy hcoord rfl).2.2

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart
end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/NormalBall/DiagonalInverseBranch.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/ReceivingCoordinates.lean ======
section


noncomputable section
open Bundle Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

variable {E P H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, SigmaCompactSpace (M k)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [∀ k, PseudoEMetricSpace (M k)]
  [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, IsRiemannianManifold I (M k)] [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]

theorem IntrinsicBallChart.eventually_mem_target_and_dist_inv_lt
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k (x : M k) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g k).inner x v v)))
    (p q : ∀ k, M k) {rho s : ℝ} (hrho : 0 < rho) (hs : s < rho / 2)
    (c : ∀ k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (p k) rho)
    (d : ∀ k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (q k) rho)
    (hnear : ∀ᶠ k in atTop, edist (p k) (q k) < ENNReal.ofReal (rho / 4))
    {J : E → E}
    (hJ : CheegerGromovCompactness.MapCInfConvergenceOnCompacts
      (Metric.ball (0 : E) (rho / 2))
      (fun k => ((c k).toNormalBallChart (g k) (hEnorm k) (p k) hrho).transition
        ((d k).toNormalBallChart (g k) (hEnorm k) (q k) hrho)) J)
    (hJc : ContinuousOn J (Metric.ball (0 : E) (rho / 2)))
    {U K : Set P} {Phi : ℕ → P → E} {PhiInf : P → E}
    (hPhi : CheegerGromovCompactness.MapCInfConvergenceOnCompacts U Phi PhiInf)
    (hK : IsCompact K) (hKU : K ⊆ U) (hPhiInf : ContinuousOn PhiInf K)
    (hmap : MapsTo PhiInf K (Metric.ball 0 s)) {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ k in atTop, ∀ z ∈ K,
      (c k).hom (Phi k z) ∈
        ((d k).toNormalBallChart (g k) (hEnorm k) (q k) hrho).restrictBall.target ∧
      dist ((d k).hom.symm ((c k).hom (Phi k z))) (J (PhiInf z)) < eps := by
  have hL : IsCompact (Metric.closedBall (0 : E) s) := isCompact_closedBall 0 s
  have hLV : Metric.closedBall (0 : E) s ⊆ Metric.ball 0 (rho / 2) :=
    Metric.closedBall_subset_ball hs
  have hPhiMap := hPhi.eventually_mapsTo hK hKU hPhiInf Metric.isOpen_ball hmap
  have hcomp := hJ.eventually_dist_comp_lt hPhi hK hKU hL hLV (hJc.mono hLV)
    (hPhiMap.mono fun _ hk => hk.mono_right Metric.ball_subset_closedBall)
    (hmap.mono_right Metric.ball_subset_closedBall) heps
  filter_upwards [hnear, hPhiMap, hcomp] with k hk hmk hck z hz
  refine ⟨?_, hck z hz⟩
  have hov := (c k).overlap_on_ball_of_edist_add_le
    (g k) (hEnorm k) (p k) (q k) (d k) hrho hrho
    (s := rho / 2) (by linarith) (show
      edist (p k) (q k) + ENNReal.ofReal (rho / 2) ≤ ENNReal.ofReal rho from by
      calc
        edist (p k) (q k) + ENNReal.ofReal (rho / 2) ≤
            ENNReal.ofReal (rho / 4) + ENNReal.ofReal (rho / 2) := add_le_add hk.le le_rfl
        _ = ENNReal.ofReal (rho / 4 + rho / 2) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
        _ ≤ ENNReal.ofReal rho := ENNReal.ofReal_le_ofReal (by linarith))
  exact (hov (Phi k z) (hLV (Metric.ball_subset_closedBall (hmk hz)))).2

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section
open Bundle Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

variable {E P H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, SigmaCompactSpace (M k)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [∀ k, PseudoEMetricSpace (M k)]
  [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, IsRiemannianManifold I (M k)] [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]

private theorem IntrinsicBallChart.tendstoUniformlyOn_recenter_inv_comp
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k (x : M k) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g k).inner x v v)))
    (p q : ∀ k, M k) {rho s : ℝ} (hrho : 0 < rho) (hs : s < rho / 2)
    (c : ∀ k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (p k) rho)
    (d : ∀ k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (q k) rho)
    (hnear : ∀ᶠ k in atTop, edist (p k) (q k) < ENNReal.ofReal (rho / 4))
    {J : E → E}
    (hJ : CheegerGromovCompactness.MapCInfConvergenceOnCompacts
      (Metric.ball (0 : E) (rho / 2))
      (fun k => ((c k).toNormalBallChart (g k) (hEnorm k) (p k) hrho).transition
        ((d k).toNormalBallChart (g k) (hEnorm k) (q k) hrho)) J)
    (hJc : ContinuousOn J (Metric.ball (0 : E) (rho / 2)))
    {U K : Set P} {Phi : ℕ → P → E} {PhiInf : P → E}
    (hPhi : CheegerGromovCompactness.MapCInfConvergenceOnCompacts U Phi PhiInf)
    (hK : IsCompact K) (hKU : K ⊆ U) (hPhiInf : ContinuousOn PhiInf K)
    (hmap : MapsTo PhiInf K (Metric.ball 0 s))
    (a : E) {r : ℝ} (hr : 0 < r)
    (hball : ∀ k, Metric.ball a r ⊆ Metric.ball (0 : E)
      ((d k).toNormalBallChart (g k) (hEnorm k) (q k) hrho).radius) :
    TendstoUniformlyOn
      (fun k z => (((d k).toNormalBallChart (g k) (hEnorm k) (q k) hrho).recenter
        a hr (hball k)).inv ((c k).hom (Phi k z)))
      (fun z => J (PhiInf z) - a) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro eps heps
  filter_upwards [IntrinsicBallChart.eventually_mem_target_and_dist_inv_lt
    g hEnorm p q hrho hs c d hnear hJ hJc hPhi hK hKU hPhiInf hmap heps] with k hk z hz
  change dist (J (PhiInf z) - a) (-a + (d k).hom.symm ((c k).hom (Phi k z))) < eps
  rw [add_comm (-a), ← sub_eq_add_neg, dist_sub_right, dist_comm]
  exact (hk z hz).2

theorem IntrinsicBallChart.eventually_recenter_inv_pairs_mem_ball
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k (x : M k) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g k).inner x v v)))
    (p q : ∀ k, M k) {rho s : ℝ} (hrho : 0 < rho) (hs : s < rho / 2)
    (c : ∀ k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (p k) rho)
    (d : ∀ k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (q k) rho)
    (hnear : ∀ᶠ k in atTop, edist (p k) (q k) < ENNReal.ofReal (rho / 4))
    {J : E → E}
    (hJ : CheegerGromovCompactness.MapCInfConvergenceOnCompacts
      (Metric.ball (0 : E) (rho / 2))
      (fun k => ((c k).toNormalBallChart (g k) (hEnorm k) (p k) hrho).transition
        ((d k).toNormalBallChart (g k) (hEnorm k) (q k) hrho)) J)
    (hJc : ContinuousOn J (Metric.ball (0 : E) (rho / 2)))
    {U K : Set P} {Phi : ℕ → P → E} {PhiInf : P → E}
    (hPhi : CheegerGromovCompactness.MapCInfConvergenceOnCompacts U Phi PhiInf)
    (hK : IsCompact K) (hKU : K ⊆ U) (hPhiInf : ContinuousOn PhiInf K)
    (hmap : MapsTo PhiInf K (Metric.ball 0 s))
    (a : E) {r : ℝ} (hr : 0 < r)
    (hball : ∀ k, Metric.ball a r ⊆ Metric.ball (0 : E)
      ((d k).toNormalBallChart (g k) (hEnorm k) (q k) hrho).radius)
    {ι : Type*} [Fintype ι] {V : Set E}
    (weights : E → ι → ℝ) (xi : ℕ → E → ι → E)
    (hconfiguration : CheegerGromovCompactness.MapCInfConvergenceOnCompacts V
      (fun k z => (weights z, xi k z)) (fun z => (weights z, fun _ => z - a)))
    (B : P → E) (hB : EqOn (fun z => J (PhiInf z)) B K)
    (hBV : MapsTo B K V) {eps : ℝ}
    (hcenter : MapsTo (fun z => B z - a) K (Metric.ball 0 eps)) :
    ∀ᶠ k in atTop, ∀ z ∈ K,
      (c k).hom (Phi k z) ∈
        ((d k).toNormalBallChart (g k) (hEnorm k) (q k) hrho).restrictBall.target ∧
      ∀ i, ((((d k).toNormalBallChart (g k) (hEnorm k) (q k) hrho).recenter
        a hr (hball k)).inv ((c k).hom (Phi k z)), xi k (B z) i) ∈
        Metric.ball (0 : E × E) eps := by
  have hPhiV : MapsTo PhiInf K (Metric.ball 0 (rho / 2)) :=
    hmap.mono_right (Metric.ball_subset_ball hs.le)
  have hBc : ContinuousOn B K := (hJc.comp hPhiInf hPhiV).congr hB.symm
  have hX := (IntrinsicBallChart.tendstoUniformlyOn_recenter_inv_comp
    g hEnorm p q hrho hs c d hnear hJ hJc hPhi hK hKU hPhiInf hmap a hr hball).congr_right
      (show EqOn (fun z => J (PhiInf z) - a) (fun z => B z - a) K from
        fun z hz => congrArg (fun y => y - a) (hB hz))
  have hL := hK.image_of_continuousOn hBc
  have htu := CheegerGromovCompactness.tendstoUniformlyOn_of_cPConvergence
    (hconfiguration.cPConvergenceOn hL (image_subset_iff.mpr hBV) 0)
  have hsnd := uniformContinuous_snd.comp_tendstoUniformlyOn htu
  have hxi : TendstoUniformlyOn (fun k z => xi k (B z))
      (fun z _ => B z - a) atTop K :=
    (hsnd.comp B).mono (fun z hz => ⟨z, hz, rfl⟩)
  have hpairs := hX.eventually_forall_pair_mem_ball_of_isCompact hxi hK
    (hBc.sub continuousOn_const) hcenter
  have htarget := IntrinsicBallChart.eventually_mem_target_and_dist_inv_lt
    g hEnorm p q hrho hs c d hnear hJ hJc hPhi hK hKU hPhiInf hmap zero_lt_one
  filter_upwards [hpairs, htarget] with k hk htk z hz
  exact ⟨(htk z hz).1, hk z hz⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/ReceivingCoordinates.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/DiagonalExponential/FiberComparison.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

namespace DiagonalInverseBranch

theorem inv_is_min_of_fiber_ball_subset
    {g : SmoothRiemannianMetric I M}
    {hEnorm : IsMetricNorm (I := I) (M := M) g}
    {p y pt : M} (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {r : ℝ} (hd : riemannianEDist I y pt < ENNReal.ofReal r)
    (hsource : ∀ v : TangentSpace I y, Real.sqrt (g.inner y v v) < r →
      (⟨y, v⟩ : TangentBundle I M) ∈ B.hom.source) :
    ∃ v : TangentSpace I y,
      (y, pt) ∈ B.dom ∧
      B.inv (y, pt) = (⟨y, v⟩ : TangentBundle I M) ∧
      expMapIntrinsic (I := I) g hEnorm y v = pt ∧
      Real.sqrt (g.inner y v v) = (riemannianEDist I y pt).toReal := by
  have hfin := ne_of_lt (hd.trans ENNReal.ofReal_lt_top)
  obtain ⟨v, hexp, hlen⟩ :=
    hopf_rinow_expMapIntrinsic_surjective_minimizing_of_ne_top g hEnorm y pt hfin
  have hv : Real.sqrt (g.inner y v v) < r := by
    rw [hlen]
    exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).mp hd
  have hvsrc := hsource v hv
  have hmap : B.hom (⟨y, v⟩ : TangentBundle I M) = (y, pt) := by
    exact (B.hom_eq hvsrc).trans (by simp only [diagExp_apply, hexp])
  exact ⟨v, hmap ▸ B.hom.map_source hvsrc, B.inv_eq_of_exp hvsrc hexp, hexp, hlen⟩

theorem inv_eq_of_fiber_ball_subset
    {g : SmoothRiemannianMetric I M}
    {hEnorm : IsMetricNorm (I := I) (M := M) g}
    {p₁ p₂ y pt : M}
    (B₁ : DiagonalInverseBranch (I := I) g hEnorm p₁)
    (B₂ : DiagonalInverseBranch (I := I) g hEnorm p₂)
    {r : ℝ} (hd : riemannianEDist I y pt < ENNReal.ofReal r)
    (hsource₁ : ∀ v : TangentSpace I y, Real.sqrt (g.inner y v v) < r →
      (⟨y, v⟩ : TangentBundle I M) ∈ B₁.hom.source)
    (hsource₂ : ∀ v : TangentSpace I y, Real.sqrt (g.inner y v v) < r →
      (⟨y, v⟩ : TangentBundle I M) ∈ B₂.hom.source) :
    B₁.inv (y, pt) = B₂.inv (y, pt) := by
  obtain ⟨v, _, hv₁, hexp, hlen⟩ := B₁.inv_is_min_of_fiber_ball_subset hd hsource₁
  have hfin := ne_of_lt (hd.trans ENNReal.ofReal_lt_top)
  have hv₂ := B₂.inv_eq_of_exp (hsource₂ v (by
    rw [hlen]
    exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).mp hd)) hexp
  exact hv₁.trans hv₂.symm

end DiagonalInverseBranch
end Exponential
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/DiagonalExponential/FiberComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/NormalCoordinates/RootCompatibility.lean ======
section


noncomputable section
open scoped BigOperators ContDiff Manifold

namespace DifferentialGeometry.CheegerGromovCompactness

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup G] [Module ℝ G] {ι : Type*} [Fintype ι]

theorem invVelocitySum_eq_zero_of_linearMap_eq
    (e e' : OpenPartialHomeomorph (E × E) (E × E))
    (μ : ι → ℝ) (ξ ξ' : ι → E) (z z' : E)
    (L L' : E →ₗ[ℝ] G) (hL : Function.Injective L)
    (htransport : ∀ i, μ i ≠ 0 →
      L (e.symm (z, ξ i)).2 = L' (e'.symm (z', ξ' i)).2)
    (hroot : invVelocitySum e' μ ξ' z' = 0) :
    invVelocitySum e μ ξ z = 0 := by
  apply hL
  rw [map_zero]
  have hsum : L (invVelocitySum e μ ξ z) = L' (invVelocitySum e' μ ξ' z') := by
    simp only [invVelocitySum, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : μ i = 0
    · simp only [hi, zero_smul]
    · rw [htransport i hi]
  rw [hsum, hroot, map_zero]

end DifferentialGeometry.CheegerGromovCompactness
end

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Exponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem invVelocitySum_eq_zero_of_fiber_ball_subset
    {g : SmoothRiemannianMetric I M}
    {hEnorm : IsMetricNorm (I := I) (M := M) g}
    {p₁ p₂ y : M}
    (B₁ : DiagonalInverseBranch (I := I) g hEnorm p₁)
    (B₂ : DiagonalInverseBranch (I := I) g hEnorm p₂)
    (e₁ e₂ : OpenPartialHomeomorph (E × E) (E × E))
    {ι : Type*} [Fintype ι] (μ : ι → ℝ) (points : ι → M)
    (ξ₁ ξ₂ : ι → E) (z₁ z₂ : E)
    (L₁ L₂ : E →ₗ[ℝ] TangentSpace I y) (hL₁ : Function.Injective L₁)
    {r : ℝ}
    (hd : ∀ i, μ i ≠ 0 → riemannianEDist I y (points i) < ENNReal.ofReal r)
    (hsource₁ : ∀ v : TangentSpace I y, Real.sqrt (g.inner y v v) < r →
      (⟨y, v⟩ : TangentBundle I M) ∈ B₁.hom.source)
    (hsource₂ : ∀ v : TangentSpace I y, Real.sqrt (g.inner y v v) < r →
      (⟨y, v⟩ : TangentBundle I M) ∈ B₂.hom.source)
    (hcoords₁ : ∀ i, μ i ≠ 0 →
      B₁.inv (y, points i) = (⟨y, L₁ (e₁.symm (z₁, ξ₁ i)).2⟩ : TangentBundle I M))
    (hcoords₂ : ∀ i, μ i ≠ 0 →
      B₂.inv (y, points i) = (⟨y, L₂ (e₂.symm (z₂, ξ₂ i)).2⟩ : TangentBundle I M))
    (hroot : CheegerGromovCompactness.invVelocitySum e₂ μ ξ₂ z₂ = 0) :
    CheegerGromovCompactness.invVelocitySum e₁ μ ξ₁ z₁ = 0 := by
  apply CheegerGromovCompactness.invVelocitySum_eq_zero_of_linearMap_eq
    e₁ e₂ μ ξ₁ ξ₂ z₁ z₂ L₁ L₂ hL₁ _ hroot
  intro i hi
  have heq := B₁.inv_eq_of_fiber_ball_subset B₂ (hd i hi) hsource₁ hsource₂
  rw [hcoords₁ i hi, hcoords₂ i hi] at heq
  exact congrArg (fun t : TangentBundle I M => (t.snd : E)) heq

end Exponential
end Riemannian
end Geometry
end DifferentialGeometry
end

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Exponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem source_eq_of_invVelocity_root_of_fiber_ball_subset
    {g : SmoothRiemannianMetric I M}
    {hEnorm : IsMetricNorm (I := I) (M := M) g}
    {p₁ p₂ : M}
    (B₁ : DiagonalInverseBranch (I := I) g hEnorm p₁)
    (B₂ : DiagonalInverseBranch (I := I) g hEnorm p₂)
    (c : NormalCoordinates.NormalBallChart (I := I) p₁)
    (d : NormalCoordinates.NormalBallChart (I := I) p₂)
    (e₁ e₂ : OpenPartialHomeomorph (E × E) (E × E))
    {ι : Type*} [Fintype ι] (μ : ι → ℝ) (points : ι → M)
    (ξ₁ ξ₂ : ι → E) {u v z : E} {r rTube : ℝ}
    (hy : d.hom v ∈ c.restrictBall.target)
    (hclose : dist (c.inv (d.hom v)) z < rTube)
    (hunique : ∀ w, dist w z < rTube →
      CheegerGromovCompactness.invVelocitySum e₁ μ ξ₁ w = 0 → w = u)
    (hd : ∀ i, μ i ≠ 0 → riemannianEDist I (d.hom v) (points i) < ENNReal.ofReal r)
    (hsource₁ : ∀ w : TangentSpace I (d.hom v),
      Real.sqrt (g.inner (d.hom v) w w) < r →
      (⟨d.hom v, w⟩ : TangentBundle I M) ∈ B₁.hom.source)
    (hsource₂ : ∀ w : TangentSpace I (d.hom v),
      Real.sqrt (g.inner (d.hom v) w w) < r →
      (⟨d.hom v, w⟩ : TangentBundle I M) ∈ B₂.hom.source)
    (hcoords₁ : ∀ i, μ i ≠ 0 →
      B₁.inv (d.hom v, points i) = (⟨d.hom v,
        (mfderiv 𝓘(ℝ, E) I (fun w : E => c.hom w) (c.inv (d.hom v)))
          (e₁.symm (c.inv (d.hom v), ξ₁ i)).2⟩ : TangentBundle I M))
    (hcoords₂ : ∀ i, μ i ≠ 0 →
      B₂.inv (d.hom v, points i) = (⟨d.hom v,
        (mfderiv 𝓘(ℝ, E) I (fun w : E => d.hom w) v)
          (e₂.symm (v, ξ₂ i)).2⟩ : TangentBundle I M))
    (hroot : CheegerGromovCompactness.invVelocitySum e₂ μ ξ₂ v = 0) :
    c.hom u = d.hom v := by
  have hzero := invVelocitySum_eq_zero_of_fiber_ball_subset (y := d.hom v) B₁ B₂ e₁ e₂ μ points
    ξ₁ ξ₂ (c.inv (d.hom v)) v
    (mfderiv 𝓘(ℝ, E) I (fun w : E => c.hom w) (c.inv (d.hom v))).toLinearMap
    (mfderiv 𝓘(ℝ, E) I (fun w : E => d.hom w) v).toLinearMap
    (NormalCoordinates.NormalBallChart.mfderiv_injective c hy)
    hd hsource₁ hsource₂ hcoords₁ hcoords₂ hroot
  have heq := hunique (c.inv (d.hom v)) hclose hzero
  rw [← heq]
  exact c.restrictBall.right_inv hy

end Exponential
end Riemannian
end Geometry
end DifferentialGeometry
end

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Exponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem source_eq_of_chart_invVelocity_roots
    {g : SmoothRiemannianMetric I M}
    {hEnorm : IsMetricNorm (I := I) (M := M) g}
    {p₁ p₂ : M} (c : NormalCoordinates.NormalBallChart (I := I) p₁)
    (d : NormalCoordinates.NormalBallChart (I := I) p₂)
    (e₁ e₂ : OpenPartialHomeomorph (E × E) (E × E))
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hsource₁ : e₁.source = Metric.ball (0 : E × E) q₁)
    (hsource₂ : e₂.source = Metric.ball (0 : E × E) q₂)
    (hzero₁ : e₁ 0 = 0) (hzero₂ : e₂ 0 = 0)
    (hinv₁ : ContDiffOn ℝ ∞ (e₁.symm : E × E → E × E) e₁.target)
    (hinv₂ : ContDiffOn ℝ ∞ (e₂.symm : E × E → E × E) e₂.target)
    (hdiag₁ : ∀ z ∈ e₁.source, c.pair (e₁ z) = diagExp g hEnorm (c.tangent z))
    (hdiag₂ : ∀ z ∈ e₂.source, d.pair (e₂ z) = diagExp g hEnorm (d.tangent z))
    (hfence₁ : ∀ z ∈ e₁.source,
      z.1 ∈ Metric.ball (0 : E) c.radius ∧
      (e₁ z).1 ∈ Metric.ball (0 : E) c.radius ∧ (e₁ z).2 ∈ Metric.ball (0 : E) c.radius)
    (hfence₂ : ∀ z ∈ e₂.source,
      z.1 ∈ Metric.ball (0 : E) d.radius ∧
      (e₂ z).1 ∈ Metric.ball (0 : E) d.radius ∧ (e₂ z).2 ∈ Metric.ball (0 : E) d.radius)
    {ι : Type*} [Fintype ι] (mu : ι → ℝ) (points : ι → M)
    (xi₁ xi₂ : ι → E) {u v z : E} {rTube : ℝ}
    (hv : v ∈ Metric.ball (0 : E) d.radius)
    (hy : d.hom v ∈ c.restrictBall.target)
    (hyq₁ : ‖c.inv (d.hom v)‖ < q₁) (hyq₂ : ‖v‖ < q₂)
    (hlower₁ : ∀ w : E,
      (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ c.metric g (c.inv (d.hom v)) w w)
    (hlower₂ : ∀ w : E, (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ d.metric g v w w)
    (hclose : dist (c.inv (d.hom v)) z < rTube)
    (hunique : ∀ w, dist w z < rTube →
      CheegerGromovCompactness.invVelocitySum e₁ mu xi₁ w = 0 → w = u)
    (hdist : ∀ i, mu i ≠ 0 →
      riemannianEDist I (d.hom v) (points i) < ENNReal.ofReal (min q₁ q₂ / 2))
    (hatoms₁ : ∀ i, mu i ≠ 0 → xi₁ i ∈ Metric.ball (0 : E) c.radius ∧ c.hom (xi₁ i) = points i)
    (hatoms₂ : ∀ i, mu i ≠ 0 → xi₂ i ∈ Metric.ball (0 : E) d.radius ∧ d.hom (xi₂ i) = points i)
    (hpairs₁ : ∀ i, mu i ≠ 0 → (c.inv (d.hom v), xi₁ i) ∈ e₁.target)
    (hpairs₂ : ∀ i, mu i ≠ 0 → (v, xi₂ i) ∈ e₂.target)
    (hroot : CheegerGromovCompactness.invVelocitySum e₂ mu xi₂ v = 0) :
    c.hom u = d.hom v := by
  have hz₁ : (0 : E × E) ∈ e₁.source := by
    rw [hsource₁]
    exact Metric.mem_ball_self hq₁
  have hz₂ : (0 : E × E) ∈ e₂.source := by
    rw [hsource₂]
    exact Metric.mem_ball_self hq₂
  let B₁ := c.diagonalInverseBranch e₁ hz₁ hzero₁ hinv₁ hdiag₁
  let B₂ := d.diagonalInverseBranch e₂ hz₂ hzero₂ hinv₂ hdiag₂
  have hf₁ : MapsTo e₁ (Metric.ball (0 : E × E) q₁) c.pairHome.source := by
    intro w hw
    rw [c.pairHome_source]
    exact (hfence₁ w (hsource₁ ▸ hw)).2
  have hf₂ : MapsTo e₂ (Metric.ball (0 : E × E) q₂) d.pairHome.source := by
    intro w hw
    rw [d.pairHome_source]
    exact (hfence₂ w (hsource₂ ▸ hw)).2
  have hdy : d.hom v ∈ d.restrictBall.target := d.restrictBall.map_source hv
  have hdinv : d.inv (d.hom v) = v := d.restrictBall.left_inv hv
  have hcy : c.inv (d.hom v) ∈ Metric.ball (0 : E) c.radius := c.restrictBall.map_target hy
  have hcyEq : c.hom (c.inv (d.hom v)) = d.hom v := c.restrictBall.right_inv hy
  have hball₁ := c.diagonalInverseBranch_fiber_ball_subset_of_metric_lower_bound e₁
    hz₁ hzero₁ hinv₁ hdiag₁ (hsource₁ ▸ Set.Subset.rfl) hf₁ hy hyq₁ hlower₁
  have hball₂ := d.diagonalInverseBranch_fiber_ball_subset_of_metric_lower_bound e₂
    hz₂ hzero₂ hinv₂ hdiag₂ (hsource₂ ▸ Set.Subset.rfl) hf₂ hdy
    (by simpa only [hdinv] using hyq₂) (by simpa only [hdinv] using hlower₂)
  apply source_eq_of_invVelocity_root_of_fiber_ball_subset B₁ B₂ c d e₁ e₂ mu points
    xi₁ xi₂ hy hclose hunique hdist
    (fun w hw => hball₁ w (hw.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))))
    (fun w hw => hball₂ w (hw.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))))
    _ _ hroot
  · intro i hi
    have hc := c.diagonalInverseBranch_inv_apply e₁ hdiag₁ hfence₁ hz₁ hzero₁ hinv₁
      hcy (hatoms₁ i hi).1 (hpairs₁ i hi)
    rw [hcyEq, (hatoms₁ i hi).2] at hc
    exact hc
  · intro i hi
    have hc := d.diagonalInverseBranch_inv_apply e₂ hdiag₂ hfence₂ hz₂ hzero₂ hinv₂
      hv (hatoms₂ i hi).1 (hpairs₂ i hi)
    rw [(hatoms₂ i hi).2] at hc
    exact hc

end Exponential
end Riemannian
end Geometry
end DifferentialGeometry
end

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {κ P : Type*} {M : κ → Type*}
  [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, SigmaCompactSpace (M k)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [∀ k, RiemannianBundle (fun x : M k ↦ TangentSpace I x)]
  [∀ k, PseudoEMetricSpace (M k)] [∀ k, IsRiemannianManifold I (M k)]
  [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k ↦ TangentSpace I x)]

theorem eventually_eqOn_of_chart_invVelocity_roots
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k, IsMetricNorm (I := I) (M := M k) (g k))
    {p₁ p₂ : ∀ k, M k}
    (c : ∀ k, NormalCoordinates.NormalBallChart (I := I) (p₁ k))
    (d : ∀ k, NormalCoordinates.NormalBallChart (I := I) (p₂ k))
    (e₁ e₂ : κ → OpenPartialHomeomorph (E × E) (E × E))
    {l : Filter κ} {q₁ q₂ : κ → ℝ}
    (hsource₁ : ∀ᶠ k in l, (e₁ k).source = Metric.ball (0 : E × E) (q₁ k))
    (hsource₂ : ∀ᶠ k in l, (e₂ k).source = Metric.ball (0 : E × E) (q₂ k))
    (hzero₁ : ∀ᶠ k in l, e₁ k 0 = 0) (hzero₂ : ∀ᶠ k in l, e₂ k 0 = 0)
    (hinv₁ : ∀ᶠ k in l,
      ContDiffOn ℝ ∞ ((e₁ k).symm : E × E → E × E) (e₁ k).target)
    (hinv₂ : ∀ᶠ k in l,
      ContDiffOn ℝ ∞ ((e₂ k).symm : E × E → E × E) (e₂ k).target)
    (hdiag₁ : ∀ᶠ k in l, ∀ w ∈ (e₁ k).source,
      (c k).pair (e₁ k w) = diagExp (g k) (hEnorm k) ((c k).tangent w))
    (hdiag₂ : ∀ᶠ k in l, ∀ w ∈ (e₂ k).source,
      (d k).pair (e₂ k w) = diagExp (g k) (hEnorm k) ((d k).tangent w))
    (hfence₁ : ∀ᶠ k in l, ∀ w ∈ (e₁ k).source,
      w.1 ∈ Metric.ball (0 : E) (c k).radius ∧
      (e₁ k w).1 ∈ Metric.ball (0 : E) (c k).radius ∧
      (e₁ k w).2 ∈ Metric.ball (0 : E) (c k).radius)
    (hfence₂ : ∀ᶠ k in l, ∀ w ∈ (e₂ k).source,
      w.1 ∈ Metric.ball (0 : E) (d k).radius ∧
      (e₂ k w).1 ∈ Metric.ball (0 : E) (d k).radius ∧
      (e₂ k w).2 ∈ Metric.ball (0 : E) (d k).radius)
    {ι : Type*} [Fintype ι] {K : Set P}
    (mu : κ → P → ι → ℝ) (points : ∀ k, P → ι → M k)
    (xi₁ xi₂ : κ → P → ι → E) {u v z : κ → P → E} {rTube : κ → P → ℝ}
    (hy : ∀ᶠ k in l, ∀ x ∈ K, (d k).hom (v k x) ∈ (c k).restrictBall.target)
    (hyq₁ : ∀ᶠ k in l, ∀ x ∈ K, ‖(c k).inv ((d k).hom (v k x))‖ < q₁ k)
    (hyq₂ : ∀ᶠ k in l, ∀ x ∈ K, ‖v k x‖ < q₂ k)
    (hlower₁ : ∀ᶠ k in l, ∀ x ∈ K, ∀ w : E,
      (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ (c k).metric (g k) ((c k).inv ((d k).hom (v k x))) w w)
    (hlower₂ : ∀ᶠ k in l, ∀ x ∈ K, ∀ w : E,
      (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ (d k).metric (g k) (v k x) w w)
    (hclose : ∀ᶠ k in l, ∀ x ∈ K,
      dist ((c k).inv ((d k).hom (v k x))) (z k x) < rTube k x)
    (hunique : ∀ᶠ k in l, ∀ x ∈ K, ∀ w, dist w (z k x) < rTube k x →
      CheegerGromovCompactness.invVelocitySum (e₁ k) (mu k x) (xi₁ k x) w = 0 → w = u k x)
    (hdist : ∀ i, ∀ᶠ k in l, ∀ x ∈ K, mu k x i ≠ 0 →
      riemannianEDist I ((d k).hom (v k x)) (points k x i) <
        ENNReal.ofReal (min (q₁ k) (q₂ k) / 2))
    (hatoms₁ : ∀ i, ∀ᶠ k in l, ∀ x ∈ K, mu k x i ≠ 0 →
      (c k).hom (xi₁ k x i) = points k x i)
    (hatoms₂ : ∀ i, ∀ᶠ k in l, ∀ x ∈ K, mu k x i ≠ 0 →
      (d k).hom (xi₂ k x i) = points k x i)
    (hpairs₁ : ∀ i, ∀ᶠ k in l, ∀ x ∈ K, mu k x i ≠ 0 →
      ((c k).inv ((d k).hom (v k x)), xi₁ k x i) ∈ (e₁ k).target)
    (hpairs₂ : ∀ i, ∀ᶠ k in l, ∀ x ∈ K, mu k x i ≠ 0 →
      (v k x, xi₂ k x i) ∈ (e₂ k).target)
    (hroot : ∀ᶠ k in l, ∀ x ∈ K,
      CheegerGromovCompactness.invVelocitySum (e₂ k) (mu k x) (xi₂ k x) (v k x) = 0) :
    ∀ᶠ k in l, EqOn (fun x => (c k).hom (u k x)) (fun x => (d k).hom (v k x)) K := by
  filter_upwards [hsource₁, hsource₂, hzero₁, hzero₂, hinv₁, hinv₂, hdiag₁, hdiag₂,
    hfence₁, hfence₂, hy, hyq₁, hyq₂, hlower₁, hlower₂, hclose, hunique,
    eventually_all.mpr hdist, eventually_all.mpr hatoms₁, eventually_all.mpr hatoms₂,
    eventually_all.mpr hpairs₁, eventually_all.mpr hpairs₂, hroot]
      with k hs₁ hs₂ hz₁ hz₂ hi₁ hi₂ hd₁ hd₂ hf₁ hf₂ hyt hy₁ hy₂ hl₁ hl₂ hc hu hdt ha₁ ha₂
        hp₁ hp₂ hr x hx
  have hq₁ : 0 < q₁ k := (norm_nonneg _).trans_lt (hy₁ x hx)
  have hq₂ : 0 < q₂ k := (norm_nonneg _).trans_lt (hy₂ x hx)
  have hv : v k x ∈ Metric.ball (0 : E) (d k).radius := by
    apply (hf₂ (v k x, 0) ?_).1
    rw [hs₂]
    simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_def, norm_zero, max_lt_iff]
      using And.intro (hy₂ x hx) hq₂
  apply source_eq_of_chart_invVelocity_roots (c k) (d k) (e₁ k) (e₂ k) hq₁ hq₂
    hs₁ hs₂ hz₁ hz₂ hi₁ hi₂ hd₁ hd₂ hf₁ hf₂ (mu k x) (points k x) (xi₁ k x) (xi₂ k x)
    hv (hyt x hx) (hy₁ x hx) (hy₂ x hx) (hl₁ x hx) (hl₂ x hx) (hc x hx) (hu x hx)
    (fun i => hdt i x hx) _ _ (fun i => hp₁ i x hx) (fun i => hp₂ i x hx) (hr x hx)
  · intro i hi
    refine ⟨?_, ha₁ i x hx hi⟩
    have ht := hp₁ i x hx hi
    have hf := (hf₁ _ ((e₁ k).map_target ht)).2.2
    simpa only [(e₁ k).right_inv ht] using hf
  · intro i hi
    refine ⟨?_, ha₂ i x hx hi⟩
    have ht := hp₂ i x hx hi
    have hf := (hf₂ _ ((e₂ k).map_target ht)).2.2
    simpa only [(e₂ k).right_inv ht] using hf

end DifferentialGeometry.Geometry.Riemannian.Exponential
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/NormalCoordinates/RootCompatibility.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/SourceRootCompatibility.lean ======
section


noncomputable section
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open DifferentialGeometry.CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type*}
  [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, SigmaCompactSpace (M k)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [∀ k, RiemannianBundle (fun x : M k ↦ TangentSpace I x)]
  [∀ k, PseudoEMetricSpace (M k)] [∀ k, IsRiemannianManifold I (M k)]
  [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k ↦ TangentSpace I x)]

theorem IntrinsicBallChart.eventually_eqOn_recentered_hom_of_invVelocity_roots
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k, IsMetricNorm (I := I) (M := M k) (g k))
    (p q : ∀ k, M k) {rho : ℝ} (hrho : 0 < rho)
    (c : ∀ k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (p k) rho)
    (d : ∀ k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (q k) rho)
    (hell₁ : ∀ k, ∀ z ∈ Metric.ball (0 : E) rho, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ intrinsicFrameMetric (I := I) (g k) (hEnorm k) (p k) z v v ∧
      intrinsicFrameMetric (I := I) (g k) (hEnorm k) (p k) z v v ≤ 2 * ‖v‖ ^ 2)
    (hell₂ : ∀ k, ∀ z ∈ Metric.ball (0 : E) rho, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ intrinsicFrameMetric (I := I) (g k) (hEnorm k) (q k) z v v ∧
      intrinsicFrameMetric (I := I) (g k) (hEnorm k) (q k) z v v ≤ 2 * ‖v‖ ^ 2)
    (hnear : ∀ᶠ k in atTop, edist (q k) (p k) < ENNReal.ofReal (rho / 4))
    {J : E → E}
    (hJ : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) (rho / 2))
      (fun k => ((d k).toNormalBallChart (g k) (hEnorm k) (q k) hrho).transition
        ((c k).toNormalBallChart (g k) (hEnorm k) (p k) hrho)) J)
    (hJc : ContinuousOn J (Metric.ball (0 : E) (rho / 2)))
    (a b : E) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hball₁ : ∀ k, Metric.ball a r₁ ⊆ Metric.ball (0 : E)
      ((c k).toNormalBallChart (g k) (hEnorm k) (p k) hrho).radius)
    (hball₂ : ∀ k, Metric.ball b r₂ ⊆ Metric.ball (0 : E)
      ((d k).toNormalBallChart (g k) (hEnorm k) (q k) hrho).radius) :
    let nc := fun k => (c k).toNormalBallChart (g k) (hEnorm k) (p k) hrho
    let nd := fun k => (d k).toNormalBallChart (g k) (hEnorm k) (q k) hrho
    let cc := fun k => (nc k).recenter a hr₁ (hball₁ k)
    let dd := fun k => (nd k).recenter b hr₂ (hball₂ k)
    ∀ (e₁ e₂ : ℕ → OpenPartialHomeomorph (E × E) (E × E))
      (q₁ q₂ qInner ε₁ ε₂ rTube : ℝ), 0 < q₁ → 0 < q₂ → qInner < q₁ → 0 < rTube →
      (∀ k, (e₁ k).source = Metric.ball (0 : E × E) q₁ ∧ e₁ k 0 = 0 ∧
        Metric.closedBall (0 : E × E) ε₁ ⊆ (e₁ k).target ∧
        ContDiffOn ℝ ∞ ((e₁ k).symm : E × E → E × E) (e₁ k).target ∧
        (∀ z ∈ (e₁ k).source,
          (cc k).pair (e₁ k z) = Exponential.diagExp (g k) (hEnorm k) ((cc k).tangent z)) ∧
        ∀ z ∈ (e₁ k).source,
          z.1 ∈ Metric.ball (0 : E) (cc k).radius ∧
          (e₁ k z).1 ∈ Metric.ball (0 : E) (cc k).radius ∧
          (e₁ k z).2 ∈ Metric.ball (0 : E) (cc k).radius) →
      (∀ k, (e₂ k).source = Metric.ball (0 : E × E) q₂ ∧ e₂ k 0 = 0 ∧
        Metric.closedBall (0 : E × E) ε₂ ⊆ (e₂ k).target ∧
        ContDiffOn ℝ ∞ ((e₂ k).symm : E × E → E × E) (e₂ k).target ∧
        (∀ z ∈ (e₂ k).source,
          (dd k).pair (e₂ k z) = Exponential.diagExp (g k) (hEnorm k) ((dd k).tangent z)) ∧
        ∀ z ∈ (e₂ k).source,
          z.1 ∈ Metric.ball (0 : E) (dd k).radius ∧
          (e₂ k z).1 ∈ Metric.ball (0 : E) (dd k).radius ∧
          (e₂ k z).2 ∈ Metric.ball (0 : E) (dd k).radius) →
      (∀ᶠ k in atTop, MapsTo (e₁ k).symm (Metric.closedBall 0 ε₁) (Metric.ball 0 qInner)) →
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι]
        (weights₁ weights₂ : E → ι → ℝ) (xi₁ xi₂ : ℕ → E → ι → E)
        (Phi₁ Phi₂ : ℕ → E → E) (points : ∀ k, E → ι → M k)
        (W₁ W₂ K : Set E),
      MapCInfConvergenceOnCompacts (Metric.ball (0 : E) (rho / 8))
        (fun k z => (weights₁ z, xi₁ k z)) (fun z => (weights₁ z, fun _ => z - a)) →
      MapCInfConvergenceOnCompacts (Metric.ball (0 : E) (rho / 8))
        (fun k z => (weights₂ z, xi₂ k z)) (fun z => (weights₂ z, fun _ => z - b)) →
      MapCInfConvergenceOnCompacts W₂ Phi₂ (fun z => z - b) →
      W₂ ⊆ Metric.ball (0 : E) (rho / 8) →
      IsCompact K → K ⊆ W₂ → MapsTo J K W₁ → W₁ ⊆ Metric.ball (0 : E) (rho / 8) →
      (∀ z ∈ W₁, z - a ∈ Metric.ball (0 : E) ε₁) →
      (∀ z ∈ W₂, z - b ∈ Metric.ball (0 : E) q₂ ∧ z - b ∈ Metric.ball (0 : E) ε₂) →
      EqOn (fun z => weights₁ (J z)) weights₂ K →
      (∀ᶠ k in atTop, ∀ z ∈ K, ∀ i, weights₂ z i ≠ 0 →
        (cc k).hom (xi₁ k (J z) i) = points k z i ∧
        (dd k).hom (xi₂ k z i) = points k z i) →
      (∀ᶠ k in atTop, ∀ z ∈ W₂,
        invVelocitySum (e₂ k) (weights₂ z) (xi₂ k z) (Phi₂ k z) = 0) →
      (∀ᶠ k in atTop, ∀ z ∈ W₁, ∀ y, dist y (z - a) < rTube →
        invVelocitySum (e₁ k) (weights₁ z) (xi₁ k z) y = 0 → y = Phi₁ k z) →
      ∀ᶠ k in atTop, EqOn (fun z => (cc k).hom (Phi₁ k (J z)))
        (fun z => (dd k).hom (Phi₂ k z)) K := by
  intro nc nd cc dd e₁ e₂ q₁ q₂ qInner ε₁ ε₂ rTube hq₁ hq₂ hqInner hrTube hstage₁ hstage₂
    hcapture ι instι instNonempty weights₁ weights₂ xi₁ xi₂ Phi₁ Phi₂ points W₁ W₂ K
    hcfg₁ hcfg₂ hPhi hW₂ hK hKW₂ hJK hW₁ hcenter₁ hcenter₂ hweights hatoms hroot hunique
  have hid : (fun z : E => b + (z - b)) = id := by
    funext z
    dsimp
    abel
  have hPhiOriginal : MapCInfConvergenceOnCompacts W₂ (fun k z => b + Phi₂ k z) id := by
    simpa only [hid] using hPhi.const_add b
  have hmap : MapsTo (id : E → E) K (Metric.ball (0 : E) (rho / 8)) := hKW₂.trans hW₂
  have hrecv := IntrinsicBallChart.eventually_recenter_inv_pairs_mem_ball
    g hEnorm q p hrho (show rho / 8 < rho / 2 by linarith) d c hnear hJ hJc
    hPhiOriginal hK hKW₂ continuousOn_id hmap a hr₁ hball₁
    weights₁ xi₁ hcfg₁ J (fun _ _ => rfl) (hJK.mono_right hW₁)
    (fun z hz => hcenter₁ _ (hJK hz))
  have hcloseOriginal := IntrinsicBallChart.eventually_mem_target_and_dist_inv_lt
    g hEnorm q p hrho (show rho / 8 < rho / 2 by linarith) d c hnear hJ hJc
    hPhiOriginal hK hKW₂ continuousOn_id hmap hrTube
  have hPhiUnif := tendstoUniformlyOn_of_cPConvergence (hPhi K hK hKW₂ 0)
  have hcfgUnif := tendstoUniformlyOn_of_cPConvergence (hcfg₂ K hK (hKW₂.trans hW₂) 0)
  have hxiUnif := uniformContinuous_snd.comp_tendstoUniformlyOn hcfgUnif
  have hpairsDonor := hPhiUnif.eventually_forall_pair_mem_ball_of_isCompact hxiUnif hK
    (continuousOn_id.sub continuousOn_const) (fun z hz => (hcenter₂ z (hKW₂ hz)).2)
  have hnormDonor := hPhi.eventually_mapsTo hK hKW₂
    (continuousOn_id.sub continuousOn_const) Metric.isOpen_ball
    (fun z hz => (hcenter₂ z (hKW₂ hz)).1)
  have hcfg₂W : MapCInfConvergenceOnCompacts W₂
      (fun k z => (weights₂ z, xi₂ k z)) (fun z => (weights₂ z, fun _ => z - b)) :=
    fun L hL hLW => hcfg₂ L hL (hLW.trans hW₂)
  have hdist := IntrinsicBallChart.eventually_riemannianEDist_lt_of_configuration_convergence
    g hEnorm q d (show rho / 8 < rho by linarith) (C := 2)
    (Eventually.of_forall fun k z hz v => by
      have h := (hell₂ k z hz v).2
      norm_num
      nlinarith [sq_nonneg ‖v‖])
    hPhi hcfg₂W hK hKW₂ (continuousOn_id.sub continuousOn_const) b
    (by simpa only [hid] using hmap)
    (show 0 < min q₁ q₂ / 2 from div_pos (lt_min hq₁ hq₂) (by norm_num))
  have hmetric₁ : ∀ k, (nc k).MetricEquivOn (g k) (Metric.ball (0 : E) (nc k).radius) :=
    fun k => (c k).metricEquivOn_of_intrinsicFrameMetric (g k) (hEnorm k) (p k) hrho (hell₁ k)
  have hmetric₂ : ∀ k, (nd k).MetricEquivOn (g k) (Metric.ball (0 : E) (nd k).radius) :=
    fun k => (d k).metricEquivOn_of_intrinsicFrameMetric (g k) (hEnorm k) (q k) hrho (hell₂ k)
  have hreceiving : ∀ᶠ k in atTop, ∀ z ∈ K,
      (dd k).hom (Phi₂ k z) ∈ (cc k).restrictBall.target ∧
      ‖(cc k).inv ((dd k).hom (Phi₂ k z))‖ < q₁ ∧
      ∀ i, ((cc k).inv ((dd k).hom (Phi₂ k z)), xi₁ k (J z) i) ∈ (e₁ k).target := by
    filter_upwards [hrecv, hcapture] with k hk hcap z hz
    have hpair := fun i => (hstage₁ k).2.2.1 (Metric.ball_subset_closedBall ((hk z hz).2 i))
    let i₀ : ι := Classical.choice instNonempty
    have hy : (dd k).hom (Phi₂ k z) ∈ (nc k).hom.target := by
      obtain ⟨w, hw, hwy⟩ := (hk z hz).1
      change (d k).hom (b + Phi₂ k z) ∈ (nc k).hom.target
      rw [← hwy]
      exact (nc k).hom.map_source ((nc k).ball_subset hw)
    refine ⟨(nc k).mem_recenter_target_of_inverse_pair_mem a hr₁ (hball₁ k)
      (e₁ k) (hstage₁ k).2.2.2.2.1 (hstage₁ k).2.2.2.2.2 hy (hpair i₀), ?_, hpair⟩
    exact ((cc k).diagonal_inverse_norm_lt (e₁ k) (hstage₁ k).2.2.2.2.1
      (hstage₁ k).2.2.2.2.2 (hpair i₀)
      (hcap (Metric.ball_subset_closedBall ((hk z hz).2 i₀)))).trans hqInner
  have hdonor : ∀ᶠ k in atTop, ∀ z ∈ K,
      ‖Phi₂ k z‖ < q₂ ∧ Phi₂ k z ∈ Metric.ball (0 : E) (dd k).radius ∧
      ∀ i, (Phi₂ k z, xi₂ k z i) ∈ (e₂ k).target := by
    filter_upwards [hnormDonor, hpairsDonor] with k hn hp z hz
    have hpair := fun i => (hstage₂ k).2.2.1 (Metric.ball_subset_closedBall (hp z hz i))
    let i₀ : ι := Classical.choice instNonempty
    have hf := ((hstage₂ k).2.2.2.2.2 _ ((e₂ k).map_target (hpair i₀))).1
    rw [(dd k).diagonal_inverse_fst (e₂ k) (hstage₂ k).2.2.2.2.1
      (hstage₂ k).2.2.2.2.2 (hpair i₀)] at hf
    exact ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hn hz, hf, hpair⟩
  apply Exponential.eventually_eqOn_of_chart_invVelocity_roots g hEnorm cc dd e₁ e₂
    (Eventually.of_forall fun k => (hstage₁ k).1)
    (Eventually.of_forall fun k => (hstage₂ k).1)
    (Eventually.of_forall fun k => (hstage₁ k).2.1)
    (Eventually.of_forall fun k => (hstage₂ k).2.1)
    (Eventually.of_forall fun k => (hstage₁ k).2.2.2.1)
    (Eventually.of_forall fun k => (hstage₂ k).2.2.2.1)
    (Eventually.of_forall fun k => (hstage₁ k).2.2.2.2.1)
    (Eventually.of_forall fun k => (hstage₂ k).2.2.2.2.1)
    (Eventually.of_forall fun k => (hstage₁ k).2.2.2.2.2)
    (Eventually.of_forall fun k => (hstage₂ k).2.2.2.2.2)
    (fun _ => weights₂) points (fun k z => xi₁ k (J z)) xi₂
    (hreceiving.mono fun k hk z hz => (hk z hz).1)
    (hreceiving.mono fun k hk z hz => (hk z hz).2.1)
    (hdonor.mono fun k hk z hz => (hk z hz).1)
  · filter_upwards [hreceiving] with k hk z hz v
    exact ((hmetric₁ k).recenter_inv (g k) a hr₁ (hball₁ k) (hk z hz).1 v).1
  · filter_upwards [hdonor] with k hk z hz v
    exact (NormalBallChart.MetricEquivOn.recenter (g k) b hr₂ (hball₂ k)
      (fun w hw => hmetric₂ k w (hball₂ k hw)) _ (hk z hz).2.1 v).1
  · filter_upwards [hcloseOriginal] with k hk z hz
    change dist (-a + (c k).hom.symm ((d k).hom (b + Phi₂ k z))) (J z - a) < rTube
    rw [add_comm (-a), ← sub_eq_add_neg, dist_sub_right]
    exact (hk z hz).2
  · filter_upwards [hunique] with k hk z hz y hy hrootY
    apply hk (J z) (hJK hz) y hy
    have hw : weights₁ (J z) = weights₂ z := hweights hz
    rw [hw]
    exact hrootY
  · intro i
    filter_upwards [hdist, hatoms] with k hd ha z hz hi
    rw [← (ha z hz i hi).2]
    exact hd z hz i
  · intro i
    exact hatoms.mono fun k hk z hz hi => (hk z hz i hi).1
  · intro i
    exact hatoms.mono fun k hk z hz hi => (hk z hz i hi).2
  · intro i
    exact hreceiving.mono fun k hk z hz _ => (hk z hz).2.2 i
  · intro i
    exact hdonor.mono fun k hk z hz _ => (hk z hz).2.2 i
  · exact hroot.mono fun k hk z hz => hk z (hKW₂ hz)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/SourceRootCompatibility.lean ======
