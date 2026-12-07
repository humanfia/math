-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientHamiltonJacobiEquality.lean, DifferentialGeometry/Topology/Manifold/ProductDifferentiability.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointHamiltonJacobiAE.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointHamiltonJacobiQuadratic.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointWeakHamiltonJacobi.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedLengthHamiltonJacobi
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientEndpoint
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Approximation
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.Deriv.Prod
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointJointDifferentiability
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointJointDifferentiabilityTail
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.GradientPullback
import Submission.DG.Geometry.Operator.Gradient.SpacetimeQuadraticForm
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointJointLipschitz
import Submission.DG.Analysis.Integration.Integral.LipschitzIntegrationByParts

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientHamiltonJacobiEquality.lean ======
section



noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Set Filter MeasureTheory
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : T2Space F.M := F.t2
private local instance : SigmaCompactSpace F.M := F.sigmaCompact

theorem ancient_lCost_hamilton_jacobi_eq_of_mdifferentiableAt
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {b : ℝ} (hb : 0 < b) (p q : F.M)
    (hdiff : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun z : ℝ × F.M ↦ lCost F.S 0 p z.2 (z.1 ^ 2)) (b, q)) :
    deriv (fun a ↦ lCost F.S 0 p q (a ^ 2)) b +
        (1 / 2 : ℝ) * (F.S.base.metric (-(b ^ 2))).inner q
          (gradientFun (F.S.base.metric (-(b ^ 2)))
            (fun y ↦ lCost F.S 0 p y (b ^ 2)) q)
          (gradientFun (F.S.base.metric (-(b ^ 2)))
            (fun y ↦ lCost F.S 0 p y (b ^ 2)) q) -
        2 * b ^ 2 * F.S.scalar (-(b ^ 2)) q = 0 := by
  let g := F.S.base.metric (-(b ^ 2))
  let w := gradientFun g (fun y ↦ lCost F.S 0 p y (b ^ 2)) q
  let dt := deriv (fun a ↦ lCost F.S 0 p q (a ^ 2)) b
  have hupper : dt + (1 / 2 : ℝ) * g.inner q w w -
      2 * b ^ 2 * F.S.scalar (-(b ^ 2)) q ≤ 0 := by
    exact ancient_lCost_hamilton_jacobi_upper_test_terminal F hF hb p q
      (fun a y ↦ lCost F.S 0 p y (a ^ 2)) hdiff rfl
      (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  obtain ⟨alpha, halpha, hstart, hend, _, hcost⟩ :=
    exists_lRegularized_minimizer_of_ancient F hF p q (sq_pos_of_pos hb)
  have hsqrt : Real.sqrt (b ^ 2) = b := Real.sqrt_sq hb.le
  rw [hsqrt] at hend hcost
  have hlag : Continuous (fun a ↦ lRegularizedLagrangian F.S 0 alpha a) := by
    have h := lRegularizedLagrangian_continuousOn_carrier F.S F.isSolution alpha halpha
    exact h.comp_continuous (f := fun a : ℝ => ((0 : ℝ), a)) (continuous_const.prodMk continuous_id)
      (fun a ↦ by change 0 - a ^ 2 ≤ 0; nlinarith [sq_nonneg a])
  have hact : HasDerivAt (fun a ↦ lRegularizedAction F.S 0 alpha 0 a)
      (lRegularizedLagrangian F.S 0 alpha b) b :=
    intervalIntegral.integral_hasDerivAt_right (hlag.intervalIntegrable 0 b)
      hlag.stronglyMeasurable.stronglyMeasurableAtFilter hlag.continuousAt
  have htime : HasDerivAt (fun a ↦ lCost F.S 0 p (alpha b) (a ^ 2)) dt b := by
    rw [hend]
    exact (hdiff.comp b (mdifferentiableAt_id.prodMk
      mdifferentiableAt_const)).differentiableAt.hasDerivAt
  have hcurve := DifferentialGeometry.Analysis.Calculus.hasDerivAt_along_curve g
    (F := fun a y ↦ lCost F.S 0 p y (a ^ 2)) (gamma := alpha) (t := b)
    (by simpa only [hend] using hdiff)
    (halpha.mdifferentiableAt (by simp)) htime
  have hbound : ∀ᶠ a in 𝓝 b,
      lCost F.S 0 p (alpha a) (a ^ 2) ≤ lRegularizedAction F.S 0 alpha 0 a := by
    filter_upwards [eventually_gt_nhds hb] with a ha
    have hscalar : ∀ s ∈ Icc (0 : ℝ) (a ^ 2), ∀ y : F.M,
        0 ≤ F.S.scalar (0 - s) y := by
      obtain ⟨C, hC⟩ := hF.globalScalarBound
      intro s hs y
      exact (hC (0 - s) (by change 0 - s ≤ 0; linarith [hs.1]) y).1
    simpa only [Real.sqrt_sq ha.le, hstart] using
      lCost_le_lRegularizedAction_of_scalar_nonneg F.S (sq_nonneg a)
        hscalar alpha halpha
  have hmin : IsLocalMin
      (fun a ↦ lRegularizedAction F.S 0 alpha 0 a -
        lCost F.S 0 p (alpha a) (a ^ 2)) b := by
    change ∀ᶠ a in 𝓝 b,
      lRegularizedAction F.S 0 alpha 0 b - lCost F.S 0 p (alpha b) (b ^ 2) ≤
        lRegularizedAction F.S 0 alpha 0 a - lCost F.S 0 p (alpha a) (a ^ 2)
    rw [hcost, sub_self]
    exact hbound.mono fun _ ha ↦ sub_nonneg.mpr ha
  have hcontact := hmin.hasDerivAt_eq_zero (hact.sub hcurve)
  let v : TangentSpace I q := lVelocity (I := I) alpha b
  have hpair : dt + g.inner q w v =
      (1 / 2 : ℝ) * g.inner q v v + 2 * b ^ 2 * F.S.scalar (-(b ^ 2)) q := by
    have hmetric : g.inner (alpha b) = g.inner q := congrArg _ hend
    have hgrad : (gradientFun g (fun y ↦ lCost F.S 0 p y (b ^ 2)) (alpha b) : E) = w :=
      congrArg (fun y ↦ (gradientFun g (fun z ↦ lCost F.S 0 p z (b ^ 2)) y : E)) hend
    simp only [lRegularizedLagrangian, zero_sub, hend] at hcontact
    change (1 / 2 : ℝ) * g.inner (alpha b) v v +
      2 * b ^ 2 * F.S.scalar (-(b ^ 2)) q -
      (dt + g.inner (alpha b)
        (gradientFun g (fun y ↦ lCost F.S 0 p y (b ^ 2)) (alpha b)) v) = 0 at hcontact
    rw [hmetric, hgrad] at hcontact
    change (1 / 2 : ℝ) * g.inner q v v + 2 * b ^ 2 * F.S.scalar (-(b ^ 2)) q -
      (dt + g.inner q w v) = 0 at hcontact
    linarith
  have hnonneg := DifferentialGeometry.metric_inner_self_nonneg g q (v - w)
  have hsymm : g.inner q v w = g.inner q w v := g.symm q v w
  simp only [map_sub, sub_apply, hsymm] at hnonneg
  change dt + (1 / 2 : ℝ) * g.inner q w w -
    2 * b ^ 2 * F.S.scalar (-(b ^ 2)) q = 0
  linarith

theorem ancient_redLength_hamilton_jacobi_eq_of_mdifferentiableAt
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {tau : ℝ} (htau : 0 < tau) (p q : F.M)
    (hdiff : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun z : ℝ × F.M ↦ redLength F.S 0 p z.2 z.1) (tau, q)) :
    deriv (fun a ↦ redLength F.S 0 p q a) tau +
        (1 / 2 : ℝ) * (F.S.base.metric (-tau)).inner q
          (gradientFun (F.S.base.metric (-tau)) (fun y ↦ redLength F.S 0 p y tau) q)
          (gradientFun (F.S.base.metric (-tau)) (fun y ↦ redLength F.S 0 p y tau) q) -
        (1 / 2 : ℝ) * F.S.scalar (-tau) q + redLength F.S 0 p q tau / (2 * tau) = 0 := by
  let b := Real.sqrt tau
  have hb : 0 < b := Real.sqrt_pos.mpr htau
  have hb2 : b ^ 2 = tau := Real.sq_sqrt htau.le
  let phi : ℝ → F.M → ℝ := fun a y ↦ redLength F.S 0 p y a
  let psi : ℝ → F.M → ℝ := fun a y ↦ 2 * a * phi (a ^ 2) y
  have hmap : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I)
      (fun z : ℝ × F.M ↦ (z.1 ^ 2, z.2)) (b, q) :=
    (mdifferentiableAt_fst.pow 2).prodMk mdifferentiableAt_snd
  have hcomp : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun z : ℝ × F.M ↦ phi (z.1 ^ 2) z.2) (b, q) :=
    hdiff.comp_of_eq (b, q) hmap (by rw [hb2])
  have hpsi : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun z : ℝ × F.M ↦ psi z.1 z.2) (b, q) :=
    (mdifferentiableAt_const.mul mdifferentiableAt_fst).mul hcomp
  have hscale (a : ℝ) (ha : 0 < a) (y : F.M) :
      lCost F.S 0 p y (a ^ 2) = psi a y := by
    change lCost F.S 0 p y (a ^ 2) = 2 * a * redLength F.S 0 p y (a ^ 2)
    simp only [redLength, Real.sqrt_sq ha.le]
    field_simp
  have hcostPsi : (fun z : ℝ × F.M ↦ lCost F.S 0 p z.2 (z.1 ^ 2))
      =ᶠ[𝓝 (b, q)] (fun z ↦ psi z.1 z.2) := by
    have hpos : ∀ᶠ z : ℝ × F.M in 𝓝 (b, q), 0 < z.1 :=
      continuous_fst.continuousAt.tendsto.eventually (eventually_gt_nhds hb)
    exact hpos.mono fun z hz ↦ hscale z.1 hz z.2
  have hcostMD := hpsi.congr_of_eventuallyEq hcostPsi
  have hHJ := ancient_lCost_hamilton_jacobi_eq_of_mdifferentiableAt F hF hb p q hcostMD
  have htime : HasDerivAt (fun a ↦ phi a q) (deriv (fun a ↦ phi a q) tau) tau := by
    have htmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun a ↦ phi a q) tau :=
      hdiff.comp (f := fun a : ℝ => (a, q)) tau
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    exact htmd.differentiableAt.hasDerivAt
  have hpsitime : HasDerivAt (fun a ↦ psi a q)
      (2 * phi tau q + 4 * tau * deriv (fun a ↦ phi a q) tau) b := by
    have htimeb : HasDerivAt (fun a ↦ phi a q) (deriv (fun a ↦ phi a q) tau) (b ^ 2) := by
      rw [hb2]
      exact htime
    have hsq : HasDerivAt (fun a : ℝ ↦ a ^ 2) (2 * b) b := by
      simpa using hasDerivAt_pow 2 b
    have h := ((hasDerivAt_id b).const_mul 2).mul (htimeb.comp b (h := fun a : ℝ ↦ a ^ 2) hsq)
    apply h.congr_deriv
    simp only [id_eq, Function.comp_apply, hb2, mul_one]
    calc
      2 * phi tau q + 2 * b * (deriv (fun a ↦ phi a q) tau * (2 * b)) =
          2 * phi tau q + 4 * b ^ 2 * deriv (fun a ↦ phi a q) tau := by ring
      _ = _ := by rw [hb2]
  have hcostTime : HasDerivAt (fun a ↦ lCost F.S 0 p q (a ^ 2))
      (2 * phi tau q + 4 * tau * deriv (fun a ↦ phi a q) tau) b :=
    hpsitime.congr_of_eventuallyEq
      ((eventually_gt_nhds hb).mono fun a ha ↦ hscale a ha q)
  have hspace : MDifferentiableAt I 𝓘(ℝ, ℝ) (phi tau) q :=
    hdiff.comp q (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hgrad : gradientFun (F.S.base.metric (-(b ^ 2)))
      (fun y ↦ lCost F.S 0 p y (b ^ 2)) q =
      (2 * b) • gradientFun (F.S.base.metric (-tau)) (phi tau) q := by
    have hfun : (fun y ↦ lCost F.S 0 p y (b ^ 2)) = psi b :=
      funext (hscale b hb)
    rw [hfun, hb2]
    change gradientFun (F.S.base.metric (-tau)) ((2 * b) • phi (b ^ 2)) q = _
    rw [hb2, gradientFun_const_smul _ _ hspace]
  rw [hcostTime.deriv, hgrad, hb2,
    DifferentialGeometry.SmoothRiemannianMetric.metric_inner_smul_self] at hHJ
  have halgebra : 4 * tau *
      (deriv (fun a ↦ phi a q) tau +
        (1 / 2 : ℝ) * (F.S.base.metric (-tau)).inner q
          (gradientFun (F.S.base.metric (-tau)) (phi tau) q)
          (gradientFun (F.S.base.metric (-tau)) (phi tau) q) -
        (1 / 2 : ℝ) * F.S.scalar (-tau) q + phi tau q / (2 * tau)) =
      2 * phi tau q + 4 * tau * deriv (fun a ↦ phi a q) tau +
        (1 / 2 : ℝ) * (2 * b) ^ 2 * (F.S.base.metric (-tau)).inner q
          (gradientFun (F.S.base.metric (-tau)) (phi tau) q)
          (gradientFun (F.S.base.metric (-tau)) (phi tau) q) -
        2 * tau * F.S.scalar (-tau) q := by
    have hs : (2 * b) ^ 2 = 4 * tau := by nlinarith [hb2]
    rw [hs]
    field_simp
    ring
  have hzero := halgebra.trans (by simpa only [mul_assoc] using hHJ)
  exact (mul_eq_zero.mp hzero).resolve_left (by positivity)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientHamiltonJacobiEquality.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/ProductDifferentiability.lean ======
section


noncomputable section

open Filter Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E H M T G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem mdifferentiableAt_prod_of_differentiableAt_chart
    (f : T × M → G) (x : M) {v : E} (hv : v ∈ (extChartAt I x).target) (t : T)
    (hf : DifferentiableAt ℝ
      (fun z : E × T => f (z.2, (extChartAt I x).symm z.1)) (v, t)) :
    MDifferentiableAt ((𝓘(ℝ, T)).prod I) 𝓘(ℝ, G) f (t, (extChartAt I x).symm v) := by
  have hsource : (extChartAt I x).symm v ∈ (extChartAt I x).source :=
    (extChartAt I x).map_target hv
  have hchart := mdifferentiableAt_extChartAt (I := I) (by
    simpa only [extChartAt_source] using hsource)
  have hmap : MDifferentiableAt ((𝓘(ℝ, T)).prod I) 𝓘(ℝ, E × T)
      (fun z : T × M => ((extChartAt I x) z.2, z.1))
      (t, (extChartAt I x).symm v) :=
    (hchart.comp (t, (extChartAt I x).symm v)
      mdifferentiableAt_snd).prodMk_space mdifferentiableAt_fst
  have hcomp := hf.mdifferentiableAt.comp_of_eq
    (t, (extChartAt I x).symm v) hmap (by
      simp only [(extChartAt I x).right_inv hv])
  apply hcomp.congr_of_eventuallyEq
  have hnear : ∀ᶠ z : T × M in 𝓝 (t, (extChartAt I x).symm v),
      z.2 ∈ (extChartAt I x).source :=
    continuous_snd.continuousAt.tendsto.eventually
      ((isOpen_extChartAt_source (I := I) x).mem_nhds hsource)
  filter_upwards [hnear] with z hz
  simp only [Function.comp_apply, (extChartAt I x).left_inv hz]

end DifferentialGeometry.Topology.Manifold

variable {E₁ E₂ E₃ E₄ H₁ H₂ H₃ H₄ M₁ M₂ M₃ M₄ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
  [TopologicalSpace H₁] [TopologicalSpace H₂]
  [TopologicalSpace H₃] [TopologicalSpace H₄]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  {I₃ : ModelWithCorners ℝ E₃ H₃} {I₄ : ModelWithCorners ℝ E₄ H₄}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
  [TopologicalSpace M₄] [ChartedSpace H₄ M₄]

theorem IsLocalDiffeomorphAt.mdifferentiableAt_prodMap_of_comp
    {q : M₁ → M₂} {x : M₁} {n : WithTop ℕ∞}
    (hq : IsLocalDiffeomorphAt I₁ I₂ n q x) (hn : n ≠ 0)
    {f : M₄ × M₂ → M₃} (t : M₄)
    (hf : MDifferentiableAt (I₄.prod I₁) I₃ (fun z : M₄ × M₁ => f (z.1, q z.2))
      (t, x)) :
    MDifferentiableAt (I₄.prod I₂) I₃ f (t, q x) := by
  have hmap : MDifferentiableAt (I₄.prod I₂) (I₄.prod I₁)
      (fun z : M₄ × M₂ => (z.1, hq.localInverse z.2)) (t, q x) :=
    mdifferentiableAt_fst.prodMk
      ((hq.mdifferentiableAt_localInverse hn).comp (t, q x) mdifferentiableAt_snd)
  have hcomp := hf.comp_of_eq (t, q x) hmap (by
    simp only [hq.localInverse_left_inv hq.localInverse_mem_target])
  apply hcomp.congr_of_eventuallyEq
  have hsnd : Tendsto (Prod.snd : M₄ × M₂ → M₂)
      (𝓝 (t, q x)) (𝓝 (q x)) := continuous_snd.continuousAt
  have hnear : ∀ᶠ z : M₄ × M₂ in 𝓝 (t, q x),
      q (hq.localInverse z.2) = z.2 :=
    hsnd.eventually hq.localInverse_eventuallyEq_right
  filter_upwards [hnear] with z hz
  change f z = f (z.1, q (hq.localInverse z.2))
  rw [hz]
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ProductDifferentiability.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointHamiltonJacobiAE.lean ======
section



noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Bundle Filter _root_.Manifold MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem ae_eventually_poleEndpoint_redLength_hamilton_jacobi_eq_chart
    [ConnectedSpace P.M]
    (Phi : PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {A a c : ℝ} (ha : 1 ≤ a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A)
    (x : P.M) {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I x).target)
    (hWJ : MapsTo (extChartAt I x).symm W J) :
    ∀ᵐ z ∂(DifferentialGeometry.Integral.Measure.modelHaar (E := E)).prod volume,
      z ∈ W ×ˢ Ioo a c → ∀ᶠ k in atTop,
        let i := phi (co.φ k)
        let y := Phi.map (co.φ k) ((extChartAt I x).symm z.1)
        let g := ((U).term i).S.base.metric (-z.2)
        let ell := fun v : E × ℝ => redLength ((U).term i).S 0 p
          (Phi.map (co.φ k) ((extChartAt I x).symm v.1)) v.2
        let grad := gradientFun g (fun w => redLength ((U).term i).S 0 p w z.2) y
        fderiv ℝ ell z (0, 1) + (1 / 2 : ℝ) * g.inner y grad grad -
          (1 / 2 : ℝ) * ((U).term i).S.scalar (-z.2) y + ell z / (2 * z.2) = 0 := by
  have hae := ae_eventually_differentiableAt_poleEndpoint_redLength_chart
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ (c := c) ha hbase
    x hW hWt hWJ
  obtain ⟨N, hN⟩ := Phi.source_subset hJ
  have hsource : ∀ᶠ k in atTop, J ⊆ Phi.source (co.φ k) :=
    (co.strictMono.tendsto_atTop.eventually (eventually_ge_atTop N)).mono
      fun k hk => hN (co.φ k) hk
  filter_upwards [hae] with z hz
  intro hzw
  filter_upwards [hz hzw, hsource] with k hk hksource
  let i := phi (co.φ k)
  let y := Phi.map (co.φ k) ((extChartAt I x).symm z.1)
  let ell := fun v : E × ℝ => redLength ((U).term i).S 0 p
    (Phi.map (co.φ k) ((extChartAt I x).symm v.1)) v.2
  have hcoord : DifferentiableAt ℝ ell z := hk
  have hpull : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun v : ℝ × P.M => redLength ((U).term i).S 0 p
        (Phi.map (co.φ k) v.2) v.1) (z.2, (extChartAt I x).symm z.1) :=
    DifferentialGeometry.Topology.Manifold.mdifferentiableAt_prod_of_differentiableAt_chart
      (fun v : ℝ × P.M => redLength ((U).term i).S 0 p (Phi.map (co.φ k) v.2) v.1)
      x (hWt hzw.1) z.2 hcoord
  have hlocal := (Phi.partialDiffeomorph (co.φ k)).isLocalDiffeomorphAt I I ∞
    (hksource (hWJ hzw.1))
  have hdiff : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun v : ℝ × F.M => redLength ((U).term i).S 0 p v.2 v.1) (z.2, y) :=
    hlocal.mdifferentiableAt_prodMap_of_comp (by simp) z.2 hpull
  have hpos : 0 < z.2 := (zero_lt_one.trans_le ha).trans hzw.2.1
  have hHJ := ancient_redLength_hamilton_jacobi_eq_of_mdifferentiableAt
    ((U).term i) (hancient i) hpos p y hdiff
  have htime : deriv (fun s => redLength ((U).term i).S 0 p y s) z.2 =
      fderiv ℝ ell z (0, 1) := by
    exact (hcoord.hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv
  rw [htime] at hHJ
  exact hHJ

end HalfLineMetricConvergenceData

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointHamiltonJacobiAE.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointHamiltonJacobiQuadratic.lean ======
section



noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Bundle Filter _root_.Manifold MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem eventually_ae_poleEndpoint_redLength_hamilton_jacobi_eq_chartGradientBilin
    [ConnectedSpace P.M]
    (Phi : PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {A a c : ℝ} (ha : 1 ≤ a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A)
    (x : P.M) {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I x).target)
    (hWJ : MapsTo (extChartAt I x).symm W J) :
    ∀ᶠ k in atTop,
      ∀ᵐ z ∂(DifferentialGeometry.Integral.Measure.modelHaar (E := E)).prod volume,
        z ∈ W ×ˢ Ioo a c →
        let i := phi (co.φ k)
        let v := (extChartAt I x).symm z.1
        let ell := fun w : E × ℝ => redLength ((U).term i).S 0 p
          (Phi.map (co.φ k) ((extChartAt I x).symm w.1)) w.2
        let d := (fderiv ℝ ell z).comp (ContinuousLinearMap.inl ℝ E ℝ)
        fderiv ℝ ell z (0, 1) + (1 / 2 : ℝ) *
          chartGradientBilin (gSeqExt Phi R bf hsrc htgt (co.φ k) (1 - z.2)) x v d d -
          (1 / 2 : ℝ) * ((Y).term i).S.scalar (1 - z.2) (Phi.map (co.φ k) v) +
          ell z / (2 * z.2) = 0 := by
  have hae := eventually_ae_differentiableAt_poleEndpoint_redLength_chart
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ (c := c) ha hbase
    x hW hWt hWJ
  have henergy := co.strictMono.tendsto_atTop.eventually
    (eventually_normGradSqFun_gSeqExt_eq_on_compact Phi R bf hsrc htgt hJ)
  obtain ⟨N, hN⟩ := Phi.source_subset hJ
  have hsource : ∀ᶠ k in atTop, J ⊆ Phi.source (co.φ k) :=
    (co.strictMono.tendsto_atTop.eventually (eventually_ge_atTop N)).mono
      fun k hk => hN (co.φ k) hk
  filter_upwards [hae, henergy, hsource] with k hkd hke hksource
  filter_upwards [hkd] with z hdz
  intro hzw
  let i := phi (co.φ k)
  let v := (extChartAt I x).symm z.1
  let y := Phi.map (co.φ k) v
  let ell := fun w : E × ℝ => redLength ((U).term i).S 0 p
    (Phi.map (co.φ k) ((extChartAt I x).symm w.1)) w.2
  have hcoord : DifferentiableAt ℝ ell z := hdz hzw
  have hpull : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun w : ℝ × P.M => redLength ((U).term i).S 0 p
        (Phi.map (co.φ k) w.2) w.1) (z.2, v) :=
    DifferentialGeometry.Topology.Manifold.mdifferentiableAt_prod_of_differentiableAt_chart
      (fun w : ℝ × P.M => redLength ((U).term i).S 0 p (Phi.map (co.φ k) w.2) w.1)
      x (hWt hzw.1) z.2 hcoord
  have hlocal := (Phi.partialDiffeomorph (co.φ k)).isLocalDiffeomorphAt I I ∞
    (hksource (hWJ hzw.1))
  have hdiff : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun w : ℝ × F.M => redLength ((U).term i).S 0 p w.2 w.1) (z.2, y) :=
    hlocal.mdifferentiableAt_prodMap_of_comp (by simp) z.2 hpull
  have hpos : 0 < z.2 := (zero_lt_one.trans_le ha).trans hzw.2.1
  have hk := ancient_redLength_hamilton_jacobi_eq_of_mdifferentiableAt
    ((U).term i) (hancient i) hpos p y hdiff
  have htime : deriv (fun s => redLength ((U).term i).S 0 p y s) z.2 =
      fderiv ℝ ell z (0, 1) := by
    exact (hcoord.hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv
  rw [htime] at hk
  have hslice : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun w => redLength ((U).term i).S 0 p w z.2) y :=
    hdiff.comp (f := fun w : F.M => (z.2, w)) y
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hmetric : ((Y).term i).S.base.metric (1 - z.2) =
      ((U).term i).S.base.metric (-z.2) := by
    rw [poleEndpointRescaledFlowSeq_metric_eq_shift]
    congr 1
    ring
  have hscalar : ((Y).term i).S.scalar (1 - z.2) y =
      ((U).term i).S.scalar (-z.2) y := by
    change metricScalarAt (((Y).term i).S.base.metric (1 - z.2)) y =
      metricScalarAt (((U).term i).S.base.metric (-z.2)) y
    rw [hmetric]
    rfl
  have he := hke (1 - z.2) v (hWJ hzw.1)
    (fun w => redLength ((U).term i).S 0 p w z.2) hslice
  have hv : v ∈ (chartAt H x).source := by
    simpa only [extChartAt_source] using (extChartAt I x).map_target (hWt hzw.1)
  have hchart := normGradSqFun_eq_chartGradientBilin_comp_inl
    (gSeqExt Phi R bf hsrc htgt (co.φ k) (1 - z.2))
    (f := fun w s => redLength ((U).term i).S 0 p (Phi.map (co.φ k) w) s)
    (t := z.2) hv (by
      simpa only [v, (extChartAt I x).right_inv (hWt hzw.1), Prod.mk.eta] using hcoord)
  simp only [v, (extChartAt I x).right_inv (hWt hzw.1), Prod.mk.eta] at hchart
  rw [hmetric] at he
  have heq := hchart.symm.trans he
  dsimp only at hk ⊢
  rw [heq, hscalar]
  exact hk

theorem ae_eventually_poleEndpoint_redLength_hamilton_jacobi_eq_chartGradientBilin
    [ConnectedSpace P.M]
    (Phi : PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {A a c : ℝ} (ha : 1 ≤ a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A)
    (x : P.M) {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I x).target)
    (hWJ : MapsTo (extChartAt I x).symm W J) :
    ∀ᵐ z ∂(DifferentialGeometry.Integral.Measure.modelHaar (E := E)).prod volume,
      z ∈ W ×ˢ Ioo a c → ∀ᶠ k in atTop,
        let i := phi (co.φ k)
        let v := (extChartAt I x).symm z.1
        let ell := fun w : E × ℝ => redLength ((U).term i).S 0 p
          (Phi.map (co.φ k) ((extChartAt I x).symm w.1)) w.2
        let d := (fderiv ℝ ell z).comp (ContinuousLinearMap.inl ℝ E ℝ)
        fderiv ℝ ell z (0, 1) + (1 / 2 : ℝ) *
          chartGradientBilin (gSeqExt Phi R bf hsrc htgt (co.φ k) (1 - z.2)) x v d d -
          (1 / 2 : ℝ) * ((Y).term i).S.scalar (1 - z.2) (Phi.map (co.φ k) v) +
          ell z / (2 * z.2) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_ae_poleEndpoint_redLength_hamilton_jacobi_eq_chartGradientBilin
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ (c := c) ha hbase
      x hW hWt hWJ)
  have hcommon := ae_all_iff.mpr (fun k : {k : ℕ // N ≤ k} => hN k.1 k.2)
  filter_upwards [hcommon] with z hz
  intro hzw
  filter_upwards [eventually_ge_atTop N] with k hk
  exact hz ⟨k, hk⟩ hzw

end HalfLineMetricConvergenceData

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointHamiltonJacobiQuadratic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointWeakHamiltonJacobi.lean ======
section



noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Bundle Filter _root_.Manifold MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem eventually_poleEndpoint_redLength_weak_hamilton_jacobi
    [ConnectedSpace P.M]
    (Phi : PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {A a c : ℝ} (ha : 1 ≤ a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A)
    (x : P.M) {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I x).target)
    (hWJ : MapsTo (extChartAt I x).symm W J)
    (ψ : E × ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψW : tsupport ψ ⊆ W ×ˢ Ioo a c) :
    ∀ᶠ k in atTop,
      let ν := (DifferentialGeometry.Integral.Measure.modelHaar (E := E)).prod
        (volume : Measure ℝ)
      let f := fun z : E × ℝ => redLength ((U).term (phi (co.φ k))).S 0 p
        (Phi.map (co.φ k) ((extChartAt I x).symm z.1)) z.2
      let d := fun z => (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E ℝ)
      ∫ z, f z * fderiv ℝ ψ z (0, 1) ∂ν =
        ∫ z, ((1 / 2 : ℝ) *
          chartGradientBilin (gSeqExt Phi R bf hsrc htgt (co.φ k) (1 - z.2)) x
            ((extChartAt I x).symm z.1) (d z) (d z) -
          (1 / 2 : ℝ) * ((Y).term (phi (co.φ k))).S.scalar (1 - z.2)
            (Phi.map (co.φ k) ((extChartAt I x).symm z.1)) +
          f z / (2 * z.2)) * ψ z ∂ν := by
  have hlip := eventually_locallyLipschitzOn_poleEndpoint_redLength_chart
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ (c := c) ha hbase
    x hWt hWJ
  have hhj := eventually_ae_poleEndpoint_redLength_hamilton_jacobi_eq_chartGradientBilin
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ (c := c) ha hbase
    x hW hWt hWJ
  filter_upwards [hlip, hhj] with k hkLip hkHJ
  let ν := (DifferentialGeometry.Integral.Measure.modelHaar (E := E)).prod
    (volume : Measure ℝ)
  let f := fun z : E × ℝ => redLength ((U).term (phi (co.φ k))).S 0 p
    (Phi.map (co.φ k) ((extChartAt I x).symm z.1)) z.2
  let d := fun z => (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E ℝ)
  let H := fun z => (1 / 2 : ℝ) *
      chartGradientBilin (gSeqExt Phi R bf hsrc htgt (co.φ k) (1 - z.2)) x
        ((extChartAt I x).symm z.1) (d z) (d z) -
      (1 / 2 : ℝ) * ((Y).term (phi (co.φ k))).S.scalar (1 - z.2)
        (Phi.map (co.φ k) ((extChartAt I x).symm z.1)) + f z / (2 * z.2)
  have hf : LocallyLipschitzOn (W ×ˢ Ioo a c) f :=
    hkLip.mono (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)
  have hibp := hf.integral_fderiv_mul_eq_neg_mul_fderiv (μ := ν)
    (hW.prod isOpen_Ioo) hψ hψc hψW (0, 1)
  have hnegative : (fun z => fderiv ℝ f z (0, 1) * ψ z) =ᵐ[ν]
      (fun z => -(H z * ψ z)) := by
    filter_upwards [hkHJ] with z hz
    by_cases hψz : ψ z = 0
    · simp only [hψz, mul_zero, neg_zero]
    · have hzw : z ∈ W ×ˢ Ioo a c := hψW (subset_tsupport ψ hψz)
      have heq : fderiv ℝ f z (0, 1) + H z = 0 := by
        have hsource := hz hzw
        dsimp only at hsource
        dsimp only [H, f, d]
        linarith only [hsource]
      have hd : fderiv ℝ f z (0, 1) = -H z := by linarith
      rw [hd, neg_mul]
  change (∫ z, f z * fderiv ℝ ψ z (0, 1) ∂ν) = ∫ z, H z * ψ z ∂ν
  have heq := integral_congr_ae hnegative
  rw [integral_neg] at heq
  linarith

end HalfLineMetricConvergenceData

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointWeakHamiltonJacobi.lean ======
