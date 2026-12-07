-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Hamilton/Ancient.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Geodesic/Naturality.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientTerminalMinimizer.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientEndpoint.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.HamiltonHarnack.TraceCorollaries
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Hamilton.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Naturality
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.ExponentialMap
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Regularity
import Submission.DG.Geometry.Connection.ParallelTransport.Naturality.Pullback
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.Basic
import Submission.DG.Geometry.Operator.Pullback
import Submission.DG.Geometry.Curvature.RicciPullback
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientMinimizerInterior
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.SmoothExtension
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientPullback
import Submission.DG.Topology.Manifold.ModelWithCorners
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientTerminalBounds
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TensorNormFinrankNeZero
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.CarrierBaseTime

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Hamilton/Ancient.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Set
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M]
  {D : RealTimeInterval}

theorem lHamilton_ge_neg_scalar_div_of_ancient
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hcomplete : ∀ t ∈ D.regular,
      RiemannianMetricComplete (I := I) (S.base.metric t))
    (hcurv : ∀ a b : ℝ, Icc a b ⊆ D.regular →
      ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x : M,
        normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C)
    (hR : ∀ t ∈ D.regular, ∀ x : M,
      metricAlgebraicCurvatureTensorAt (I := I) (S.base.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (T : ℝ) {tau : ℝ} (htau : 0 < tau)
    (hregular : Iic (T - tau) ⊆ D.regular)
    (x : M) (V : TangentSpace I x) :
    -(S.scalar (T - tau) x / tau) ≤ lHamilton S T tau x V := by
  have ht : T - tau ∈ D.regular := hregular (mem_Iic.mpr le_rfl)
  have h := hamilton_ancient_backward_time_trace (I := I) S hS
    hcomplete hcurv hR T ⟨tau, htau⟩ hregular x V
  change 0 ≤ -deriv (fun s : ℝ => S.scalar (T - s) x) tau -
    2 * (S.base.metric (T - tau)).inner x
      (gradientFun (I := I) (S.base.metric (T - tau))
        (S.scalar (T - tau)) x) V +
    2 * S.ricciAt (T - tau) x (vec2 V V) at h
  rw [lHamilton_eq S hS T tau ht x V]
  linarith

theorem lHamSq_ge_neg_sq_mul_scalar_of_ancient
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hcomplete : ∀ t ∈ D.regular,
      RiemannianMetricComplete (I := I) (S.base.metric t))
    (hcurv : ∀ a b : ℝ, Icc a b ⊆ D.regular →
      ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x : M,
        normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C)
    (hR : ∀ t ∈ D.regular, ∀ x : M,
      metricAlgebraicCurvatureTensorAt (I := I) (S.base.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (T : ℝ) (alpha : ℝ → M) {s : ℝ} (hs : s ≠ 0)
    (hregular : Iic (T - s ^ 2) ⊆ D.regular) :
    -(s ^ 2 * S.scalar (T - s ^ 2) (alpha s)) ≤ lHamSq S T alpha s := by
  let V : TangentSpace I (alpha s) := (2 * s)⁻¹ • lVelocity (I := I) alpha s
  have hV : lVelocity (I := I) alpha s = (2 * s) • V := by
    dsimp only [V]
    rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero (by norm_num) hs), one_smul]
  have h := mul_le_mul_of_nonneg_left
    (lHamilton_ge_neg_scalar_div_of_ancient S hS hcomplete hcurv hR T
      (sq_pos_of_ne_zero hs) hregular (alpha s) V) (pow_nonneg (by exact sq_nonneg s) 2)
  rw [lHamSq_eq S T alpha s V hV]
  calc
    -(s ^ 2 * S.scalar (T - s ^ 2) (alpha s)) =
        (s ^ 2) ^ 2 * -(S.scalar (T - s ^ 2) (alpha s) / s ^ 2) := by
      field_simp [hs]
    _ ≤ (s ^ 2) ^ 2 * lHamilton S T (s ^ 2) (alpha s) V := h
    _ = s ^ 4 * lHamilton S T (s ^ 2) (alpha s) V := by ring

theorem lK_ge_neg_lRegularizedAction_of_ancient
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hcomplete : ∀ t ∈ D.regular,
      RiemannianMetricComplete (I := I) (S.base.metric t))
    (hcurv : ∀ a b : ℝ, Icc a b ⊆ D.regular →
      ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x : M,
        normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C)
    (hR : ∀ t ∈ D.regular, ∀ x : M,
      metricAlgebraicCurvatureTensorAt (I := I) (S.base.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (T : ℝ) (alpha : ℝ → M) {b : ℝ} (hb : 0 ≤ b)
    (hregular : ∀ s ∈ Ioc 0 b, Iic (T - s ^ 2) ⊆ D.regular)
    (hLag : IntervalIntegrable (lRegularizedLagrangian S T alpha)
      MeasureTheory.volume 0 b)
    (hHam : IntervalIntegrable (lHamSq S T alpha) MeasureTheory.volume 0 b) :
    -lRegularizedAction S T alpha 0 b ≤ lK S T alpha b := by
  have hpoint (s : ℝ) (hs : s ∈ Icc 0 b) :
      -lRegularizedLagrangian S T alpha s ≤ 2 * lHamSq S T alpha s := by
    by_cases hs0 : s = 0
    · subst s
      have hspeed := metric_inner_self_nonneg (S.base.metric T) (alpha 0)
        (lVelocity (I := I) alpha 0)
      norm_num [lRegularizedLagrangian, lHamSq]
      exact hspeed
    have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have hbound := lHamSq_ge_neg_sq_mul_scalar_of_ancient S hS hcomplete hcurv hR T
      alpha hs0 (hregular s ⟨hspos, hs.2⟩)
    have hspeed : 0 ≤ (S.base.metric (T - s ^ 2)).inner (alpha s)
        (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s) :=
      metric_inner_self_nonneg _ _ _
    dsimp only [lRegularizedLagrangian]
    linarith
  have h := intervalIntegral.integral_mono_on hb hLag.neg (hHam.const_mul 2) hpoint
  simpa only [Pi.neg_apply, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    lRegularizedAction, lK] using h

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem lK_energy_eq_of_geodesic
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (alpha : ℝ → M) {b : ℝ} (hb : 0 ≤ b)
    (hgeo : IsLRegularizedGeodesicOn S T alpha (Ioo 0 b))
    (hcont : ContinuousOn (lRegularizedLagrangian S T alpha) (Icc 0 b))
    (hHam : IntervalIntegrable (lHamSq S T alpha) MeasureTheory.volume 0 b) :
    lK S T alpha b =
      (lRegularizedAction S T alpha 0 b - b * lRegularizedLagrangian S T alpha b) / 2 := by
  have h := integral_lHamSq_eq_boundary_of_geodesic S hS T alpha hb hgeo hcont hHam
  simp only [zero_mul, sub_zero] at h
  dsimp only [lK]
  linarith only [h]

theorem lRegularizedLagrangian_mul_le_three_mul_action_of_ancient
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hcomplete : ∀ t ∈ D.regular,
      RiemannianMetricComplete (I := I) (S.base.metric t))
    (hcurv : ∀ a b : ℝ, Icc a b ⊆ D.regular →
      ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x : M,
        normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C)
    (hR : ∀ t ∈ D.regular, ∀ x : M,
      metricAlgebraicCurvatureTensorAt (I := I) (S.base.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (T : ℝ) (alpha : ℝ → M) {b : ℝ} (hb : 0 ≤ b)
    (hregular : ∀ s ∈ Ioo 0 b, Iic (T - s ^ 2) ⊆ D.regular)
    (hgeo : IsLRegularizedGeodesicOn S T alpha (Ioo 0 b))
    (hcont : ContinuousOn (lRegularizedLagrangian S T alpha) (Icc 0 b)) :
    b * lRegularizedLagrangian S T alpha b ≤ 3 * lRegularizedAction S T alpha 0 b := by
  let G : ℝ → ℝ := fun s => s * lRegularizedLagrangian S T alpha s -
    3 * lRegularizedAction S T alpha 0 s
  have hLag : IntervalIntegrable (lRegularizedLagrangian S T alpha) MeasureTheory.volume 0 b :=
    hcont.intervalIntegrable_of_Icc hb
  have hactionCont : ContinuousOn (fun s => lRegularizedAction S T alpha 0 s) (Icc 0 b) := by
    simpa only [lRegularizedAction, uIcc_of_le hb] using
      intervalIntegral.continuousOn_primitive_interval' hLag (a := 0) left_mem_uIcc
  have hGcont : ContinuousOn G (Icc 0 b) :=
    (continuousOn_id.mul hcont).sub (continuousOn_const.mul hactionCont)
  have hcurve : IsLRegularizedCurveOn S T alpha (Ioo 0 b) (alpha 0)
      ((1 / 2 : ℝ) • lVelocity (I := I) alpha 0) := by
    refine ⟨rfl, ?_, hgeo⟩
    rw [two_smul, ← add_smul]
    norm_num
  have hderiv (s : ℝ) (hs : s ∈ Ioo 0 b) :
      HasDerivAt G (-2 * lRegularizedLagrangian S T alpha s - 4 * lHamSq S T alpha s) s := by
    have hscc : s ∈ Icc 0 b := ⟨hs.1.le, hs.2.le⟩
    let _ : Fact (s ∈ Icc 0 b) := ⟨hscc⟩
    have hhead : IntervalIntegrable (lRegularizedLagrangian S T alpha) MeasureTheory.volume 0 s :=
      hLag.mono_set (by rw [uIcc_of_le hs.1.le, uIcc_of_le hb]; exact Icc_subset_Icc le_rfl hs.2.le)
    have hFTC : HasDerivWithinAt
        (fun r => ∫ q in (0 : ℝ)..r, lRegularizedLagrangian S T alpha q)
        (lRegularizedLagrangian S T alpha s) (Icc 0 b) s :=
      intervalIntegral.integral_hasDerivWithinAt_right hhead
      (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hcont s hscc)
    have ha : HasDerivAt (fun r => lRegularizedAction S T alpha 0 r)
        (lRegularizedLagrangian S T alpha s) s :=
      hFTC.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have h := (lLagMul_deriv S hS T hcurve hs).sub (ha.const_mul 3)
    apply h.congr_deriv
    ring
  have hnonpos (s : ℝ) (hs : s ∈ Ioo 0 b) :
      -2 * lRegularizedLagrangian S T alpha s - 4 * lHamSq S T alpha s ≤ 0 := by
    have hHam := lHamSq_ge_neg_sq_mul_scalar_of_ancient S hS hcomplete hcurv hR T
      alpha (ne_of_gt hs.1) (hregular s hs)
    have hspeed := metric_inner_self_nonneg (S.base.metric (T - s ^ 2)) (alpha s)
      (lVelocity (I := I) alpha s)
    dsimp only [lRegularizedLagrangian]
    linarith
  have hanti : AntitoneOn G (Icc 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 b) hGcont
    · intro s hs
      have hs' : s ∈ Ioo 0 b := by simpa only [interior_Icc] using hs
      exact (hderiv s hs').differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Ioo 0 b := by simpa only [interior_Icc] using hs
      rw [(hderiv s hs').deriv]
      exact hnonpos s hs'
  have h := hanti ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb
  dsimp only [G] at h
  have hzero : lRegularizedAction S T alpha 0 0 = 0 := intervalIntegral.integral_same
  rw [hzero, zero_mul, mul_zero, sub_zero] at h
  linarith

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Hamilton/Ancient.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Geodesic/Naturality.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

universe uM uN uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {N : Type uN} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
variable {D : RealTimeInterval}

private lemma infty_ne_zero_nat : (∞ : WithTop ℕ∞) ≠ 0 := by decide

omit [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [IsManifold I ∞ M] [IsManifold I ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] in
private theorem mfderiv_apply_symm_apply
    (Phi : M ≃ₘ⟮I, I⟯ N) (x : M) (Y : TangentSpace I (Phi x)) :
    mfderiv I I (Phi : M → N) x
        (mfderiv I I (Phi.symm : N → M) (Phi x) Y) = Y := by
  rw [← mfderiv_symm_apply (I := I) Phi x Y]
  rw [← Phi.mfderivToContinuousLinearEquiv_coe infty_ne_zero_nat]
  exact (Phi.mfderivToContinuousLinearEquiv infty_ne_zero_nat x).apply_symm_apply Y

omit [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [IsManifold I ∞ M] [IsManifold I ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] in
private theorem mfderiv_symm_apply_apply
    (Phi : M ≃ₘ⟮I, I⟯ N) (x : M) (X : TangentSpace I x) :
    mfderiv I I (Phi.symm : N → M) (Phi x)
        (mfderiv I I (Phi : M → N) x X) = X := by
  rw [← mfderiv_symm_apply (I := I) Phi x]
  rw [← Phi.mfderivToContinuousLinearEquiv_coe infty_ne_zero_nat]
  exact (Phi.mfderivToContinuousLinearEquiv infty_ne_zero_nat x).symm_apply_apply X

omit [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [IsManifold I ∞ M] [IsManifold I ∞ N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N] in
private theorem lVelocity_pull
    (Phi : M ≃ₘ⟮I, I⟯ N) (alpha : Real → M) (s : Real) :
    lVelocity (I := I) (fun r => Phi (alpha r)) s =
      mfderiv I I (Phi : M → N) (alpha s) (lVelocity (I := I) alpha s) := by
  change (mfderiv 𝓘(Real, Real) I (Phi ∘ alpha) s) (1 : Real) = _
  rw [Phi.mfderiv_comp (by decide)]
  rfl

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)] in
omit [SigmaCompactSpace N] in
theorem lRegularizedAccel_pull
    (S : SolutionOn (I := I) (M := N) D) (Phi : M ≃ₘ⟮I, I⟯ N)
    (T s : Real) (x : M) (A : TangentSpace I x) :
    mfderiv I I (Phi : M → N) x
        (lRegularizedAccel (solutionOnPullback (I := I) S Phi) T s x A) =
      lRegularizedAccel S T s (Phi x) (mfderiv I I (Phi : M → N) x A) := by
  let SP := solutionOnPullback (I := I) S Phi
  let t := T - s ^ 2
  let g := S.base.metric t
  let Yback : TangentSpace I (Phi x) → TangentSpace I x :=
    fun Y => mfderiv I I (Phi.symm : N → M) (Phi x) Y
  apply (metricFlatEquiv (I := I) g (Phi x)).injective
  ext Y
  rw [metricFlatEquiv_apply, metricFlatEquiv_apply]
  have hY : mfderiv I I (Phi : M → N) x (Yback Y) = Y :=
    mfderiv_apply_symm_apply (I := I) Phi x Y
  have hscalar : SP.scalar t = S.scalar t ∘ (Phi : M → N) := by
    funext y
    exact scalar_pullback (I := I) S Phi t y
  have hgrad := gradientFun_pullback (I := I) g Phi (S.scalar t) x
    ((scalarSmoothOfSolution (I := I) S t).contMDiffAt.mdifferentiableAt (by simp))
  have hgradMap :
      mfderiv I I (Phi : M → N) x
          (gradientFun (I := I) (Diffeomorph.pullbackMetric (I := I) g Phi)
            (SP.scalar t) x) =
        gradientFun (I := I) g (S.scalar t) (Phi x) := by
    rw [hscalar, hgrad]
    rw [← Phi.mfderivToContinuousLinearEquiv_coe infty_ne_zero_nat]
    exact (Phi.mfderivToContinuousLinearEquiv infty_ne_zero_nat x).apply_symm_apply _
  have hric :
      SP.ricciAt t x (vec2 (Yback Y) A) =
        S.ricciAt t (Phi x)
          (vec2 Y (mfderiv I I (Phi : M → N) x A)) := by
    change metricRicci (I := I)
        (Diffeomorph.pullbackMetric (I := I) g Phi) x (vec2 (Yback Y) A) = _
    rw [metricRicci_pullback_eval (I := I) g Phi]
    congr 1
    funext q
    fin_cases q
    · exact hY
    · rfl
  calc
    g.inner (Phi x)
        (mfderiv I I (Phi : M → N) x
          (lRegularizedAccel SP T s x A)) Y =
      g.inner (Phi x) Y
        (mfderiv I I (Phi : M → N) x
          (lRegularizedAccel SP T s x A)) := g.symm _ _ _
    _ = (SP.base.metric t).inner x
        (Yback Y) (lRegularizedAccel SP T s x A) := by
          rw [show SP.base.metric t = Diffeomorph.pullbackMetric (I := I) g Phi from rfl,
            Diffeomorph.pullbackMetric_inner, hY]
    _ = 2 * s ^ 2 * (SP.base.metric t).inner x
          (gradientFun (I := I) (SP.base.metric t) (SP.scalar t) x) (Yback Y) -
        4 * s * SP.ricciAt t x (vec2 (Yback Y) A) :=
      by simpa only [t] using lRegularizedAccel_inner SP T s x A (Yback Y)
    _ = 2 * s ^ 2 * g.inner (Phi x)
          (gradientFun (I := I) g (S.scalar t) (Phi x)) Y -
        4 * s * S.ricciAt t (Phi x)
          (vec2 Y (mfderiv I I (Phi : M → N) x A)) := by
      rw [show SP.base.metric t = Diffeomorph.pullbackMetric (I := I) g Phi from rfl,
        Diffeomorph.pullbackMetric_inner, hgradMap, hY, hric]
    _ = g.inner (Phi x)
        Y (lRegularizedAccel S T s (Phi x) (mfderiv I I (Phi : M → N) x A)) := by
      simpa only [t, g] using (lRegularizedAccel_inner S T s (Phi x)
        (mfderiv I I (Phi : M → N) x A) Y).symm
    _ = g.inner (Phi x)
        (lRegularizedAccel S T s (Phi x) (mfderiv I I (Phi : M → N) x A)) Y :=
      g.symm _ _ _

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace N] in
theorem isLRegularizedCurve_pull
    (S : SolutionOn (I := I) (M := N) D) (Phi : M ≃ₘ⟮I, I⟯ N)
    (T : Real) (alpha : Real → M) (J : Set Real) (x : M)
    (Z : TangentSpace I x) (halpha :
      IsLRegularizedCurveOn (solutionOnPullback (I := I) S Phi) T alpha J x Z) :
    IsLRegularizedCurveOn S T (fun s => Phi (alpha s)) J (Phi x)
      (mfderiv I I (Phi : M → N) x Z) := by
  refine ⟨?_, ?_, ?_⟩
  · change Phi (alpha 0) = Phi x
    rw [halpha.1]
  · rw [lVelocity_pull (I := I), halpha.2.1, halpha.1]
    exact map_nsmul (mfderiv I I (Phi : M → N) x) 2 Z
  · intro s hs
    obtain ⟨ht, hmd, hvel, hacc⟩ := halpha.2.2 s hs
    refine ⟨ht, (Phi.contMDiff.mdifferentiableAt infty_ne_zero_nat).comp s hmd, ?_, ?_⟩
    · have hmap := chartRep_map_diff (I := I) Phi alpha
        (fun r => lVelocity (I := I) alpha r) s hmd hvel
      have heq :
          (fun r => lVelocity (I := I) (fun q => Phi (alpha q)) r) =
            fun r => mfderiv I I (Phi : M → N) (alpha r)
              (lVelocity (I := I) alpha r) := by
        funext r
        exact lVelocity_pull (I := I) Phi alpha r
      rw [heq]
      exact hmap
    · have hnat := covAlong_natMDiff (I := I)
        (S.base.metric (T - s ^ 2)) Phi alpha
        (fun r => lVelocity (I := I) alpha r) s hmd hvel
      have hvelEq :
          (fun r => mfderiv I I (Phi : M → N) (alpha r)
            (lVelocity (I := I) alpha r)) =
            fun r => lVelocity (I := I) (fun q => Phi (alpha q)) r := by
        funext r
        exact (lVelocity_pull (I := I) Phi alpha r).symm
      have hacc' :
          covDerivAlong (I := I)
              (Diffeomorph.pullbackMetric (I := I) (S.base.metric (T - s ^ 2)) Phi)
              alpha (fun r => lVelocity (I := I) alpha r) s =
            lRegularizedAccel (solutionOnPullback (I := I) S Phi) T s (alpha s)
              (lVelocity (I := I) alpha s) := hacc
      rw [← hvelEq, ← hnat, hacc', lRegularizedAccel_pull, lVelocity_pull]

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)] [I.Boundaryless] in
private theorem solution_pull_inv
    (S : SolutionOn (I := I) (M := N) D) (Phi : M ≃ₘ⟮I, I⟯ N) :
    solutionOnPullback (I := I) (solutionOnPullback (I := I) S Phi) Phi.symm = S := by
  cases S with
  | mk base =>
      cases base with
      | mk metric =>
          unfold solutionOnPullback
          congr 2
          funext t
          change Diffeomorph.pullbackMetric
              (Diffeomorph.pullbackMetric (metric t) Phi) Phi.symm = metric t
          rw [Diffeomorph.pullbackMetric_trans, Phi.symm_trans_self,
            Diffeomorph.pullbackMetric_refl]

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)] in
theorem lRegularizedDomain_pull
    (S : SolutionOn (I := I) (M := N) D) (Phi : M ≃ₘ⟮I, I⟯ N)
    (T : Real) (x : M) (Z : TangentSpace I x) :
    lRegularizedDomain (solutionOnPullback (I := I) S Phi) T x Z =
      lRegularizedDomain S T (Phi x) (mfderiv I I (Phi : M → N) x Z) := by
  ext s
  constructor
  · rintro ⟨alpha, J, hJopen, hJconn, h0J, hsJ, halpha⟩
    exact ⟨fun r => Phi (alpha r), J, hJopen, hJconn, h0J, hsJ,
      isLRegularizedCurve_pull (I := I) S Phi T alpha J x Z halpha⟩
  · rintro ⟨beta, J, hJopen, hJconn, h0J, hsJ, hbeta⟩
    have hdouble :
        solutionOnPullback (I := I) (solutionOnPullback (I := I) S Phi) Phi.symm = S :=
      solution_pull_inv (I := I) S Phi
    have hbeta' : IsLRegularizedCurveOn
        (solutionOnPullback (I := I) (solutionOnPullback (I := I) S Phi) Phi.symm)
        T beta J (Phi x) (mfderiv I I (Phi : M → N) x Z) := by
      rw [hdouble]
      exact hbeta
    have hback := isLRegularizedCurve_pull (I := I)
      (solutionOnPullback (I := I) S Phi) Phi.symm T beta J (Phi x)
      (mfderiv I I (Phi : M → N) x Z) hbeta'
    have hZ := mfderiv_symm_apply_apply (I := I) Phi x Z
    refine ⟨fun r => Phi.symm (beta r), J, hJopen, hJconn, h0J, hsJ, ?_⟩
    convert hback using 1 <;> simp only [Phi.symm_apply_apply, hZ]

omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lRegularizedCurve_pull
    (S : SolutionOn (I := I) (M := N) D) (hS : IsSolutionOn (I := I) S)
    (Phi : M ≃ₘ⟮I, I⟯ N) (T : Real) (x : M) (Z : TangentSpace I x) (s : Real) :
    lRegularizedCurve S T (Phi x) (mfderiv I I (Phi : M → N) x Z) s =
      Phi (lRegularizedCurve (solutionOnPullback (I := I) S Phi) T x Z s) := by
  by_cases hs : s ∈ lRegularizedDomain (solutionOnPullback (I := I) S Phi) T x Z
  · obtain ⟨J, hJopen, hJconn, h0J, hsJ, hchosen⟩ :=
      lRegularizedChosen_spec (solutionOnPullback (I := I) S Phi) T x Z hs
    have hmap := isLRegularizedCurve_pull (I := I) S Phi T
      (lRegularizedChosen (solutionOnPullback (I := I) S Phi) T x Z hs) J x Z hchosen
    have heq := lRegularizedCurve_eqOn S hS T hJopen hJconn h0J hmap hsJ
    rw [heq, lRegularizedCurve_of_mem hs]
  · have ht : s ∉ lRegularizedDomain S T (Phi x)
        (mfderiv I I (Phi : M → N) x Z) := by
      rw [← lRegularizedDomain_pull (I := I) S Phi T x Z]
      exact hs
    rw [lRegularizedCurve_of_not_mem hs, lRegularizedCurve_of_not_mem ht]

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)] in
theorem lExpDomain_pull
    (S : SolutionOn (I := I) (M := N) D) (Phi : M ≃ₘ⟮I, I⟯ N)
    (T : Real) (x : M) (Z : TangentSpace I x) :
    lExpDomain (solutionOnPullback (I := I) S Phi) T x Z =
      lExpDomain S T (Phi x) (mfderiv I I (Phi : M → N) x Z) := by
  ext tau
  simp only [lExpDomain, mem_ofPred_eq, and_congr_right_iff]
  intro _
  rw [lRegularizedDomain_pull (I := I) S Phi T x Z]

omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lExp_pull
    (S : SolutionOn (I := I) (M := N) D) (hS : IsSolutionOn (I := I) S)
    (Phi : M ≃ₘ⟮I, I⟯ N) (T : Real) (x : M) (Z : TangentSpace I x) (tau : Real) :
    lExp S T (Phi x) (mfderiv I I (Phi : M → N) x Z) tau =
      Phi (lExp (solutionOnPullback (I := I) S Phi) T x Z tau) := by
  exact lRegularizedCurve_pull (I := I) S hS Phi T x Z (Real.sqrt tau)

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  {D : RealTimeInterval}

theorem lRegularizedAccel_pullback
    (S : SolutionOn (I := J) (M := N) D) (Φ : M ≃ₘ⟮I, J⟯ N)
    (T s : ℝ) (x : M) (v : TangentSpace I x) :
    mfderiv I J Φ x (lRegularizedAccel (S.pullback Φ) T s x v) =
      lRegularizedAccel S T s (Φ x) (mfderiv I J Φ x v) := by
  let instCompleteF : CompleteSpace F := FiniteDimensional.complete ℝ F
  let g := S.base.metric (T - s ^ 2)
  have hscalar : (S.pullback Φ).scalar (T - s ^ 2) =
      S.scalar (T - s ^ 2) ∘ (Φ : M → N) := by
    funext y
    exact S.pullback_scalar Φ (T - s ^ 2) y
  have hgrad : mfderiv I J Φ x
      (gradientFun (Diffeomorph.pullbackMetricCross g Φ)
        ((S.pullback Φ).scalar (T - s ^ 2)) x) =
      gradientFun g (S.scalar (T - s ^ 2)) (Φ x) := by
    rw [hscalar, gradientFun_pullbackCross g Φ (S.scalar (T - s ^ 2)) x
      ((scalarSmoothOfSolution S (T - s ^ 2)).contMDiffAt.mdifferentiableAt (by simp))]
    rw [← Φ.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply _
  change mfderiv I J Φ x
      ((2 * s ^ 2) • gradientFun (Diffeomorph.pullbackMetricCross g Φ)
        ((S.pullback Φ).scalar (T - s ^ 2)) x -
        (4 * s) • ricciSharp (Diffeomorph.pullbackMetricCross g Φ) x v) =
      (2 * s ^ 2) • gradientFun g (S.scalar (T - s ^ 2)) (Φ x) -
        (4 * s) • ricciSharp g (Φ x) (mfderiv I J Φ x v)
  rw [map_sub, map_smul, map_smul, hgrad, ricciSharp_pullbackMetricCross]

end DifferentialGeometry.PDE.RicciFlow.Perelman

end

end
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped _root_.Manifold ContDiff

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  {D : RealTimeInterval}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [I.Boundaryless] [J.Boundaryless]
  [IsManifold I ∞ M] [IsManifold J ∞ N] [T2Space M] [T2Space N] in
theorem lVelocity_comp_diffeomorph (Φ : M ≃ₘ⟮I, J⟯ N) (alpha : ℝ → M) (s : ℝ) :
    lVelocity (I := J) (Φ ∘ alpha) s =
      mfderiv I J Φ (alpha s) (lVelocity (I := I) alpha s) := by
  change (mfderiv 𝓘(ℝ, ℝ) J (Φ ∘ alpha) s) 1 = _
  rw [Φ.mfderiv_comp (by decide)]
  rfl

theorem IsLRegularizedGeodesicOn.comp_diffeomorph
    (S : SolutionOn (I := J) (M := N) D) (Φ : M ≃ₘ⟮I, J⟯ N)
    {T : ℝ} {alpha : ℝ → M} {K : Set ℝ}
    (h : IsLRegularizedGeodesicOn (S.pullback Φ) T alpha K) :
    IsLRegularizedGeodesicOn S T (Φ ∘ alpha) K := by
  intro s hs
  obtain ⟨ht, hmd, hvel, hacc⟩ := h s hs
  refine ⟨ht, (Φ.contMDiff.mdifferentiableAt (by decide)).comp s hmd, ?_, ?_⟩
  · have hmap := chartRep_map_diff Φ alpha
      (fun r => lVelocity (I := I) alpha r) s hmd hvel
    simpa only [← lVelocity_comp_diffeomorph, Function.comp_def] using hmap
  · have hnat := covDerivAlong_pullback (S.base.metric (T - s ^ 2)) Φ alpha
      (fun r => lVelocity (I := I) alpha r) s hmd hvel
    change covDerivAlong
      (Diffeomorph.pullbackMetricCross (S.base.metric (T - s ^ 2)) Φ) alpha
      (fun r => lVelocity (I := I) alpha r) s = _ at hacc
    rw [hacc, lRegularizedAccel_pullback] at hnat
    simpa only [← lVelocity_comp_diffeomorph, Function.comp_def] using hnat.symm


theorem isLRegularizedGeodesicOn_pullback_iff
    (S : SolutionOn (I := J) (M := N) D) (Φ : M ≃ₘ⟮I, J⟯ N)
    {T : ℝ} {alpha : ℝ → M} {K : Set ℝ} :
    IsLRegularizedGeodesicOn (S.pullback Φ) T alpha K ↔
      IsLRegularizedGeodesicOn S T (Φ ∘ alpha) K := by
  constructor
  · exact IsLRegularizedGeodesicOn.comp_diffeomorph S Φ
  · intro h
    have hsource : IsLRegularizedGeodesicOn
        ((S.pullback Φ).pullback Φ.symm) T (Φ ∘ alpha) K := by
      simpa only [SolutionOn.pullback_symm] using h
    have h' := IsLRegularizedGeodesicOn.comp_diffeomorph (S.pullback Φ) Φ.symm hsource
    have heq : Φ.symm ∘ (Φ ∘ alpha) = alpha := by
      funext s
      exact Φ.symm_apply_apply (alpha s)
    rw [heq] at h'
    exact h'

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Geodesic/Naturality.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientTerminalMinimizer.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood Set
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance ancientTerminalMinimizerTopology : TopologicalSpace F.M := F.topology
local instance ancientTerminalMinimizerCharted : ChartedSpace H F.M := F.charted
local instance ancientTerminalMinimizerSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientTerminalMinimizerT2 : T2Space F.M := F.t2
local instance ancientTerminalMinimizerSigma : SigmaCompactSpace F.M := F.sigmaCompact

private theorem exists_lRegularized_minimizer_of_ancient_of_innerProductSpace
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (x y : F.M) {tau : ℝ} (htau : 0 < tau) :
    ∃ alpha : ℝ → F.M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧
      alpha 0 = x ∧ alpha (Real.sqrt tau) = y ∧
      IsLRegularizedGeodesicOn F.S 0 alpha (Ioc 0 (Real.sqrt tau)) ∧
      lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
        lCost F.S 0 x (alpha (Real.sqrt tau)) tau := by
  obtain ⟨alpha, halpha, hgeo, ha0, hab, hact, _⟩ :=
    exists_lRegularizedMin_contMDiff_one_regularizedGeodesicOn_of_ancient F hF x y htau
  have hb : 0 < Real.sqrt tau := Real.sqrt_pos.mpr htau
  have hregb : 0 - (Real.sqrt tau) ^ 2 ∈ ancientTimeInterval.regular := by
    rw [ancientTimeInterval_regular, mem_Iio, zero_sub]
    exact neg_neg_of_pos (sq_pos_of_pos hb)
  obtain ⟨beta, hbeta, heq, hgeob⟩ :=
    exists_lRegularizedGeodesic_extension_Ioc_of_contMDiff_one
      F.S F.isSolution 0 hb halpha hregb hgeo
  have hb0 : beta 0 = x := (heq ⟨le_rfl, hb.le⟩).trans ha0
  have hbb : beta (Real.sqrt tau) = y := (heq ⟨hb.le, le_rfl⟩).trans hab
  refine ⟨beta, hbeta, hb0, hbb, hgeob, ?_⟩
  rw [hbb, ← hact]
  apply lRegularizedAction_congr F.S 0
  intro s hs
  rw [uIoo_of_le hb.le] at hs
  exact heq ⟨hs.1.le, hs.2.le⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood Set
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance ancientTerminalTopology : TopologicalSpace F.M := F.topology
local instance ancientTerminalCharted : ChartedSpace H F.M := F.charted
local instance ancientTerminalSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientTerminalT2 : T2Space F.M := F.t2
local instance ancientTerminalSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem exists_lRegularized_minimizer_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (x y : F.M) {tau : ℝ} (htau : 0 < tau) :
    ∃ alpha : ℝ → F.M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧
      alpha 0 = x ∧ alpha (Real.sqrt tau) = y ∧
      IsLRegularizedGeodesicOn F.S 0 alpha (Ioc 0 (Real.sqrt tau)) ∧
      lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
        lCost F.S 0 x (alpha (Real.sqrt tau)) tau := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  let J := I.transContinuousLinearEquiv e
  let Phi : F.M ≃ₘ⟮I, J⟯ F.M := ContinuousLinearEquiv.toTransContinuousLinearEquiv I F.M e
  let G := F.pullback Phi.symm
  have hG : IsAncientKappaSolution kappa G := F.pullback_isAncientKappaSolution Phi.symm hF
  obtain ⟨alpha, halpha, hstart, hend, hgeo, haction⟩ :=
    exists_lRegularized_minimizer_of_ancient_of_innerProductSpace G hG x y htau
  refine ⟨alpha, ?_, hstart, hend, ?_, ?_⟩
  · exact (Phi.symm.contMDiff.of_le (by simp)).comp halpha
  · exact hgeo.comp_diffeomorph F.S Phi.symm
  · change lRegularizedAction (F.S.pullback Phi.symm) 0 alpha 0 (Real.sqrt tau) =
      lCost (F.S.pullback Phi.symm) 0 x (alpha (Real.sqrt tau)) tau at haction
    exact (lRegularizedAction_pullback F.S Phi.symm 0 alpha 0 (Real.sqrt tau)).symm.trans
      (haction.trans (lCost_pullback F.S Phi.symm 0 x (alpha (Real.sqrt tau)) tau))

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientTerminalMinimizer.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientEndpoint.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Set MeasureTheory Filter Function
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff


universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance ancientEndpointTopology : TopologicalSpace F.M := F.topology
local instance ancientEndpointCharted : ChartedSpace H F.M := F.charted
local instance ancientEndpointSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientEndpointC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance ancientEndpointT2 : T2Space F.M := F.t2
local instance ancientEndpointSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem lRegularizedLagrangian_mul_le_three_mul_action_of_ancientKappa
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (alpha : ℝ → F.M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    {b : ℝ} (hb : 0 ≤ b)
    (hgeo : IsLRegularizedGeodesicOn F.S 0 alpha (Ioo 0 b)) :
    b * lRegularizedLagrangian F.S 0 alpha b ≤ 3 * lRegularizedAction F.S 0 alpha 0 b := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : NeZero (Module.finrank ℝ E) := ⟨by
    obtain ⟨t, ht, x, hx⟩ := hF.notFlat
    exact finrank_ne_zero_of_normSq0S_ne_zero (F.S.base.metric t) x (by norm_num : 0 < 4)
      (F.S.base.rm04 t x) hx⟩
  have hcomplete : ∀ t ∈ ancientTimeInterval.regular,
      RiemannianMetricComplete (I := I) (F.S.base.metric t) :=
    fun t ht => ⟨hF.complete t (ancientTimeInterval.regular_subset ht)⟩
  have hR : ∀ t ∈ ancientTimeInterval.regular, ∀ x : F.M,
      metricAlgebraicCurvatureTensorAt (I := I) (F.S.base.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) := by
    intro t ht x
    apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
    intro n c v w
    have h := hF.nonnegativeCurvatureOperator t (ancientTimeInterval.regular_subset ht) x n c v w
    simpa only [algebraicCurvatureOperatorQuadraticEval, metricAlgebraicCurvatureTensorAt,
      tensor04StandardAt, SolutionFamily.rm04, metricRm04_apply] using h
  have hregular : ∀ s ∈ Ioo 0 b, Iic ((0 : ℝ) - s ^ 2) ⊆ ancientTimeInterval.regular := by
    intro s hs t ht
    rw [ancientTimeInterval_regular]
    exact mem_Iio.mpr (lt_of_le_of_lt (mem_Iic.mp ht) (by nlinarith [sq_pos_of_pos hs.1]))
  have hLag := lRegularizedLagrangian_continuousOn_carrier F.S F.isSolution alpha halpha
  have hcont : ContinuousOn (lRegularizedLagrangian F.S 0 alpha) (Icc 0 b) := by
    apply hLag.comp (continuous_const.prodMk continuous_id).continuousOn
    intro r hr
    change (0 : ℝ) - r ^ 2 ∈ ancientTimeInterval.carrier
    simpa only [ancientTimeInterval_carrier, mem_Iic, zero_sub] using neg_nonpos.mpr (sq_nonneg r)
  exact lRegularizedLagrangian_mul_le_three_mul_action_of_ancient F.S F.isSolution hcomplete
    (ancientKappa_regularSlabBound_finrank F hF) hR 0 alpha hb hregular hgeo hcont

theorem scalar_le_three_mul_redLength_div_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {tau : ℝ} (htau : 0 < tau) :
    F.S.scalar (-tau) q ≤ 3 * redLength F.S 0 p q tau / tau := by
  obtain ⟨alpha, halpha, _hstart, hend, hgeo, hcost⟩ :=
    exists_lRegularized_minimizer_of_ancient F hF p q htau
  rw [← hend]
  have hsqrt : 0 < Real.sqrt tau := Real.sqrt_pos.mpr htau
  have henergy := lRegularizedLagrangian_mul_le_three_mul_action_of_ancientKappa F hF alpha
    halpha hsqrt.le (fun s hs => hgeo s ⟨hs.1, hs.2.le⟩)
  have hspeed := metric_inner_self_nonneg (F.S.base.metric (-tau)) (alpha (Real.sqrt tau))
    (lVelocity (I := I) alpha (Real.sqrt tau))
  rw [hcost] at henergy
  dsimp only [lRegularizedLagrangian] at henergy
  rw [Real.sq_sqrt htau.le, zero_sub] at henergy
  have hbound : 2 * Real.sqrt tau * tau * F.S.scalar (-tau) (alpha (Real.sqrt tau)) ≤
      3 * lCost F.S 0 p (alpha (Real.sqrt tau)) tau := by
    nlinarith [mul_nonneg hsqrt.le hspeed]
  unfold redLength
  apply (le_div_iff₀ htau).mpr
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (mul_pos (by norm_num) hsqrt)).mpr
  nlinarith

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood Set MeasureTheory
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

private local instance tailScalarTopology : TopologicalSpace F.M := F.topology
private local instance tailScalarCharted : ChartedSpace H F.M := F.charted
private local instance tailScalarSmooth : IsManifold I ∞ F.M := F.smooth
private local instance tailScalarT2 : T2Space F.M := F.t2
private local instance tailScalarSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem scalar_le_three_mul_action_div_cube_on_tail_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (alpha : ℝ → F.M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    {c s b : ℝ} (hc : 0 < c) (hcs : c ≤ s) (hsb : s ≤ b)
    (hgeo : IsLRegularizedGeodesicOn F.S 0 alpha (Ioo 0 b)) :
    F.S.scalar (-(s ^ 2)) (alpha s) ≤
      3 * lRegularizedAction F.S 0 alpha 0 b / (2 * c ^ 3) := by
  have hs : 0 < s := hc.trans_le hcs
  have henergy := lRegularizedLagrangian_mul_le_three_mul_action_of_ancientKappa
    F hF alpha halpha hs.le (fun r hr => hgeo r ⟨hr.1, hr.2.trans_le hsb⟩)
  have hscalar (r : ℝ) : 0 ≤ F.S.scalar (0 - r ^ 2) (alpha r) := by
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    exact (hC (0 - r ^ 2) (by
      simpa only [ancientTimeInterval_carrier, mem_Iic, zero_sub] using
        neg_nonpos.mpr (sq_nonneg r)) (alpha r)).1
  have hlag (r : ℝ) : 0 ≤ lRegularizedLagrangian F.S 0 alpha r := by
    change 0 ≤ (1 / 2 : ℝ) * lRegularizedSpeedSq F.S 0 alpha r +
      2 * r ^ 2 * F.S.scalar (0 - r ^ 2) (alpha r)
    exact add_nonneg (mul_nonneg (by norm_num) (lRegularizedSpeedSq_nonneg F.S 0 alpha r))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg r)) (hscalar r))
  have hcont : ContinuousOn (lRegularizedLagrangian F.S 0 alpha) (Icc 0 b) := by
    apply (lRegularizedLagrangian_continuousOn_carrier F.S F.isSolution alpha halpha).comp
      (continuous_const.prodMk continuous_id).continuousOn
    intro r _
    change (0 : ℝ) - r ^ 2 ∈ ancientTimeInterval.carrier
    simpa only [ancientTimeInterval_carrier, mem_Iic, zero_sub] using
      neg_nonpos.mpr (sq_nonneg r)
  have hint : IntervalIntegrable (lRegularizedLagrangian F.S 0 alpha) volume 0 b :=
    hcont.intervalIntegrable_of_Icc (hs.le.trans hsb)
  have haction : lRegularizedAction F.S 0 alpha 0 s ≤
      lRegularizedAction F.S 0 alpha 0 b :=
    intervalIntegral.integral_mono_interval le_rfl hs.le hsb
      (Filter.Eventually.of_forall hlag) hint
  change s * ((1 / 2 : ℝ) * lRegularizedSpeedSq F.S 0 alpha s +
      2 * s ^ 2 * F.S.scalar (0 - s ^ 2) (alpha s)) ≤
    3 * lRegularizedAction F.S 0 alpha 0 s at henergy
  have hspeed := lRegularizedSpeedSq_nonneg F.S 0 alpha s
  have hpotential : F.S.scalar (0 - s ^ 2) (alpha s) * (2 * s ^ 3) ≤
      3 * lRegularizedAction F.S 0 alpha 0 s := by
    nlinarith [mul_nonneg hs.le hspeed]
  have hcube : c ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hc.le hcs 3
  rw [← zero_sub (s ^ 2)]
  apply (le_div_iff₀ (by positivity : 0 < 2 * c ^ 3)).mpr
  calc
    F.S.scalar (0 - s ^ 2) (alpha s) * (2 * c ^ 3) ≤
        F.S.scalar (0 - s ^ 2) (alpha s) * (2 * s ^ 3) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcube (by norm_num)) (hscalar s)
    _ ≤ 3 * lRegularizedAction F.S 0 alpha 0 s := hpotential
    _ ≤ 3 * lRegularizedAction F.S 0 alpha 0 b :=
      mul_le_mul_of_nonneg_left haction (by norm_num)

theorem scalar_le_twenty_four_mul_redLength_div_on_half_tail_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (alpha : ℝ → F.M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    (p : F.M) {tau s : ℝ} (htau : 0 < tau)
    (hs : s ∈ Icc (Real.sqrt tau / 2) (Real.sqrt tau))
    (hgeo : IsLRegularizedGeodesicOn F.S 0 alpha (Ioo 0 (Real.sqrt tau)))
    (hcost : lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
      lCost F.S 0 p (alpha (Real.sqrt tau)) tau) :
    F.S.scalar (-(s ^ 2)) (alpha s) ≤
      24 * redLength F.S 0 p (alpha (Real.sqrt tau)) tau / tau := by
  have hb : 0 < Real.sqrt tau := Real.sqrt_pos.mpr htau
  have h := scalar_le_three_mul_action_div_cube_on_tail_of_ancient F hF alpha halpha
    (half_pos hb) hs.1 hs.2 hgeo
  rw [hcost] at h
  convert h using 1
  unfold redLength
  have hden : 2 * (Real.sqrt tau / 2) ^ 3 = Real.sqrt tau * tau / 4 := by
    calc
      2 * (Real.sqrt tau / 2) ^ 3 = Real.sqrt tau * (Real.sqrt tau) ^ 2 / 4 := by ring
      _ = Real.sqrt tau * tau / 4 := by rw [Real.sq_sqrt htau.le]
  rw [hden]
  field_simp
  ring

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientEndpoint.lean ======
