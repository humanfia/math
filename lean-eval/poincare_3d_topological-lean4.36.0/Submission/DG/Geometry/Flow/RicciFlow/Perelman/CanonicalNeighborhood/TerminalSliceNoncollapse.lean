-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ClosedWindowScalarPropagation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ModelCurvaturePropagation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ParabolicBallOfCylinder.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalSliceNoncollapse.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.LocalPropagation
import Submission.DG.Analysis.Calculus.Derivative.LeftEndpoint
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedGoodPointBounds
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedUniformCurvature
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientKappaModelCurvatureWindow
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RmNormFromEigenvalues
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Parabolic
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Restriction
import Submission.DG.Geometry.Measure.OpenSubtypeVolume
import Submission.DG.Geometry.Curvature.RicciRestriction
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Restriction
import Submission.DG.Geometry.Comparison.Distance.Continuity
import Submission.DG.Geometry.Curvature.Bounds.ScalarNorm

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ClosedWindowScalarPropagation.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u uE uH

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open Bundle DifferentialGeometry.Tensor0SBundle
open Filter
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [T2Space M]
variable {D : RealTimeInterval}


theorem scalar_le_of_left_derivative_bounds
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    {CStar Q Hd L t0 s v : Real} {z y : M}
    (hCStar : 0 ≤ CStar) (hQ : 0 < Q) (hL1 : 1 ≤ L)
    (hHd : 2 * localPropagationRadius CStar ≤ Hd)
    (hJ : Set.Icc (t0 - Hd / Q) t0 ⊆ D.carrier)
    (hleft : ∀ rho ∈ Set.Icc (t0 - Hd / Q) t0, D.carrier ∈ 𝓝[≤] rho)
    (hbound : ∀ (w : M) (t : Real), t ∈ Set.Icc (t0 - Hd / Q) t0 →
      2 * Q ≤ S.scalar t w →
      (∀ a : TangentSpace I w, |scalarDifferential (I := I) S t w a| ≤
        2 * CStar * (S.scalar t w * Real.sqrt (S.scalar t w)) *
          Real.sqrt ((S.base.metric t).inner w a a)) ∧
      |derivWithin (fun rho : Real => S.scalar rho w) (Set.Iic t) t| ≤
        CStar * S.scalar t w ^ 2)
    (hs : s ∈ Set.Icc (t0 - Hd / (2 * Q)) t0)
    (hz : S.scalar s z ≤ Q * (L - 1))
    (hy : y ∈ riemannianClosedBallOf (I := I) (S.base.metric s) z
      (localPropagationRadius CStar / Real.sqrt (Q * L)))
    (hv : v ∈ Set.Icc (s - localPropagationRadius CStar / (Q * L)) s) :
    S.scalar v y ≤ 4 * (Q * L) := by
  have hLpos : (0 : Real) < L := lt_of_lt_of_le zero_lt_one hL1
  have hP : (0 : Real) < Q * L := mul_pos hQ hLpos
  have hQL : Q ≤ Q * L := by nlinarith
  have hcpos : 0 < localPropagationRadius CStar := localPropagationRadius_pos hCStar
  have hcsmall : CStar * localPropagationRadius CStar < 1 / 20 :=
    mul_localPropagationRadius_lt hCStar
  have hQinv : (0 : Real) < Q⁻¹ := inv_pos.2 hQ
  have hcQpos : (0 : Real) < localPropagationRadius CStar / Q := div_pos hcpos hQ
  have hshift : localPropagationRadius CStar / (Q * L) ≤ localPropagationRadius CStar / Q :=
    div_le_div_of_nonneg_left hcpos.le hQ hQL
  have hhalf : Hd / (2 * Q) + localPropagationRadius CStar / Q ≤ Hd / Q := by
    have e1 : Hd / (2 * Q) = Hd / 2 * Q⁻¹ := by
      field_simp
    have e2 : localPropagationRadius CStar / Q = localPropagationRadius CStar * Q⁻¹ :=
      div_eq_mul_inv _ _
    have e3 : Hd / Q = Hd * Q⁻¹ := div_eq_mul_inv _ _
    rw [e1, e2, e3, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hQinv.le
  have hsJ : s ∈ Set.Icc (t0 - Hd / Q) t0 := by
    refine ⟨?_, hs.2⟩
    have h1 := hs.1
    linarith
  have hwin : Set.Icc (s - localPropagationRadius CStar / (Q * L)) s ⊆
      Set.Icc (t0 - Hd / Q) t0 := by
    intro w hw
    refine ⟨?_, le_trans hw.2 hs.2⟩
    have h1 := hs.1
    have h2 := hw.1
    linarith
  have hradpos : 0 < localPropagationRadius CStar / Real.sqrt (Q * L) :=
    div_pos hcpos (Real.sqrt_pos.2 hP)
  have hsqP : (0 : Real) < Real.sqrt (Q * L) := Real.sqrt_pos.2 hP
  obtain ⟨gam, hgam, hgam0, hgam1, hspeed⟩ :=
    exists_path_lintegral_speed_lt_of_mem_closedBall (I := I) (S.base.metric s)
      hradpos.le hradpos hy
  have hspeed2 := hspeed.le
  rw [show localPropagationRadius CStar / Real.sqrt (Q * L) +
        localPropagationRadius CStar / Real.sqrt (Q * L) =
      2 * (localPropagationRadius CStar / Real.sqrt (Q * L)) from by ring] at hspeed2
  have hbudnn : (0 : Real) ≤ 2 * (localPropagationRadius CStar / Real.sqrt (Q * L)) := by
    positivity
  have hstep1 : S.scalar s y ≤ 3 * (Q * L) := by
    have hcont : ContinuousOn (fun sig : Real => S.scalar s (gam sig)) (Set.Icc 0 1) :=
      (((scalarSmoothOfSolution (I := I) S s).continuous).comp hgam.continuous).continuousOn
    have hkey : ∀ t ∈ Set.Icc (0 : Real) 1,
        (fun sig : Real => S.scalar s (gam sig)) t ≤ 3 * (Q * L) := by
      refine forall_le_of_no_crossing (B := 2 * Q) (by linarith) hcont ?_
      intro uu vv h0u huv hv1 hge hstart hend
      have hsub : Set.Icc uu vv ⊆ Set.Icc (0 : Real) 1 := Set.Icc_subset_Icc h0u hv1
      have hpos : ∀ w ∈ Set.Icc uu vv, 0 < S.scalar s (gam w) := by
        intro w hw
        exact lt_of_lt_of_le (by linarith) (hge w hw)
      have hderiv : ∀ w ∈ Set.Icc uu vv,
          HasDerivAt (fun sig : Real => (Real.sqrt (S.scalar s (gam sig)))⁻¹)
            (-(1 / (2 * Real.sqrt (S.scalar s (gam w))) *
                scalarDifferential (I := I) S s (gam w)
                  (mfderiv 𝓘(Real, Real) I gam w (realTangentOne w))) /
                Real.sqrt (S.scalar s (gam w)) ^ 2) w := by
        intro w hw
        exact hasDerivAt_inv_sqrt (hasDerivAt_scalar_comp (I := I) S s hgam w) (hpos w hw)
      have hbdd : ∀ w ∈ Set.Icc uu vv,
          |-(1 / (2 * Real.sqrt (S.scalar s (gam w))) *
              scalarDifferential (I := I) S s (gam w)
                (mfderiv 𝓘(Real, Real) I gam w (realTangentOne w))) /
              Real.sqrt (S.scalar s (gam w)) ^ 2| ≤
            CStar * Real.sqrt ((S.base.metric s).inner (gam w)
              (mfderiv 𝓘(Real, Real) I gam w (realTangentOne w))
              (mfderiv 𝓘(Real, Real) I gam w (realTangentOne w))) := by
        intro w hw
        refine abs_deriv_inv_sqrt_le (hpos w hw) ?_
        have hgd := (hbound (gam w) s hsJ (hge w hw)).1
          (mfderiv 𝓘(Real, Real) I gam w (realTangentOne w))
        have hring : 2 * (CStar * Real.sqrt ((S.base.metric s).inner (gam w)
              (mfderiv 𝓘(Real, Real) I gam w (realTangentOne w))
              (mfderiv 𝓘(Real, Real) I gam w (realTangentOne w)))) *
            (S.scalar s (gam w) * Real.sqrt (S.scalar s (gam w))) =
          2 * CStar * (S.scalar s (gam w) * Real.sqrt (S.scalar s (gam w))) *
            Real.sqrt ((S.base.metric s).inner (gam w)
              (mfderiv 𝓘(Real, Real) I gam w (realTangentOne w))
              (mfderiv 𝓘(Real, Real) I gam w (realTangentOne w))) := by
          ring
        rw [hring]
        exact hgd
      have hbud : |(Real.sqrt (S.scalar s (gam vv)))⁻¹ -
          (Real.sqrt (S.scalar s (gam uu)))⁻¹| ≤
            CStar * (2 * (localPropagationRadius CStar / Real.sqrt (Q * L))) :=
        abs_sub_le_of_hasDerivAt_of_lintegral_le
          (f := fun sig : Real => (Real.sqrt (S.scalar s (gam sig)))⁻¹)
          (a := uu) (b := vv)
          (v := fun w : Real => Real.sqrt ((S.base.metric s).inner (gam w)
            (mfderiv 𝓘(Real, Real) I gam w (realTangentOne w))
            (mfderiv 𝓘(Real, Real) I gam w (realTangentOne w))))
          huv hsub hCStar hbudnn hderiv hbdd hspeed2
      have huupos : 0 < S.scalar s (gam uu) := hpos uu (Set.left_mem_Icc.2 huv)
      have hstart' : S.scalar s (gam uu) ≤ max (2 * Q) (S.scalar s (gam 0)) := hstart
      rw [hgam0] at hstart'
      have hend' : 3 * (Q * L) ≤ S.scalar s (gam vv) := hend
      have hstart2 : S.scalar s (gam uu) ≤ 2 * (Q * L) := by
        refine le_trans hstart' (max_le (by linarith) ?_)
        nlinarith [hz, hP, hQ]
      have hA : (Real.sqrt (2 * (Q * L)))⁻¹ ≤ (Real.sqrt (S.scalar s (gam uu)))⁻¹ := by
        have h2 := one_div_le_one_div_of_le (Real.sqrt_pos.2 huupos)
          (Real.sqrt_le_sqrt hstart2)
        rwa [one_div, one_div] at h2
      have hB : (Real.sqrt (S.scalar s (gam vv)))⁻¹ ≤ (Real.sqrt (3 * (Q * L)))⁻¹ := by
        have h2 := one_div_le_one_div_of_le
          (Real.sqrt_pos.2 (by linarith : (0 : Real) < 3 * (Q * L)))
          (Real.sqrt_le_sqrt hend')
        rwa [one_div, one_div] at h2
      have hgapEq : (Real.sqrt (2 * (Q * L)))⁻¹ - (Real.sqrt (3 * (Q * L)))⁻¹ =
          ((Real.sqrt 2)⁻¹ - (Real.sqrt 3)⁻¹) * (Real.sqrt (Q * L))⁻¹ := by
        rw [Real.sqrt_mul (by norm_num : (0 : Real) ≤ 2),
          Real.sqrt_mul (by norm_num : (0 : Real) ≤ 3), mul_inv, mul_inv]
        ring
      have hbudEq : CStar * (2 * (localPropagationRadius CStar / Real.sqrt (Q * L))) =
          2 * (CStar * localPropagationRadius CStar) * (Real.sqrt (Q * L))⁻¹ := by
        rw [div_eq_mul_inv]
        ring
      have hnum : 2 * (CStar * localPropagationRadius CStar) <
          (Real.sqrt 2)⁻¹ - (Real.sqrt 3)⁻¹ := by
        linarith [one_div_ten_lt_inv_sqrt_two_sub_inv_sqrt_three]
      have hfin : CStar * (2 * (localPropagationRadius CStar / Real.sqrt (Q * L))) <
          (Real.sqrt (2 * (Q * L)))⁻¹ - (Real.sqrt (3 * (Q * L)))⁻¹ := by
        rw [hgapEq, hbudEq]
        exact mul_lt_mul_of_pos_right hnum (inv_pos.2 hsqP)
      have hdrop : (Real.sqrt (2 * (Q * L)))⁻¹ - (Real.sqrt (3 * (Q * L)))⁻¹ ≤
          CStar * (2 * (localPropagationRadius CStar / Real.sqrt (Q * L))) := by
        refine le_trans ?_ hbud
        linarith [hA, hB, neg_le_abs ((Real.sqrt (S.scalar s (gam vv)))⁻¹ -
          (Real.sqrt (S.scalar s (gam uu)))⁻¹)]
      linarith
    have h1 : S.scalar s (gam 1) ≤ 3 * (Q * L) := hkey 1 ⟨by norm_num, le_rfl⟩
    rwa [hgam1] at h1
  have hvs : v ≤ s := hv.2
  have hsv : (0 : Real) ≤ s - v := by linarith
  have hsvle : s - v ≤ localPropagationRadius CStar / (Q * L) := by
    have h1 := hv.1
    linarith
  have htimes : ∀ sg ∈ Set.Icc (0 : Real) 1,
      s - sg * (s - v) ∈ Set.Icc (s - localPropagationRadius CStar / (Q * L)) s := by
    intro sg hsg
    exact ⟨by nlinarith [hsg.1, hsg.2], by nlinarith [hsg.1]⟩
  have hdiffy : ∀ rho ∈ Set.Icc (s - localPropagationRadius CStar / (Q * L)) s,
      HasDerivWithinAt (fun sigma : Real => S.scalar sigma y)
        (derivWithin (fun sigma : Real => S.scalar sigma y) (Set.Iic rho) rho) D.carrier rho := by
    intro rho hrho
    exact DifferentialGeometry.Analysis.hasDerivWithinAt_left_of_mem_nhdsLE
      (hS.scalarTime (K := D.carrier) (hJ (hwin hrho)) Set.Subset.rfl y)
      (hleft rho (hwin hrho))
  have hftd : ∀ sg ∈ Set.Icc (0 : Real) 1,
      HasDerivWithinAt (fun sig : Real => S.scalar (s - sig * (s - v)) y)
        (derivWithin (fun rho : Real => S.scalar rho y) (Set.Iic (s - sg * (s - v)))
          (s - sg * (s - v)) * -(s - v)) (Set.Icc 0 1) sg := by
    intro sg hsg
    have hline : HasDerivAt (fun sig : Real => s - sig * (s - v)) (-(s - v)) sg := by
      simpa using ((hasDerivAt_id sg).mul_const (s - v)).const_sub s
    exact (hdiffy _ (htimes sg hsg)).comp (h := fun sig : Real => s - sig * (s - v)) sg
      hline.hasDerivWithinAt
      (fun r hr => hJ (hwin (htimes r hr)))
  have hcontT : ContinuousOn (fun sig : Real => S.scalar (s - sig * (s - v)) y)
      (Set.Icc 0 1) := fun sg hsg => (hftd sg hsg).continuousWithinAt
  have hkeyT : ∀ t ∈ Set.Icc (0 : Real) 1,
      (fun sig : Real => S.scalar (s - sig * (s - v)) y) t ≤ 4 * (Q * L) := by
    refine forall_le_of_no_crossing (B := 2 * Q) (by linarith) hcontT ?_
    intro uu vv h0u huv hv1 hge hstart hend
    have hsub : Set.Icc uu vv ⊆ Set.Icc (0 : Real) 1 := Set.Icc_subset_Icc h0u hv1
    have hpos : ∀ w ∈ Set.Icc uu vv, 0 < S.scalar (s - w * (s - v)) y := by
      intro w hw
      exact lt_of_lt_of_le (by linarith) (hge w hw)
    have hderiv : ∀ w ∈ Set.Icc uu vv,
        HasDerivWithinAt (fun sig : Real => (S.scalar (s - sig * (s - v)) y)⁻¹)
          (-(derivWithin (fun rho : Real => S.scalar rho y) (Set.Iic (s - w * (s - v))) (s - w * (s - v)) *
              -(s - v)) / S.scalar (s - w * (s - v)) y ^ 2) (Set.Icc uu vv) w := by
      intro w hw
      exact ((hftd w (hsub hw)).inv (ne_of_gt (hpos w hw))).mono hsub
    have hbdd : ∀ w ∈ Set.Icc uu vv,
        ‖-(derivWithin (fun rho : Real => S.scalar rho y) (Set.Iic (s - w * (s - v))) (s - w * (s - v)) *
            -(s - v)) / S.scalar (s - w * (s - v)) y ^ 2‖ ≤ CStar * (s - v) := by
      intro w hw
      rw [Real.norm_eq_abs]
      refine abs_deriv_inv_le (hpos w hw) ?_
      have htb := (hbound y (s - w * (s - v)) (hwin (htimes w (hsub hw))) (hge w hw)).2
      have habs : |derivWithin (fun rho : Real => S.scalar rho y) (Set.Iic (s - w * (s - v))) (s - w * (s - v)) * -(s - v)|
          = |derivWithin (fun rho : Real => S.scalar rho y) (Set.Iic (s - w * (s - v))) (s - w * (s - v))| * (s - v) := by
        rw [abs_mul, abs_neg, abs_of_nonneg hsv]
      rw [habs]
      nlinarith [htb, hsv, sq_nonneg (S.scalar (s - w * (s - v)) y)]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbdd
      (convex_Icc uu vv) (Set.left_mem_Icc.2 huv) (Set.right_mem_Icc.2 huv)
    have hlen : ‖vv - uu‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : Real) ≤ vv - uu)]
      linarith
    have hCnn : (0 : Real) ≤ CStar * (s - v) := mul_nonneg hCStar hsv
    have hbud : ‖(S.scalar (s - vv * (s - v)) y)⁻¹ - (S.scalar (s - uu * (s - v)) y)⁻¹‖ ≤
        CStar * (s - v) := by
      refine le_trans hmvt ?_
      nlinarith [hlen, hCnn]
    have huupos : 0 < S.scalar (s - uu * (s - v)) y := hpos uu (Set.left_mem_Icc.2 huv)
    have hstart' : S.scalar (s - uu * (s - v)) y ≤
        max (2 * Q) (S.scalar (s - 0 * (s - v)) y) := hstart
    rw [zero_mul, sub_zero] at hstart'
    have hend' : 4 * (Q * L) ≤ S.scalar (s - vv * (s - v)) y := hend
    have hstart2 : S.scalar (s - uu * (s - v)) y ≤ 3 * (Q * L) :=
      le_trans hstart' (max_le (by linarith) hstep1)
    have hA : (3 * (Q * L))⁻¹ ≤ (S.scalar (s - uu * (s - v)) y)⁻¹ := by
      have h2 := one_div_le_one_div_of_le huupos hstart2
      rwa [one_div, one_div] at h2
    have hB : (S.scalar (s - vv * (s - v)) y)⁻¹ ≤ (4 * (Q * L))⁻¹ := by
      have h2 := one_div_le_one_div_of_le (by linarith : (0 : Real) < 4 * (Q * L)) hend'
      rwa [one_div, one_div] at h2
    have hgapEq : (3 * (Q * L))⁻¹ - (4 * (Q * L))⁻¹ = 1 / 12 * (Q * L)⁻¹ := by
      rw [mul_inv, mul_inv]
      ring
    have hbudLe : CStar * (s - v) ≤ CStar * localPropagationRadius CStar * (Q * L)⁻¹ := by
      have h1 : s - v ≤ localPropagationRadius CStar * (Q * L)⁻¹ := by
        rw [← div_eq_mul_inv]
        exact hsvle
      nlinarith [hCStar, h1]
    have hfin : CStar * localPropagationRadius CStar * (Q * L)⁻¹ < 1 / 12 * (Q * L)⁻¹ :=
      mul_lt_mul_of_pos_right (by linarith) (inv_pos.2 hP)
    have hdrop : (3 * (Q * L))⁻¹ - (4 * (Q * L))⁻¹ ≤ CStar * (s - v) := by
      refine le_trans ?_ hbud
      rw [Real.norm_eq_abs]
      linarith [hA, hB, neg_le_abs ((S.scalar (s - vv * (s - v)) y)⁻¹ -
        (S.scalar (s - uu * (s - v)) y)⁻¹)]
    rw [hgapEq] at hdrop
    linarith
  have hfinal : S.scalar (s - 1 * (s - v)) y ≤ 4 * (Q * L) := hkeyT 1 ⟨by norm_num, le_rfl⟩
  rwa [one_mul, sub_sub_cancel] at hfinal

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ClosedWindowScalarPropagation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ModelCurvaturePropagation.lean ======
section



set_option autoImplicit false
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

private local instance propagationC1 {M : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M] : IsManifold I3 1 M :=
  IsManifold.of_le (n := ∞) (by decide)


theorem NormalizedSequence.carrier_mem_nhdsLE
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (i : ℕ) {t : ℝ} (ht : t ∈ Icc (-X.depth i) 0) :
    (X.interval i).carrier ∈ 𝓝[≤] t := by
  rw [X.carrier_eq i]
  have hl : -(2 * X.depth i) < t := by linarith [X.depth_pos i, ht.1]
  exact Filter.mem_of_superset (Icc_mem_nhdsLE hl)
    (fun r hr => ⟨hr.1, hr.2.trans ht.2⟩)


theorem NormalizedSequence.local_propagation_of_bounds
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (hPhi : AdmissiblePinchingFunction Phi) (i : ℕ) {CStar : ℝ} (hCStar : 0 ≤ CStar)
    (hdepth : 2 * localPropagationRadius CStar ≤ X.depth i)
    (hbound : ∀ (w : (X.term i).M) (t : ℝ), t ∈ Icc (-X.depth i) 0 →
      2 ≤ (X.term i).S.scalar t w →
      (∀ a : TangentSpace I3 w, |scalarDifferential (X.term i).S t w a| ≤
        2 * CStar * ((X.term i).S.scalar t w * Real.sqrt ((X.term i).S.scalar t w)) *
          Real.sqrt (((X.term i).S.base.metric t).inner w a a)) ∧
      |derivWithin (fun rho : ℝ => (X.term i).S.scalar rho w) (Iic t) t| ≤
        CStar * (X.term i).S.scalar t w ^ 2)
    {s : ℝ} (hs : s ∈ Icc (-(X.depth i / 2)) 0) (z : (X.term i).M) :
    let L := 1 + |(X.term i).S.scalar s z|
    Icc (s - localPropagationRadius CStar / L) s ⊆ (X.interval i).carrier ∧
      ∀ y v, (y, v) ∈ frozenBackwardCylinder (X.term i).S z s
        (localPropagationRadius CStar) (localPropagationRadius CStar) L →
        -6 * (X.scale i)⁻¹ * Phi 0 ≤ (X.term i).S.scalar v y ∧
          (X.term i).S.scalar v y ≤ 4 * L ∧
          Real.sqrt (FlowMetricBall.rmNormSq (X.term i).S v y) ≤
            4 * Real.sqrt 3 * (L + (Phi (4 * X.scale i * L) + Phi 0) / X.scale i) := by
  let S := (X.term i).S
  let L := 1 + |S.scalar s z|
  have hL1 : 1 ≤ L := by dsimp [L]; linarith [abs_nonneg (S.scalar s z)]
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hc : 0 < localPropagationRadius CStar := localPropagationRadius_pos hCStar
  have hJ : Icc (-X.depth i) 0 ⊆ (X.interval i).carrier := by
    intro r hr
    rw [X.carrier_eq i]
    exact ⟨by linarith [hr.1, X.depth_pos i], hr.2⟩
  have hwin : Icc (s - localPropagationRadius CStar / L) s ⊆ Icc (-X.depth i) 0 := by
    intro r hr
    have hh := parabolicTime_mem_window (t0 := 0) (Q := 1) (Hd := X.depth i) (L := L)
      (c := localPropagationRadius CStar) zero_lt_one hc hL1 hdepth hs hr
    simpa only [parabolicTime, div_one, zero_add, zero_sub] using hh
  refine ⟨hwin.trans hJ, ?_⟩
  intro y v hmem
  have hv : v ∈ (X.interval i).carrier := hJ (hwin hmem.2)
  have hscalar : S.scalar v y ≤ 4 * L := by
    have hh := scalar_le_of_left_derivative_bounds (I := I3) (X.term i).isSolution
      (Q := 1) (Hd := X.depth i) (t0 := 0) (L := L) (s := s) (v := v) (z := z) (y := y)
      hCStar zero_lt_one hL1 hdepth
      (by simpa only [div_one, zero_sub] using hJ)
      (by simpa only [div_one, zero_sub] using
        fun (r : ℝ) (hr : r ∈ Icc (-X.depth i) 0) => X.carrier_mem_nhdsLE i hr)
      (by simpa only [mul_one, div_one, zero_sub] using hbound)
      (by simpa only [mul_one, zero_sub] using hs)
      (by dsimp [L]; simpa only [one_mul, add_sub_cancel_left] using le_abs_self (S.scalar s z))
      (by simpa only [one_mul] using hmem.1)
      (by simpa only [one_mul] using hmem.2)
    simpa only [one_mul] using hh
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hPhi' := hPhi.rescale (X.scale_pos i)
  have hpinch : PhiAlmostNonnegative S (X.interval i).carrier
      (rescalePinchingFunction (X.scale i) Phi) := X.pinching i
  have hlower := neg_six_mul_phi_zero_le_scalar hPhi' hpinch hdim hv y
  have hbridge : RmNormBoundOn S (2 * Real.sqrt 3) :=
    fun t w basis horth a ha =>
      sqrt_rmNormSq_le_of_abs_orderedSectionalCurvaturesAt_le S t w basis horth ha
  have hrm := sqrt_rmNormSq_le_of_scalar_le (I := I3)
    (by positivity : 0 ≤ 2 * Real.sqrt 3) hbridge hPhi' hpinch hdim hv y hL hscalar
  have hrhs : 2 * (2 * Real.sqrt 3) *
      (L + rescalePinchingFunction (X.scale i) Phi (4 * L) +
        rescalePinchingFunction (X.scale i) Phi 0) =
      4 * Real.sqrt 3 * (L + (Phi (4 * X.scale i * L) + Phi 0) / X.scale i) := by
    simp only [rescalePinchingFunction, mul_zero]
    rw [show X.scale i * (4 * L) = 4 * X.scale i * L by ring]
    ring
  rw [hrhs] at hrm
  refine ⟨?_, hscalar, hrm⟩
  simpa only [rescalePinchingFunction, mul_zero, mul_assoc] using hlower


theorem local_propagation_of_modelBound
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} I3 kappa) :
    ∃ epsStar c C : ℝ, 0 < epsStar ∧ 0 < c ∧ 0 < C ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in atTop,
            ∀ s ∈ Icc (-(X.depth i / 2)) 0, ∀ z : (X.term i).M,
              let L := 1 + |(X.term i).S.scalar s z|
              Icc (s - c / L) s ⊆ (X.interval i).carrier ∧
                ∀ y v, (y, v) ∈ frozenBackwardCylinder (X.term i).S z s c c L →
                  -6 * (X.scale i)⁻¹ * Phi 0 ≤ (X.term i).S.scalar v y ∧
                  (X.term i).S.scalar v y ≤ 4 * L ∧
                  Real.sqrt (FlowMetricBall.rmNormSq (X.term i).S v y) ≤
                    C * (L + (Phi (4 * X.scale i * L) + Phi 0) / X.scale i) := by
  obtain ⟨epsStar, CStar, hepsStar, hCStar, hGP⟩ :=
    good_point_derivatives_of_modelCurvatureBound hmod
  refine ⟨epsStar, localPropagationRadius CStar, 4 * Real.sqrt 3,
    hepsStar, localPropagationRadius_pos hCStar.le, by positivity, ?_⟩
  intro eps heps hepsBound sigma _ Phi hPhi X
  filter_upwards [X.depth_tendsto.eventually (eventually_ge_atTop (2 * localPropagationRadius CStar))]
    with i hi
  intro s hs z
  have hregular : interior (X.interval i).carrier ⊆ (X.interval i).regular := by
    simpa only [X.carrier_eq i, X.regular_eq i, interior_Icc] using
      (Subset.rfl : Ioo (-(2 * X.depth i)) 0 ⊆ Ioo (-(2 * X.depth i)) 0)
  have hbnd : ∀ (w : (X.term i).M) (t : ℝ), t ∈ Icc (-X.depth i) 0 →
      2 ≤ (X.term i).S.scalar t w →
      (∀ a : TangentSpace I3 w, |scalarDifferential (X.term i).S t w a| ≤
        2 * CStar * ((X.term i).S.scalar t w * Real.sqrt ((X.term i).S.scalar t w)) *
          Real.sqrt (((X.term i).S.base.metric t).inner w a a)) ∧
      |derivWithin (fun rho : ℝ => (X.term i).S.scalar rho w) (Iic t) t| ≤
        CStar * (X.term i).S.scalar t w ^ 2 := by
    intro w t ht hw
    obtain ⟨W, _⟩ := X.higher_good i t ht w hw
    have hh := hGP (X.term i).M (X.interval i) (X.term i).S (X.term i).isSolution
      hregular eps heps hepsBound w t ⟨W⟩
    simpa only [mul_assoc] using hh
  exact X.local_propagation_of_bounds hPhi i hCStar.le hi hbnd hs z


theorem canonical_neighborhood_local_propagation {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar c C : ℝ, 0 < epsStar ∧ 0 < c ∧ 0 < C ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in atTop,
            ∀ s ∈ Icc (-(X.depth i / 2)) 0, ∀ z : (X.term i).M,
              let L := 1 + |(X.term i).S.scalar s z|
              Icc (s - c / L) s ⊆ (X.interval i).carrier ∧
                ∀ y v, (y, v) ∈ frozenBackwardCylinder (X.term i).S z s c c L →
                  -6 * (X.scale i)⁻¹ * Phi 0 ≤ (X.term i).S.scalar v y ∧
                  (X.term i).S.scalar v y ≤ 4 * L ∧
                  Real.sqrt (FlowMetricBall.rmNormSq (X.term i).S v y) ≤
                    C * (L + (Phi (4 * X.scale i * L) + Phi 0) / X.scale i) := by
  exact local_propagation_of_modelBound
    (KappaSolutions.ancientKappa_modelCurvatureBoundNearBase
      (I := I3) (by simp [ThreeSpace]) hkappa)


theorem eventually_scalar_le_of_edist_tendsto_zero {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            ∀ (s : ℕ → ℝ) (z y : ∀ i, (X.term i).M) (A : ℝ),
              (∀ᶠ i in atTop, s i ∈ Icc (-(X.depth i / 2)) 0) →
              (∀ᶠ i in atTop, |(X.term i).S.scalar (s i) (z i)| ≤ A) →
              Tendsto (fun i => riemannianEDistOf ((X.term i).S.base.metric (s i))
                (z i) (y i)) atTop (𝓝 0) →
              ∀ᶠ i in atTop, (X.term i).S.scalar (s i) (y i) ≤ 4 * (1 + A) := by
  obtain ⟨epsStar, c, C, hepsStar, hc, _, hprop⟩ := canonical_neighborhood_local_propagation hkappa
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X s z y A hs hA hd
  have hAnonneg : 0 ≤ A := by
    obtain ⟨i, hi⟩ := hA.exists
    exact (abs_nonneg _).trans hi
  have hr : 0 < c / Real.sqrt (1 + A) := div_pos hc (Real.sqrt_pos.mpr (by linarith))
  filter_upwards [hprop eps heps hle sigma hsigma Phi hPhi X, hs, hA,
    hd.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr hr))] with i hi hsi hAi hdi
  have hL : 0 < 1 + |(X.term i).S.scalar (s i) (z i)| := by positivity
  have hradius : c / Real.sqrt (1 + A) ≤
      c / Real.sqrt (1 + |(X.term i).S.scalar (s i) (z i)|) :=
    div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr hL)
      (Real.sqrt_le_sqrt (by linarith))
  have hmem : (y i, s i) ∈ frozenBackwardCylinder (X.term i).S (z i) (s i) c c
      (1 + |(X.term i).S.scalar (s i) (z i)|) := by
    exact ⟨hdi.le.trans (ENNReal.ofReal_le_ofReal hradius),
      ⟨by linarith [div_pos hc hL], le_rfl⟩⟩
  exact ((hi (s i) hsi (z i)).2 (y i) (s i) hmem).2.1.trans (by linarith)


theorem eventually_edist_gt_of_scalar_tendsto_atTop {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar c : ℝ, 0 < epsStar ∧ 0 < c ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            ∀ (s : ℕ → ℝ) (z y : ∀ i, (X.term i).M) (A : ℝ),
              (∀ᶠ i in atTop, s i ∈ Icc (-(X.depth i / 2)) 0) →
              (∀ᶠ i in atTop, |(X.term i).S.scalar (s i) (z i)| ≤ A) →
              Tendsto (fun i => (X.term i).S.scalar (s i) (y i)) atTop atTop →
              ∀ᶠ i in atTop,
                ENNReal.ofReal (c / Real.sqrt (1 + A)) <
                  riemannianEDistOf ((X.term i).S.base.metric (s i)) (z i) (y i) := by
  obtain ⟨epsStar, c, C, hepsStar, hc, _, hprop⟩ := canonical_neighborhood_local_propagation hkappa
  refine ⟨epsStar, c, hepsStar, hc, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X s z y A hs hA hy
  filter_upwards [hprop eps heps hle sigma hsigma Phi hPhi X, hs, hA,
    hy.eventually (eventually_gt_atTop (4 * (1 + A)))] with i hi hsi hAi hyi
  by_contra hd
  have hL : 0 < 1 + |(X.term i).S.scalar (s i) (z i)| :=
    add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have hradius : c / Real.sqrt (1 + A) ≤
      c / Real.sqrt (1 + |(X.term i).S.scalar (s i) (z i)|) :=
    div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr hL)
      (Real.sqrt_le_sqrt (by linarith))
  have hmem : (y i, s i) ∈ frozenBackwardCylinder (X.term i).S (z i) (s i) c c
      (1 + |(X.term i).S.scalar (s i) (z i)|) := by
    exact ⟨(not_lt.mp hd).trans (ENNReal.ofReal_le_ofReal hradius),
      ⟨by linarith [div_pos hc hL], le_rfl⟩⟩
  have hb := ((hi (s i) hsi (z i)).2 (y i) (s i) hmem).2.1
  linarith

theorem exists_curvature_radius_lower_bound_of_scalar_tendsto_atTop {r : ℝ} (hr : 0 ≤ r) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, eps ≤ epsStar →
      ∀ (kappa sigma : ℝ) (Phi : ℝ → ℝ) (X : NormalizedSequence.{u} eps kappa sigma Phi)
        (s : ℕ → ℝ) (z y : ∀ i, (X.term i).M) (R d : ℝ) (ell : ℕ → ℝ),
        (∀ᶠ i in atTop, s i ∈ Icc (-(X.depth i)) 0) → 2 < R →
        Tendsto (fun i => (X.term i).S.scalar (s i) (z i)) atTop (𝓝 R) →
        Tendsto (fun i => (X.term i).S.scalar (s i) (y i)) atTop atTop →
        Tendsto ell atTop (𝓝 d) →
        (∀ᶠ i in atTop, riemannianEDistOf ((X.term i).S.base.metric (s i)) (z i) (y i) ≤
          ENNReal.ofReal (ell i)) → r / Real.sqrt R ≤ d := by
  obtain ⟨epsStar, hepsStar, hbound⟩ :=
    exists_windowed_curvature_radius_lower_bound_of_scalar_tendsto_atTop.{u} hr
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps kappa sigma Phi X s z y R d ell hs hR hz hy hell hdist
  apply hbound (fun i => (X.term i).M) X.interval (fun i => (X.term i).S)
    (fun _ => eps) (fun _ => kappa) s z y R d ell ?_
    (Eventually.of_forall fun _ => heps) (by linarith) hz hy hell hdist
  filter_upwards [hs, hz.eventually (eventually_gt_nhds hR)] with i hsi hzi
  obtain ⟨W, -⟩ := X.higher_good i (s i) hsi (z i) hzi.le
  exact ⟨W⟩

theorem NormalizedSequence.pinching_error_eventually
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (hPhi : AdmissiblePinchingFunction Phi) {L0 eta : ℝ} (heta : 0 < eta) :
    ∀ᶠ i in atTop, ∀ L ∈ Icc (1 : ℝ) L0,
      (Phi (4 * X.scale i * L) + Phi 0) / X.scale i < eta := by
  obtain ⟨Q0, _, hQ0⟩ := exists_pinching_error_lt (L0 := L0) hPhi heta
  filter_upwards [X.scale_tendsto.eventually (eventually_ge_atTop Q0)] with i hi
  exact hQ0 (X.scale i) hi

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

private theorem pinching_term_le_of_scale_ge_one
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    {scale Q L : ℝ} (hs : 1 ≤ scale) (hQ : 1 ≤ Q) (hL : L ≤ 3 * Q) :
    (Phi (4 * scale * L) + Phi 0) / scale ≤ 13 * Phi 1 * Q := by
  have hspos : 0 < scale := zero_lt_one.trans_le hs
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hsq : 1 ≤ scale * Q := one_le_mul_of_one_le_of_one_le hs hQ
  have harg : 1 ≤ 12 * scale * Q := by nlinarith
  have hquot := hPhi.quotientAntitoneOn (by norm_num : (1 : ℝ) ∈ Ioi 0)
    (show 12 * scale * Q ∈ Ioi 0 from by change 0 < 12 * scale * Q; positivity) harg
  have hquot' : Phi (12 * scale * Q) / (12 * scale * Q) ≤ Phi 1 := by
    simpa using hquot
  have hPhiarg : Phi (12 * scale * Q) ≤ Phi 1 * (12 * scale * Q) :=
    (div_le_iff₀ (show 0 < 12 * scale * Q by positivity)).mp hquot'
  have hmono := hPhi.mono (show 4 * scale * L ≤ 12 * scale * Q by nlinarith)
  have hzero : Phi 0 ≤ Phi 1 := hPhi.mono (by norm_num)
  have hPhi1 : 0 < Phi 1 := hPhi.pos 1
  rw [div_le_iff₀ hspos]
  nlinarith

theorem exists_local_curvature_cylinder_at_scale
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} I3 kappa) :
    ∃ epsStar c C : ℝ, 0 < epsStar ∧ 0 < c ∧ 0 < C ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in atTop,
            ∀ Q : ℝ, 1 ≤ Q → ∀ z : (X.term i).M,
              |(X.term i).S.scalar 0 z| ≤ 2 * Q →
              Icc (-(c / (3 * Q))) 0 ⊆ (X.interval i).carrier ∧
              ∀ y : (X.term i).M, ∀ t ∈ Icc (-(c / (3 * Q))) 0,
                y ∈ riemannianClosedBallOf ((X.term i).S.base.metric 0) z
                  (c / Real.sqrt (3 * Q)) →
                (X.term i).S.scalar t y ≤ 12 * Q ∧
                Real.sqrt (FlowMetricBall.rmNormSq (X.term i).S t y) ≤
                  C * (3 + 13 * Phi 1) * Q := by
  obtain ⟨epsStar, c, C, hepsStar, hc, hC, hprop⟩ := local_propagation_of_modelBound hmod
  refine ⟨epsStar, c, C, hepsStar, hc, hC, ?_⟩
  intro eps heps hepsStar' sigma hsigma Phi hPhi X
  filter_upwards [hprop eps heps hepsStar' sigma hsigma Phi hPhi X,
    X.scale_tendsto.eventually_ge_atTop 1] with i hi hscale
  intro Q hQ z hz
  let L := 1 + |(X.term i).S.scalar 0 z|
  have hL : 0 < L := by dsimp [L]; positivity
  have hLQ : L ≤ 3 * Q := by dsimp [L]; linarith
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have htime : Icc (-(c / (3 * Q))) 0 ⊆ Icc (0 - c / L) 0 := by
    have hdiv : c / (3 * Q) ≤ c / L :=
      div_le_div_of_nonneg_left hc.le hL hLQ
    exact Icc_subset_Icc (by linarith) le_rfl
  have hrad : c / Real.sqrt (3 * Q) ≤ c / Real.sqrt L :=
    div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr hL) (Real.sqrt_le_sqrt hLQ)
  have hzero : (0 : ℝ) ∈ Icc (-(X.depth i / 2)) 0 :=
    ⟨by linarith [X.depth_pos i], le_rfl⟩
  have hpi := hi 0 hzero z
  refine ⟨htime.trans hpi.1, ?_⟩
  intro y t ht hy
  have hmem : (y, t) ∈ frozenBackwardCylinder (X.term i).S z 0 c c L :=
    ⟨hy.trans (ENNReal.ofReal_le_ofReal hrad), htime ht⟩
  obtain ⟨_, hsc, hrm⟩ := hpi.2 y t hmem
  have hPhiBound := pinching_term_le_of_scale_ge_one hPhi hscale hQ hLQ
  have hcurv : C * (L + (Phi (4 * X.scale i * L) + Phi 0) / X.scale i) ≤
      C * (3 + 13 * Phi 1) * Q := by
    calc _ ≤ C * (3 * Q + 13 * Phi 1 * Q) := by gcongr
      _ = _ := by ring
  exact ⟨by linarith, hrm.trans hcurv⟩

theorem exists_rescaled_local_curvature_cylinder
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} I3 kappa) :
    ∃ epsStar c C : ℝ, 0 < epsStar ∧ 0 < c ∧ 0 < C ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in atTop,
            ∀ Q : ℝ, ∀ hQ : 0 < Q, 1 ≤ Q → ∀ z : (X.term i).M,
              |(X.term i).S.scalar 0 z| ≤ 2 * Q →
              ∀ hzero : (0 : ℝ) ∈ (X.interval i).carrier,
                let S := parabolicSolution (X.term i).S 0 Q hQ hzero
                Icc (-(c / 3)) 0 ⊆
                  (parabolicInterval (X.interval i) 0 Q hzero).carrier ∧
                ∀ y : (X.term i).M, ∀ t ∈ Icc (-(c / 3)) 0,
                  y ∈ riemannianClosedBallOf (S.base.metric 0) z (c / Real.sqrt 3) →
                  S.scalar t y ≤ 12 ∧
                  Real.sqrt (FlowMetricBall.rmNormSq S t y) ≤ C * (3 + 13 * Phi 1) := by
  obtain ⟨epsStar, c, C, hepsStar, hc, hC, hbound⟩ :=
    exists_local_curvature_cylinder_at_scale hmod
  refine ⟨epsStar, c, C, hepsStar, hc, hC, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X
  filter_upwards [hbound eps heps hle sigma hsigma Phi hPhi X] with i hi
  intro Q hQ hQone z hz hzero
  let S := parabolicSolution (X.term i).S 0 Q hQ hzero
  obtain ⟨hwindow, hlocal⟩ := hi Q hQone z hz
  have htime : ∀ t ∈ Icc (-(c / 3)) 0,
      parabolicTime 0 Q t ∈ Icc (-(c / (3 * Q))) 0 := by
    intro t ht
    dsimp only [parabolicTime]
    rw [zero_add]
    constructor
    · rw [le_div_iff₀ hQ]
      have heq : -(c / (3 * Q)) * Q = -(c / 3) := by field_simp
      rw [heq]
      exact ht.1
    · exact div_nonpos_of_nonpos_of_nonneg ht.2 hQ.le
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [parabolicInterval_carrier]
    exact hwindow (htime t ht)
  · intro y t ht hy
    have hsqrtQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
    have hrad : Real.sqrt Q * (c / Real.sqrt (3 * Q)) = c / Real.sqrt 3 := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
      field_simp
    have hball := riemannianClosedBallOf_scaleMetric Q hQ
      ((X.term i).S.base.metric 0) z (c / Real.sqrt (3 * Q))
    rw [hrad] at hball
    have hy' : y ∈ riemannianClosedBallOf ((X.term i).S.base.metric 0) z
        (c / Real.sqrt (3 * Q)) := by
      change y ∈ riemannianClosedBallOf (scaleMetric Q hQ
        ((X.term i).S.base.metric (parabolicTime 0 Q 0))) z _ at hy
      rw [parabolicTime_zero] at hy
      rwa [← hball]
    obtain ⟨hsc, hrm⟩ := hlocal y _ (htime t ht) hy'
    constructor
    · change S.scalar t y ≤ 12
      rw [parabolicSolution_scalar]
      calc Q⁻¹ * (X.term i).S.scalar (parabolicTime 0 Q t) y
          ≤ Q⁻¹ * (12 * Q) := mul_le_mul_of_nonneg_left hsc (inv_nonneg.mpr hQ.le)
        _ = 12 := by field_simp
    · change Real.sqrt (FlowMetricBall.rmNormSq S t y) ≤ _
      rw [rmNormSq_paraSolution, Real.sqrt_mul (sq_nonneg Q⁻¹),
        Real.sqrt_sq (inv_nonneg.mpr hQ.le)]
      calc Q⁻¹ * Real.sqrt (FlowMetricBall.rmNormSq (X.term i).S (parabolicTime 0 Q t) y)
          ≤ Q⁻¹ * (C * (3 + 13 * Phi 1) * Q) :=
            mul_le_mul_of_nonneg_left hrm (inv_nonneg.mpr hQ.le)
        _ = C * (3 + 13 * Phi 1) := by field_simp

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ModelCurvaturePropagation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ParabolicBallOfCylinder.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Set
open scoped ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem exists_isParabolicallyRmControlled_of_isSpatiallyRmControlled_at_base
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} I3 kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
        ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
          ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
            ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in atTop,
              ∀ (time : (X.interval i).FlowTime), (time : ℝ) = 0 →
              ∀ B : FlowMetricBall (X.term i).S time, B.radius ≤ 1 →
                B.IsSpatiallyRmControlled →
              ∀ B' : FlowMetricBall (X.term i).S time, B'.center = B.center →
                B'.radius ≤ lam * B.radius → B'.IsParabolicallyRmControlled := by
  obtain ⟨epsStar, c, C, hepsStar, hc, hC, hcyl⟩ := exists_local_curvature_cylinder_at_scale hmod
  refine ⟨epsStar, hepsStar, fun Phi hPhi => ?_⟩
  set A : ℝ := C * (3 + 13 * Phi 1) with hA
  have hPhi1 : 0 < Phi 1 := hPhi.pos 1
  have hApos : 0 < A := mul_pos hC (by linarith)
  set lam : ℝ := min 1 (min (c / 14) (2 / (9 * A)))
  have hlam1 : lam ≤ 1 := min_le_left _ _
  have hlamc : lam ≤ c / 14 := (min_le_right _ _).trans (min_le_left _ _)
  have hlamA : lam ≤ 2 / (9 * A) := (min_le_right _ _).trans (min_le_right _ _)
  have hlampos : 0 < lam := lt_min one_pos (lt_min (by positivity) (by positivity))
  refine ⟨lam, hlampos, hlam1, fun eps heps hepsle sigma hsigma X => ?_⟩
  filter_upwards [hcyl eps heps hepsle sigma hsigma Phi hPhi X] with i hi
  intro time htime B hr1 hB B' hcenter hradius
  set r : ℝ := B.radius
  set z : (X.term i).M := B.center
  have hr : 0 < r := B.radius_pos
  have hr' : 0 < B'.radius := B'.radius_pos
  set Q : ℝ := 9 / (2 * r ^ 2) with hQ
  have hr2 : 0 < r ^ 2 := by positivity
  have hr2le : r ^ 2 ≤ 1 := by nlinarith
  have hQ1 : 1 ≤ Q := by
    rw [hQ, le_div_iff₀ (by positivity)]
    linarith
  have hQpos : 0 < Q := by linarith
  have hzB : z ∈ B.set := by
    change riemannianEDistOf ((X.term i).S.base.metric time) B.center B.center <
      ENNReal.ofReal B.radius
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  have hrmz := hB z hzB
  have hnnz := normSq0S_nonneg ((X.term i).S.base.metric time) z 4
    ((X.term i).S.base.rm04 time z)
  have hρ : FlowMetricBall.rmNormSq (X.term i).S time z ≤ (1 / r ^ 2) ^ 2 := by
    have e : (1 / r ^ 2) ^ 2 = 1 / r ^ 4 := by ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have hsqrtz : Real.sqrt (FlowMetricBall.rmNormSq (X.term i).S time z) ≤ 1 / r ^ 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hρ⟩
  have hscalarz : |(X.term i).S.scalar 0 z| ≤ 2 * Q := by
    have habs := scalar_abs_le_rm (I := I3) ((X.term i).S.base.metric time) z
    have hdimx : Module.finrank ℝ (TangentSpace I3 z) = 3 := by
      change Module.finrank ℝ ThreeSpace = 3
      simp [ThreeSpace]
    rw [hdimx] at habs
    change |(X.term i).S.scalar time z| ≤ ((3 : ℕ) : ℝ) ^ 2 *
      Real.sqrt (FlowMetricBall.rmNormSq (X.term i).S time z) at habs
    rw [htime] at habs
    have h9 : ((3 : ℕ) : ℝ) ^ 2 = 9 := by norm_num
    rw [h9] at habs
    have h2Q : 2 * Q = 9 * (1 / r ^ 2) := by
      rw [hQ]
      field_simp
    rw [h2Q]
    rw [htime] at hsqrtz
    exact habs.trans (mul_le_mul_of_nonneg_left hsqrtz (by norm_num))
  obtain ⟨hwin, hcurv⟩ := hi Q hQ1 z hscalarz
  have hB'r : B'.radius ≤ c / 14 * r :=
    hradius.trans (mul_le_mul_of_nonneg_right hlamc hr.le)
  have hB'sq : B'.radius ^ 2 ≤ c / (3 * Q) := by
    have h1 : B'.radius ^ 2 ≤ (lam * r) ^ 2 := pow_le_pow_left₀ hr'.le hradius 2
    have h2 : lam ^ 2 ≤ lam := by nlinarith
    have h3 : c / (3 * Q) = 2 * c / 27 * r ^ 2 := by
      rw [hQ]
      field_simp
      ring
    rw [h3]
    nlinarith
  have hwindow : Icc ((time : ℝ) - B'.radius ^ 2) time ⊆ Icc (-(c / (3 * Q))) 0 := by
    intro s hs
    rw [htime] at hs
    exact ⟨by linarith [hs.1], hs.2⟩
  have hball : B'.set ⊆ riemannianClosedBallOf ((X.term i).S.base.metric 0) z
      (c / Real.sqrt (3 * Q)) := by
    intro x hx
    have hsq : Real.sqrt (3 * Q) ≤ 14 / r := by
      rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ hr2, hQ]
      field_simp
      norm_num
    have hle : c / 14 * r ≤ c / Real.sqrt (3 * Q) := by
      calc c / 14 * r = c / (14 / r) := by field_simp
        _ ≤ c / Real.sqrt (3 * Q) :=
          div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr (by positivity)) hsq
    change riemannianEDistOf ((X.term i).S.base.metric time) B'.center x <
      ENNReal.ofReal B'.radius at hx
    rw [hcenter, htime] at hx
    exact hx.le.trans (ENNReal.ofReal_le_ofReal (hB'r.trans hle))
  refine ⟨fun s hs => hwin (hwindow hs), fun s hs x hx => ?_⟩
  have hbound := (hcurv x s (hwindow hs) (hball hx)).2
  have hnn := normSq0S_nonneg ((X.term i).S.base.metric s) x 4 ((X.term i).S.base.rm04 s x)
  have hrm : FlowMetricBall.rmNormSq (X.term i).S s x ≤ (A * Q) ^ 2 := by
    have h := (Real.sqrt_le_left (by positivity)).mp hbound
    simpa only [hA, mul_assoc] using h
  have hpow : B'.radius ^ 4 ≤ (lam * r) ^ 4 := pow_le_pow_left₀ hr'.le hradius 4
  have hlam4 : lam ^ 4 * A ^ 2 * 81 / 4 ≤ 1 := by
    have h1 : lam * A ≤ 2 / 9 := by
      have h := mul_le_mul_of_nonneg_right hlamA hApos.le
      have e : 2 / (9 * A) * A = 2 / 9 := by field_simp
      linarith
    have h2 : lam ^ 2 ≤ 1 := pow_le_one₀ hlampos.le hlam1
    have h3 : (lam * A) ^ 2 ≤ (2 / 9) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    calc lam ^ 4 * A ^ 2 * 81 / 4 = (lam * A) ^ 2 * lam ^ 2 * (81 / 4) := by ring
      _ ≤ (2 / 9) ^ 2 * 1 * (81 / 4) := by gcongr
      _ = 1 := by norm_num
  have hval : (lam * r) ^ 4 * (A * Q) ^ 2 = lam ^ 4 * A ^ 2 * 81 / 4 := by
    rw [hQ]
    field_simp
    ring
  calc B'.radius ^ 4 * FlowMetricBall.rmNormSq (X.term i).S s x
      ≤ (lam * r) ^ 4 * (A * Q) ^ 2 :=
        mul_le_mul hpow hrm hnn (by positivity)
    _ ≤ 1 := by rw [hval]; exact hlam4

section Restriction

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

private local instance parabolicRestrictionC1 : IsManifold I3 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

open _root_.MeasureTheory in
theorem parabolicallyKappaNoncollapsedBelowScale_restrictOpen_of_isClosed
    {S : SolutionOn (I := I3) (M := M) D}
    {kappa rho : ℝ} (h : ParabolicallyKappaNoncollapsedBelowScale S kappa rho)
    (U : TopologicalSpace.Opens M) (hU : IsClosed (U : Set M)) [SigmaCompactSpace U] :
    ParabolicallyKappaNoncollapsedBelowScale (solutionOnRestrictOpen S U) kappa rho := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  refine ⟨h.1, ?_⟩
  intro t B hr hRm
  let B' : FlowMetricBall S t := ⟨B.center.val, B.radius, B.radius_pos⟩
  have hset : B'.set = (Subtype.val : U → M) '' B.set :=
    riemannianBallOf_eq_image_restrictOpen_of_isClosed (S.base.metric t) U hU B.center B.radius
  have hpre : B.set = (Subtype.val : U → M) ⁻¹' B'.set := by
    rw [hset, preimage_image_eq _ Subtype.val_injective]
  have hsubset : B'.set ⊆ U := by
    rw [hset]
    rintro y ⟨x, _, rfl⟩
    exact x.property
  have hnorm : ∀ (s : ℝ) (x : U), FlowMetricBall.rmNormSq (solutionOnRestrictOpen S U) s x =
      FlowMetricBall.rmNormSq S s x.val := by
    intro s x
    have hsec : metricRm04 (I := I3) (M := U) ((S.base.metric s).restrictOpen U) x =
        metricRm04 (I := I3) (M := M) (S.base.metric s) x.val := by
      ext slots
      have heq := metricRm04_restrictOpen_eval (I := I3) (S.base.metric s) U x slots
      simp only [mfderiv_subtype_val_apply] at heq
      exact heq
    change normSq0S ((S.base.metric s).restrictOpen U) x 4
        (metricRm04 ((S.base.metric s).restrictOpen U) x) =
      normSq0S (S.base.metric s) x.val 4 (metricRm04 (S.base.metric s) x.val)
    rw [normSq0S_restrictOpen_apply, hsec]
  have hRm' : B'.IsParabolicallyRmControlled := by
    refine ⟨hRm.1, fun s hs y hy => ?_⟩
    rw [hset] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [← hnorm s x]
    exact hRm.2 s hs x hx
  have hvol : B.volume = B'.volume := by
    have hmeas : MeasurableSet B'.set := by
      have hd : Continuous (fun y : M ↦
          riemannianEDistOf (S.base.metric t) B'.center y) := by
        simpa only [riemannianEDistOf] using
          Geometry.Riemannian.continuous_riemannianEDist (S.base.metric t) B'.center
      exact (isOpen_lt hd continuous_const).measurableSet
    change DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I3) (M := U)
        ((S.base.metric t).restrictOpen U) B.set =
      DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I3) (M := M)
        (S.base.metric t) B'.set
    rw [hpre]
    exact Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
      (S.base.metric t) U hmeas hsubset
  have hnc := h.2 t B' hr hRm'
  exact ⟨hnc.1, hvol ▸ hnc.2⟩

end Restriction

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ParabolicBallOfCylinder.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalSliceNoncollapse.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Set
open scoped ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

def NormalizedSequence.TerminalSliceNoncollapsed {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (kappa' : ℝ) : Prop :=
  0 < kappa' ∧ ∀ᶠ i in atTop, ∀ time : (X.interval i).FlowTime, (time : ℝ) = 0 →
    ∀ B : FlowMetricBall (X.term i).S time, B.radius ≤ 1 → B.IsSpatiallyRmControlled →
      B.IsKappaNoncollapsed kappa'

theorem exists_terminalSliceNoncollapsed {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
      ∃ kappa' : ℝ, 0 < kappa' ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ,
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, X.TerminalSliceNoncollapsed kappa' := by
  obtain ⟨epsStar, hepsStar, hcyl⟩ :=
    exists_isParabolicallyRmControlled_of_isSpatiallyRmControlled_at_base
      (KappaSolutions.ancientKappa_modelCurvatureBoundNearBase.{u, 0, 0} (I := I3)
        (by simp [ThreeSpace]) hkappa)
  refine ⟨epsStar, hepsStar, fun Phi hPhi => ?_⟩
  obtain ⟨lam, hlam, hlam1, hshrink⟩ := hcyl Phi hPhi
  have hK : 0 < modelNoncollapseFactor * kappa := mul_pos modelNoncollapseFactor_pos hkappa
  have hK' : 0 < modelNoncollapseFactor * kappa * lam ^ 3 := mul_pos hK (pow_pos hlam 3)
  refine ⟨modelNoncollapseFactor * kappa * lam ^ 3, hK', ?_⟩
  intro eps heps hle sigma X
  have hsigma : 0 < sigma := pos_of_mul_pos_right (X.noncollapse 0).1 (Real.sqrt_nonneg _)
  refine ⟨hK', ?_⟩
  have hscale : ∀ᶠ i in atTop, 1 ≤ Real.sqrt (X.scale i) * sigma :=
    ((Real.tendsto_sqrt_atTop.comp X.scale_tendsto).atTop_mul_const hsigma).eventually_ge_atTop 1
  filter_upwards [hshrink eps heps hle sigma hsigma X, hscale] with i hi hsi
  intro time htime B hr hB
  have hBr := B.radius_pos
  have hsmall : (B.shrink lam hlam).radius ≤ Real.sqrt (X.scale i) * sigma := by
    change lam * B.radius ≤ _
    nlinarith
  have hB' := hi time htime B hr hB (B.shrink lam hlam) rfl le_rfl
  obtain ⟨-, hvol⟩ := (X.noncollapse i).2 time (B.shrink lam hlam) hsmall hB'
  have hnest := FlowMetricBall.volume_mono (FlowMetricBall.shrink_nested B hlam hlam1)
  refine ⟨hK', le_trans (le_of_eq ?_) (hvol.trans hnest)⟩
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  change ENNReal.ofReal (modelNoncollapseFactor * kappa * lam ^ 3) *
      ENNReal.ofReal B.radius ^ Module.finrank ℝ ThreeSpace =
    ENNReal.ofReal (modelNoncollapseFactor * kappa) *
      ENNReal.ofReal (lam * B.radius) ^ Module.finrank ℝ ThreeSpace
  rw [hdim, ← ENNReal.ofReal_pow hBr.le, ← ENNReal.ofReal_pow (mul_pos hlam hBr).le,
    ← ENNReal.ofReal_mul hK'.le, ← ENNReal.ofReal_mul hK.le]
  congr 1
  ring

theorem NormalizedSequence.TerminalSliceNoncollapsed.eventually_metricNoncollapsed
    {eps kappa sigma kappa' : ℝ} {Phi : ℝ → ℝ} {X : NormalizedSequence.{u} eps kappa sigma Phi}
    (h : X.TerminalSliceNoncollapsed kappa') :
    ∀ᶠ i in atTop, MetricNoncollapsed ((X.term i).atTime 0) kappa' (Ioc 0 1) := by
  filter_upwards [h.2] with i hi
  intro y r hr hrpos hcurv
  have hzero : (0 : ℝ) ∈ (X.interval i).carrier := by
    rw [X.carrier_eq i]
    exact ⟨by linarith [X.depth_pos i], le_rfl⟩
  let B : FlowMetricBall (X.term i).S ⟨0, hzero⟩ := ⟨y, r, hrpos⟩
  have hB : B.IsSpatiallyRmControlled := hcurv
  have hvol := (hi ⟨0, hzero⟩ rfl B hr.2 hB).2
  rw [ENNReal.ofReal_mul' (pow_nonneg hrpos.le 3), ENNReal.ofReal_pow hrpos.le]
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  simp only [hdim, B, FlowMetricBall.volume, FlowMetricBall.set, FlowMetricBall.setAt,
    volumeMeasureOn_eq_metric, SolutionOn.family_metric, PointedFlowData.atTime,
    riemannianBallOf] at hvol ⊢
  with_unfolding_all exact hvol

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalSliceNoncollapse.lean ======
