-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Operator/Family/Gram/Inverse.lean, DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Quadratic/Regularity.lean, DifferentialGeometry/Analysis/Parabolic/TimeSobolev/MetricFamily/Velocity.lean, DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Nonlinear/EulerLagrange.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/SpatialForceIntegrability.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/SpatialFirstVariation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Operator.Family.Gram.Smoothness
import Submission.DG.Geometry.Operator.Family.Gram.Carrier
import Submission.DG.Analysis.Parabolic.TimeSobolev.Quadratic.EulerLagrange
import Submission.DG.Analysis.Parabolic.TimeSobolev.WeakDerivative.FundamentalTheorem
import Submission.DG.Analysis.Parabolic.TimeSobolev.Quadratic.L1Regularity
import Submission.DG.Analysis.Parabolic.TimeSobolev.H1.Regularity.C1Representative
import Submission.DG.Analysis.Parabolic.TimeSobolev.Nonlinear.Action
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.Force
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.Defs
import Submission.DG.Geometry.Comparison.Variation.Coordinates.FixedChartIdentities
import Submission.DG.Geometry.Operator.Gradient.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Operator/Family/Gram/Inverse.lean ======
section


set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Curvature

open Analysis.Parabolic.TensorSpectral
open Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M]

theorem chartGramOp_unit {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set Real} (hJ : J ⊆ D.regular) (alpha : M) {K : Set E}
    (hK : K ⊆ interior (extChartAt I alpha).target)
    (p : Real × E) (hp : p ∈ J ×ˢ K) :
    IsUnit (chartGramOp (I := I) G alpha p) := by
  obtain ⟨c, hc, hlower⟩ := chartGramOp_lower (I := I) hG
    (show ({p.1} : Set Real) ⊆ D.regular from fun t ht => by
      rcases Set.mem_singleton_iff.mp ht with rfl
      exact hJ hp.1)
    isCompact_singleton alpha
    (show ({p.2} : Set E) ⊆ interior (extChartAt I alpha).target from fun x hx => by
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact hK hp.2)
    isCompact_singleton
  let B : E →L[Real] E →L[Real] Real :=
    DifferentialGeometry.Tensor.Coordinates.chartGramBilin (E := E) (I := I) (M := M) (G.metric p.1) alpha
      ((extChartAt I alpha).symm p.2)
  have hco : IsCoercive B := by
    refine ⟨c, hc, ?_⟩
    intro v
    have hv := hlower p (by simp) v
    have heq : B v v =
        inner Real (chartGramOp (I := I) G alpha p v) v := by
      dsimp only [B]
      rw [DifferentialGeometry.Tensor.Coordinates.chartGramBilin_eq_innerJinv]
      exact (chartGramOp_inner (I := I) G alpha p v v).symm
    rw [heq]
    simpa only [pow_two, mul_assoc] using hv
  change IsUnit (IsCoercive.gramCLM B)
  exact IsCoercive.gramCLM_isUnit hco

theorem chartGramInv_smooth {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set Real} (hJ : J ⊆ D.regular) (alpha : M) {K : Set E}
    (hK : K ⊆ interior (extChartAt I alpha).target) :
    ContDiffOn Real ∞
      (fun p => Ring.inverse (chartGramOp (I := I) G alpha p))
      (J ×ˢ K) := by
  have hGram : ContDiffOn Real ∞ (chartGramOp (I := I) G alpha)
      (J ×ˢ K) :=
    (chartGramOp_smooth (I := I) hG alpha hK).mono
      (prod_mono hJ Subset.rfl)
  intro p hp
  have hunit := chartGramOp_unit (I := I) hG hJ alpha hK p hp
  exact (contDiffAt_ringInverse Real (IsUnit.unit hunit)).comp_contDiffWithinAt
    p (hGram p hp)

theorem chartGramInv_cont {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set Real} (hJ : J ⊆ D.regular) (alpha : M) {K : Set E}
    (hK : K ⊆ interior (extChartAt I alpha).target) :
    ContinuousOn (fun p => Ring.inverse (chartGramOp (I := I) G alpha p))
      (J ×ˢ K) := by
  intro p hp
  obtain ⟨u, hu⟩ := chartGramOp_unit (I := I) hG hJ alpha hK p hp
  have hinv : ContinuousAt (fun A : E →L[Real] E => Ring.inverse A)
      (chartGramOp (I := I) G alpha p) := by
    rw [show chartGramOp (I := I) G alpha p = (u : E →L[Real] E) from hu.symm]
    exact NormedRing.inverse_continuousAt u
  simpa only [Function.comp_def] using hinv.continuousWithinAt.comp
    (chartGramOp_cont (I := I) hG hJ alpha hK p hp) (mapsTo_univ _ _)

end DifferentialGeometry.Geometry.Curvature

end

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Curvature

open Analysis.Parabolic.TensorSpectral
open Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M]

theorem chartGramOp_unit_of_carrier {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set Real} (hJ : J ⊆ D.carrier) (alpha : M) {K : Set E}
    (hK : K ⊆ (extChartAt I alpha).target)
    (p : Real × E) (hp : p ∈ J ×ˢ K) :
    IsUnit (chartGramOp (I := I) G alpha p) := by
  obtain ⟨c, hc, hlower⟩ := chartGramOp_lower_of_carrier (I := I) hG
    (show ({p.1} : Set Real) ⊆ D.carrier from fun t ht => by
      rcases Set.mem_singleton_iff.mp ht with rfl
      exact hJ hp.1)
    isCompact_singleton alpha
    (show ({p.2} : Set E) ⊆ (extChartAt I alpha).target from fun x hx => by
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact hK hp.2)
    isCompact_singleton
  let B : E →L[Real] E →L[Real] Real :=
    DifferentialGeometry.Tensor.Coordinates.chartGramBilin (E := E) (I := I) (M := M) (G.metric p.1) alpha
      ((extChartAt I alpha).symm p.2)
  have hco : IsCoercive B := by
    refine ⟨c, hc, ?_⟩
    intro v
    have hv := hlower p (by simp) v
    have heq : B v v =
        inner Real (chartGramOp (I := I) G alpha p v) v := by
      dsimp only [B]
      rw [DifferentialGeometry.Tensor.Coordinates.chartGramBilin_eq_innerJinv]
      exact (chartGramOp_inner (I := I) G alpha p v v).symm
    rw [heq]
    simpa only [pow_two, mul_assoc] using hv
  change IsUnit (IsCoercive.gramCLM B)
  exact IsCoercive.gramCLM_isUnit hco

theorem chartGramInv_continuousOn_of_carrier {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set Real} (hJ : J ⊆ D.carrier) (alpha : M) {K : Set E}
    (hK : K ⊆ (extChartAt I alpha).target) :
    ContinuousOn (fun p => Ring.inverse (chartGramOp (I := I) G alpha p))
      (J ×ˢ K) := by
  intro p hp
  obtain ⟨u, hu⟩ := chartGramOp_unit_of_carrier (I := I) hG hJ alpha hK p hp
  have hinv : ContinuousAt (fun A : E →L[Real] E => Ring.inverse A)
      (chartGramOp (I := I) G alpha p) := by
    rw [show chartGramOp (I := I) G alpha p = (u : E →L[Real] E) from hu.symm]
    exact NormedRing.inverse_continuousAt u
  simpa only [Function.comp_def] using hinv.continuousWithinAt.comp
    (chartGramOp_continuousOn_of_carrier (I := I) hG hJ alpha hK p hp) (mapsTo_univ _ _)

end DifferentialGeometry.Geometry.Curvature

end
section

set_option autoImplicit false

noncomputable section

open Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem contDiffOn_chart_velocity_of_momentum {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (alpha : M) (tau : Real → Real) (u q P : Real → E) {U : Set Real}
    {n : ℕ∞} (htau : ContDiffOn Real n tau U)
    (hu : ContDiffOn Real n u U) (hP : ContDiffOn Real n P U)
    (htime : MapsTo tau U D.regular)
    (hchart : MapsTo u U (interior (extChartAt I alpha).target))
    (hPeq : EqOn P (fun s => (2 : Real) •
      chartGramOp (I := I) G alpha (tau s, u s) (q s)) U) :
    ContDiffOn Real n q U := by
  have hinv : ContDiffOn Real n
      (fun s => Ring.inverse (chartGramOp (I := I) G alpha (tau s, u s))) U :=
    ((chartGramInv_smooth (I := I) hG Subset.rfl alpha Subset.rfl).of_le
      (show (n : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).comp
      (htau.prodMk hu) (fun s hs => ⟨htime hs, hchart hs⟩)
  refine ((hinv.clm_apply hP).const_smul (1 / 2 : Real)).congr ?_
  intro s hs
  rw [hPeq hs, ContinuousLinearMap.map_smul, smul_smul]
  have hunit := chartGramOp_unit (I := I) hG Subset.rfl alpha Subset.rfl
    (tau s, u s) ⟨htime hs, hchart hs⟩
  have hmul := congrArg (fun A : E →L[Real] E => A (q s))
    (Ring.inverse_mul_cancel _ hunit)
  norm_num only [one_div, inv_mul_cancel₀ (by norm_num : (2 : Real) ≠ 0), one_smul]
  simpa only [mul_apply_eq_comp, one_apply_eq_self] using hmul.symm

end DifferentialGeometry.Geometry.Curvature

end

end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Family/Gram/Inverse.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Quadratic/Regularity.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {T : ℝ}

theorem mom_primitive
    (hT : 0 < T)
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (u : timeH1 X T) (F : timeL2 X T)
    (hEuler : ∀ v : timeH1 X T, v.initial = 0 → v.toFun T = 0 →
      2 * inner ℝ (timeOp A hA C hC u.deriv) v.deriv +
        inner ℝ F v.toFunL2 = 0) :
    ∃ c : X, (fun t ↦ (2 : ℝ) • A t (u.deriv t))
      =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
        fun t ↦ c + ∫ r in (0 : ℝ)..t, F r := by
  let L : timeL2 X T := timeOp A hA C hC u.deriv
  have hL : L =ᵐ[timeMeasure T] fun t ↦ A t (u.deriv t) := by
    simpa only [L] using timeOp_apply_ae A hA C hC u.deriv
  have hp_mem : MemLp (fun t ↦ (2 : ℝ) • A t (u.deriv t)) 2 (timeMeasure T) := by
    have h2L : ((2 : ℝ) • L : timeL2 X T) =ᵐ[timeMeasure T]
        fun t ↦ (2 : ℝ) • A t (u.deriv t) := by
      filter_upwards [Lp.coeFn_smul (2 : ℝ) L, hL] with t hsmul hLt
      rw [hsmul, Pi.smul_apply, hLt]
    exact (Lp.memLp ((2 : ℝ) • L)).ae_eq h2L
  have hp : IntegrableOn (fun t ↦ (2 : ℝ) • A t (u.deriv t))
      (Ioo (0 : ℝ) T) volume := by
    have hpIcc : IntegrableOn (fun t ↦ (2 : ℝ) • A t (u.deriv t))
        (Icc (0 : ℝ) T) volume := hp_mem.integrable (by norm_num)
    exact hpIcc.congr_set_ae Ioo_ae_eq_Icc
  have hF : IntegrableOn (fun t ↦ F t) (Ioo (0 : ℝ) T) volume := by
    have hFIcc : IntegrableOn (fun t ↦ F t) (Icc (0 : ℝ) T) volume :=
      (Lp.memLp F).integrable (by norm_num)
    exact hFIcc.congr_set_ae Ioo_ae_eq_Icc
  apply weakDeriv_primitive hT hp hF
  intro φ hφ hφ_comp hφ_support
  have hφ0 : φ 0 = 0 := by
    by_contra hne
    have hmem : (0 : ℝ) ∈ tsupport φ := subset_tsupport φ hne
    exact (lt_irrefl (0 : ℝ)) (hφ_support hmem).1
  have hφT : φ T = 0 := by
    by_contra hne
    have hmem : T ∈ tsupport φ := subset_tsupport φ hne
    exact (lt_irrefl T) (hφ_support hmem).2
  apply ext_inner_right ℝ
  intro x
  let fx : ℝ → X := fun t ↦ φ t • x
  have hfx : ContDiff ℝ 1 fx :=
    (hφ.of_le (by norm_num)).smul contDiff_const
  let v : timeH1 X T := timeH1.ofContDiffOn hT.le fx hfx.contDiffOn
  have hv0 : v.initial = 0 := by
    change fx 0 = 0
    simp only [fx, hφ0, zero_smul]
  have hvT : v.toFun T = 0 := by
    rw [timeH1.toFun_ofContDiffOn hT.le fx hfx.contDiffOn ⟨hT.le, le_rfl⟩]
    simp only [fx, hφT, zero_smul]
  have he := hEuler v hv0 hvT
  have hv_deriv : v.deriv =ᵐ[timeMeasure T] fun t ↦ deriv φ t • x := by
    have hφdiff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
    filter_upwards [timeH1.deriv_ofContDiffOn hT.le fx hfx.contDiffOn] with t ht
    rw [ht]
    exact deriv_smul_const hφdiff.differentiableAt x
  have hv_fun : v.toFunL2 =ᵐ[timeMeasure T] fun t ↦ φ t • x := by
    filter_upwards [TimeSobolev.coeFn_ofContinuousOn v.continuousOn_toFun,
      ae_restrict_mem measurableSet_Icc] with t ht htmem
    exact ht.trans (timeH1.toFun_ofContDiffOn hT.le fx hfx.contDiffOn htmem)
  rw [TimeSobolev.inner_def, TimeSobolev.inner_def] at he
  have hscalar :
      (∫ t in Ioo (0 : ℝ) T,
          inner ℝ ((deriv φ t) • ((2 : ℝ) • A t (u.deriv t))) x) =
        -(∫ t in Ioo (0 : ℝ) T, inner ℝ ((φ t) • F t) x) := by
    have hkin :
        (∫ t in Icc (0 : ℝ) T, inner ℝ (L t) (v.deriv t)) =
          ∫ t in Ioo (0 : ℝ) T,
            deriv φ t * inner ℝ (A t (u.deriv t)) x := by
      rw [show (∫ t in Icc (0 : ℝ) T, inner ℝ (L t) (v.deriv t)) =
          ∫ t in Ioo (0 : ℝ) T, inner ℝ (L t) (v.deriv t) by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]]
      apply MeasureTheory.integral_congr_ae
      have hL' : L =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
          fun t ↦ A t (u.deriv t) := by
        simpa only [timeMeasure, Measure.restrict_congr_set Ioo_ae_eq_Icc]
          using hL
      have hv' : v.deriv =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
          fun t ↦ deriv φ t • x := by
        simpa only [timeMeasure, Measure.restrict_congr_set Ioo_ae_eq_Icc]
          using hv_deriv
      filter_upwards [hL', hv'] with t hLt hvt
      rw [hLt, hvt, real_inner_smul_right]
    have hpot :
        (∫ t in Icc (0 : ℝ) T, inner ℝ (F t) (v.toFunL2 t)) =
          ∫ t in Ioo (0 : ℝ) T, φ t * inner ℝ (F t) x := by
      rw [show (∫ t in Icc (0 : ℝ) T, inner ℝ (F t) (v.toFunL2 t)) =
          ∫ t in Ioo (0 : ℝ) T, inner ℝ (F t) (v.toFunL2 t) by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]]
      apply MeasureTheory.integral_congr_ae
      have hv' : v.toFunL2 =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
          fun t ↦ φ t • x := by
        simpa only [timeMeasure, Measure.restrict_congr_set Ioo_ae_eq_Icc]
          using hv_fun
      filter_upwards [hv'] with t hvt
      rw [hvt, real_inner_smul_right]
    change 2 * (∫ t in Icc (0 : ℝ) T, inner ℝ (L t) (v.deriv t)) +
      (∫ t in Icc (0 : ℝ) T, inner ℝ (F t) (v.toFunL2 t)) = 0 at he
    rw [hkin, hpot] at he
    calc
      (∫ t in Ioo (0 : ℝ) T,
          inner ℝ ((deriv φ t) • ((2 : ℝ) • A t (u.deriv t))) x)
          = 2 * ∫ t in Ioo (0 : ℝ) T,
              deriv φ t * inner ℝ (A t (u.deriv t)) x := by
              rw [← MeasureTheory.integral_const_mul]
              apply MeasureTheory.integral_congr_ae
              filter_upwards [] with t
              simp only [smul_smul, real_inner_smul_left]
              ring
      _ = -(∫ t in Ioo (0 : ℝ) T, φ t * inner ℝ (F t) x) := by linarith
      _ = -(∫ t in Ioo (0 : ℝ) T, inner ℝ ((φ t) • F t) x) := by
            congr 1
            apply MeasureTheory.integral_congr_ae
            filter_upwards [] with t
            rw [real_inner_smul_left]
  have hleft : inner ℝ (∫ t in Ioo (0 : ℝ) T,
      deriv φ t • ((2 : ℝ) • A t (u.deriv t))) x =
      ∫ t in Ioo (0 : ℝ) T,
        inner ℝ (deriv φ t • ((2 : ℝ) • A t (u.deriv t))) x := by
    have hpφ : Integrable (fun t ↦ deriv φ t • ((2 : ℝ) • A t (u.deriv t)))
        (volume.restrict (Ioo (0 : ℝ) T)) :=
      (show Integrable (fun t ↦ (2 : ℝ) • A t (u.deriv t))
          (volume.restrict (Ioo (0 : ℝ) T)) from hp).locallyIntegrable
        |>.integrable_smul_left_of_hasCompactSupport
          (hφ.continuous_deriv (by norm_cast)) hφ_comp.deriv
    calc
      inner ℝ (∫ t in Ioo (0 : ℝ) T,
          deriv φ t • ((2 : ℝ) • A t (u.deriv t))) x =
          inner ℝ x (∫ t in Ioo (0 : ℝ) T,
            deriv φ t • ((2 : ℝ) • A t (u.deriv t))) := real_inner_comm _ _
      _ = ∫ t in Ioo (0 : ℝ) T,
          inner ℝ x (deriv φ t • ((2 : ℝ) • A t (u.deriv t))) :=
            ((innerSL ℝ x).integral_comp_comm hpφ).symm
      _ = ∫ t in Ioo (0 : ℝ) T,
          inner ℝ (deriv φ t • ((2 : ℝ) • A t (u.deriv t))) x := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards [] with t
            exact real_inner_comm _ _
  have hright : inner ℝ (-∫ t in Ioo (0 : ℝ) T, φ t • F t) x =
      -(∫ t in Ioo (0 : ℝ) T, inner ℝ ((φ t) • F t) x) := by
    have hFφ : Integrable (fun t ↦ φ t • F t)
        (volume.restrict (Ioo (0 : ℝ) T)) :=
      (show Integrable (fun t ↦ F t) (volume.restrict (Ioo (0 : ℝ) T)) from hF)
        |>.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
          hφ.continuous hφ_comp
    rw [inner_neg_left]
    congr 1
    calc
      inner ℝ (∫ t in Ioo (0 : ℝ) T, φ t • F t) x =
          inner ℝ x (∫ t in Ioo (0 : ℝ) T, φ t • F t) := real_inner_comm _ _
      _ = ∫ t in Ioo (0 : ℝ) T, inner ℝ x (φ t • F t) :=
        ((innerSL ℝ x).integral_comp_comm hFφ).symm
      _ = ∫ t in Ioo (0 : ℝ) T, inner ℝ (φ t • F t) x := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [] with t
        exact real_inner_comm _ _
  rw [hleft, hright]
  exact hscalar

theorem mom_rep_cont
    (hT : 0 < T)
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (u : timeH1 X T) (F : timeL2 X T)
    (hEuler : ∀ v : timeH1 X T, v.initial = 0 → v.toFun T = 0 →
      2 * inner ℝ (timeOp A hA C hC u.deriv) v.deriv +
        inner ℝ F v.toFunL2 = 0) :
    ∃ c : X,
      ((fun t ↦ (2 : ℝ) • A t (u.deriv t))
        =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
          fun t ↦ c + ∫ r in (0 : ℝ)..t, F r) ∧
      ContinuousOn (fun t ↦ c + ∫ r in (0 : ℝ)..t, F r)
        (Icc (0 : ℝ) T) := by
  obtain ⟨c, hc⟩ := mom_primitive hT A hA C hC u F hEuler
  refine ⟨c, hc, continuousOn_const.add ?_⟩
  have hFIcc : IntegrableOn (fun t ↦ F t) (Icc (0 : ℝ) T) volume :=
    (Lp.memLp F).integrable (by norm_num)
  have hcont := continuousOn_primitive_interval (a := (0 : ℝ)) (b := T)
    (f := fun t ↦ F t) (μ := volume) (by
      rw [uIcc_of_le hT.le]
      exact hFIcc)
  rwa [uIcc_of_le hT.le] at hcont

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Quadratic/Regularity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/MetricFamily/Velocity.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Manifold Topology ContDiff Interval

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M]

theorem exists_chartGramOp_ae_bound {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (alpha : M) {L : Real} (τ : Real → Real)
    (hτc : ContinuousOn τ (Icc (0 : Real) L))
    (hτregularity : MapsTo τ (Icc (0 : Real) L) D.regular)
    {K : Set E} (hKc : IsCompact K)
    (hKchart : K ⊆ interior (extChartAt I alpha).target)
    (u : timeH1 E L) (huK : MapsTo u.toFun (Icc (0 : Real) L) K) :
    ∃ (C : NNReal)
      (_ : AEStronglyMeasurable
        (fun r ↦ chartGramOp (I := I) G alpha (τ r, u.toFun r)) (timeMeasure L)),
      ∀ᵐ r ∂timeMeasure L,
        ‖chartGramOp (I := I) G alpha (τ r, u.toFun r)‖ ≤ (C : Real) := by
  let J : Set Real := τ '' Icc (0 : Real) L
  have hJc : IsCompact J := isCompact_Icc.image_of_continuousOn hτc
  have hJreg : J ⊆ D.regular := by
    rintro t ⟨r, hr, rfl⟩
    exact hτregularity hr
  let A : Real → E →L[Real] E := fun r ↦
    chartGramOp (I := I) G alpha (τ r, u.toFun r)
  have hpair : ContinuousOn (fun r ↦ (τ r, u.toFun r)) (Icc (0 : Real) L) :=
    hτc.prodMk u.continuousOn_toFun
  have hAcont : ContinuousOn A (Icc (0 : Real) L) := by
    exact (chartGramOp_cont (I := I) hG hJreg alpha hKchart).comp hpair
      fun r hr ↦ ⟨⟨r, hr, rfl⟩, huK hr⟩
  have hA : AEStronglyMeasurable A (timeMeasure L) := by
    simpa only [timeMeasure] using hAcont.aestronglyMeasurable measurableSet_Icc
  obtain ⟨C, hC⟩ := chartGramOp_bound (I := I) hG hJreg hJc alpha hKchart hKc
  refine ⟨C, hA, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact hC (τ r, u.toFun r) ⟨⟨r, hr, rfl⟩, huK hr⟩

theorem exists_continuous_velocity_representative_of_momentum {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (alpha : M) {L : Real} (τ : Real → Real)
    (hτc : ContinuousOn τ (Icc (0 : Real) L))
    (hτregularity : MapsTo τ (Icc (0 : Real) L) D.regular)
    {K : Set E} (hKchart : K ⊆ interior (extChartAt I alpha).target)
    (u : timeH1 E L) (huK : MapsTo u.toFun (Icc (0 : Real) L) K)
    (p : Real → E)
    (hp : (fun t ↦ (2 : Real) •
      chartGramOp (I := I) G alpha (τ t, u.toFun t) (u.deriv t))
        =ᵐ[volume.restrict (Ioo (0 : Real) L)] p)
    (hpcont : ContinuousOn p (Icc (0 : Real) L)) :
    ∃ q : Real → E, ContinuousOn q (Icc (0 : Real) L) ∧
      u.deriv =ᵐ[volume.restrict (Ioo (0 : Real) L)] q := by
  let J : Set Real := τ '' Icc (0 : Real) L
  have hJreg : J ⊆ D.regular := by
    rintro t ⟨r, hr, rfl⟩
    exact hτregularity hr
  have hpair : ContinuousOn (fun t ↦ (τ t, u.toFun t)) (Icc (0 : Real) L) :=
    hτc.prodMk u.continuousOn_toFun
  have hinv : ContinuousOn
      (fun t ↦ Ring.inverse (chartGramOp (I := I) G alpha (τ t, u.toFun t)))
      (Icc (0 : Real) L) := by
    exact (chartGramInv_cont (I := I) hG hJreg alpha hKchart).comp hpair
      fun t ht ↦ ⟨⟨t, ht, rfl⟩, huK ht⟩
  let q : Real → E := fun t ↦ (1 / 2 : Real) •
    Ring.inverse (chartGramOp (I := I) G alpha (τ t, u.toFun t)) (p t)
  refine ⟨q, (hinv.clm_apply hpcont).const_smul _, ?_⟩
  filter_upwards [hp, ae_restrict_mem measurableSet_Ioo] with t ht htime
  dsimp only [q]
  rw [← ht]
  rw [ContinuousLinearMap.map_smul, smul_smul]
  have hunit := chartGramOp_unit (I := I) hG hJreg alpha hKchart
    (τ t, u.toFun t) ⟨⟨t, ⟨htime.1.le, htime.2.le⟩, rfl⟩,
      huK ⟨htime.1.le, htime.2.le⟩⟩
  have hmul := congrArg (fun A : E →L[Real] E ↦ A (u.deriv t))
    (Ring.inverse_mul_cancel _ hunit)
  have hhalf : (1 / 2 : Real) * 2 = 1 := by norm_num
  rw [hhalf, one_smul]
  simpa only [mul_apply_eq_comp, one_apply_eq_self] using hmul.symm

theorem exists_continuous_velocity_representative_of_weak_euler {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (alpha : M) {L : Real} (hL : 0 < L) (τ : Real → Real)
    (hτc : ContinuousOn τ (Icc (0 : Real) L))
    (hτregularity : MapsTo τ (Icc (0 : Real) L) D.regular)
    {K : Set E} (hKchart : K ⊆ interior (extChartAt I alpha).target)
    (u : timeH1 E L) (huK : MapsTo u.toFun (Icc (0 : Real) L) K)
    (hA : AEStronglyMeasurable
      (fun t ↦ chartGramOp (I := I) G alpha (τ t, u.toFun t)) (timeMeasure L))
    (C : NNReal) (hC : ∀ᵐ t ∂timeMeasure L,
      ‖chartGramOp (I := I) G alpha (τ t, u.toFun t)‖ ≤ (C : Real))
    (F : Real → E) (hF : IntegrableOn F (Icc (0 : Real) L) volume)
    (hEuler : ∀ v : timeH1 E L, v.initial = 0 → v.toFun L = 0 →
      2 * inner Real
          (timeOp (fun t ↦ chartGramOp (I := I) G alpha (τ t, u.toFun t))
            hA C hC u.deriv) v.deriv +
        ∫ t in Icc (0 : Real) L, inner Real (F t) (v.toFun t) = 0) :
    ∃ q : Real → E, ContinuousOn q (Icc (0 : Real) L) ∧
      u.deriv =ᵐ[volume.restrict (Ioo (0 : Real) L)] q := by
  obtain ⟨c, hmom, hcont⟩ := mom_rep_cont_l1 hL
    (fun t ↦ chartGramOp (I := I) G alpha (τ t, u.toFun t)) hA C hC u F hF hEuler
  exact exists_continuous_velocity_representative_of_momentum hG alpha τ hτc hτregularity hKchart u huK
    (fun t ↦ c + ∫ r in (0 : Real)..t, F r) hmom hcont

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Manifold Topology ContDiff Interval

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M]

theorem exists_chartGramOp_ae_bound_of_carrier {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (alpha : M) {L : Real} (τ : Real → Real)
    (hτc : ContinuousOn τ (Icc (0 : Real) L))
    (hτcarrier : MapsTo τ (Icc (0 : Real) L) D.carrier)
    {K : Set E} (hKc : IsCompact K)
    (hKchart : K ⊆ (extChartAt I alpha).target)
    (u : timeH1 E L) (huK : MapsTo u.toFun (Icc (0 : Real) L) K) :
    ∃ (C : NNReal)
      (_ : AEStronglyMeasurable
        (fun r ↦ chartGramOp (I := I) G alpha (τ r, u.toFun r)) (timeMeasure L)),
      ∀ᵐ r ∂timeMeasure L,
        ‖chartGramOp (I := I) G alpha (τ r, u.toFun r)‖ ≤ (C : Real) := by
  let J : Set Real := τ '' Icc (0 : Real) L
  have hJc : IsCompact J := isCompact_Icc.image_of_continuousOn hτc
  have hJreg : J ⊆ D.carrier := by
    rintro t ⟨r, hr, rfl⟩
    exact hτcarrier hr
  let A : Real → E →L[Real] E := fun r ↦
    chartGramOp (I := I) G alpha (τ r, u.toFun r)
  have hpair : ContinuousOn (fun r ↦ (τ r, u.toFun r)) (Icc (0 : Real) L) :=
    hτc.prodMk u.continuousOn_toFun
  have hAcont : ContinuousOn A (Icc (0 : Real) L) := by
    exact (chartGramOp_continuousOn_of_carrier (I := I) hG hJreg alpha hKchart).comp hpair
      fun r hr ↦ ⟨⟨r, hr, rfl⟩, huK hr⟩
  have hA : AEStronglyMeasurable A (timeMeasure L) := by
    simpa only [timeMeasure] using hAcont.aestronglyMeasurable measurableSet_Icc
  obtain ⟨C, hC⟩ := chartGramOp_bound_of_carrier (I := I) hG hJreg hJc alpha hKchart hKc
  refine ⟨C, hA, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact hC (τ r, u.toFun r) ⟨⟨r, hr, rfl⟩, huK hr⟩

theorem exists_continuous_velocity_representative_of_momentum_of_carrier {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (alpha : M) {L : Real} (τ : Real → Real)
    (hτc : ContinuousOn τ (Icc (0 : Real) L))
    (hτcarrier : MapsTo τ (Icc (0 : Real) L) D.carrier)
    {K : Set E} (hKchart : K ⊆ (extChartAt I alpha).target)
    (u : timeH1 E L) (huK : MapsTo u.toFun (Icc (0 : Real) L) K)
    (p : Real → E)
    (hp : (fun t ↦ (2 : Real) •
      chartGramOp (I := I) G alpha (τ t, u.toFun t) (u.deriv t))
        =ᵐ[volume.restrict (Ioo (0 : Real) L)] p)
    (hpcont : ContinuousOn p (Icc (0 : Real) L)) :
    ∃ q : Real → E, ContinuousOn q (Icc (0 : Real) L) ∧
      u.deriv =ᵐ[volume.restrict (Ioo (0 : Real) L)] q := by
  let J : Set Real := τ '' Icc (0 : Real) L
  have hJreg : J ⊆ D.carrier := by
    rintro t ⟨r, hr, rfl⟩
    exact hτcarrier hr
  have hpair : ContinuousOn (fun t ↦ (τ t, u.toFun t)) (Icc (0 : Real) L) :=
    hτc.prodMk u.continuousOn_toFun
  have hinv : ContinuousOn
      (fun t ↦ Ring.inverse (chartGramOp (I := I) G alpha (τ t, u.toFun t)))
      (Icc (0 : Real) L) := by
    exact (chartGramInv_continuousOn_of_carrier (I := I) hG hJreg alpha hKchart).comp hpair
      fun t ht ↦ ⟨⟨t, ht, rfl⟩, huK ht⟩
  let q : Real → E := fun t ↦ (1 / 2 : Real) •
    Ring.inverse (chartGramOp (I := I) G alpha (τ t, u.toFun t)) (p t)
  refine ⟨q, (hinv.clm_apply hpcont).const_smul _, ?_⟩
  filter_upwards [hp, ae_restrict_mem measurableSet_Ioo] with t ht htime
  dsimp only [q]
  rw [← ht]
  rw [ContinuousLinearMap.map_smul, smul_smul]
  have hunit := chartGramOp_unit_of_carrier (I := I) hG hJreg alpha hKchart
    (τ t, u.toFun t) ⟨⟨t, ⟨htime.1.le, htime.2.le⟩, rfl⟩,
      huK ⟨htime.1.le, htime.2.le⟩⟩
  have hmul := congrArg (fun A : E →L[Real] E ↦ A (u.deriv t))
    (Ring.inverse_mul_cancel _ hunit)
  have hhalf : (1 / 2 : Real) * 2 = 1 := by norm_num
  rw [hhalf, one_smul]
  simpa only [mul_apply_eq_comp, one_apply_eq_self] using hmul.symm

theorem exists_continuous_velocity_representative_of_weak_euler_of_carrier {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (alpha : M) {L : Real} (hL : 0 < L) (τ : Real → Real)
    (hτc : ContinuousOn τ (Icc (0 : Real) L))
    (hτcarrier : MapsTo τ (Icc (0 : Real) L) D.carrier)
    {K : Set E} (hKchart : K ⊆ (extChartAt I alpha).target)
    (u : timeH1 E L) (huK : MapsTo u.toFun (Icc (0 : Real) L) K)
    (hA : AEStronglyMeasurable
      (fun t ↦ chartGramOp (I := I) G alpha (τ t, u.toFun t)) (timeMeasure L))
    (C : NNReal) (hC : ∀ᵐ t ∂timeMeasure L,
      ‖chartGramOp (I := I) G alpha (τ t, u.toFun t)‖ ≤ (C : Real))
    (F : Real → E) (hF : IntegrableOn F (Icc (0 : Real) L) volume)
    (hEuler : ∀ v : timeH1 E L, v.initial = 0 → v.toFun L = 0 →
      2 * inner Real
          (timeOp (fun t ↦ chartGramOp (I := I) G alpha (τ t, u.toFun t))
            hA C hC u.deriv) v.deriv +
        ∫ t in Icc (0 : Real) L, inner Real (F t) (v.toFun t) = 0) :
    ∃ q : Real → E, ContinuousOn q (Icc (0 : Real) L) ∧
      u.deriv =ᵐ[volume.restrict (Ioo (0 : Real) L)] q := by
  obtain ⟨c, hmom, hcont⟩ := mom_rep_cont_l1 hL
    (fun t ↦ chartGramOp (I := I) G alpha (τ t, u.toFun t)) hA C hC u F hF hEuler
  exact exists_continuous_velocity_representative_of_momentum_of_carrier hG alpha τ hτc hτcarrier hKchart u huK
    (fun t ↦ c + ∫ r in (0 : Real)..t, F r) hmom hcont

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory Set
open scoped Manifold Topology ContDiff Interval
namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M]

open DifferentialGeometry.Geometry.Curvature

theorem exists_contDiffOn_one_of_weak_euler_of_carrier
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (alpha : M) {L : Real} (hL : 0 < L) (τ : Real → Real)
    (hτc : ContinuousOn τ (Icc (0 : Real) L))
    (hτcarrier : MapsTo τ (Icc (0 : Real) L) D.carrier)
    {K : Set E} (hKchart : K ⊆ (extChartAt I alpha).target)
    (u : timeH1 E L) (huK : MapsTo u.toFun (Icc (0 : Real) L) K)
    (hA : AEStronglyMeasurable
      (fun t ↦ chartGramOp (I := I) G alpha (τ t, u.toFun t)) (timeMeasure L))
    (C : NNReal) (hC : ∀ᵐ t ∂timeMeasure L,
      ‖chartGramOp (I := I) G alpha (τ t, u.toFun t)‖ ≤ (C : Real))
    (F : Real → E) (hF : IntegrableOn F (Icc (0 : Real) L) volume)
    (hEuler : ∀ v : timeH1 E L, v.initial = 0 → v.toFun L = 0 →
      2 * inner Real (timeOp (fun t ↦ chartGramOp (I := I) G alpha
        (τ t, u.toFun t)) hA C hC u.deriv) v.deriv +
        ∫ t in Icc (0 : Real) L, inner Real (F t) (v.toFun t) = 0) :
    ∃ q : Real → E, ContinuousOn q (Icc (0 : Real) L) ∧
      u.deriv =ᵐ[timeMeasure L] q ∧
      ContDiffOn Real 1 u.toFun (Icc (0 : Real) L) ∧
      EqOn (derivWithin u.toFun (Icc (0 : Real) L)) q (Icc (0 : Real) L) := by
  obtain ⟨q, hq, hqae⟩ := exists_continuous_velocity_representative_of_weak_euler_of_carrier
    hG alpha hL τ hτc hτcarrier hKchart u huK hA C hC F hF hEuler
  have hqtime : u.deriv =ᵐ[timeMeasure L] q := by
    simpa only [timeMeasure, Measure.restrict_congr_set Ioo_ae_eq_Icc] using hqae
  obtain ⟨hc1, hderiv⟩ := toFun_c1_of_rep hL u q hq hqtime
  exact ⟨q, hq, hqtime, hc1, hderiv⟩

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/MetricFamily/Velocity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Nonlinear/EulerLagrange.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [FiniteDimensional ℝ X]
variable {T : ℝ}

def timeCoeffPot
    (B : ℝ → X → X →L[ℝ] X) (V : ℝ → X → ℝ)
    (u : timeH1 X T) : ℝ :=
  timeCoeffAction B u + timeNlinPot V u

omit [FiniteDimensional ℝ X] in
theorem coeffForce_norm
    (DB : X →L[ℝ] (X →L[ℝ] X)) (p : X) :
    ‖coeffForce DB p‖ ≤ ‖DB‖ * ‖p‖ ^ 2 := by
  rw [← (InnerProductSpace.toDual ℝ X).norm_map]
  simp only [coeffForce, (InnerProductSpace.toDual ℝ X).apply_symm_apply]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg DB) (sq_nonneg ‖p‖)) ?_
  intro w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply]
  calc
    ‖inner ℝ p ((DB w) p)‖ ≤ ‖p‖ * ‖(DB w) p‖ := norm_inner_le_norm _ _
    _ ≤ ‖p‖ * (‖DB w‖ * ‖p‖) := by
      gcongr
      exact (DB w).le_opNorm p
    _ ≤ ‖p‖ * ((‖DB‖ * ‖w‖) * ‖p‖) := by
      gcongr
      exact DB.le_opNorm w
    _ = (‖DB‖ * ‖p‖ ^ 2) * ‖w‖ := by ring

omit [FiniteDimensional ℝ X] in
private theorem coeffQuad_at
    (B : X → X →L[ℝ] X)
    (DB : X → X →L[ℝ] (X →L[ℝ] X))
    (x p w q : X) (c : ℝ)
    (hB : HasFDerivAt B (DB (x + c • w)) (x + c • w))
    (hself : IsSelfAdjoint (B (x + c • w))) :
    HasDerivAt
      (fun z : ℝ ↦
        inner ℝ (B (x + z • w) (p + z • q)) (p + z • q))
      (inner ℝ (((DB (x + c • w)) w) (p + c • q)) (p + c • q) +
        2 * inner ℝ (B (x + c • w) (p + c • q)) q) c := by
  let xc : ℝ → X := fun z ↦ x + z • w
  let pc : ℝ → X := fun z ↦ p + z • q
  have hxc : HasDerivAt xc w c := by
    change HasDerivAt (fun z : ℝ => x + id z • w) w c
    simpa only [one_smul] using ((hasDerivAt_id c).smul_const w).const_add x
  have hpc : HasDerivAt pc q c := by
    change HasDerivAt (fun z : ℝ => p + id z • q) q c
    simpa only [one_smul] using ((hasDerivAt_id c).smul_const q).const_add p
  have hBc : HasDerivAt (fun z ↦ B (xc z)) ((DB (xc c)) w) c := by
    change HasDerivAt (B ∘ xc) ((DB (xc c)) w) c
    exact hB.comp_hasDerivAt c hxc
  have hBpc : HasDerivAt (fun z ↦ B (xc z) (pc z))
      (((DB (xc c)) w) (pc c) + B (xc c) q) c := hBc.clm_apply hpc
  have hinner := hBpc.inner ℝ hpc
  have hsym : inner ℝ (B (xc c) q) (pc c) =
      inner ℝ (B (xc c) (pc c)) q := by
    calc
      inner ℝ (B (xc c) q) (pc c) =
          inner ℝ (pc c) (B (xc c) q) := real_inner_comm _ _
      _ = inner ℝ (B (xc c) (pc c)) q := by
        exact (hself.isSymmetric (pc c) q).symm
  simpa only [xc, pc, inner_add_left, hsym, two_mul, add_assoc, add_comm,
    add_left_comm] using hinner

omit [FiniteDimensional ℝ X] in
theorem timeCoeff_line_on
    (hT : 0 ≤ T)
    (B : ℝ → X → X →L[ℝ] X)
    (DB : ℝ → X → X →L[ℝ] (X →L[ℝ] X))
    (u v : timeH1 X T)
    (hB_on : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) T →
      ∀ c ∈ Icc (-1 : ℝ) 1,
        HasFDerivAt (B t) (DB t (u.toFun t + c • v.toFun t))
          (u.toFun t + c • v.toFun t))
    (hself_on : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) T →
      ∀ c ∈ Icc (-1 : ℝ) 1,
        IsSelfAdjoint (B t (u.toFun t + c • v.toFun t)))
    (bound : ℝ → ℝ)
    (hmeas : ∀ᶠ c in nhds (0 : ℝ),
      AEStronglyMeasurable (coeffLineLag B u v c)
        (volume.restrict (uIoc (0 : ℝ) T)))
    (hint : IntervalIntegrable (coeffLineLag B u v 0) volume 0 T)
    (hdmeas : AEStronglyMeasurable (coeffLineDeriv B DB u v 0)
      (volume.restrict (uIoc (0 : ℝ) T)))
    (hbound : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) T →
      ∀ c ∈ Icc (-1 : ℝ) 1, ‖coeffLineDeriv B DB u v c t‖ ≤ bound t)
    (hboundInt : IntervalIntegrable bound volume 0 T) :
    IntervalIntegrable (coeffLineDeriv B DB u v 0) volume 0 T ∧
      HasDerivAt (fun c : ℝ ↦ timeCoeffAction B (u + c • v))
        (∫ t in (0 : ℝ)..T, coeffLineDeriv B DB u v 0 t) 0 := by
  have hdiff : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) T →
      ∀ c ∈ Icc (-1 : ℝ) 1,
        HasDerivAt (fun z : ℝ ↦ coeffLineLag B u v z t)
          (coeffLineDeriv B DB u v c t) c := by
    filter_upwards [hB_on, hself_on] with t hBt hst
    intro ht c hc
    have h := coeffQuad_at (B t) (DB t) (u.toFun t) (u.deriv t)
      (v.toFun t) (v.deriv t) c (hBt ht c hc) (hst ht c hc)
    simpa only [coeffLineLag, coeffLineDeriv, coeffForce_apply] using h
  have hparam :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := coeffLineLag B u v) (F' := coeffLineDeriv B DB u v)
      (x₀ := (0 : ℝ)) (μ := volume) (s := Icc (-1 : ℝ) 1)
      (a := (0 : ℝ)) (b := T) (bound := bound)
      (Icc_mem_nhds (by norm_num) (by norm_num)) hmeas hint hdmeas hbound
      hboundInt hdiff
  refine ⟨hparam.1, ?_⟩
  have hlineEq (c : ℝ) : timeCoeffAction B (u + c • v) =
      ∫ t in (0 : ℝ)..T, coeffLineLag B u v c t := by
    unfold timeCoeffAction
    have hderiv : ⇑((u + c • v).deriv) =ᵐ[timeMeasure T]
        fun t ↦ u.deriv t + c • v.deriv t := by
      rw [timeH1.deriv_add, timeH1.deriv_smul]
      filter_upwards [Lp.coeFn_add u.deriv (c • v.deriv),
        Lp.coeFn_smul c v.deriv] with t hadd hsmul
      calc
        (u.deriv + c • v.deriv) t = u.deriv t + (c • v.deriv) t := by
          simpa only [Pi.add_apply] using hadd
        _ = u.deriv t + c • v.deriv t := congrArg (fun z ↦ u.deriv t + z)
          (by simpa only [Pi.smul_apply] using hsmul)
    have hderiv' : ⇑((u + c • v).deriv) =ᵐ[volume.restrict (uIoc (0 : ℝ) T)]
        fun t ↦ u.deriv t + c • v.deriv t := by
      have hsub : uIoc (0 : ℝ) T ⊆ Icc (0 : ℝ) T := by
        simpa only [uIcc_of_le hT] using
          (uIoc_subset_uIcc : uIoc (0 : ℝ) T ⊆ uIcc (0 : ℝ) T)
      have hm := hderiv.filter_mono
        (ae_mono (Measure.restrict_mono hsub le_rfl))
      simpa only [timeMeasure] using hm
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [hderiv', ae_restrict_mem measurableSet_uIoc] with t hd ht
    have ht' : t ∈ Icc (0 : ℝ) T := by
      simpa only [uIcc_of_le hT] using uIoc_subset_uIcc ht
    change inner ℝ (B t ((u + c • v).toFun t) ((u + c • v).deriv t))
      ((u + c • v).deriv t) = coeffLineLag B u v c t
    rw [timeH1.toFun_add u (c • v) ht', timeH1.toFun_smul c v ht', hd]
    rfl
  exact hparam.2.congr_of_eventuallyEq (Eventually.of_forall hlineEq)

omit [FiniteDimensional ℝ X] in
private theorem coeffForce_cont : Continuous
    (fun q : (X →L[ℝ] (X →L[ℝ] X)) × X ↦ coeffForce q.1 q.2) := by
  unfold coeffForce
  fun_prop

omit [FiniteDimensional ℝ X] in
theorem timeCoeff_euler
    (hT : 0 < T)
    (B : ℝ → X → X →L[ℝ] X)
    (DB : ℝ → X → X →L[ℝ] (X →L[ℝ] X))
    (V : ℝ → X → ℝ) (G : ℝ → X → X)
    (hVcont : Continuous (fun p : ℝ × X ↦ V p.1 p.2))
    (hGcont : Continuous (fun p : ℝ × X ↦ G p.1 p.2))
    (hgrad : ∀ t x, HasFDerivAt (V t) (innerSL ℝ (G t x)) x)
    (u : timeH1 X T)
    (hA : AEStronglyMeasurable (fun t ↦ B t (u.toFun t)) (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖B t (u.toFun t)‖ ≤ (C : ℝ))
    (hDBm : AEStronglyMeasurable (fun t ↦ DB t (u.toFun t)) (timeMeasure T))
    (D : NNReal)
    (hD : ∀ᵐ t ∂timeMeasure T, ‖DB t (u.toFun t)‖ ≤ (D : ℝ))
    (hactInt : IntervalIntegrable
      (fun t ↦ inner ℝ (B t (u.toFun t) (u.deriv t)) (u.deriv t))
      volume 0 T)
    (scale : timeH1 X T → ℝ)
    (hscale : ∀ v, 0 < scale v)
    (lineBound : timeH1 X T → ℝ → ℝ)
    (hlineMeas : ∀ v, ∀ᶠ c in nhds (0 : ℝ),
      AEStronglyMeasurable (coeffLineLag B u (scale v • v) c)
        (volume.restrict (uIoc (0 : ℝ) T)))
    (hdlineMeas : ∀ v,
      AEStronglyMeasurable (coeffLineDeriv B DB u (scale v • v) 0)
      (volume.restrict (uIoc (0 : ℝ) T)))
    (hB_on : ∀ v, ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) T →
      ∀ c ∈ Icc (-1 : ℝ) 1,
        HasFDerivAt
          (B t) (DB t (u.toFun t + c • (scale v • v).toFun t))
          (u.toFun t + c • (scale v • v).toFun t))
    (hself_on : ∀ v, ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) T →
      ∀ c ∈ Icc (-1 : ℝ) 1,
        IsSelfAdjoint (B t (u.toFun t + c • (scale v • v).toFun t)))
    (hlineDom : ∀ v, ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) T →
      ∀ c ∈ Icc (-1 : ℝ) 1,
        ‖coeffLineDeriv B DB u (scale v • v) c t‖ ≤ lineBound v t)
    (hlineInt : ∀ v, IntervalIntegrable (lineBound v) volume 0 T)
    (hmin : IsLocalMinOn (timeCoeffPot B V) (sameTimeEnds u) u) :
    let A : ℝ → X →L[ℝ] X := fun t ↦ B t (u.toFun t)
    let F : ℝ → X := fun t ↦
      coeffForce (DB t (u.toFun t)) (u.deriv t) + G t (u.toFun t)
    IntegrableOn F (Icc (0 : ℝ) T) volume ∧
      ∀ v : timeH1 X T, v.initial = 0 → v.toFun T = 0 →
        2 * inner ℝ (timeOp A hA C hC u.deriv) v.deriv +
          ∫ t in Icc (0 : ℝ) T, inner ℝ (F t) (v.toFun t) = 0 := by
  dsimp only
  let A : ℝ → X →L[ℝ] X := fun t ↦ B t (u.toFun t)
  let Fc : ℝ → X := fun t ↦ coeffForce (DB t (u.toFun t)) (u.deriv t)
  let Fp : ℝ → X := fun t ↦ G t (u.toFun t)
  let F : ℝ → X := fun t ↦ Fc t + Fp t
  have hFcMeas : AEStronglyMeasurable Fc (timeMeasure T) := by
    have hp : AEStronglyMeasurable
        (fun t ↦ (DB t (u.toFun t), u.deriv t)) (timeMeasure T) :=
      hDBm.prodMk (Lp.aestronglyMeasurable u.deriv)
    have hc := (coeffForce_cont (X := X)).comp_aestronglyMeasurable hp
    simpa only [Fc] using hc
  have hsq : Integrable (fun t ↦ ‖u.deriv t‖ ^ 2) (timeMeasure T) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u.deriv)).mp
      (Lp.memLp u.deriv)
  have hFc : Integrable Fc (timeMeasure T) := by
    refine Integrable.mono' (hsq.const_mul (D : ℝ)) hFcMeas ?_
    filter_upwards [hD] with t ht
    calc
      ‖Fc t‖ ≤ ‖DB t (u.toFun t)‖ * ‖u.deriv t‖ ^ 2 :=
        coeffForce_norm _ _
      _ ≤ (D : ℝ) * ‖u.deriv t‖ ^ 2 := by gcongr
  have huCont := u.continuousOn_toFun
  have hFpCont : ContinuousOn Fp (Icc (0 : ℝ) T) := by
    apply hGcont.continuousOn.comp (continuousOn_id.prodMk huCont)
    exact Set.mapsTo_univ _ _
  have hFp : Integrable Fp (timeMeasure T) := by
    change IntegrableOn Fp (Icc (0 : ℝ) T)
    exact hFpCont.integrableOn_Icc
  have hF : Integrable F (timeMeasure T) := hFc.add hFp
  change IntegrableOn F (Icc (0 : ℝ) T) at hF
  refine ⟨by simpa only [F, Fc, Fp] using hF, ?_⟩
  intro v hv0 hvT
  let r : ℝ := scale v
  let w : timeH1 X T := r • v
  have hr : 0 < r := hscale v
  have hw0 : w.initial = 0 := by
    simp only [w, timeH1.initial_smul, hv0, smul_zero]
  have hwT : w.toFun T = 0 := by
    simp only [w]
    rw [timeH1.toFun_smul r v ⟨hT.le, le_rfl⟩, hvT, smul_zero]
  let line : ℝ → timeH1 X T := fun c ↦ u + c • w
  have hline0 : line 0 = u := by simp only [line, zero_smul, add_zero]
  have hmaps : univ ⊆ line ⁻¹' sameTimeEnds u := by
    intro c _
    constructor
    · simp only [line, timeH1.initial_add, timeH1.initial_smul, hw0, smul_zero, add_zero]
    · change (u + c • w).toFun T = u.toFun T
      rw [timeH1.toFun_add u (c • w) ⟨hT.le, le_rfl⟩,
        timeH1.toFun_smul c w ⟨hT.le, le_rfl⟩, hwT, smul_zero, add_zero]
  have hscalar : IsLocalMin (timeCoeffPot B V ∘ line) 0 := by
    rw [← isLocalMinOn_univ_iff]
    have hmin' : IsLocalMinOn (timeCoeffPot B V) (sameTimeEnds u) (line 0) := by
      simpa only [hline0] using hmin
    exact hmin'.comp_continuousOn hmaps
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      (mem_univ (0 : ℝ))
  have hint : IntervalIntegrable (coeffLineLag B u w 0) volume 0 T := by
    refine hactInt.congr ?_
    intro t _
    simp [coeffLineLag]
  have hcoeff := (timeCoeff_line_on hT.le B DB u w
    (by simpa only [w] using hB_on v)
    (by simpa only [w] using hself_on v)
    (lineBound v) (by simpa only [w] using hlineMeas v) hint
    (by simpa only [w] using hdlineMeas v)
    (by simpa only [w] using hlineDom v) (hlineInt v)).2
  have hpot := timeNlinPot_line hT.le V G hVcont hGcont hgrad u w
  have henergy : HasDerivAt (timeCoeffPot B V ∘ line)
      ((∫ t in (0 : ℝ)..T, coeffLineDeriv B DB u w 0 t) +
        ∫ t in (0 : ℝ)..T, inner ℝ (Fp t) (w.toFun t)) 0 := by
    rw [show timeCoeffPot B V ∘ line =
      ((fun c : ℝ => timeCoeffAction B (u + c • w)) +
        fun c : ℝ => timeNlinPot V (u + c • w)) by rfl]
    simpa only [Fp] using hcoeff.add hpot
  have hzero := hscalar.deriv_eq_zero
  rw [henergy.deriv] at hzero
  have hFpPair : IntervalIntegrable (fun t ↦ inner ℝ (Fp t) (w.toFun t))
      volume 0 T := by
    have hc : ContinuousOn (fun t ↦ inner ℝ (Fp t) (w.toFun t))
        (uIcc (0 : ℝ) T) := by
      simpa only [uIcc_of_le hT.le] using hFpCont.inner w.continuousOn_toFun
    exact hc.intervalIntegrable
  have hmomPair : IntervalIntegrable
      (fun t ↦ 2 * inner ℝ (A t (u.deriv t)) (w.deriv t)) volume 0 T := by
    have hmomTime : Integrable
        (fun t ↦ 2 * inner ℝ (A t (u.deriv t)) (w.deriv t))
        (timeMeasure T) := by
      refine ((L2.integrable_inner (timeOp A hA C hC u.deriv) w.deriv).const_mul 2).congr ?_
      filter_upwards [timeOp_apply_ae A hA C hC u.deriv] with t ht
      rw [ht]
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
    change IntegrableOn
      (fun t ↦ 2 * inner ℝ (A t (u.deriv t)) (w.deriv t)) (Icc (0 : ℝ) T)
      at hmomTime
    exact hmomTime
  have hFcPair : IntervalIntegrable (fun t ↦ inner ℝ (Fc t) (w.toFun t))
      volume 0 T := by
    have hd := (timeCoeff_line_on hT.le B DB u w
      (by simpa only [w] using hB_on v)
      (by simpa only [w] using hself_on v)
      (lineBound v) (by simpa only [w] using hlineMeas v) hint
      (by simpa only [w] using hdlineMeas v)
      (by simpa only [w] using hlineDom v) (hlineInt v)).1
    have hsum : IntervalIntegrable
        (fun t ↦ inner ℝ (Fc t) (w.toFun t) +
          2 * inner ℝ (A t (u.deriv t)) (w.deriv t)) volume 0 T := by
      refine hd.congr ?_
      intro t _
      simp [coeffLineDeriv, Fc, A]
    simpa only [add_sub_cancel_right] using hsum.sub hmomPair
  have hsplit :
      (∫ t in (0 : ℝ)..T, coeffLineDeriv B DB u w 0 t) =
        (∫ t in (0 : ℝ)..T, inner ℝ (Fc t) (w.toFun t)) +
          ∫ t in (0 : ℝ)..T,
            2 * inner ℝ (A t (u.deriv t)) (w.deriv t) := by
    rw [← intervalIntegral.integral_add hFcPair hmomPair]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [coeffLineDeriv, Fc, A, zero_smul, add_zero]
  rw [hsplit] at hzero
  have hmom :
      2 * inner ℝ (timeOp A hA C hC u.deriv) w.deriv =
        ∫ t in (0 : ℝ)..T,
          2 * inner ℝ (A t (u.deriv t)) (w.deriv t) := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hT.le,
      ← integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [timeOp_apply_ae A hA C hC u.deriv] with t ht
    rw [ht]
  have hforceSplit :
      (∫ t in (0 : ℝ)..T, inner ℝ (F t) (w.toFun t)) =
        (∫ t in (0 : ℝ)..T, inner ℝ (Fc t) (w.toFun t)) +
          ∫ t in (0 : ℝ)..T, inner ℝ (Fp t) (w.toFun t) := by
    rw [← intervalIntegral.integral_add hFcPair hFpPair]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [F, inner_add_left]
  have hscaled :
      2 * inner ℝ (timeOp A hA C hC u.deriv) w.deriv +
        ∫ t in Icc (0 : ℝ) T, inner ℝ (F t) (w.toFun t) = 0 := by
    rw [hmom, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hT.le, hforceSplit]
    linarith
  have hderivScale : w.deriv = r • v.deriv := by
    simp only [w, timeH1.deriv_smul]
  have hforceScale :
      (∫ t in Icc (0 : ℝ) T, inner ℝ (F t) (w.toFun t)) =
        r * ∫ t in Icc (0 : ℝ) T, inner ℝ (F t) (v.toFun t) := by
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [w]
    rw [timeH1.toFun_smul r v ht]
    simp only [real_inner_smul_right]
  rw [hderivScale, real_inner_smul_right, hforceScale] at hscaled
  nlinarith

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Nonlinear/EulerLagrange.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/SpatialForceIntegrability.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor.Coordinates (chartCoordCLM)
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

private noncomputable def lGramDir
    (S : SolutionOn (I := I) (M := M) D) (p : M)
    (i : Fin (Module.finrank Real E)) (q : Real × E) : E →L[Real] E :=
  (1 / 2 : Real) •
    (fderiv Real (fun y : E => chartGramOp (I := I) S.family p (q.1, y)) q.2)
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)

private noncomputable def lScalarDir
    (S : SolutionOn (I := I) (M := M) D) (p : M)
    (i : Fin (Module.finrank Real E)) (q : Real × E) : Real :=
  fderiv Real (scalarOnE (I := I) p (S.scalar q.1)) q.2
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [SigmaCompactSpace M] in
theorem integrableOn_lChartForce_of_spatial_derivatives
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a : Real) (p : M)
    {L : Real} (hL : 0 < L) (u : timeH1 E L)
    {J : Set Real}
    (htime : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ J)
    (hreg : ∀ r ∈ Ioo (0 : Real) L, T - (a + r) ^ 2 ∈ D.regular)
    (hGramFd : ContinuousOn (fun z : Real × E => fderiv Real
      (fun y : E => chartGramOp (I := I) S.family p (z.1, y)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hScalFd : ContinuousOn (fun z : Real × E => fderiv Real
      (scalarOnE (I := I) p (S.scalar z.1)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hchart : MapsTo u.toFun (Icc (0 : Real) L)
      (interior (extChartAt I p).target)) :
    IntegrableOn (lChartForce (I := I) S T a p u)
      (Icc (0 : Real) L) volume := by
  classical
  let tau : Real → Real := fun r ↦ T - (a + r) ^ 2
  let Jt : Set Real := tau '' Icc (0 : Real) L
  let K : Set E := u.toFun '' Icc (0 : Real) L
  let U : Set (Real × E) := J ×ˢ interior (extChartAt I p).target
  have htau : ContinuousOn tau (Icc (0 : Real) L) :=
    continuousOn_const.sub ((continuousOn_const.add continuousOn_id).pow 2)
  have hJc : IsCompact Jt := isCompact_Icc.image_of_continuousOn htau
  have hKc : IsCompact K :=
    isCompact_Icc.image_of_continuousOn u.continuousOn_toFun
  have hJreg : Jt ⊆ J := by
    rintro t ⟨r, hr, rfl⟩
    exact htime r hr
  have hKchart : K ⊆ interior (extChartAt I p).target := by
    rintro x ⟨r, hr, rfl⟩
    exact hchart hr
  have hpair : ContinuousOn (fun r ↦ (tau r, u.toFun r))
      (Icc (0 : Real) L) := htau.prodMk u.continuousOn_toFun
  have hpair_mem : MapsTo (fun r ↦ (tau r, u.toFun r))
      (Icc (0 : Real) L) U := by
    intro r hr
    exact ⟨htime r hr, hchart hr⟩
  have hkin (i : Fin (Module.finrank Real E)) : IntegrableOn
      (fun r ↦ inner Real
        (lGramDir (I := I) S p i (tau r, u.toFun r) (u.deriv r))
        (u.deriv r)) (Icc (0 : Real) L) volume := by
    let A : Real → E →L[Real] E := fun r ↦
      lGramDir (I := I) S p i (tau r, u.toFun r)
    have hdir : ContinuousOn
        (fun q ↦ lGramDir (I := I) S p i q) U := by
      exact (hGramFd.clm_apply continuousOn_const).const_smul (1 / 2 : Real)
    have hAcont : ContinuousOn A (Icc (0 : Real) L) :=
      hdir.comp hpair hpair_mem
    have hA : AEStronglyMeasurable A (timeMeasure L) := by
      simpa only [timeMeasure] using
        hAcont.aestronglyMeasurable measurableSet_Icc
    have hdirJK : ContinuousOn
        (fun q ↦ lGramDir (I := I) S p i q) (Jt ×ˢ K) :=
      hdir.mono (prod_mono hJreg hKchart)
    obtain ⟨C0, hC0⟩ := (hJc.prod hKc).bddAbove_image hdirJK.norm
    let C : NNReal := ⟨max C0 0, le_max_right C0 0⟩
    have hC : ∀ᵐ r ∂timeMeasure L, ‖A r‖ ≤ (C : Real) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      have hmem : (tau r, u.toFun r) ∈ Jt ×ˢ K :=
        ⟨⟨r, hr, rfl⟩, ⟨r, hr, rfl⟩⟩
      exact (hC0 ⟨(tau r, u.toFun r), hmem, rfl⟩).trans
        (le_max_left C0 0)
    have hq := timeQuad_int A hA C hC hL.le u.deriv
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hL.le] at hq
    simpa only [A] using hq
  have hscalar (i : Fin (Module.finrank Real E)) : IntegrableOn
      (fun r ↦ 2 * (a + r) ^ 2 *
        lScalarDir (I := I) S p i (tau r, u.toFun r))
      (Icc (0 : Real) L) volume := by
    have hsmooth : ContinuousOn
        (fun q : Real × E ↦ lScalarDir (I := I) S p i q) U :=
      hScalFd.clm_apply continuousOn_const
    have hcomp : ContinuousOn
        (fun r ↦ lScalarDir (I := I) S p i (tau r, u.toFun r))
        (Icc (0 : Real) L) :=
      hsmooth.comp hpair hpair_mem
    exact (((continuousOn_const.mul
      ((continuousOn_const.add continuousOn_id).pow 2)).mul hcomp)).integrableOn_Icc
  have hcov : IntegrableOn
    (fun r ↦ ∑ i : Fin (Module.finrank Real E),
      (inner Real
          (lGramDir (I := I) S p i (tau r, u.toFun r) (u.deriv r))
          (u.deriv r) +
        2 * (a + r) ^ 2 *
          lScalarDir (I := I) S p i (tau r, u.toFun r)) •
        chartCoordCLM E i)
    (Icc (0 : Real) L) volume := by
    change Integrable (fun r ↦ ∑ i : Fin (Module.finrank Real E),
      (inner Real
          (lGramDir (I := I) S p i (tau r, u.toFun r) (u.deriv r))
          (u.deriv r) +
        2 * (a + r) ^ 2 *
          lScalarDir (I := I) S p i (tau r, u.toFun r)) •
        chartCoordCLM E i) (volume.restrict (Icc (0 : Real) L))
    refine integrable_finsetSum Finset.univ
      (f := fun i r ↦
        (inner Real
            (lGramDir (I := I) S p i (tau r, u.toFun r) (u.deriv r))
            (u.deriv r) +
          2 * (a + r) ^ 2 *
            lScalarDir (I := I) S p i (tau r, u.toFun r)) •
          chartCoordCLM E i) ?_
    intro i _
    exact (hkin i).add (hscalar i) |>.smul_const (chartCoordCLM E i)
  have hadj : Continuous
      (fun A : E →L[Real] Real ↦ A.adjoint (1 : Real)) :=
    (ContinuousLinearMap.adjoint (E := E) (F := Real)).continuous.clm_apply
      continuous_const
  have haeReg : ∀ᵐ r ∂volume.restrict (Icc (0 : Real) L), r ∈ Ioo (0 : Real) L := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hcov' : IntegrableOn
      (lChartPositionDerivative (I := I) S T a p u) (Icc (0 : Real) L) volume := by
    refine hcov.congr ?_
    filter_upwards [haeReg] with r hr
    have hx := hchart ⟨hr.1.le, hr.2.le⟩
    have hG := chartGramOp_spatial_fderiv_eq S.family hS.smoothMetric p (hreg r hr) hx
    have hscalar (i : Fin (Module.finrank Real E)) :
        lScalarDir (I := I) S p i (tau r, u.toFun r) =
          mvfderiv (I := I) (S.scalar (tau r)) ((extChartAt I p).symm (u.toFun r))
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) p i
              ((extChartAt I p).symm (u.toFun r))) := by
      rw [lScalarDir, DifferentialGeometry.mvfderiv_real_eq_mfderiv]
      have hsrc : (extChartAt I p).symm (u.toFun r) ∈ (chartAt H p).source := by
        simpa only [extChartAt_source] using (extChartAt I p).map_target (interior_subset hx)
      have hright := (extChartAt I p).right_inv (interior_subset hx)
      have hf := scalarSmoothOfSolution (I := I) S (tau r)
      rw [mfderiv_chartBasisVecFiber_of_mdifferentiableAt
        (I := I) p (hf.mdifferentiableAt (by simp)) hsrc
          (by simpa only [hright] using hx) i]
      simp only [DifferentialGeometry.Tensor.Coordinates.partialDeriv, hright]
      rfl
    unfold lChartPositionDerivative
    apply Finset.sum_congr rfl
    intro i _
    rw [hscalar i]
    dsimp only [lGramDir]
    rw [hG]
    rfl
  change Integrable (lChartForce (I := I) S T a p u)
    (volume.restrict (Icc (0 : Real) L))
  refine Integrable.mono' hcov'.norm
    (hadj.comp_aestronglyMeasurable hcov'.aestronglyMeasurable) ?_
  filter_upwards [] with r
  change ‖(lChartPositionDerivative (I := I) S T a p u r).adjoint (1 : Real)‖ ≤
    ‖lChartPositionDerivative (I := I) S T a p u r‖
  simpa using
    (lChartPositionDerivative (I := I) S T a p u r).adjoint.le_opNorm (1 : Real)

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/SpatialForceIntegrability.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/SpatialFirstVariation.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor.Coordinates (chartCoordCLM chartGramBilin)
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Variation.ChartCoordinateExpansion
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

private noncomputable def lWeakCoeff
    (S : SolutionOn (I := I) (M := M) D) (T a : Real) (p : M)
    (r : Real) (x : E) : E →L[Real] E :=
  (1 / 2 : Real) • chartGramOp (I := I) S.family p
    (T - (a + r) ^ 2, x)

private noncomputable def lWeakCoeffD
    (S : SolutionOn (I := I) (M := M) D) (T a : Real) (p : M)
    (r : Real) (x : E) : E →L[Real] (E →L[Real] E) :=
  (1 / 2 : Real) •
    fderiv Real (fun y : E => chartGramOp (I := I) S.family p
      (T - (a + r) ^ 2, y)) x

private noncomputable def lWeakScal
    (S : SolutionOn (I := I) (M := M) D) (T a : Real) (p : M)
    (r : Real) (x : E) : Real :=
  2 * (a + r) ^ 2 * S.scalar (T - (a + r) ^ 2)
    ((extChartAt I p).symm x)

private noncomputable def lWeakScalLine
    (S : SolutionOn (I := I) (M := M) D) (T a : Real) (p : M)
    {L : Real} (u v : timeH1 E L) (q : Real × Real) : Real :=
  lWeakScal (I := I) S T a p q.2
    (u.toFun q.2 + q.1 • v.toFun q.2)

private noncomputable def lWeakScalCov
    (S : SolutionOn (I := I) (M := M) D) (T a : Real) (p : M)
    (r : Real) (x : E) : E →L[Real] Real :=
  (2 * (a + r) ^ 2) •
    fderiv Real (scalarOnE (I := I) p (S.scalar (T - (a + r)^2))) x

omit [SigmaCompactSpace M] in
private theorem lWeakScal_fderiv
    (S : SolutionOn (I := I) (M := M) D)
    (T a : Real) (p : M)
    (r : Real) (x : E)
    (hx : x ∈ interior (extChartAt I p).target) :
    HasFDerivAt (lWeakScal (I := I) S T a p r)
      (lWeakScalCov (I := I) S T a p r x) x := by
  let f : M → Real := S.scalar (T - (a + r) ^ 2)
  have hxt : x ∈ (extChartAt I p).target := interior_subset hx
  have hf : ContMDiff I 𝓘(Real, Real) ∞ f := by
    simpa only [f] using scalarSmoothOfSolution (I := I) S (T - (a + r) ^ 2)
  have hcoord : ContDiffAt Real ∞ (scalarOnE (I := I) p f) x :=
    (scalarOnE_contDiffOn (I := I) p hf).contDiffAt
      ((isOpen_extChartAt_target (I := I) p).mem_nhds hxt)
  have hbase := hcoord.differentiableAt (by simp) |>.hasFDerivAt
  have hscaled := hbase.const_smul (2 * (a + r) ^ 2)
  change HasFDerivAt
    ((2 * (a + r) ^ 2) • scalarOnE (I := I) p f)
    ((2 * (a + r) ^ 2) • fderiv Real (scalarOnE (I := I) p f) x) x
  exact hscaled

omit [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private theorem lWeakScal_dcont
    (S : SolutionOn (I := I) (M := M) D)
    (T a : Real) (p : M)
    {L : Real} (u v : timeH1 E L)
    (J : Set Real)
    (htime : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ J)
    (hScalFd : ContinuousOn (fun z : Real × E => fderiv Real
      (scalarOnE (I := I) p (S.scalar z.1)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hbuf : MapsTo
      (fun q : Real × Real ↦ u.toFun q.2 + q.1 • v.toFun q.2)
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L)
      (interior (extChartAt I p).target)) :
    ContinuousOn
      (fun q : Real × Real ↦ lWeakScalCov (I := I) S T a p q.2
        (u.toFun q.2 + q.1 • v.toFun q.2) (v.toFun q.2))
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L) := by
  let K : Set (Real × Real) := Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L
  let pos : Real × Real → E := fun q => u.toFun q.2 + q.1 • v.toFun q.2
  let pair : Real × Real → Real × E := fun q => (T - (a + q.2)^2, pos q)
  have hp : ContinuousOn pos K :=
    (u.continuousOn_toFun.comp (s := K) continuousOn_snd (fun q hq => hq.2)).add
      (continuousOn_fst.smul
        (v.continuousOn_toFun.comp continuousOn_snd (fun q hq => hq.2)))
  have ht : ContinuousOn (fun q : Real × Real => T - (a + q.2)^2) K :=
    continuousOn_const.sub ((continuousOn_const.add continuousOn_snd).pow 2)
  have hpair : ContinuousOn pair K := ht.prodMk hp
  have hpair_mem : MapsTo pair K (J ×ˢ interior (extChartAt I p).target) :=
    fun q hq => ⟨htime q.2 hq.2, hbuf hq⟩
  have hc := hScalFd.comp hpair hpair_mem
  have hv := v.continuousOn_toFun.comp continuousOn_snd (fun q : Real × Real => fun hq : q ∈ K => hq.2)
  have heval : ContinuousOn (fun q : Real × Real =>
      fderiv Real (scalarOnE (I := I) p (S.scalar (pair q).1)) (pair q).2 (v.toFun q.2)) K :=
    hc.clm_apply hv
  have hw : ContinuousOn (fun q : Real × Real => 2 * (a + q.2)^2) K :=
    (continuousOn_const.add continuousOn_snd).pow 2 |>.const_mul 2
  have hm := hw.mul heval
  convert hm using 1
  funext q
  simp only [lWeakScalCov, smul_apply, smul_eq_mul]
  rfl

omit [I.Boundaryless]
  [SigmaCompactSpace M] in
private theorem lWeakScalLine_cont
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a : Real) (p : M)
    {L : Real} (u v : timeH1 E L)
    (J : Set Real) (hJ : J ⊆ D.carrier)
    (htime : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ J)
    (hbuf : MapsTo
      (fun q : Real × Real ↦ u.toFun q.2 + q.1 • v.toFun q.2)
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L)
      (interior (extChartAt I p).target)) :
    ContinuousOn (lWeakScalLine (I := I) S T a p u v)
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L) := by
  let K : Set (Real × Real) :=
    Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L
  let tau : Real → Real := fun r ↦ T - (a + r) ^ 2
  let pos : Real × Real → E :=
    fun q ↦ u.toFun q.2 + q.1 • v.toFun q.2
  have htau : ContinuousOn (fun q : Real × Real ↦ tau q.2) K := by
    exact continuousOn_const.sub
      ((continuousOn_const.add continuousOn_snd).pow 2)
  have hpos : ContinuousOn pos K := by
    exact (u.continuousOn_toFun.comp (s := K) continuousOn_snd fun q hq ↦ hq.2).add
      (continuousOn_fst.smul
        (v.continuousOn_toFun.comp continuousOn_snd fun q hq ↦ hq.2))
  have hchart : ContinuousOn
      (fun q : Real × Real ↦ (extChartAt I p).symm (pos q)) K := by
    exact (continuousOn_extChartAt_symm (I := I) p).comp' hpos
      (fun q hq ↦ interior_subset (hbuf hq))
  have hweight : ContinuousOn
      (fun q : Real × Real ↦ 2 * (a + q.2) ^ 2) K :=
    ((continuousOn_const.add continuousOn_snd).pow 2).const_mul 2
  let hSc : ScalarSTContOn (I := I) (M := M) S := ⟨hS.scalarCont⟩
  rw [continuousOn_iff_continuous_domRestrict]
  let tau' : K → {t : Real // t ∈ D.carrier} := fun q ↦
    ⟨tau q.1.2, hJ (htime q.1.2 q.2.2)⟩
  have htau' : Continuous tau' := by
    exact continuous_induced_rng.mpr htau.domRestrict
  have hchart' : Continuous (fun q : K ↦
      (extChartAt I p).symm (pos q.1)) := hchart.domRestrict
  have hscalar' : Continuous (fun q : K ↦
      S.scalar (tau q.1.2) ((extChartAt I p).symm (pos q.1))) := by
    have h := hSc.continuous_subtype.comp (htau'.prodMk hchart')
    with_unfolding_all exact h
  exact (hweight.domRestrict.mul hscalar').congr fun _ ↦ rfl

private theorem compactLine_deriv
    {L : Real} (hL : 0 ≤ L) (lag dLag : Real → Real → Real)
    (hlagJoint : ContinuousOn (fun q : Real × Real ↦ lag q.1 q.2)
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L))
    (hdJoint : ContinuousOn (fun q : Real × Real ↦ dLag q.1 q.2)
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L))
    (hslice : ∀ c r, c ∈ Icc (-1 : Real) 1 → r ∈ Icc (0 : Real) L →
      HasDerivAt (fun z : Real ↦ lag z r) (dLag c r) c) :
    (∀ c ∈ Icc (-1 : Real) 1,
      IntervalIntegrable (lag c) volume 0 L) ∧
      IntervalIntegrable (dLag 0) volume 0 L ∧
        HasDerivAt (fun c : Real ↦ ∫ r in (0 : Real)..L, lag c r)
          (∫ r in (0 : Real)..L, dLag 0 r) 0 := by
  let K : Set (Real × Real) :=
    Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L
  have hlagInt : ∀ c ∈ Icc (-1 : Real) 1,
      IntervalIntegrable (lag c) volume 0 L := by
    intro c hc
    have hs : ContinuousOn (lag c) (Icc (0 : Real) L) := by
      with_unfolding_all
        exact hlagJoint.comp (f := fun r : Real => (c, r)) (continuousOn_const.prodMk continuousOn_id)
          (fun r hr ↦ ⟨hc, hr⟩)
    exact ContinuousOn.intervalIntegrable_of_Icc hL hs
  have hKcompact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C₀, hC₀⟩ := hKcompact.bddAbove_image hdJoint.norm
  let C : Real := max C₀ 0
  have hC : ∀ q ∈ K, ‖dLag q.1 q.2‖ ≤ C := by
    intro q hq
    exact (hC₀ ⟨q, hq, rfl⟩).trans (le_max_left C₀ 0)
  refine ⟨hlagInt, ?_⟩
  exact intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := lag) (F' := dLag) (x₀ := (0 : Real)) (μ := volume)
      (s := Icc (-1 : Real) 1) (a := (0 : Real)) (b := L)
      (bound := fun _ : Real ↦ C)
      (Icc_mem_nhds (by norm_num) (by norm_num))
      (by
        filter_upwards [Icc_mem_nhds (by norm_num : (-1 : Real) < 0)
          (by norm_num : (0 : Real) < 1)] with c hc
        exact (hlagInt c hc).def'.aestronglyMeasurable)
      (hlagInt 0 (by norm_num))
      (by
        have hs : ContinuousOn (dLag 0) (Icc (0 : Real) L) := by
          with_unfolding_all
            exact hdJoint.comp (f := fun r : Real => ((0 : Real), r)) (continuousOn_const.prodMk continuousOn_id)
              (fun r hr ↦ ⟨by norm_num, hr⟩)
        exact (hs.mono (by
          simpa only [uIcc_of_le hL] using
            (uIoc_subset_uIcc : uIoc (0 : Real) L ⊆ uIcc (0 : Real) L)))
          |>.aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun r hr c hc ↦
        hC (c, r) ⟨hc, by
          simpa only [uIcc_of_le hL] using uIoc_subset_uIcc hr⟩)
      continuousOn_const.intervalIntegrable
      (Eventually.of_forall fun r hr c hc ↦
        hslice c r hc (by
          simpa only [uIcc_of_le hL] using uIoc_subset_uIcc hr))

private theorem cont_zero_slice
    {Y : Type*} [TopologicalSpace Y] {L : Real}
    {f : Real × Real → Y}
    (hf : ContinuousOn f
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L)) :
    ContinuousOn (fun r : Real ↦ f (0, r)) (Icc (0 : Real) L) := by
  exact hf.comp' (continuousOn_const.prodMk continuousOn_id)
    (fun _ hr ↦ ⟨by norm_num, hr⟩)

omit [SigmaCompactSpace M] in
private theorem lWeakScal_line
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a : Real) (p : M)
    {L : Real} (hL : 0 ≤ L) (u v : timeH1 E L)
    (J : Set Real) (hJ : J ⊆ D.carrier)
    (htime : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ J)
    (hScalFd : ContinuousOn (fun z : Real × E => fderiv Real
      (scalarOnE (I := I) p (S.scalar z.1)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hbuf : MapsTo
      (fun q : Real × Real ↦ u.toFun q.2 + q.1 • v.toFun q.2)
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L)
      (interior (extChartAt I p).target)) :
    (∀ c ∈ Icc (-1 : Real) 1, IntervalIntegrable
      (fun r ↦ lWeakScal (I := I) S T a p r
        ((u + c • v).toFun r)) volume 0 L) ∧
      IntervalIntegrable
          (fun r ↦ lWeakScalCov (I := I) S T a p r
            (u.toFun r) (v.toFun r)) volume 0 L ∧
        HasDerivAt
        (fun c : Real ↦ ∫ r in (0 : Real)..L,
          lWeakScal (I := I) S T a p r ((u + c • v).toFun r))
        (∫ r in (0 : Real)..L,
          lWeakScalCov (I := I) S T a p r (u.toFun r) (v.toFun r)) 0 := by
  classical
  let K : Set (Real × Real) :=
    Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L
  let pos : Real × Real → E :=
    fun q ↦ u.toFun q.2 + q.1 • v.toFun q.2
  let lag : Real → Real → Real :=
    fun c r ↦ lWeakScal (I := I) S T a p r (pos (c, r))
  let dLag : Real → Real → Real :=
    fun c r ↦ lWeakScalCov (I := I) S T a p r (pos (c, r)) (v.toFun r)
  have hlagJoint : ContinuousOn (fun q : Real × Real ↦ lag q.1 q.2) K :=
    lWeakScalLine_cont (I := I) S hS T a p u v J hJ htime hbuf
  have hdJoint : ContinuousOn (fun q : Real × Real ↦ dLag q.1 q.2) K :=
    lWeakScal_dcont (I := I) S T a p u v J htime hScalFd hbuf
  have hslice (c r : Real) (hc : c ∈ Icc (-1 : Real) 1)
      (hr : r ∈ Icc (0 : Real) L) :
      HasDerivAt (fun z : Real ↦ lag z r) (dLag c r) c := by
    have hline : HasDerivAt (fun z : Real ↦ u.toFun r + z • v.toFun r)
        (v.toFun r) c := by
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id c).smul_const (v.toFun r)).const_add (u.toFun r)
    exact (lWeakScal_fderiv (I := I) S T a p r (pos (c, r)) (hbuf ⟨hc, hr⟩)).comp_hasDerivAt c hline
  have hparam := compactLine_deriv hL lag dLag hlagJoint hdJoint hslice
  have hlineEq (c : Real) :
      (∫ r in (0 : Real)..L,
        lWeakScal (I := I) S T a p r ((u + c • v).toFun r)) =
      ∫ r in (0 : Real)..L, lag c r := by
    apply intervalIntegral.integral_congr
    intro r hr
    change lWeakScal (I := I) S T a p r ((u + c • v).toFun r) =
      lWeakScal (I := I) S T a p r (pos (c, r))
    rw [timeH1.toFun_add u (c • v) (by simpa only [uIcc_of_le hL] using hr),
      timeH1.toFun_smul c v (by simpa only [uIcc_of_le hL] using hr)]
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    apply (hparam.1 c hc).congr
    intro r hr
    have hr' : r ∈ Icc (0 : Real) L := by
      simpa only [uIcc_of_le hL] using uIoc_subset_uIcc hr
    change lWeakScal (I := I) S T a p r (pos (c, r)) =
      lWeakScal (I := I) S T a p r ((u + c • v).toFun r)
    rw [timeH1.toFun_add u (c • v) hr', timeH1.toFun_smul c v hr']
  · simpa only [dLag, pos, zero_smul, add_zero] using hparam.2.1
  · have hder :=
      hparam.2.2.congr_of_eventuallyEq (Eventually.of_forall hlineEq)
    refine hder.congr_deriv ?_
    apply intervalIntegral.integral_congr
    intro r _
    simp only [dLag, pos, zero_smul, add_zero]

omit [FiniteDimensional Real E] in
private theorem bilin_cont_bound
    {Q : Type*} [TopologicalSpace Q] (K : Set Q) (hK : IsCompact K)
    (F : Q → E →L[Real] (E →L[Real] E)) (hF : ContinuousOn F K) :
    ∃ C : Real, 0 ≤ C ∧ ∀ q ∈ K, ∀ x y : E,
      ‖F q x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  obtain ⟨C₀, hC₀⟩ := hK.bddAbove_image hF.norm
  refine ⟨max C₀ 0, le_max_right C₀ 0, ?_⟩
  intro q hq x y
  calc
    ‖F q x y‖ ≤ ‖F q‖ * ‖x‖ * ‖y‖ := (F q).le_opNorm₂ x y
    _ ≤ max C₀ 0 * ‖x‖ * ‖y‖ := by
      gcongr
      exact (hC₀ ⟨q, hq, rfl⟩).trans (le_max_left C₀ 0)

private theorem coeff_lag_int
    {L : Real} (hL : 0 ≤ L) (B : Real → E → E →L[Real] E)
    (u v : timeH1 E L) (C : NNReal)
    (hcont : ContinuousOn
      (fun q : Real × Real ↦ B q.2 (u.toFun q.2 + q.1 • v.toFun q.2))
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L))
    (hbound : ∀ q ∈ Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L,
      ‖B q.2 (u.toFun q.2 + q.1 • v.toFun q.2)‖ ≤ (C : Real)) :
    ∀ c ∈ Icc (-1 : Real) 1,
      IntervalIntegrable
        (fun r ↦ inner Real
          (B r ((u + c • v).toFun r) ((u + c • v).deriv r))
          ((u + c • v).deriv r)) volume 0 L := by
  intro c hc
  let wc : timeH1 E L := u + c • v
  have hAc : ContinuousOn
      (fun r ↦ B r (u.toFun r + c • v.toFun r)) (Icc (0 : Real) L) :=
    hcont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun r hr ↦ ⟨hc, hr⟩)
  have hAcMeas : AEStronglyMeasurable (fun r ↦ B r (wc.toFun r))
      (timeMeasure L) := by
    have heq : EqOn (fun r ↦ B r (u.toFun r + c • v.toFun r))
        (fun r ↦ B r (wc.toFun r)) (Icc (0 : Real) L) := by
      intro r hr
      simp only [wc, timeH1.toFun_add u (c • v) hr,
        timeH1.toFun_smul c v hr]
    simpa only [timeMeasure] using
      (hAc.congr heq.symm).aestronglyMeasurable measurableSet_Icc
  have hAcb : ∀ᵐ r ∂timeMeasure L, ‖B r (wc.toFun r)‖ ≤ (C : Real) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    simp only [wc, timeH1.toFun_add u (c • v) hr,
      timeH1.toFun_smul c v hr]
    exact hbound (c, r) ⟨hc, hr⟩
  exact timeQuad_int (fun r ↦ B r (wc.toFun r))
    hAcMeas C hAcb hL wc.deriv

private theorem coeff_lag_meas
    {L : Real} (hL : 0 ≤ L) (B : Real → E → E →L[Real] E)
    (u v : timeH1 E L)
    (hcont : ContinuousOn
      (fun q : Real × Real ↦ B q.2 (u.toFun q.2 + q.1 • v.toFun q.2))
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L)) :
    ∀ᶠ c in nhds (0 : Real), AEStronglyMeasurable
      (coeffLineLag B u v c) (volume.restrict (uIoc (0 : Real) L)) := by
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : Real) < 0)
    (by norm_num : (0 : Real) < 1)] with c hc
  have hAc : ContinuousOn
      (fun r ↦ B r (u.toFun r + c • v.toFun r)) (Icc (0 : Real) L) :=
    hcont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun r hr ↦ ⟨hc, hr⟩)
  have hAcMeas : AEStronglyMeasurable
      (fun r ↦ B r (u.toFun r + c • v.toFun r)) (timeMeasure L) := by
    simpa only [timeMeasure] using
      hAc.aestronglyMeasurable measurableSet_Icc
  have hpMeas : AEStronglyMeasurable
      (fun r ↦ u.deriv r + c • v.deriv r) (timeMeasure L) :=
    (Lp.aestronglyMeasurable u.deriv).add
      ((Lp.aestronglyMeasurable v.deriv).const_smul c)
  have heval : Continuous (fun q : (E →L[Real] E) × E ↦ q.1 q.2) := by
    fun_prop
  have hinner : Continuous (fun q : E × E ↦ inner Real q.1 q.2) := by
    fun_prop
  have hm := hinner.comp_aestronglyMeasurable
    (AEStronglyMeasurable.prodMk
      (heval.comp_aestronglyMeasurable
        (AEStronglyMeasurable.prodMk hAcMeas hpMeas)) hpMeas)
  simp only [timeMeasure] at hm
  rw [uIoc_of_le hL, restrict_Ioc_eq_restrict_Icc]
  refine hm.congr (Eventually.of_forall fun r ↦ ?_)
  rfl

omit [SigmaCompactSpace M] in
private theorem coeff_int_deriv
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a : Real) (p : M)
    {L : Real} (hL : 0 ≤ L) (u v : timeH1 E L)
    (J : Set Real) (hJ : J ⊆ D.carrier)
    (htime : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ J)
    (hGramFd : ContinuousOn (fun z : Real × E => fderiv Real
      (fun y : E => chartGramOp (I := I) S.family p (z.1, y)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hbuf : MapsTo
      (fun q : Real × Real ↦ u.toFun q.2 + q.1 • v.toFun q.2)
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L)
      (interior (extChartAt I p).target)) :
    IntervalIntegrable
        (coeffLineDeriv
          (lWeakCoeff (I := I) S T a p)
          (lWeakCoeffD (I := I) S T a p) u v 0) volume 0 L ∧
      HasDerivAt
      (fun c : Real ↦
        timeCoeffAction (lWeakCoeff (I := I) S T a p) (u + c • v))
      (∫ r in (0 : Real)..L,
        coeffLineDeriv
          (lWeakCoeff (I := I) S T a p)
          (lWeakCoeffD (I := I) S T a p) u v 0 r) 0 := by
  classical
  let K : Set (Real × Real) :=
    Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L
  let U : Set (Real × E) :=
    J ×ˢ interior (extChartAt I p).target
  let tau : Real → Real := fun r ↦ T - (a + r) ^ 2
  let pos : Real × Real → E :=
    fun q ↦ u.toFun q.2 + q.1 • v.toFun q.2
  have htau : ContinuousOn (fun q : Real × Real ↦ tau q.2) K := by
    exact continuousOn_const.sub
      ((continuousOn_const.add continuousOn_snd).pow 2)
  have hpos : ContinuousOn pos K := by
    exact (u.continuousOn_toFun.comp (s := K) continuousOn_snd fun q hq ↦ hq.2).add
      (continuousOn_fst.smul
        (v.continuousOn_toFun.comp continuousOn_snd fun q hq ↦ hq.2))
  have hpair : ContinuousOn
      (fun q : Real × Real ↦ (tau q.2, pos q)) K := htau.prodMk hpos
  have hpair_mem : MapsTo (fun q : Real × Real ↦ (tau q.2, pos q)) K U := by
    intro q hq
    exact ⟨htime q.2 hq.2, hbuf hq⟩
  have hBJoint : ContinuousOn
      (fun q : Real × Real ↦
        lWeakCoeff (I := I) S T a p q.2 (pos q)) K := by
    exact ((chartGramOp_continuousOn_of_carrier hS.smoothMetric hJ p interior_subset).comp hpair hpair_mem).const_smul (1 / 2 : Real)
  have hDBJoint : ContinuousOn
      (fun q : Real × Real ↦
        lWeakCoeffD (I := I) S T a p q.2 (pos q)) K := by
    exact (hGramFd.comp hpair hpair_mem).const_smul
      (1 / 2 : Real)
  have hKcompact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hBNorm : ContinuousOn
      (fun q ↦ ‖lWeakCoeff (I := I) S T a p q.2 (pos q)‖) K :=
    continuous_norm.comp_continuousOn hBJoint
  obtain ⟨CB₀, hCB₀⟩ := hKcompact.bddAbove_image hBNorm
  let CB : Real := max CB₀ 0
  have hCB0 : 0 ≤ CB := le_max_right CB₀ 0
  have hCB : ∀ q ∈ K,
      ‖lWeakCoeff (I := I) S T a p q.2 (pos q)‖ ≤ CB := by
    intro q hq
    exact (hCB₀ ⟨q, hq, rfl⟩).trans (le_max_left CB₀ 0)
  obtain ⟨CD, hCD0, hCD⟩ := bilin_cont_bound K hKcompact
    (fun q ↦ lWeakCoeffD (I := I) S T a p q.2 (pos q)) hDBJoint
  obtain ⟨V₀, hV₀⟩ := isCompact_Icc.bddAbove_image
    v.continuousOn_toFun.norm
  let V : Real := max V₀ 0
  have hV0 : 0 ≤ V := le_max_right V₀ 0
  have hV : ∀ r ∈ Icc (0 : Real) L, ‖v.toFun r‖ ≤ V := by
    intro r hr
    exact (hV₀ ⟨r, hr, rfl⟩).trans (le_max_left V₀ 0)
  have hB_on : ∀ᵐ r ∂volume, r ∈ uIoc (0 : Real) L →
      ∀ c ∈ Icc (-1 : Real) 1,
        HasFDerivAt (lWeakCoeff (I := I) S T a p r)
          (lWeakCoeffD (I := I) S T a p r
            (u.toFun r + c • v.toFun r))
          (u.toFun r + c • v.toFun r) := by
    filter_upwards [] with r hr c hc
    have hr' : r ∈ Icc (0 : Real) L := by
      simpa only [uIcc_of_le hL] using uIoc_subset_uIcc hr
    have hchart : u.toFun r + c • v.toFun r ∈
        interior (extChartAt I p).target :=
      hbuf (x := (c, r)) (show (c, r) ∈ K from ⟨hc, hr'⟩)
    have hs : ContDiffAt Real ∞
        (fun y : E => chartGramOp (I := I) S.family p (tau r, y))
        (u.toFun r + c • v.toFun r) := by
      rw [show (fun y : E => chartGramOp (I := I) S.family p (tau r, y)) =
        (IsCoercive.gramCLM (F := E)) ∘ (fun y : E =>
          chartGramBilin (I := I) (S.family.metric (tau r)) p ((extChartAt I p).symm y)) from rfl]
      apply (IsCoercive.gramCLM (F := E)).contDiff.contDiffAt.comp
      change ContDiffAt Real ∞ (fun y : E =>
        ∑ i : Fin (Module.finrank Real E), ∑ j : Fin (Module.finrank Real E),
          chartGramOnE (I := I) (S.family.metric (tau r)) p i j y •
            (chartCoordCLM E i).smulRight (chartCoordCLM E j)) _
      exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        ((chartGramOnE_contDiffOn (I := I) (S.family.metric (tau r)) p i j).contDiffAt
          ((isOpen_extChartAt_target (I := I) p).mem_nhds (interior_subset hchart))).smul_const _
    exact (hs.differentiableAt (by simp) |>.hasFDerivAt).const_smul (1 / 2 : Real)
  have hself_on : ∀ᵐ r ∂volume, r ∈ uIoc (0 : Real) L →
      ∀ c ∈ Icc (-1 : Real) 1,
        IsSelfAdjoint (lWeakCoeff (I := I) S T a p r
          (u.toFun r + c • v.toFun r)) := by
    exact Eventually.of_forall fun r _ c _ ↦ by
      rw [lWeakCoeff]
      exact (IsSelfAdjoint.all (1 / 2 : Real)).smul
        (chartGramOp_self (I := I) S.family p
          (T - (a + r) ^ 2, u.toFun r + c • v.toFun r))
  let CBn : NNReal := ⟨CB, hCB0⟩
  have hlagInt := coeff_lag_int hL
    (lWeakCoeff (I := I) S T a p) u v CBn hBJoint
    (fun q hq ↦ by
      change ‖lWeakCoeff (I := I) S T a p q.2
        (u.toFun q.2 + q.1 • v.toFun q.2)‖ ≤ CB
      exact hCB q hq)
  have hlineMeas : ∀ᶠ c in nhds (0 : Real),
      AEStronglyMeasurable
        (coeffLineLag (lWeakCoeff (I := I) S T a p) u v c)
        (volume.restrict (uIoc (0 : Real) L)) :=
    coeff_lag_meas hL (lWeakCoeff (I := I) S T a p) u v hBJoint
  have hA0 : AEStronglyMeasurable
      (fun r ↦ lWeakCoeff (I := I) S T a p r (u.toFun r))
      (timeMeasure L) := by
    have hc : ContinuousOn
        (fun r ↦ lWeakCoeff (I := I) S T a p r (pos (0, r)))
        (Icc (0 : Real) L) :=
      cont_zero_slice hBJoint
    simpa only [timeMeasure, pos, zero_smul, add_zero] using
      hc.aestronglyMeasurable measurableSet_Icc
  have hA0b : ∀ᵐ r ∂timeMeasure L,
      ‖lWeakCoeff (I := I) S T a p r (u.toFun r)‖ ≤ (CBn : Real) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    change ‖lWeakCoeff (I := I) S T a p r (u.toFun r)‖ ≤ CB
    have h := hCB (0, r) ⟨by norm_num, hr⟩
    simpa only [pos, zero_smul, add_zero] using h
  have hint : IntervalIntegrable
      (coeffLineLag (lWeakCoeff (I := I) S T a p) u v 0) volume 0 L := by
    refine (timeQuad_int
        (fun r ↦ lWeakCoeff (I := I) S T a p r (u.toFun r))
        hA0 CBn hA0b hL u.deriv).congr ?_
    intro r _
    simp only [coeffLineLag, zero_smul, add_zero]
  have hD0Meas : AEStronglyMeasurable
      (fun r ↦ lWeakCoeffD (I := I) S T a p r (u.toFun r))
      (timeMeasure L) := by
    have hc : ContinuousOn
        (fun r ↦ lWeakCoeffD (I := I) S T a p r (pos (0, r)))
        (Icc (0 : Real) L) :=
      cont_zero_slice hDBJoint
    simpa only [timeMeasure, pos, zero_smul, add_zero] using
      hc.aestronglyMeasurable measurableSet_Icc
  have hdlineMeas : AEStronglyMeasurable
      (coeffLineDeriv
        (lWeakCoeff (I := I) S T a p)
        (lWeakCoeffD (I := I) S T a p) u v 0)
      (volume.restrict (uIoc (0 : Real) L)) := by
    have hpMeas := Lp.aestronglyMeasurable u.deriv
    have hvMeas : AEStronglyMeasurable v.toFun (timeMeasure L) := by
      simpa only [timeMeasure] using
        v.continuousOn_toFun.aestronglyMeasurable measurableSet_Icc
    have hvdMeas := Lp.aestronglyMeasurable v.deriv
    have hcfCont : Continuous
        (fun q : (E →L[Real] (E →L[Real] E)) × E ↦
          coeffForce q.1 q.2) := by
      unfold coeffForce
      fun_prop
    have hforce := hcfCont.comp_aestronglyMeasurable
      (hD0Meas.prodMk hpMeas)
    have hBvec : AEStronglyMeasurable
        (fun r ↦ lWeakCoeff (I := I) S T a p r (u.toFun r) (u.deriv r))
        (timeMeasure L) := by
      have heval : Continuous (fun q : (E →L[Real] E) × E ↦ q.1 q.2) := by
        fun_prop
      exact heval.comp_aestronglyMeasurable (hA0.prodMk hpMeas)
    have hinner : Continuous (fun q : E × E ↦ inner Real q.1 q.2) := by
      fun_prop
    have hfirst := hinner.comp_aestronglyMeasurable (hforce.prodMk hvMeas)
    have hsecond := (hinner.comp_aestronglyMeasurable
      (hBvec.prodMk hvdMeas)).const_mul 2
    have hm := hfirst.add hsecond
    have hm' : AEStronglyMeasurable
        (fun r ↦
          inner Real
              (coeffForce
                (lWeakCoeffD (I := I) S T a p r (u.toFun r)) (u.deriv r))
              (v.toFun r) +
            2 * inner Real
              (lWeakCoeff (I := I) S T a p r (u.toFun r) (u.deriv r))
              (v.deriv r))
        (volume.restrict (uIoc (0 : Real) L)) := by
      simp only [timeMeasure] at hm
      rw [uIoc_of_le hL, restrict_Ioc_eq_restrict_Icc]
      refine hm.congr (Eventually.of_forall fun r ↦ ?_)
      rfl
    refine hm'.congr (Eventually.of_forall fun r ↦ ?_)
    simp only [coeffLineDeriv, zero_smul, add_zero]
  let C : Real := 2 * CD * V + 3 * CB
  let bound : Real → Real := fun r ↦
    C * (‖u.deriv r‖ ^ 2 + ‖v.deriv r‖ ^ 2)
  have hC0 : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hbound : ∀ᵐ r ∂volume, r ∈ uIoc (0 : Real) L →
      ∀ c ∈ Icc (-1 : Real) 1,
        ‖coeffLineDeriv
          (lWeakCoeff (I := I) S T a p)
          (lWeakCoeffD (I := I) S T a p) u v c r‖ ≤ bound r := by
    filter_upwards [] with r hr c hc
    have hr' : r ∈ Icc (0 : Real) L := by
      simpa only [uIcc_of_le hL] using uIoc_subset_uIcc hr
    have hcabs : ‖c‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      exact hc
    let q : Real × Real := (c, r)
    let z : E := u.deriv r + c • v.deriv r
    have hz : ‖z‖ ≤ ‖u.deriv r‖ + ‖v.deriv r‖ := by
      calc
        ‖z‖ ≤ ‖u.deriv r‖ + ‖c • v.deriv r‖ := norm_add_le _ _
        _ = ‖u.deriv r‖ + ‖c‖ * ‖v.deriv r‖ := by rw [norm_smul]
        _ ≤ ‖u.deriv r‖ + 1 * ‖v.deriv r‖ := by gcongr
        _ = ‖u.deriv r‖ + ‖v.deriv r‖ := by ring
    have hb := hCB q ⟨hc, hr'⟩
    have hvb := hV r hr'
    have hforce :
        ‖inner Real
          (coeffForce
            (lWeakCoeffD (I := I) S T a p r (pos q)) z)
          (v.toFun r)‖ ≤
          CD * (‖u.deriv r‖ + ‖v.deriv r‖) ^ 2 * V := by
      rw [coeffForce_apply]
      calc
        ‖inner Real
            (lWeakCoeffD (I := I) S T a p r (pos q) (v.toFun r) z) z‖ ≤
            ‖lWeakCoeffD (I := I) S T a p r (pos q) (v.toFun r) z‖ *
              ‖z‖ := norm_inner_le_norm _ _
        _ ≤ (CD * ‖v.toFun r‖ * ‖z‖) * ‖z‖ := by
          gcongr
          exact hCD q ⟨hc, hr'⟩ (v.toFun r) z
        _ ≤ (CD * V * (‖u.deriv r‖ + ‖v.deriv r‖)) *
              (‖u.deriv r‖ + ‖v.deriv r‖) := by gcongr
        _ = (CD * (‖u.deriv r‖ + ‖v.deriv r‖) ^ 2) * V := by ring
        _ = CD * (‖u.deriv r‖ + ‖v.deriv r‖) ^ 2 * V := rfl
    have hmom :
        ‖2 * inner Real
          (lWeakCoeff (I := I) S T a p r (pos q) z) (v.deriv r)‖ ≤
          2 * CB * (‖u.deriv r‖ + ‖v.deriv r‖) * ‖v.deriv r‖ := by
      rw [norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : Real) ≤ 2)]
      calc
        2 * ‖inner Real
            (lWeakCoeff (I := I) S T a p r (pos q) z) (v.deriv r)‖ ≤
            2 * (‖lWeakCoeff (I := I) S T a p r (pos q) z‖ *
              ‖v.deriv r‖) := by gcongr; exact norm_inner_le_norm _ _
        _ ≤ 2 * ((‖lWeakCoeff (I := I) S T a p r (pos q)‖ * ‖z‖) *
              ‖v.deriv r‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ 2 * ((CB * (‖u.deriv r‖ + ‖v.deriv r‖)) *
              ‖v.deriv r‖) := by gcongr
        _ = 2 * CB * (‖u.deriv r‖ + ‖v.deriv r‖) * ‖v.deriv r‖ := by ring
    change ‖inner Real
        (coeffForce
          (lWeakCoeffD (I := I) S T a p r (pos q)) z) (v.toFun r) +
      2 * inner Real
        (lWeakCoeff (I := I) S T a p r (pos q) z) (v.deriv r)‖ ≤ bound r
    have hsumSq : (‖u.deriv r‖ + ‖v.deriv r‖) ^ 2 ≤
        2 * (‖u.deriv r‖ ^ 2 + ‖v.deriv r‖ ^ 2) := by
      nlinarith [sq_nonneg (‖u.deriv r‖ - ‖v.deriv r‖)]
    have hforceQuad :
        CD * (‖u.deriv r‖ + ‖v.deriv r‖) ^ 2 * V ≤
          2 * CD * V * (‖u.deriv r‖ ^ 2 + ‖v.deriv r‖ ^ 2) := by
      calc
        CD * (‖u.deriv r‖ + ‖v.deriv r‖) ^ 2 * V =
            (CD * V) * (‖u.deriv r‖ + ‖v.deriv r‖) ^ 2 := by ring
        _ ≤ (CD * V) *
            (2 * (‖u.deriv r‖ ^ 2 + ‖v.deriv r‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsumSq (mul_nonneg hCD0 hV0)
        _ = _ := by ring
    have hcrossBase :
        2 * (‖u.deriv r‖ + ‖v.deriv r‖) * ‖v.deriv r‖ ≤
          3 * (‖u.deriv r‖ ^ 2 + ‖v.deriv r‖ ^ 2) := by
      nlinarith [sq_nonneg (‖u.deriv r‖ - ‖v.deriv r‖),
        sq_nonneg ‖u.deriv r‖]
    have hmomQuad :
        2 * CB * (‖u.deriv r‖ + ‖v.deriv r‖) * ‖v.deriv r‖ ≤
          3 * CB * (‖u.deriv r‖ ^ 2 + ‖v.deriv r‖ ^ 2) := by
      calc
        2 * CB * (‖u.deriv r‖ + ‖v.deriv r‖) * ‖v.deriv r‖ =
            CB * (2 * (‖u.deriv r‖ + ‖v.deriv r‖) * ‖v.deriv r‖) := by ring
        _ ≤ CB * (3 * (‖u.deriv r‖ ^ 2 + ‖v.deriv r‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcrossBase hCB0
        _ = _ := by ring
    calc
      _ ≤ ‖inner Real
          (coeffForce
            (lWeakCoeffD (I := I) S T a p r (pos q)) z) (v.toFun r)‖ +
          ‖2 * inner Real
            (lWeakCoeff (I := I) S T a p r (pos q) z) (v.deriv r)‖ :=
        norm_add_le _ _
      _ ≤ CD * (‖u.deriv r‖ + ‖v.deriv r‖) ^ 2 * V +
          2 * CB * (‖u.deriv r‖ + ‖v.deriv r‖) * ‖v.deriv r‖ :=
        add_le_add hforce hmom
      _ ≤ 2 * CD * V * (‖u.deriv r‖ ^ 2 + ‖v.deriv r‖ ^ 2) +
          3 * CB * (‖u.deriv r‖ ^ 2 + ‖v.deriv r‖ ^ 2) :=
        add_le_add hforceQuad hmomQuad
      _ = bound r := by
        dsimp only [bound, C]
        ring
  have huSq : Integrable (fun r ↦ ‖u.deriv r‖ ^ 2) (timeMeasure L) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u.deriv)).mp
      (Lp.memLp u.deriv)
  have hvSq : Integrable (fun r ↦ ‖v.deriv r‖ ^ 2) (timeMeasure L) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v.deriv)).mp
      (Lp.memLp v.deriv)
  have hboundInt : IntervalIntegrable bound volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hL]
    with_unfolding_all exact (huSq.add hvSq).const_mul C
  have hmain := timeCoeff_line_on hL
    (lWeakCoeff (I := I) S T a p)
    (lWeakCoeffD (I := I) S T a p) u v hB_on hself_on bound
    hlineMeas hint hdlineMeas hbound hboundInt
  exact hmain

omit [SigmaCompactSpace M] in
private theorem lWeakCoeff_line
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a : Real) (p : M)
    {L : Real} (hL : 0 ≤ L) (u v : timeH1 E L)
    (J : Set Real) (hJ : J ⊆ D.carrier)
    (htime : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ J)
    (hGramFd : ContinuousOn (fun z : Real × E => fderiv Real
      (fun y : E => chartGramOp (I := I) S.family p (z.1, y)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hbuf : MapsTo
      (fun q : Real × Real ↦ u.toFun q.2 + q.1 • v.toFun q.2)
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L)
      (interior (extChartAt I p).target)) :
    (∀ c ∈ Icc (-1 : Real) 1, IntervalIntegrable
      (fun r ↦ inner Real
        (lWeakCoeff (I := I) S T a p r ((u + c • v).toFun r)
          ((u + c • v).deriv r))
        ((u + c • v).deriv r)) volume 0 L) ∧
      IntervalIntegrable
          (coeffLineDeriv
            (lWeakCoeff (I := I) S T a p)
            (lWeakCoeffD (I := I) S T a p) u v 0) volume 0 L ∧
        HasDerivAt
        (fun c : Real ↦
          timeCoeffAction (lWeakCoeff (I := I) S T a p) (u + c • v))
        (∫ r in (0 : Real)..L,
          coeffLineDeriv
            (lWeakCoeff (I := I) S T a p)
            (lWeakCoeffD (I := I) S T a p) u v 0 r) 0 := by
  let K : Set (Real × Real) :=
    Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L
  let U : Set (Real × E) :=
    J ×ˢ interior (extChartAt I p).target
  let tau : Real → Real := fun r ↦ T - (a + r) ^ 2
  let pos : Real × Real → E :=
    fun q ↦ u.toFun q.2 + q.1 • v.toFun q.2
  have hpair : ContinuousOn (fun q : Real × Real ↦ (tau q.2, pos q)) K :=
    (continuousOn_const.sub
      ((continuousOn_const.add continuousOn_snd).pow 2)).prodMk
      ((u.continuousOn_toFun.comp (s := K) continuousOn_snd fun q hq ↦ hq.2).add
        (continuousOn_fst.smul
          (v.continuousOn_toFun.comp continuousOn_snd fun q hq ↦ hq.2)))
  have hpair_mem : MapsTo (fun q : Real × Real ↦ (tau q.2, pos q)) K U := by
    intro q hq
    exact ⟨htime q.2 hq.2, hbuf hq⟩
  have hBJoint : ContinuousOn
      (fun q : Real × Real ↦ lWeakCoeff (I := I) S T a p q.2 (pos q)) K :=
    ((chartGramOp_continuousOn_of_carrier hS.smoothMetric hJ p interior_subset).comp hpair hpair_mem).const_smul (1 / 2 : Real)
  have hKcompact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hBNorm : ContinuousOn
      (fun q ↦ ‖lWeakCoeff (I := I) S T a p q.2 (pos q)‖) K :=
    continuous_norm.comp_continuousOn hBJoint
  obtain ⟨CB₀, hCB₀⟩ := hKcompact.bddAbove_image hBNorm
  let CB : Real := max CB₀ 0
  let CBn : NNReal := ⟨CB, le_max_right CB₀ 0⟩
  have hlag := coeff_lag_int hL (lWeakCoeff (I := I) S T a p) u v CBn
    hBJoint (fun q hq ↦ by
      exact (hCB₀ ⟨q, hq, rfl⟩).trans (le_max_left CB₀ 0))
  exact ⟨hlag, coeff_int_deriv (I := I) S hS T a p hL u v J hJ htime hGramFd hbuf⟩

omit [I.Boundaryless]
  [SigmaCompactSpace M] in
private theorem lWeak_pos_pair
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a : Real) (p : M)
    {L : Real} (u : timeH1 E L) (r : Real) (w : E) :
    T - (a + r) ^ 2 ∈ D.regular →
    u.toFun r ∈ interior (extChartAt I p).target →
    inner Real
        (coeffForce (lWeakCoeffD (I := I) S T a p r (u.toFun r))
          (u.deriv r)) w +
      lWeakScalCov (I := I) S T a p r (u.toFun r) w =
      inner Real (lChartForce (I := I) S T a p u r) w := by
  intro ht hx
  have hGramEq := chartGramOp_spatial_fderiv_eq S.family hS.smoothMetric p ht hx
  have hScalEq := chartScalCov_eq (I := I) S hS p ht hx
  let f : M → Real := S.scalar (T - (a + r) ^ 2)
  let y : M := (extChartAt I p).symm (u.toFun r)
  have hxt : u.toFun r ∈ (extChartAt I p).target := interior_subset hx
  have hysrc : y ∈ (chartAt H p).source := by
    have hyext : y ∈ (extChartAt I p).source :=
      (extChartAt I p).map_target hxt
    rwa [extChartAt_source_eq_chartAt_source (I := I)] at hyext
  have hright : extChartAt I p y = u.toFun r :=
    (extChartAt I p).right_inv hxt
  have hf : ContMDiff I 𝓘(Real, Real) ∞ f := by
    simpa only [f] using scalarSmoothOfSolution (I := I) S (T - (a + r) ^ 2)
  have hcovBasis (i : Fin (Module.finrank Real E)) :
      chartScalCov (I := I) S p (T - (a + r) ^ 2, u.toFun r)
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) =
        mvfderiv (I := I) f y
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) p i y) := by
    rw [chartScalCov_apply (I := I) S hS p ht hx]
    rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv]
    rw [mfderiv_chartBasisVecFiber_of_mdifferentiableAt
      (I := I) p (hf.mdifferentiableAt (by simp)) hysrc
        (by simpa only [hright] using hx) i]
    simp only [DifferentialGeometry.Tensor.Coordinates.partialDeriv, hright, f]
    rfl
  have hcovDecomp :
      chartScalCov (I := I) S p (T - (a + r) ^ 2, u.toFun r) w =
        ∑ i : Fin (Module.finrank Real E),
          mvfderiv (I := I) f y
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) p i y) *
            chartCoordCLM E i w := by
    conv_lhs => rw [← (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr w]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, hcovBasis]
    have hc : chartCoordCLM E i w = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr w i := rfl
    rw [hc, mul_comm]
  have hscal :
      lWeakScalCov (I := I) S T a p r (u.toFun r) w =
        ∑ i : Fin (Module.finrank Real E),
          2 * (a + r) ^ 2 *
              mvfderiv (I := I) (S.scalar (T - (a + r) ^ 2))
                ((extChartAt I p).symm (u.toFun r))
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) p i
                  ((extChartAt I p).symm (u.toFun r))) *
            chartCoordCLM E i w := by
    rw [lWeakScalCov, ← hScalEq, smul_apply, smul_eq_mul, hcovDecomp]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f, y]
    ring
  rw [inner_lChartForce, coeffForce_apply]
  rw [lChartPositionDerivative]
  simp only [sum_apply, smul_apply,
    smul_eq_mul, lWeakCoeffD]
  rw [hGramEq]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [hscal]
  change
    inner Real
          (((1 / 2 : Real) •
            (fderiv Real (chartGramOp (I := I) S.family p)
              (T - (a + r) ^ 2, u.toFun r)) (0, w)) (u.deriv r))
          (u.deriv r) +
        ∑ i : Fin (Module.finrank Real E),
          2 * (a + r) ^ 2 *
              mvfderiv (I := I) (S.scalar (T - (a + r) ^ 2))
                ((extChartAt I p).symm (u.toFun r))
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) p i
                  ((extChartAt I p).symm (u.toFun r))) *
            chartCoordCLM E i w =
      ∑ i : Fin (Module.finrank Real E),
        (inner Real
            (((1 / 2 : Real) •
              (fderiv Real (chartGramOp (I := I) S.family p)
                (T - (a + r) ^ 2, u.toFun r))
                (0, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)) (u.deriv r))
            (u.deriv r) +
          2 * (a + r) ^ 2 *
            mvfderiv (I := I) (S.scalar (T - (a + r) ^ 2))
              ((extChartAt I p).symm (u.toFun r))
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) p i
                ((extChartAt I p).symm (u.toFun r)))) *
          chartCoordCLM E i w
  have hsplit :
      (∑ i : Fin (Module.finrank Real E),
        (inner Real
            (((1 / 2 : Real) •
              (fderiv Real (chartGramOp (I := I) S.family p)
                (T - (a + r) ^ 2, u.toFun r))
                (0, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)) (u.deriv r))
            (u.deriv r) +
          2 * (a + r) ^ 2 *
            mvfderiv (I := I) (S.scalar (T - (a + r) ^ 2))
              ((extChartAt I p).symm (u.toFun r))
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) p i
                ((extChartAt I p).symm (u.toFun r)))) *
          chartCoordCLM E i w) =
        (∑ i : Fin (Module.finrank Real E),
          inner Real
              (((1 / 2 : Real) •
                (fderiv Real (chartGramOp (I := I) S.family p)
                  (T - (a + r) ^ 2, u.toFun r))
                  (0, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)) (u.deriv r))
              (u.deriv r) * chartCoordCLM E i w) +
        ∑ i : Fin (Module.finrank Real E),
          2 * (a + r) ^ 2 *
              mvfderiv (I := I) (S.scalar (T - (a + r) ^ 2))
                ((extChartAt I p).symm (u.toFun r))
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) p i
                  ((extChartAt I p).symm (u.toFun r))) *
            chartCoordCLM E i w := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_mul]
  rw [hsplit]
  congr 1
  · have hcoord (i : Fin (Module.finrank Real E)) :
        chartCoordCLM E i w = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr w i := rfl
    simp_rw [hcoord]
    conv_lhs => rw [← (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr w]
    simp only [smul_apply, real_inner_smul_left]
    change (1 / 2 : Real) * inner Real
        (((fderiv Real (chartGramOp (I := I) S.family p)
          (T - (a + r) ^ 2, u.toFun r)).comp
            (ContinuousLinearMap.inr Real Real E))
          (∑ i, ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr w i) • DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) (u.deriv r))
        (u.deriv r) = _
    rw [map_sum, sum_apply, sum_inner]
    simp only [map_smul, smul_apply,
      real_inner_smul_left]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.inr_apply]
    ring

omit [SigmaCompactSpace M] in
theorem hasDerivAt_lChartAction_line_of_spatial_derivatives
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a : Real) (p : M)
    {L : Real} (hL : 0 ≤ L) (u v : timeH1 E L)
    {J : Set Real} (hJ : J ⊆ D.carrier)
    (htime : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ J)
    (hreg : ∀ r ∈ Ioo (0 : Real) L, T - (a + r) ^ 2 ∈ D.regular)
    (hGramFd : ContinuousOn (fun z : Real × E => fderiv Real
      (fun y : E => chartGramOp (I := I) S.family p (z.1, y)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hScalFd : ContinuousOn (fun z : Real × E => fderiv Real
      (scalarOnE (I := I) p (S.scalar z.1)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hbuf : MapsTo
      (fun q : Real × Real ↦ u.toFun q.2 + q.1 • v.toFun q.2)
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L)
      (interior (extChartAt I p).target)) :
    HasDerivAt (fun c : Real ↦ lChartAction S T a p (u + c • v))
      (∫ r in (0 : Real)..L,
        inner Real (lChartForce (I := I) S T a p u r) (v.toFun r) +
          inner Real
            (chartGramOp (I := I) S.family p
              (T - (a + r) ^ 2, u.toFun r) (u.deriv r))
            (v.deriv r)) 0 := by
  have hkin := lWeakCoeff_line (I := I) S hS T a p hL u v J hJ htime hGramFd hbuf
  have hpot := lWeakScal_line (I := I) S hS T a p hL u v J hJ htime hScalFd hbuf
  have hsum := hkin.2.2.add hpot.2.2
  have hsplit (c : Real) (hc : c ∈ Icc (-1 : Real) 1) :
      lChartAction S T a p (u + c • v) =
        timeCoeffAction (lWeakCoeff (I := I) S T a p) (u + c • v) +
          ∫ r in (0 : Real)..L,
            lWeakScal (I := I) S T a p r ((u + c • v).toFun r) := by
    unfold lChartAction lChartLagrangian timeCoeffAction
    change (∫ r in (0 : Real)..L,
      inner Real
          (lWeakCoeff (I := I) S T a p r ((u + c • v).toFun r)
            ((u + c • v).deriv r)) ((u + c • v).deriv r) +
        lWeakScal (I := I) S T a p r ((u + c • v).toFun r)) = _
    rw [intervalIntegral.integral_add (hkin.1 c hc) (hpot.1 c hc)]
  have heq : ∀ᶠ c in nhds (0 : Real),
      lChartAction S T a p (u + c • v) =
        timeCoeffAction (lWeakCoeff (I := I) S T a p) (u + c • v) +
          ∫ r in (0 : Real)..L,
            lWeakScal (I := I) S T a p r ((u + c • v).toFun r) := by
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : Real) < 0)
      (by norm_num : (0 : Real) < 1)] with c hc
    exact hsplit c hc
  have hder := hsum.congr_of_eventuallyEq heq
  refine hder.congr_deriv ?_
  rw [← intervalIntegral.integral_add hkin.2.1 hpot.2.1]
  apply intervalIntegral.integral_congr_ae_restrict
  have hregular : ∀ᵐ r ∂volume.restrict (uIoc (0 : Real) L), r ∈ Ioo (0 : Real) L := by
    rw [uIoc_of_le hL, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hregular] with r hr
  have hr' : r ∈ Icc (0 : Real) L := ⟨hr.1.le, hr.2.le⟩
  have hx : u.toFun r ∈ interior (extChartAt I p).target := by
    simpa only [zero_smul, add_zero] using
      hbuf (show ((0 : Real), r) ∈
        Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L from ⟨by norm_num, hr'⟩)
  simp only [coeffLineDeriv, zero_smul, add_zero]
  rw [← lWeak_pos_pair (I := I) S hS T a p u r (v.toFun r)
    (hreg r hr) hx]
  simp only [lWeakCoeff, smul_apply, real_inner_smul_left]
  ring

omit [SigmaCompactSpace M] in
theorem lChartAction_weak_euler_lagrange_of_spatial_derivatives
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a : Real) (p : M)
    {L : Real} (hL : 0 < L) (u : timeH1 E L)
    {J : Set Real} (hJ : J ⊆ D.carrier)
    (htime : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ J)
    (hreg : ∀ r ∈ Ioo (0 : Real) L, T - (a + r) ^ 2 ∈ D.regular)
    (hGramFd : ContinuousOn (fun z : Real × E => fderiv Real
      (fun y : E => chartGramOp (I := I) S.family p (z.1, y)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hScalFd : ContinuousOn (fun z : Real × E => fderiv Real
      (scalarOnE (I := I) p (S.scalar z.1)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hchart : MapsTo u.toFun (Icc (0 : Real) L)
      (interior (extChartAt I p).target))
    (hmin : IsLocalMinOn (lChartAction S T a p) (sameTimeEnds u) u) :
    IntegrableOn (lChartForce (I := I) S T a p u)
        (Icc (0 : Real) L) volume ∧
      ∀ v : timeH1 E L, v.initial = 0 → v.toFun L = 0 →
        (∫ r in (0 : Real)..L,
          inner Real (lChartForce (I := I) S T a p u r) (v.toFun r) +
            inner Real
              (chartGramOp (I := I) S.family p
                (T - (a + r) ^ 2, u.toFun r) (u.deriv r))
              (v.deriv r)) = 0 := by
  refine ⟨integrableOn_lChartForce_of_spatial_derivatives (I := I) S hS T a p hL u (J := J) htime hreg hGramFd hScalFd hchart, ?_⟩
  intro v hv0 hvL
  let Ku : Set E := u.toFun '' Icc (0 : Real) L
  have hKuc : IsCompact Ku :=
    isCompact_Icc.image_of_continuousOn u.continuousOn_toFun
  have hKuchart : Ku ⊆ interior (extChartAt I p).target := by
    rintro x ⟨r, hr, rfl⟩
    exact hchart hr
  obtain ⟨δ, hδ, hδsub⟩ := hKuc.exists_cthickening_subset_open
    isOpen_interior hKuchart
  obtain ⟨V₀, hV₀⟩ := isCompact_Icc.bddAbove_image
    v.continuousOn_toFun.norm
  let V : Real := max V₀ 0
  have hV0 : 0 ≤ V := le_max_right V₀ 0
  have hV : ∀ r ∈ Icc (0 : Real) L, ‖v.toFun r‖ ≤ V := by
    intro r hr
    exact (hV₀ ⟨r, hr, rfl⟩).trans (le_max_left V₀ 0)
  let scale : Real := δ / (V + 1)
  have hden : 0 < V + 1 := by linarith
  have hscale : 0 < scale := div_pos hδ hden
  have hscaleV : scale * V ≤ δ := by
    calc
      scale * V ≤ scale * (V + 1) := by
        exact mul_le_mul_of_nonneg_left (by linarith) hscale.le
      _ = δ := by
        dsimp only [scale]
        field_simp
  let w : timeH1 E L := scale • v
  have hbuf : MapsTo
      (fun q : Real × Real ↦ u.toFun q.2 + q.1 • w.toFun q.2)
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L)
      (interior (extChartAt I p).target) := by
    intro q hq
    apply hδsub
    refine Metric.mem_cthickening_of_dist_le
      (u.toFun q.2 + q.1 • w.toFun q.2) (u.toFun q.2) δ Ku
      ⟨q.2, hq.2, rfl⟩ ?_
    rw [dist_eq_norm, add_sub_cancel_left,
      timeH1.toFun_smul scale v hq.2, smul_smul, norm_smul]
    have hc : ‖q.1‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      exact hq.1
    have hs : ‖q.1 * scale‖ ≤ scale := by
      have hcabs : |q.1| ≤ 1 := by
        simpa only [Real.norm_eq_abs] using hc
      rw [norm_mul]
      simp only [Real.norm_eq_abs, abs_of_pos hscale]
      nlinarith [abs_nonneg q.1]
    calc
      ‖q.1 * scale‖ * ‖v.toFun q.2‖ ≤ scale * V := by
        exact mul_le_mul hs (hV q.2 hq.2) (norm_nonneg _) hscale.le
      _ ≤ δ := hscaleV
  have hw0 : w.initial = 0 := by
    simp only [w, timeH1.initial_smul, hv0, smul_zero]
  have hwL : w.toFun L = 0 := by
    rw [show w = scale • v from rfl,
      timeH1.toFun_smul scale v ⟨hL.le, le_rfl⟩, hvL, smul_zero]
  let line : Real → timeH1 E L := fun c ↦ u + c • w
  have hline0 : line 0 = u := by
    simp only [line, zero_smul, add_zero]
  have hmaps : univ ⊆ line ⁻¹' sameTimeEnds u := by
    intro c _
    constructor
    · simp only [line, timeH1.initial_add, timeH1.initial_smul,
        hw0, smul_zero, add_zero]
    · change (u + c • w).toFun L = u.toFun L
      rw [timeH1.toFun_add u (c • w) ⟨hL.le, le_rfl⟩,
        timeH1.toFun_smul c w ⟨hL.le, le_rfl⟩, hwL, smul_zero, add_zero]
  have hscalar : IsLocalMin (lChartAction S T a p ∘ line) 0 := by
    rw [← isLocalMinOn_univ_iff]
    have hmin' : IsLocalMinOn (lChartAction S T a p) (sameTimeEnds u) (line 0) := by
      simpa only [hline0] using hmin
    exact hmin'.comp_continuousOn hmaps
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      (mem_univ (0 : Real))
  have hline := hasDerivAt_lChartAction_line_of_spatial_derivatives (I := I) S hS T a p hL.le u w (J := J) hJ htime hreg hGramFd hScalFd hbuf
  have hzero := hscalar.deriv_eq_zero
  have hline' : HasDerivAt (lChartAction S T a p ∘ line)
      (∫ r in (0 : Real)..L,
        inner Real (lChartForce (I := I) S T a p u r) (w.toFun r) +
          inner Real
            (chartGramOp (I := I) S.family p
              (T - (a + r) ^ 2, u.toFun r) (u.deriv r))
            (w.deriv r)) 0 := by
    with_unfolding_all exact hline
  rw [hline'.deriv] at hzero
  have hd : ⇑w.deriv =ᵐ[timeMeasure L]
      fun r ↦ scale • v.deriv r := by
    have heq : w.deriv = scale • v.deriv := by
      simp only [w, timeH1.deriv_smul]
    rw [heq]
    exact Lp.coeFn_smul scale v.deriv
  have hd' : ⇑w.deriv =ᵐ[volume.restrict (uIoc (0 : Real) L)]
      fun r ↦ scale • v.deriv r := by
    have hsub : uIoc (0 : Real) L ⊆ Icc (0 : Real) L := by
      simpa only [uIcc_of_le hL.le] using
        (uIoc_subset_uIcc : uIoc (0 : Real) L ⊆ uIcc (0 : Real) L)
    have hm := hd.filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
    simpa only [timeMeasure] using hm
  have hscaled :
      (∫ r in (0 : Real)..L,
        inner Real (lChartForce (I := I) S T a p u r) (w.toFun r) +
          inner Real
            (chartGramOp (I := I) S.family p
              (T - (a + r) ^ 2, u.toFun r) (u.deriv r))
            (w.deriv r)) =
        scale * (∫ r in (0 : Real)..L,
          inner Real (lChartForce (I := I) S T a p u r) (v.toFun r) +
            inner Real
              (chartGramOp (I := I) S.family p
                (T - (a + r) ^ 2, u.toFun r) (u.deriv r))
              (v.deriv r)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [hd', ae_restrict_mem measurableSet_uIoc] with r hdr hr
    have hr' : r ∈ Icc (0 : Real) L := by
      simpa only [uIcc_of_le hL.le] using uIoc_subset_uIcc hr
    rw [show w = scale • v from rfl,
      timeH1.toFun_smul scale v hr', hdr]
    simp only [real_inner_smul_right]
    ring
  rw [hscaled] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hscale.ne'

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/SpatialFirstVariation.lean ======
