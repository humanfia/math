import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry.Localization
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace.KernelBridge
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.ChartKernels
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.HeatDuhamel

/-! # Gaussian bounds for the residual in unnormalized box coordinates -/

noncomputable section

namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedHeatColumns
open Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry
open Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace
open Submission.Obl.Weinstein__smallCurvaturePrimitive
open MeasureTheory Set Metric Real
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M]

/-- The normalized frame Gaussian has a single wider isotropic Gaussian majorant
in the original box charts, uniform over every chart and center. -/
theorem centered_gaussian_bound (c : BoxCover I M) (f : Frame I M) :
    ∃ S > (0:ℝ), ∃ A ≥ (0:ℝ), ∀ i (p q : BoxSpace), p ∈ box → ∀ {u : ℝ}, 0 < u →
      gaussian (2*u) (Submission.Lib.FramedHeatColumns.displacement f (c.chart i) p q) ≤
        A * GaussianVolume.density (S*sqrt u) ‖q-p‖ := by
  obtain ⟨N,hN,hF⟩ := finite_box_jet_bound (fun i => centerFrameMap f (c.chart i))
    (fun i _ hp => centerFrameMap_smoothAt f (c.smooth i) hp)
  let S := 4*N
  have hS : 0 < S := by dsimp only [S]; linarith
  let A := (8*π)^(-(3/2:ℝ))*S^3
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨S,hS,A,hA,?_⟩
  intro i p q hp u hu
  let z := Geometry.displacement f (c.chart i) p q
  have hd : ‖q-p‖ ≤ N*‖z‖ := by
    have hz : centerFrameMap f (c.chart i) p z = q-p := (centerFrameEquiv f (c.smooth i) hp).apply_symm_apply _
    rw [← hz]
    exact ((centerFrameMap f (c.chart i) p).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (hF i p hp).1 (norm_nonneg z))
  have hNpos := zero_lt_one.trans_le hN
  have hs := sqrt_pos.mpr hu
  have hsq : (‖q-p‖/(S*sqrt u))^2 ≤ ‖z‖^2/(4*(2*u)) := by
    calc
      _ ≤ (N*‖z‖/(S*sqrt u))^2 := by gcongr
      _ = ‖z‖^2/(16*u) := by
        dsimp only [S]
        rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt hu.le]
        field_simp
        ring
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hpow : (sqrt u)^3 = u^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast _ 3,← Real.rpow_mul hu.le]
    norm_num
  have hscale : (4*π*(2*u))^(-(3/2:ℝ)) = A*((S*sqrt u)^3)⁻¹ := by
    rw [show 4*π*(2*u) = (8*π)*u by ring,Real.mul_rpow (by positivity) hu.le,
      Real.rpow_neg hu.le,mul_pow,hpow]
    dsimp only [A]
    field_simp
  change (4*π*(2*u))^(-(3/2:ℝ)) * exp (-(‖z‖^2)/(4*(2*u))) ≤ _
  rw [GaussianVolume.density,← mul_assoc A _ _,← hscale]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  simpa only [neg_div] using neg_le_neg hsq

theorem envelope_eq_frame {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    HeatDuhamel.envelope r u = 1/sqrt u + r*sqrt r*sqrt u + r^2*u := by
  rw [HeatDuhamel.envelope,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.rpow_neg hu.le,
    show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hr, Real.rpow_one]
  simp only [one_div]


set_option maxHeartbeats 700000 in
/-- The geometric residual bound, expressed on spinors, gives the chart estimate for
the real adjoint matrix kernel that acts on physical Hessian modes. -/
theorem localized_residual_rows (c : BoxCover I M) (f : Frame I M) [T2Space M] [CompactSpace M] :
    ∃ S > (0:ℝ), ∃ A ≥ (0:ℝ), ∀ (L : Localization f c)
      (Q : OneForm I (M := M)) (G : TwoForm I (M := M)) {r C : ℝ}, 0 < r → 0 ≤ C →
      ResidualBound L Q G r C →
      ∀ (i : Fin c.size) {u : ℝ}, 0 < u → r*u ≤ 1 → ∀ R : C(M × M,SpinEnd),
      (∀ x y, x ∉ tsupport (L.weight i) ∨ y ∉ c.chart i '' box → R (x,y) = 0) →
      (∀ (p q : BoxSpace), ‖p‖ ≤ L.radius → q ∈ box → ∀ v : Spinor,
        let e := c.chart i
        let k t y := kernel L Q G i t (e p) y v
        let D := f.dirac (f.components Q)
        R (e p,e q) v = deriv (fun t => k t (e q)) u + D (D (k u)) (e q)) →
      ChartKernels.LocalBound c (S*sqrt u) ((A*C)*HeatDuhamel.envelope r u)
        (fun j => if j = i then rowKernelMap M R else 0) := by
  obtain ⟨S,hS,A,hA,hgauss⟩ := centered_gaussian_bound c f
  refine ⟨S,hS,‖rowMap‖*A,by positivity,?_⟩
  intro L Q G r C hr hC hres i u hu hru R hzero hcol
  let l := chartCutoffsOfLocalization L
  let W := S*sqrt u
  let b := HeatDuhamel.envelope r u
  have hb : 0 ≤ b := by
    dsimp only [b]
    rw [envelope_eq_frame hr hu]
    positivity
  have hW : 0 ≤ W := mul_nonneg hS.le (sqrt_nonneg _)
  constructor
  · intro j x y hxy
    by_cases hj : j = i
    · subst j
      have hR : R (x,y) = 0 := hzero x y (hxy.imp_left fun hx hx' =>
        hx ((image_mono l.small_box) (L.weight_support i hx')))
      simp [rowKernelMap_apply,hR]
    · simp [hj]
  · intro j p hp q hq
    by_cases hj : j = i
    · subst j
      simp only [ite_true, rowKernelMap_apply]
      by_cases hx : c.chart i p ∈ tsupport (L.weight i)
      · obtain ⟨hp',_⟩ := l.center_in_box i hx
        rw [(c.chart i).left_inv (c.smooth i p (box_in_double hp)).1] at hp'
        have hpL : ‖p‖ ≤ L.radius := (mem_ball_zero_iff.mp hp').le
        let z := Submission.Lib.FramedHeatColumns.displacement f (c.chart i) p q
        have hg : 0 ≤ gaussian (2*u) z := by unfold gaussian; positivity
        have hnorm : ‖R (c.chart i p,c.chart i q)‖ ≤ C*b*gaussian (2*u) z := by
          apply (R (c.chart i p,c.chart i q)).opNorm_le_bound (mul_nonneg (mul_nonneg hC hb) hg)
          intro v
          rw [hcol p q hpL hq v]
          simpa only [b,envelope_eq_frame hr hu] using hres i p q hpL hq u hu hru v
        calc
          _ ≤ ‖rowMap‖ * ‖R (c.chart i p,c.chart i q)‖ := rowMap.le_opNorm _
          _ ≤ ‖rowMap‖ * (C*b*(A*GaussianVolume.density W ‖q-p‖)) := by
            exact mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_mul_of_nonneg_left
              (hgauss i p q hp hu) (mul_nonneg hC hb))) rowMap.opNorm_nonneg
          _ = _ := by ring
      · rw [hzero _ _ (Or.inl hx),map_zero,norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg rowMap.opNorm_nonneg hA) hC) hb)
          (GaussianVolume.density_nonneg hW _)
    · simp only [hj, reduceIte, ContinuousMap.zero_apply,norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg rowMap.opNorm_nonneg hA) hC) hb)
        (GaussianVolume.density_nonneg hW _)

end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution
