-- Adapted from this LOT tree, o058/x0147 at 7a7615f, LocalSobolevPower.lean.
-- Adapted from this LOT tree, o028/x0139 at 28a70e1, LocalSobolevPower.lean.
-- Adapted from this LOT tree, o008/x0087 at 2551309, LocalSobolev.lean.
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.LocalSobolev

/-! # Interior fourth- and sixth-power estimates in flow-box coordinates -/

noncomputable section

namespace Submission.Obl.Weinstein__stationaryWindowActionConcentration.LocalSobolev

open Submission.Lib.MonopoleVortices Submission.Lib.ContactMonopole
open Set Metric MeasureTheory Filter Function
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.LocalSobolev (lpNorm_pow)
open scoped ENNReal NNReal Topology ContDiff Manifold

open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_ball)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local instance : (volume : Measure BoxSpace).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _

/-- The Euclidean Gagliardo–Nirenberg–Sobolev inequality in the integral form
used for products of sections. The constant is uniform over the supported functions. -/
theorem compact_sobolev_power (m : ℕ) (hm : m = 2 ∨ m = 3) : ∃ C ≥ (0:ℝ), ∀ (f : BoxSpace → W), ContDiff ℝ 1 f →
    tsupport f ⊆ closedBall 0 1 →
    (∫ x, ‖f x‖^(2*m)) ≤ C*(∫ x, ‖fderiv ℝ f x‖^2)^m := by
  let K := eLpNormLESNormFDerivOfLeConst W (volume : Measure BoxSpace) (closedBall 0 1) 2 (2*m)
  refine ⟨(K:ℝ)^(2*m),by positivity,?_⟩
  intro f hf hsup
  have hfs : HasCompactSupport f := (isCompact_closedBall (0 : BoxSpace) 1).of_isClosed_subset
    (isClosed_tsupport _) hsup
  have hd := hf.continuous_fderiv (by simp)
  have hmem := hd.memLp_of_hasCompactSupport (μ := volume) (p := 2) (hfs.fderiv ℝ)
  have dim : Module.finrank ℝ BoxSpace = 3 := by simp [BoxSpace,Module.finrank_prod,Complex.finrank_real_complex]
  have h := eLpNorm_le_eLpNorm_fderiv_of_le (F := W) volume hf ((subset_tsupport f).trans hsup)
    (p := 2) (q := (2*m : ℕ)) (by norm_num) (by rw [dim]; norm_num)
    (by rcases hm with rfl|rfl <;> rw [dim] <;> norm_num)
    isBounded_closedBall
  have real_est : lpNorm f (2*m : ℕ) volume ≤ (K:ℝ) * lpNorm (fderiv ℝ f) 2 volume := by
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hmem.eLpNorm_ne_top) h
    simpa [ENNReal.toReal_mul,toReal_eLpNorm,K] using hto
  rw [← lpNorm_pow hf.continuous.aestronglyMeasurable (show 2*m ≠ 0 by omega),
    ← lpNorm_pow hd.aestronglyMeasurable (by decide : 2 ≠ 0)]
  convert pow_le_pow_left₀ (lpNorm_nonneg (f := f)) real_est (2*m) using 1
  rcases hm with rfl|rfl <;> push_cast <;> ring

/-- On a strictly smaller box no boundary condition is needed. The constant
depends only on the two radii and the finite-dimensional target. -/
theorem interior_sobolev_power (m : ℕ) (hm : m = 2 ∨ m = 3) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ C ≥ (0:ℝ), ∀ (v : BoxSpace → W), ContDiffOn ℝ 1 v wideBox →
      (∫ x in ball 0 ρ, ‖v x‖^(2*m)) ≤ C*(∫ x in box, ‖v x‖^2 + ‖fderiv ℝ v x‖^2)^m := by
  let b : ContDiffBump (0 : BoxSpace) := ⟨ρ,(ρ+1)/2,hρ,by linarith⟩
  have hout : b.rOut < 1 := by dsimp [b]; linarith
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : BoxSpace) 1).exists_bound_of_continuousOn
    (((b.contDiff (n := 1)).continuous_fderiv (by simp)).continuousOn)
  obtain ⟨S,hS,hSob⟩ := compact_sobolev_power (W := W) m hm
  let A := 2*(1+D^2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨S*A^m,by positivity,?_⟩
  intro v hv
  let f : BoxSpace → W := fun x => b x • v x
  have hsup : tsupport f ⊆ closedBall 0 b.rOut :=
    (tsupport_smul_subset_left (b : BoxSpace → ℝ) v).trans (by rw [b.tsupport_eq])
  have hbox : closedBall (0:BoxSpace) b.rOut ⊆ box := box_ball ▸ closedBall_subset_ball hout
  have hwide : closedBall (0:BoxSpace) 1 ⊆ wideBox := closedBall_subset_ball (by norm_num)
  have hf : ContDiff ℝ 1 f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ wideBox
    · exact b.contDiffAt.smul ((hv x hx).contDiffAt (isOpen_ball.mem_nhds hx))
    · have hn : x ∉ tsupport f := fun h => hx (hwide (closedBall_subset_closedBall hout.le (hsup h)))
      exact (contDiffAt_const (c := (0:W))).congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)
  have hi : Integrable (fun x => ‖f x‖^(2*m)) := (hf.continuous.norm.pow (2*m)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:BoxSpace) 1) (by
      intro x hx
      apply closedBall_subset_closedBall hout.le (hsup (subset_tsupport f ?_))
      simpa [mem_support, show m ≠ 0 by omega] using hx))
  have lhs : (∫ x in ball 0 ρ, ‖v x‖^(2*m)) ≤ ∫ x, ‖f x‖^(2*m) := by
    have he : (∫ x in ball 0 ρ, ‖v x‖^(2*m)) = ∫ x in ball 0 ρ, ‖f x‖^(2*m) :=
      setIntegral_congr_fun isOpen_ball.measurableSet fun x hx => by
        simp only [f,b.one_of_mem_closedBall (ball_subset_closedBall hx : x ∈ closedBall 0 ρ),one_smul]
    rw [he]
    exact integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => by positivity) hi
  let W₁ := fun x => ‖v x‖^2 + ‖fderiv ℝ v x‖^2
  have hw : ContinuousOn W₁ wideBox := (hv.continuousOn.norm.pow 2).add
    ((hv.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).norm.pow 2)
  have hiw : IntegrableOn W₁ box := ((hw.mono hwide).integrableOn_compact (isCompact_closedBall _ _)).mono_set
    (box_ball ▸ ball_subset_closedBall)
  have hip : IntegrableOn (fun x => ‖fderiv ℝ f x‖^2) box :=
    (((hf.continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall (0:BoxSpace) 1)).mono_set
      (box_ball ▸ ball_subset_closedBall)
  have energy : (∫ x, ‖fderiv ℝ f x‖^2) ≤ A*∫ x in box, W₁ x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := box) (fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ (fun hh => hx (hbox (hsup hh)))]; simp), ← integral_const_mul]
    apply integral_mono_ae hip (hiw.const_mul A)
    apply ae_restrict_of_forall_mem (box_ball ▸ isOpen_ball.measurableSet)
    intro x hx
    have hx' : x ∈ closedBall (0:BoxSpace) 1 := ball_subset_closedBall (box_ball ▸ hx)
    have dv := ((hv x (hwide hx')).contDiffAt (isOpen_ball.mem_nhds (hwide hx'))).differentiableAt (by simp)
    have hd₁ : ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ v x‖ + D*‖v x‖ := by
      rw [show fderiv ℝ f x = _ from fderiv_fun_smul ((b.contDiff (n := 1)).differentiable (by simp) x) dv]
      apply (norm_add_le ..).trans
      rw [norm_smul,Real.norm_of_nonneg b.nonneg,ContinuousLinearMap.norm_smulRight_apply]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) b.le_one)
        (mul_le_mul_of_nonneg_right (hD x hx') (norm_nonneg _))
    have hD₀ := (norm_nonneg _).trans (hD x hx')
    have h₂ := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hd₁
    dsimp only [A,W₁]
    nlinarith [sq_nonneg (‖fderiv ℝ v x‖ - D*‖v x‖),sq_nonneg (D*‖fderiv ℝ v x‖)]
  calc
    _ ≤ _ := lhs
    _ ≤ _ := hSob f hf (hsup.trans (closedBall_subset_closedBall hout.le))
    _ ≤ S*(A*(∫ x in box, W₁ x))^m := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) energy _) hS
    _ = _ := by simp only [W₁,mul_pow,mul_assoc]

end Submission.Obl.Weinstein__stationaryWindowActionConcentration.LocalSobolev
