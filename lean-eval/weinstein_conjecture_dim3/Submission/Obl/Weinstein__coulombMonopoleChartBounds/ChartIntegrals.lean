import Submission.Obl.Weinstein__coulombMonopoleChartBounds.FrameJets
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.SobolevBounds
import Submission.Obl.Weinstein__hessianSpectralWindows.CoverIntegration

/-! # Framed Sobolev bounds control Euclidean derivatives in the unit box -/

noncomputable section

namespace Submission.Obl.Weinstein__coulombMonopoleChartBounds

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__smallCurvaturePrimitive (pullOne pullOne_smoothAt box_ball box_open)
open Submission.Obl.Weinstein__hessianSpectralWindows.CoverIntegration (cover_integral_comparison)
open MeasureTheory Set Metric Filter Function
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

local notation "K" => closedBall (0 : BoxSpace) 1

private theorem box_sub : box ⊆ K := box_ball ▸ ball_subset_closedBall

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Smoothness near the closed unit box and a common squared-integral bound
for the order-m derivative on its interior. -/
structure ChartBound (m : ℕ) (F : ℕ → BoxSpace → W) : Prop where
  smooth : ∀ n p, p ∈ K → ContDiffAt ℝ ∞ (F n) p
  bound : ∃ C : ℝ, ∀ n, (∫ p in box, ‖iteratedFDeriv ℝ m (F n) p‖^2) ≤ C

private theorem ChartBound.integrable {m : ℕ} {F : ℕ → BoxSpace → W} (h : ChartBound m F) (n : ℕ) :
    IntegrableOn (fun p => ‖iteratedFDeriv ℝ m (F n) p‖^2) box := by
  have hc : ContinuousOn (fun p => ‖iteratedFDeriv ℝ m (F n) p‖^2) K :=
    fun p hp => (((h.smooth n p hp).continuousAt_iteratedFDeriv (by simp)).norm.pow 2).continuousWithinAt
  exact (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set box_sub

protected theorem ChartBound.add {m : ℕ} {F G : ℕ → BoxSpace → W} (f : ChartBound m F) (g : ChartBound m G) :
    ChartBound m (fun n p => F n p + G n p) := by
  obtain ⟨A,hA⟩ := f.bound
  obtain ⟨B,hB⟩ := g.bound
  refine ⟨fun n p hp => (f.smooth n p hp).add (g.smooth n p hp),2*(A+B),fun n => ?_⟩
  have hf := f.integrable n
  have hg := g.integrable n
  calc
    _ ≤ ∫ p in box, 2*(‖iteratedFDeriv ℝ m (F n) p‖^2 + ‖iteratedFDeriv ℝ m (G n) p‖^2) := by
      apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((hf.add hg).const_mul 2)
      apply ae_restrict_of_forall_mem box_open.measurableSet
      intro p hp
      change ‖iteratedFDeriv ℝ m (F n + G n) p‖^2 ≤ _
      rw [iteratedFDeriv_add_apply ((f.smooth n p (box_sub hp)).of_le (by simp))
        ((g.smooth n p (box_sub hp)).of_le (by simp))]
      have (y z : BoxSpace [×m]→L[ℝ] W) : ‖y+z‖^2 ≤ 2*(‖y‖^2+‖z‖^2) := by
        have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le y z) 2
        nlinarith only [h,sq_nonneg (‖y‖-‖z‖)]
      exact this _ _
    _ ≤ _ := by rw [integral_const_mul,integral_add hf hg]; linarith only [hA n,hB n]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

omit [FiniteDimensional ℝ E] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem chart_smooth (i : Fin c.size) {p : BoxSpace} (hp : p ∈ K) :
    ContMDiffAt 𝓘(ℝ,BoxSpace) I ∞ (c.chart i) p :=
  (c.smooth i p (closedBall_subset_closedBall (by norm_num) hp)).2.1

/-- The coefficient is allowed to vary smoothly in the chart. Differentiating
it either differentiates the coefficient alone or introduces a frame derivative
of the field multiplied by the pulled-back coframe. -/
theorem chartBound_coefficient (m : ℕ) (i : Fin c.size)
    (A : BoxSpace → V →L[ℝ] W) (hA : ∀ p ∈ K, ContDiffAt ℝ ∞ A p)
    (U : ℕ → M → V) (hU : ∀ n, ContMDiff I 𝓘(ℝ,V) ∞ (U n))
    (hu : UniformOrder g.frame g.vol m U) :
    ChartBound m (fun n p => A p (U n (c.chart i p))) := by
  let e := c.chart i
  have hcomp {u : M → V} (h : ContMDiff I 𝓘(ℝ,V) ∞ u) {p : BoxSpace} (hp : p ∈ K) :
      ContDiffAt ℝ ∞ (u ∘ e) p := ((h _).comp p (chart_smooth i hp)).contDiffAt
  induction m generalizing W U with
  | zero =>
    obtain ⟨D,hD⟩ := (isCompact_closedBall (0:BoxSpace) 1).exists_bound_of_continuousOn
      (fun p hp => (hA p hp).continuousAt.continuousWithinAt)
    obtain ⟨J,hJ,hvol⟩ := cover_integral_comparison g
    obtain ⟨S,hS⟩ := hu
    refine ⟨fun n p hp => (hA p hp).clm_apply (hcomp (hU n) hp), D^2*(J*S),fun n => ?_⟩
    let z (y : M) := ‖U n y‖^2
    have hz : Continuous z := (hU n).continuous.norm.pow 2
    have hi := Submission.Obl.Weinstein__hessianSpectralWindows.CoverIntegration.chart_integrable i hz
    calc
      _ ≤ ∫ p in box, D^2 * z (e p) := by
        apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hi.const_mul _)
        apply ae_restrict_of_forall_mem box_open.measurableSet
        intro p hp
        dsimp only
        rw [norm_iteratedFDeriv_zero]
        change ‖A p (U n (e p))‖^2 ≤ D^2 * ‖U n (e p)‖^2
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((A p).le_of_opNorm_le (hD p (box_sub hp)) _) 2
      _ ≤ _ := by
        rw [integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact (Finset.single_le_sum (f := fun j => ∫ p in box, z (c.chart j p))
          (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)).trans
            ((hvol z hz (fun _ => sq_nonneg _)).2.trans
            (mul_le_mul_of_nonneg_left (hS n) (zero_le_one.trans hJ)))
  | succ m ih =>
    let B (p : BoxSpace) := (fderiv ℝ A p).flip
    let L := ContinuousLinearMap.smulRightL ℝ BoxSpace W
    let T (j : Fin 3) (p : BoxSpace) := (L (pullOne I e (g.frame.covec j) p)).comp (A p)
    have hB p (hp : p ∈ K) : ContDiffAt ℝ ∞ B p := by
      let flip : (BoxSpace →L[ℝ] V →L[ℝ] W) →L[ℝ] (V →L[ℝ] BoxSpace →L[ℝ] W) :=
        (ContinuousLinearMap.flipₗᵢ ℝ BoxSpace V W).toLinearIsometry.toContinuousLinearMap
      have hf : ContDiff ℝ ∞ flip := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := BoxSpace →L[ℝ] V →L[ℝ] W)
        (F := V →L[ℝ] BoxSpace →L[ℝ] W) flip
      exact hf.contDiffAt.comp p ((hA p hp).fderiv_right (m := ∞) (by simp))
    have hT j p (hp : p ∈ K) : ContDiffAt ℝ ∞ (T j) p := by
      have hL : ContDiff ℝ ∞ L := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := BoxSpace →L[ℝ] ℝ)
        (F := W →L[ℝ] BoxSpace →L[ℝ] W) L
      exact (hL.contDiffAt.comp p (pullOne_smoothAt (g.frame.covec j) (chart_smooth i hp))).clm_comp (hA p hp)
    let Q (n : ℕ) (p : BoxSpace) := B p (U n (e p)) + ∑ j, T j p (g.frame.deriv j (U n) (e p))
    have hQ : ChartBound m Q := by
      have db := ih B hB U hU hu.1
      have dt j := ih (T j) (hT j) _ (fun n => frame_deriv_smooth _ (hU n) j) (hu.2 j)
      simpa only [Q,Fin.sum_univ_three] using db.add (((dt 0).add (dt 1)).add (dt 2))
    refine ⟨fun n p hp => (hA p hp).clm_apply (hcomp (hU n) hp),?_⟩
    obtain ⟨C,hC⟩ := hQ.bound
    refine ⟨C,fun n => le_trans (le_of_eq (setIntegral_congr_fun box_open.measurableSet ?_)) (hC n)⟩
    intro p hp
    have heq : fderiv ℝ (fun y => A y (U n (e y))) =ᶠ[𝓝 p] Q n := by
      filter_upwards [box_open.mem_nhds hp] with y hy
      have hy' := box_sub hy
      rw [show fderiv ℝ (fun y => A y (U n (e y))) y = _ from
        fderiv_clm_apply ((hA y hy').differentiableAt (by simp)) ((hcomp (hU n) hy').differentiableAt (by simp))]
      change (A y).comp (fderiv ℝ (U n ∘ c.chart i) y) + _ = _
      rw [fderiv_chart_frame g.frame (chart_smooth i hy') (hU n)]
      apply ContinuousLinearMap.ext
      intro v
      simp only [Q,B,T,L, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, sum_apply, map_sum, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact map_smul (A y) (pullOne I e (g.frame.covec j) y v) _
    change ‖iteratedFDeriv ℝ (m+1) (fun y => A y (U n (e y))) p‖^2 = ‖iteratedFDeriv ℝ m (Q n) p‖^2
    rw [← norm_iteratedFDeriv_fderiv, (heq.iteratedFDeriv ℝ m).self_of_nhds]

end Submission.Obl.Weinstein__coulombMonopoleChartBounds
