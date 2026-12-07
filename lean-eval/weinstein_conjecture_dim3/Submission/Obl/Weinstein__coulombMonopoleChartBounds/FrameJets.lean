-- Adapted from this LOT tree, o041/x0078 at bf6d38d, FrameJets.lean.
import Submission.Obl.Weinstein__smallCurvaturePrimitive.Coordinates
import Submission.Lib.FramedWeitzenbock.FrameCalculus
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Bounds for coordinate derivatives from iterated frame derivatives -/

noncomputable section

namespace Submission.Obl.Weinstein__coulombMonopoleChartBounds

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__smallCurvaturePrimitive (pullOne pullOne_smoothAt)
open Filter Set Metric Function
open scoped ContDiff Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  (f : Frame I M) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Iterated directional derivatives in a word of frame vectors, for vector-valued fields. -/
def frameJet : List (Fin 3) → (M → V) → M → V
  | [], u => u
  | j :: w, u => f.deriv j (frameJet w u)

theorem frameJet_append_singleton (w : List (Fin 3)) (j : Fin 3) (u : M → V) :
    frameJet f (w ++ [j]) u = frameJet f w (f.deriv j u) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.cons_append, frameJet, ih]

/-- Expand the derivative of a pulled-back field in the dual frame. -/
theorem fderiv_chart_frame {e : BoxSpace → M} {p : BoxSpace}
    (he : ContMDiffAt 𝓘(ℝ,BoxSpace) I ∞ e p) {u : M → V} (hu : ContMDiff I 𝓘(ℝ,V) ∞ u) :
    fderiv ℝ (u ∘ e) p = ∑ j, ContinuousLinearMap.smulRightL ℝ BoxSpace V
      (pullOne I e (f.covec j) p) (f.deriv j u (e p)) := by
  apply ContinuousLinearMap.ext
  intro d
  have hd := DFunLike.congr_fun (mfderiv_comp p (hu.mdifferentiable (by simp) _)
    (he.mdifferentiableAt (by simp))) d
  rw [mfderiv_eq_fderiv] at hd
  let v := mfderiv 𝓘(ℝ,BoxSpace) I e p d
  change fderiv ℝ (u ∘ e) p d = mfderiv I 𝓘(ℝ,V) u (e p) v at hd
  rw [hd, ← f.expand (e p) v, map_sum]
  simp only [map_smul, sum_apply]
  rfl

/-- Uniform sup bounds on all frame derivatives give uniform bounds on every coordinate jet
on each closed unit ball of a box cover. -/
theorem chart_jet_bounds_of_frame [FiniteDimensional ℝ E] (c : BoxCover I M)
    (U : ℕ → M → V) (hU : ∀ n, ContMDiff I 𝓘(ℝ,V) ∞ (U n))
    (hb : ∀ w, ∃ C : ℝ, ∀ n x, ‖frameJet f w (U n) x‖ ≤ C)
    (i : Fin c.size) (m : ℕ) : ∃ C : ℝ, ∀ n p, p ∈ closedBall (0:BoxSpace) 1 →
      ‖iteratedFDeriv ℝ m (U n ∘ c.chart i) p‖ ≤ C := by
  let K := closedBall (0:BoxSpace) 1
  let O := ball (0:BoxSpace) 2
  have hKO : K ⊆ O := closedBall_subset_ball (by norm_num)
  let e := c.chart i
  let A (j : Fin 3) := pullOne I e (f.covec j)
  let B : (BoxSpace →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] BoxSpace →L[ℝ] V :=
    ContinuousLinearMap.smulRightL ℝ BoxSpace V
  have he (x) (hx : x ∈ O) : ContMDiffAt 𝓘(ℝ,BoxSpace) I ∞ e x :=
    (c.smooth i x (ball_subset_closedBall hx)).2.1
  have hA (j x) (hx : x ∈ O) : ContDiffAt ℝ ∞ (A j) x := pullOne_smoothAt _ (he x hx)
  have hAC (j : Fin 3) (l : ℕ) : ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ l (A j) x‖ ≤ C :=
    (isCompact_closedBall (0:BoxSpace) 1).exists_bound_of_continuousOn
      (fun x hx => ((hA j x (hKO hx)).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
  choose a ha using hAC
  induction m using Nat.strong_induction_on generalizing U with
  | ind m ih =>
    cases m with
    | zero =>
      obtain ⟨C,hC⟩ := hb []
      exact ⟨C,fun n p _ => by simpa only [norm_iteratedFDeriv_zero, frameJet, comp_apply, e] using hC n (e p)⟩
    | succ m =>
      let D (j : Fin 3) (n : ℕ) := f.deriv j (U n) ∘ e
      have hD (j n p) (hp : p ∈ O) : ContDiffAt ℝ ∞ (D j n) p :=
        (((frame_deriv_smooth f (hU n) j) _).comp p (he p hp)).contDiffAt
      have hbc (j : Fin 3) (l : ℕ) : ∃ C : ℝ, ∀ n p, p ∈ K →
          ‖iteratedFDeriv ℝ (m-l) (D j n) p‖ ≤ C := by
        apply ih (m-l) (by omega) (fun n => f.deriv j (U n)) (fun n => frame_deriv_smooth f (hU n) j)
        intro w
        simpa only [frameJet_append_singleton] using hb (w ++ [j])
      choose b hb' using hbc
      let summand (j : Fin 3) (n : ℕ) (x : BoxSpace) := B (A j x) (D j n x)
      have hterm (j n p) (hp : p ∈ O) : ContDiffAt ℝ ∞ (summand j n) p :=
        (B.contDiff.contDiffAt.comp p (hA j p hp)).clm_apply (hD j n p hp)
      refine ⟨∑ j : Fin 3, ‖B‖ * ∑ l ∈ Finset.range (m+1), (m.choose l : ℝ) * a j l * b j l,?_⟩
      intro n p hp
      have hpO := hKO hp
      have hEq : fderiv ℝ (U n ∘ e) =ᶠ[𝓝 p] fun x => ∑ j, summand j n x := by
        filter_upwards [isOpen_ball.mem_nhds hpO] with x hx
        exact fderiv_chart_frame f (he x hx) (hU n)
      rw [← norm_iteratedFDeriv_fderiv, (hEq.iteratedFDeriv ℝ m).self_of_nhds,
        iteratedFDeriv_fun_sum_apply (fun j _ => (hterm j n p hpO).of_le (by simp))]
      apply (norm_sum_le ..).trans (Finset.sum_le_sum ?_)
      intro j _
      have hj := B.norm_iteratedFDerivWithin_le_of_bilinear
        (fun x hx => (hA j x hx).contDiffWithinAt) (fun x hx => (hD j n x hx).contDiffWithinAt)
        isOpen_ball.uniqueDiffOn hpO (n := m) (by simp)
      simp only [iteratedFDerivWithin_of_isOpen (s := O) _ isOpen_ball hpO] at hj
      apply hj.trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Finset.sum_le_sum
      intro l _
      exact mul_le_mul (mul_le_mul_of_nonneg_left (ha j l p hp) (by positivity)) (hb' j l n p hp)
        (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans (ha j l p hp)))

end Submission.Obl.Weinstein__coulombMonopoleChartBounds
