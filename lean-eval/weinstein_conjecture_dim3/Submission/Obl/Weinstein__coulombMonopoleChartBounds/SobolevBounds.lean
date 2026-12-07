-- Adapted from this LOT tree, o041/x0078 at 6fc1e5e, SobolevBounds.lean.
import Submission.Lib.FramedWeitzenbock.FrameCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Uniform integer Sobolev bounds for smooth sequences on a compact framed manifold -/

noncomputable section

namespace Submission.Obl.Weinstein__coulombMonopoleChartBounds

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open MeasureTheory Set
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] (f : Frame I M) (μ : Measure M) {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Uniform integral bounds for a smooth family and all frame derivatives up to order `m`. -/
def UniformOrder : ℕ → (ℕ → M → V) → Prop
  | 0, U => ∃ C : ℝ, ∀ n, (∫ x, ‖U n x‖^2 ∂μ) ≤ C
  | m+1, U => UniformOrder m U ∧ ∀ j, UniformOrder m (fun n => f.deriv j (U n))

/-- Every fixed smooth field is uniformly bounded to any fixed Sobolev order. -/
theorem uniformOrder_fixed (m : ℕ) (v : M → V) : UniformOrder f μ m (fun _ => v) := by
  induction m generalizing v with
  | zero => exact ⟨_,fun _ => le_rfl⟩
  | succ m ih => exact ⟨ih v,fun j => ih (f.deriv j v)⟩

/-- A bounded scalar varying only with the sequence index preserves each order. -/
theorem uniformOrder_param_smul {s : ℕ → ℝ} (hs : ∃ R : ℝ, ∀ n, |s n| ≤ R) (m : ℕ) {U : ℕ → M → V}
    (hU : ∀ n, ContMDiff I 𝓘(ℝ,V) ∞ (U n)) (u : UniformOrder f μ m U) :
    UniformOrder f μ m (fun n x => s n • U n x) := by
  induction m generalizing U with
  | zero =>
    obtain ⟨R,hR⟩ := hs
    obtain ⟨C,hC⟩ := u
    refine ⟨R^2*C,fun n => ?_⟩
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, integral_const_mul]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hR n) 2) (integral_nonneg (fun x => sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (hC n) (sq_nonneg _))
  | succ m ih =>
    refine ⟨ih hU u.1,fun j => ?_⟩
    have hd n : f.deriv j (fun x => s n • U n x) = fun x => s n • f.deriv j (U n) x :=
      funext (frame_deriv_linear f (s n • ContinuousLinearMap.id ℝ V) (hU n) j)
    simp_rw [hd]
    exact ih (fun n => frame_deriv_smooth f (hU n) j) (u.2 j)

variable [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ]

omit [NormedSpace ℝ V] in
private theorem integrable_sq_norm {u : M → V} (hu : Continuous u) : Integrable (fun x => ‖u x‖^2) μ :=
  (hu.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Bounds at each integer order are stable under addition. -/
theorem uniformOrder_add (m : ℕ) {U Z : ℕ → M → V}
    (hU : ∀ n, ContMDiff I 𝓘(ℝ,V) ∞ (U n)) (hZ : ∀ n, ContMDiff I 𝓘(ℝ,V) ∞ (Z n))
    (u : UniformOrder f μ m U) (z : UniformOrder f μ m Z) :
    UniformOrder f μ m (fun n x => U n x + Z n x) := by
  induction m generalizing U Z with
  | zero =>
    obtain ⟨A,ha⟩ := u
    obtain ⟨B,hb⟩ := z
    refine ⟨2*(A+B),fun n => ?_⟩
    have h₁ := integrable_sq_norm μ (hU n).continuous
    have h₂ := integrable_sq_norm μ (hZ n).continuous
    calc
      _ ≤ ∫ x, 2*(‖U n x‖^2 + ‖Z n x‖^2) ∂μ := by
        apply integral_mono (integrable_sq_norm μ ((hU n).add (hZ n)).continuous) ((h₁.add h₂).const_mul 2)
        intro x
        change ‖U n x + Z n x‖^2 ≤ 2*(‖U n x‖^2 + ‖Z n x‖^2)
        have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le (U n x) (Z n x))
        nlinarith only [h, sq_nonneg (‖U n x‖-‖Z n x‖)]
      _ = 2*((∫ x, ‖U n x‖^2 ∂μ) + ∫ x, ‖Z n x‖^2 ∂μ) := by rw [integral_const_mul, integral_add h₁ h₂]
      _ ≤ _ := by linarith only [ha n,hb n]
  | succ m ih =>
    refine ⟨ih hU hZ u.1 z.1,fun j => ?_⟩
    have hd n : f.deriv j (fun x => U n x + Z n x) = fun x => f.deriv j (U n) x + f.deriv j (Z n) x :=
      funext (frame_deriv_add f (hU n) (hZ n) j)
    simp_rw [hd]
    exact ih (fun n => frame_deriv_smooth f (hU n) j) (fun n => frame_deriv_smooth f (hZ n) j) (u.2 j) (z.2 j)

/-- An arbitrary fixed smooth matrix coefficient acts on every integer order. -/
theorem uniformOrder_coefficient (m : ℕ) {A : M → V →L[ℝ] W}
    (hA : ContMDiff I 𝓘(ℝ,V →L[ℝ] W) ∞ A) {U : ℕ → M → V}
    (hU : ∀ n, ContMDiff I 𝓘(ℝ,V) ∞ (U n)) (u : UniformOrder f μ m U) :
    UniformOrder f μ m (fun n x => A x (U n x)) := by
  induction m generalizing A U with
  | zero =>
    obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuous.continuousOn
    obtain ⟨C,hC⟩ := u
    refine ⟨K^2*C,fun n => ?_⟩
    calc
      _ ≤ ∫ x, K^2 * ‖U n x‖^2 ∂μ := by
        apply integral_mono (integrable_sq_norm μ (hA.clm_apply (hU n)).continuous)
          ((integrable_sq_norm μ (hU n).continuous).const_mul _)
        intro x
        change ‖A x (U n x)‖^2 ≤ K^2 * ‖U n x‖^2
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (((A x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hK x (mem_univ _)) (norm_nonneg _))) 2
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hC n) (sq_nonneg _)
  | succ m ih =>
    refine ⟨ih hA hU u.1,fun j => ?_⟩
    have hd n : f.deriv j (fun x => A x (U n x)) =
        fun x => f.deriv j A x (U n x) + A x (f.deriv j (U n) x) :=
      funext (frame_deriv_bilinear f (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hA (hU n) j)
    simp_rw [hd]
    have hA' := frame_deriv_smooth f hA j
    have hU' n := frame_deriv_smooth f (hU n) j
    exact uniformOrder_add f μ m (fun n => hA'.clm_apply (hU n)) (fun n => hA.clm_apply (hU' n))
      (ih hA' hU u.1) (ih hA hU' (u.2 j))

/-- Sum the three frame rows at any order. -/
theorem uniformOrder_sum_three (m : ℕ) {U : Fin 3 → ℕ → M → V}
    (hU : ∀ j n, ContMDiff I 𝓘(ℝ,V) ∞ (U j n)) (u : ∀ j, UniformOrder f μ m (U j)) :
    UniformOrder f μ m (fun n x => ∑ j, U j n x) := by
  simp only [Fin.sum_univ_three]
  exact uniformOrder_add f μ m (fun n => (hU 0 n).add (hU 1 n)) (hU 2)
    (uniformOrder_add f μ m (hU 0) (hU 1) (u 0) (u 1)) (u 2)

end Submission.Obl.Weinstein__coulombMonopoleChartBounds
