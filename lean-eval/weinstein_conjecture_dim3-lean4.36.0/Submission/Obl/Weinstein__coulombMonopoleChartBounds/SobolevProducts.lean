-- Adapted from this LOT tree, o041/x0078 at 6fc1e5e, SobolevProducts.lean.
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.SobolevBounds

/-! # The product estimate from the first two Sobolev embeddings -/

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
  [MeasurableSpace M] (f : Frame I M) (μ : Measure M)
  {V W Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The two low-order Sobolev inequalities needed for multiplication in dimension three. -/
structure ProductEmbeddings (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop where
  fourth : ∀ (U : ℕ → M → V), (∀ n, ContMDiff I 𝓘(ℝ,V) ∞ (U n)) → UniformOrder f μ 1 U →
    ∃ C : ℝ, ∀ n, (∫ x, ‖U n x‖^4 ∂μ) ≤ C
  sup : ∀ (U : ℕ → M → V), (∀ n, ContMDiff I 𝓘(ℝ,V) ∞ (U n)) → UniformOrder f μ 2 U →
    ∃ C : ℝ, ∀ n x, ‖U n x‖ ≤ C

variable [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ]

/-- Multiplying an L² family by a bounded family keeps it in L². -/
theorem uniformOrder_zero_bilinear_sup (B : V →L[ℝ] W →L[ℝ] Y) {U : ℕ → M → V} {Z : ℕ → M → W}
    (hU : ∀ n, Continuous (U n)) (hZ : ∀ n, Continuous (Z n)) (h : ∃ C : ℝ, ∀ n x, ‖U n x‖ ≤ C)
    (z : UniformOrder f μ 0 Z) : UniformOrder f μ 0 (fun n x => B (U n x) (Z n x)) := by
  obtain ⟨A,ha⟩ := h
  obtain ⟨C,hC⟩ := z
  refine ⟨(‖B‖*A)^2*C,fun n => ?_⟩
  have hu := (B.continuous.comp (hU n)).clm_apply (hZ n)
  calc
    _ ≤ ∫ x, (‖B‖*A)^2 * ‖Z n x‖^2 ∂μ := by
      apply integral_mono ((hu.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
        ((((hZ n).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
      intro x
      change ‖B (U n x) (Z n x)‖^2 ≤ (‖B‖*A)^2 * ‖Z n x‖^2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((B.le_opNorm₂ ..).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ha n x) (norm_nonneg _)) (norm_nonneg _))) 2
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hC n) (sq_nonneg _)

/-- Two bounded H¹ fields have their product bounded in H¹, by the first derivative rule. -/
theorem uniformOrder_one_bilinear_sup (B : V →L[ℝ] W →L[ℝ] Y) {U : ℕ → M → V} {Z : ℕ → M → W}
    (hU : ∀ n, ContMDiff I 𝓘(ℝ,V) ∞ (U n)) (hZ : ∀ n, ContMDiff I 𝓘(ℝ,W) ∞ (Z n))
    (us : ∃ C : ℝ, ∀ n x, ‖U n x‖ ≤ C) (zs : ∃ C : ℝ, ∀ n x, ‖Z n x‖ ≤ C)
    (u : UniformOrder f μ 1 U) (z : UniformOrder f μ 1 Z) : UniformOrder f μ 1 (fun n x => B (U n x) (Z n x)) := by
  refine ⟨uniformOrder_zero_bilinear_sup f μ B (fun n => (hU n).continuous) (fun n => (hZ n).continuous) us z.1,fun j => ?_⟩
  have hD n := frame_deriv_smooth f (hU n) j
  have hD' n := frame_deriv_smooth f (hZ n) j
  have hd n := funext (frame_deriv_bilinear f B (hU n) (hZ n) j)
  simp_rw [hd]
  exact uniformOrder_add f μ 0 (fun n => (B.contDiff.contMDiff.comp (hD n)).clm_apply (hZ n))
    (fun n => (B.contDiff.contMDiff.comp (hU n)).clm_apply (hD' n))
    (uniformOrder_zero_bilinear_sup f μ B.flip (fun n => (hZ n).continuous) (fun n => (hD n).continuous) zs (u.2 j))
    (uniformOrder_zero_bilinear_sup f μ B (fun n => (hU n).continuous) (fun n => (hD' n).continuous) us (z.2 j))

private theorem bilinear_fourth (B : V →L[ℝ] W →L[ℝ] Y) {U : ℕ → M → V} {Z : ℕ → M → W}
    (hU : ∀ n, Continuous (U n)) (hZ : ∀ n, Continuous (Z n))
    (u : ∃ A : ℝ, ∀ n, (∫ x, ‖U n x‖^4 ∂μ) ≤ A) (z : ∃ C : ℝ, ∀ n, (∫ x, ‖Z n x‖^4 ∂μ) ≤ C) :
    UniformOrder f μ 0 (fun n x => B (U n x) (Z n x)) := by
  obtain ⟨A,hA⟩ := u
  obtain ⟨C,hC⟩ := z
  refine ⟨‖B‖^2 * (A+C),fun n => ?_⟩
  have h₁ : Integrable (fun x => ‖U n x‖^4) μ := ((hU n).norm.pow 4).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable (fun x => ‖Z n x‖^4) μ := ((hZ n).norm.pow 4).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hu := (B.continuous.comp (hU n)).clm_apply (hZ n)
  calc
    _ ≤ ∫ x, ‖B‖^2 * (‖U n x‖^4 + ‖Z n x‖^4) ∂μ := by
      apply integral_mono ((hu.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) ((h₁.add h₂).const_mul _)
      intro x
      change ‖B (U n x) (Z n x)‖^2 ≤ ‖B‖^2 * (‖U n x‖^4 + ‖Z n x‖^4)
      apply (pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm₂ ..) 2).trans
      rw [mul_assoc, mul_pow, mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith only [sq_nonneg (‖U n x‖^2 - ‖Z n x‖^2), sq_nonneg (‖U n x‖^2), sq_nonneg (‖Z n x‖^2)]
    _ ≤ _ := by rw [integral_const_mul, integral_add h₁ h₂]; exact mul_le_mul_of_nonneg_left (add_le_add (hA n) (hC n)) (sq_nonneg _)

private theorem bilinear_first (B : V →L[ℝ] W →L[ℝ] Y) (eV : ProductEmbeddings f μ V) (eW : ProductEmbeddings f μ W)
    {U : ℕ → M → V} {Z : ℕ → M → W} (hU : ∀ n, ContMDiff I 𝓘(ℝ,V) ∞ (U n))
    (hZ : ∀ n, ContMDiff I 𝓘(ℝ,W) ∞ (Z n)) (u : UniformOrder f μ 2 U) (z : UniformOrder f μ 1 Z) :
    UniformOrder f μ 1 (fun n x => B (U n x) (Z n x)) := by
  have us := eV.sup U hU u
  have zf := eW.fourth Z hZ z
  refine ⟨uniformOrder_zero_bilinear_sup f μ B (fun n => (hU n).continuous) (fun n => (hZ n).continuous) us z.1,fun j => ?_⟩
  have hD n := frame_deriv_smooth f (hU n) j
  have hD' n := frame_deriv_smooth f (hZ n) j
  have hd n := funext (frame_deriv_bilinear f B (hU n) (hZ n) j)
  simp_rw [hd]
  exact uniformOrder_add f μ 0 (fun n => (B.contDiff.contMDiff.comp (hD n)).clm_apply (hZ n))
    (fun n => (B.contDiff.contMDiff.comp (hU n)).clm_apply (hD' n))
    (bilinear_fourth f μ B (fun n => (hD n).continuous) (fun n => (hZ n).continuous) (eV.fourth _ hD (u.2 j)) zf)
    (uniformOrder_zero_bilinear_sup f μ B (fun n => (hU n).continuous) (fun n => (hD' n).continuous) us (z.2 j))

/-- Every order at least two is stable under arbitrary continuous bilinear products. -/
theorem uniformOrder_bilinear (B : V →L[ℝ] W →L[ℝ] Y) (eV : ProductEmbeddings f μ V) (eW : ProductEmbeddings f μ W)
    (m : ℕ) {U : ℕ → M → V} {Z : ℕ → M → W} (hU : ∀ n, ContMDiff I 𝓘(ℝ,V) ∞ (U n))
    (hZ : ∀ n, ContMDiff I 𝓘(ℝ,W) ∞ (Z n)) (u : UniformOrder f μ (m+2) U) (z : UniformOrder f μ (m+2) Z) :
    UniformOrder f μ (m+2) (fun n x => B (U n x) (Z n x)) := by
  induction m generalizing U Z with
  | zero =>
    refine ⟨bilinear_first f μ B eV eW hU hZ u z.1,fun j => ?_⟩
    have hD n := frame_deriv_smooth f (hU n) j
    have hD' n := frame_deriv_smooth f (hZ n) j
    have hd n := funext (frame_deriv_bilinear f B (hU n) (hZ n) j)
    simp_rw [hd]
    exact uniformOrder_add f μ 1 (fun n => (B.contDiff.contMDiff.comp (hD n)).clm_apply (hZ n))
      (fun n => (B.contDiff.contMDiff.comp (hU n)).clm_apply (hD' n))
      (bilinear_first f μ B.flip eW eV hZ hD z (u.2 j)) (bilinear_first f μ B eV eW hU hD' u (z.2 j))
  | succ m ih =>
    refine ⟨ih hU hZ u.1 z.1,fun j => ?_⟩
    have hD n := frame_deriv_smooth f (hU n) j
    have hD' n := frame_deriv_smooth f (hZ n) j
    have hd n := funext (frame_deriv_bilinear f B (hU n) (hZ n) j)
    simp_rw [hd]
    exact uniformOrder_add f μ (m+2) (fun n => (B.contDiff.contMDiff.comp (hD n)).clm_apply (hZ n))
      (fun n => (B.contDiff.contMDiff.comp (hU n)).clm_apply (hD' n))
      (ih hD hZ (u.2 j) z.1) (ih hU hD' u.1 (z.2 j))

end Submission.Obl.Weinstein__coulombMonopoleChartBounds
