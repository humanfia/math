-- Adapted from this LOT tree, o008/x0017 at ea8ec44, SobolevExtension.lean.
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! # Extending linear and bilinear Sobolev estimates from a dense smooth subspace -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs.SobolevExtension

open Set Metric

private theorem bounded_of_sequences {α : Type*} (p : α → Prop) (f : α → ℝ)
    (h : ∀ u : ℕ → α, (∀ n, p (u n)) → ∃ C : ℝ, ∀ n, f (u n) ≤ C) :
    ∃ C : ℝ, ∀ a, p a → f a ≤ C := by
  by_contra! hb
  choose u hu hlu using fun n : ℕ => hb (n : ℝ)
  obtain ⟨C,hC⟩ := h u hu
  obtain ⟨n,hn⟩ := exists_nat_gt C
  exact (not_lt_of_ge (hC n)) (hn.trans (hlu n))

variable {D X F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem scaled_unit (v : D) : ‖v‖ • (‖v‖⁻¹ • v) = v := by
  by_cases h : v = 0
  · simp [h]
  · rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]

/-- A sequential bound on the unit ball gives a continuous linear map. -/
def linear (f : D →ₗ[ℝ] F)
    (h : ∀ u : ℕ → D, (∀ n, ‖u n‖ ≤ 1) → ∃ C : ℝ, ∀ n, ‖f (u n)‖ ≤ C) : D →L[ℝ] F :=
  f.mkContinuousOfExistsBound (by
    obtain ⟨C,hC⟩ := bounded_of_sequences (fun x : D => ‖x‖ ≤ 1) (fun x => ‖f x‖) h
    refine ⟨C,fun x => ?_⟩
    let v := ‖x‖⁻¹ • x
    have hv : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp (inv_norm_smul_mem_unitClosedBall x)
    calc
      ‖f x‖ = ‖f (‖x‖ • v)‖ := congrArg (fun z => ‖f z‖) (scaled_unit x).symm
      _ = ‖x‖*‖f v‖ := by rw [map_smul,norm_smul_of_nonneg (norm_nonneg _)]
      _ ≤ C*‖x‖ := by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (hC v hv) (norm_nonneg _))

/-- A sequential bound on pairs of unit vectors gives a continuous bilinear map. -/
def bilinear (B : D →ₗ[ℝ] D →ₗ[ℝ] F)
    (h : ∀ u v : ℕ → D, (∀ n, ‖u n‖ ≤ 1) → (∀ n, ‖v n‖ ≤ 1) →
      ∃ C : ℝ, ∀ n, ‖B (u n) (v n)‖ ≤ C) : D →L[ℝ] D →L[ℝ] F :=
  B.mkContinuousOfExistsBound₂ (by
    obtain ⟨C,hC⟩ := bounded_of_sequences (fun z : D × D => ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1)
      (fun z => ‖B z.1 z.2‖) (fun w hw => h _ _ (fun n => (hw n).1) (fun n => (hw n).2))
    refine ⟨C,fun x y => ?_⟩
    let v := ‖x‖⁻¹ • x
    let w := ‖y‖⁻¹ • y
    have hv : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp (inv_norm_smul_mem_unitClosedBall x)
    have hw : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp (inv_norm_smul_mem_unitClosedBall y)
    calc
      ‖B x y‖ = ‖B (‖x‖ • v) (‖y‖ • w)‖ :=
        congrArg₂ (fun z z' => ‖B z z'‖) (scaled_unit x).symm (scaled_unit y).symm
      _ = ‖x‖ * (‖y‖ * ‖B v w‖) := by
        rw [B.map_smul,LinearMap.smul_apply,(B v).map_smul,
          norm_smul_of_nonneg (norm_nonneg _),norm_smul_of_nonneg (norm_nonneg _)]
      _ ≤ C*‖x‖*‖y‖ := (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hC (v,w) ⟨hv,hw⟩) (norm_nonneg y)) (norm_nonneg x)).trans_eq (by ring))

/-- Extend both slots along the same dense linear uniform embedding. -/
def extendBilinear [CompleteSpace F] (B : D →L[ℝ] D →L[ℝ] F) (i : D →L[ℝ] X) :
    X →L[ℝ] X →L[ℝ] F := ((B.extend i).flip.extend i).flip

theorem extendBilinear_eq [CompleteSpace F] (B : D →L[ℝ] D →L[ℝ] F) (i : D →L[ℝ] X)
    (h : DenseRange i) (hi : IsUniformInducing i) (v w : D) :
    extendBilinear B i (i v) (i w) = B v w := by
  change ((B.extend i).flip.extend i (i w)) (i v) = _
  rw [ContinuousLinearMap.extend_eq _ h hi]
  change (B.extend i (i v)) w = _
  rw [ContinuousLinearMap.extend_eq _ h hi]

end Submission.Obl.Weinstein__irreducibleActionHalfArcs.SobolevExtension
