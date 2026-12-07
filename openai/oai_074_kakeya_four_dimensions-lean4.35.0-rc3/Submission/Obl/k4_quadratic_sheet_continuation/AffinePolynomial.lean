import Mathlib

/-!
# Diagonal affine changes in complex polynomial relations
-/

namespace Submission.Obl.k4_quadratic_sheet_continuation

open MvPolynomial

/-- Substitute independent affine changes into all coordinates. -/
noncomputable def affineChange {σ : Type*} (a d : σ → ℂ) :
    MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  MvPolynomial.aeval (fun i => C (a i) + C (d i) * X i)

/-- Evaluation commutes with an affine change. -/
theorem eval_affineChange {σ : Type*} (a d z : σ → ℂ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval z (affineChange a d P) =
      MvPolynomial.eval (fun i => a i + d i * z i) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [affineChange]
  | add p q hp hq => simp_all
  | mul_X p i hp => simp_all [affineChange]

/-- Nondegenerate diagonal affine substitution is injective. -/
theorem affineChange_injective {σ : Type*} (a d : σ → ℂ) (hd : ∀ i, d i ≠ 0) :
    Function.Injective (affineChange a d) := by
  have hcomp : (affineChange (fun i => -a i / d i) (fun i => (d i)⁻¹)).comp
      (affineChange a d) = AlgHom.id ℂ (MvPolynomial σ ℂ) := by
    ext1 i
    simp only [affineChange, AlgHom.comp_apply, AlgHom.id_apply, aeval_X,
      map_add, map_mul, aeval_C]
    have h₁ : (C (d i) : MvPolynomial σ ℂ) * C (-a i / d i) = -C (a i) := by
      rw [← C_mul, ← map_neg]
      congr 1
      field_simp [hd i]
    have h₂ : (C (d i) : MvPolynomial σ ℂ) * C ((d i)⁻¹) = 1 := by
      rw [← C_mul]
      simp [hd i]
    calc
      C (a i) + C (d i) * (C (-a i / d i) + C ((d i)⁻¹) * X i) =
          C (a i) + (C (d i) * C (-a i / d i)) +
            (C (d i) * C ((d i)⁻¹)) * X i := by ring
      _ = X i := by rw [h₁, h₂]; ring
  intro P Q hPQ
  have := congrArg (affineChange (fun i => -a i / d i) (fun i => (d i)⁻¹)) hPQ
  simpa only [← AlgHom.comp_apply, hcomp, AlgHom.id_apply] using this

/-- Affine substitution preserves total degree, also for complex coefficients.
The corresponding existing o029 affine-substitution lemma is real-coefficient only. -/
theorem totalDegree_affineChange_le {σ : Type*} (a d : σ → ℂ) (P : MvPolynomial σ ℂ) :
    (affineChange a d P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e he
  rw [affineChange, MvPolynomial.aeval_monomial]
  change (C (P.coeff e) * e.support.prod (fun i =>
    (C (a i) + C (d i) * X i) ^ e i)).totalDegree ≤ P.totalDegree
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  calc
    ∑ i ∈ e.support, ((C (a i) + C (d i) * X i) ^ e i).totalDegree
        ≤ ∑ i ∈ e.support, e i := by
      apply Finset.sum_le_sum
      intro i hi
      have hlin : (C (a i) + C (d i) * X i).totalDegree ≤ 1 := by
        exact (totalDegree_add _ _).trans (max_le (by simp)
          ((totalDegree_mul _ _).trans (by simp)))
      exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e i) hlin)
    _ ≤ P.totalDegree := le_totalDegree he

end Submission.Obl.k4_quadratic_sheet_continuation
