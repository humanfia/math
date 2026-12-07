import Submission.Obl.Quartic__quantum_list_verification.Tensor

set_option autoImplicit false

namespace Submission.Obl.Quartic__prepare_history

open Matrix QueryComplexity
open Submission.Obl.Quartic__quantum_list_verification

/-- An arbitrary normalized vector can be prepared by an input-independent unitary. -/
theorem exists_preparation {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (f : α → ℂ) (hf : ∑ s, Complex.normSq (f s) = 1) :
    ∃ U : Matrix.unitaryGroup α ℂ,
      (U : Matrix α α ℂ) *ᵥ Pi.single a 1 = f := by
  classical
  let v : EuclideanSpace ℂ α := WithLp.toLp 2 f
  have hv : ‖v‖ = 1 := by
    have hs : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [v, PiLp.toLp_apply, ← Complex.normSq_eq_norm_sq] using hf
    nlinarith [norm_nonneg v]
  have ho : Orthonormal ℂ (({a} : Set α).domRestrict (fun _ : α => v)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (by simpa using i.property.trans j.property.symm)
    simp only [Set.domRestrict, hij, ite_true]
    exact inner_self_eq_one_of_norm_eq_one hv
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℂ (EuclideanSpace ℂ α) = Fintype.card α)
  let e := EuclideanSpace.basisFun α ℂ
  refine ⟨⟨e.toBasis.toMatrix b, e.toMatrix_orthonormalBasis_mem_unitary b⟩, ?_⟩
  ext s
  rw [Matrix.mulVec_single_one]
  change e.toBasis.repr (b a) s = f s
  rw [hb a (by simp)]
  simp [e, v]

/-- A zero-query algorithm whose entire computational basis has the uniform law. -/
theorem exists_uniform_algorithm (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ A : QuantumAlgorithm n m 0,
      ∀ (x : Fin n → Bool) (s : QBasis n m),
        Complex.normSq (A.finalState x s) = 1 / ((n : ℝ) * 2 * m) := by
  classical
  let d : ℝ := (n : ℝ) * 2 * m
  have hd : 0 < d := by dsimp [d]; positivity
  let f : QBasis n m → ℂ := fun _ => ((Real.sqrt d)⁻¹ : ℝ)
  have hf (s : QBasis n m) : Complex.normSq (f s) = d⁻¹ := by
    simp only [f, Complex.normSq_ofReal, ← pow_two, inv_pow]
    rw [Real.sq_sqrt hd.le]
  have hsum : (∑ s, Complex.normSq (f s)) = 1 := by
    simp only [hf, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc]
    exact mul_inv_cancel₀ hd.ne'
  let a : QBasis n m := (⟨0, by omega⟩, false, ⟨0, by omega⟩)
  obtain ⟨U, hU⟩ := exists_preparation a f hsum
  let A : QuantumAlgorithm n m 0 := ⟨fun _ => U, a, fun _ => true⟩
  refine ⟨A, ?_⟩
  intro x s
  change Complex.normSq (((U : Matrix _ _ ℂ) *ᵥ Pi.single a 1) s) = _
  rw [hU]
  simpa only [one_div, d] using hf s

end Submission.Obl.Quartic__prepare_history
