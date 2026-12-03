import Submission.Obl.Quartic__addressed_comparisons.Statements
import Submission.Obl.Quartic__quantum_list_verification.Tensor
import Submission.Obl.Quartic__addressed_comparisons.Measurement

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quartic__addressed_comparisons

open QueryComplexity
open Submission.Obl.Quartic__quantum_list_verification

/-- Reindex the accepted tensor construction by any finite index type.
Its retained-outcome equivalence fixes the workspace dimension uniformly. -/
theorem raw_finite_product (n w q : ℕ) (I : Type) [Fintype I] [DecidableEq I]
    (A : I → QuantumAlgorithm n w q) (hn : 1 ≤ n) :
    ∃ (B : QuantumAlgorithm n ((n * 2 * w) ^ Fintype.card I) (Fintype.card I * q))
      (e : QBasis n ((n * 2 * w) ^ Fintype.card I) ≃
        QBasis n 1 × (I → QBasis n w)),
      ∀ (x : Fin n → Bool) (s : QBasis n 1) (u : I → QBasis n w),
        B.finalState x (e.symm (s, u)) =
          (if s = (⟨0, by omega⟩, false, 0) then 1 else 0) *
            ∏ i, (A i).finalState x (u i) := by
  classical
  let seed : QuantumAlgorithm n 1 0 :=
    ⟨fun _ => 1, (⟨0, by omega⟩, false, 0), fun _ => false⟩
  have hs : ∀ (x : Fin n → Bool) s,
      seed.finalState x s = if s = seed.init then 1 else 0 := by
    intro x s
    change Matrix.mulVec (1 : Matrix (QBasis n 1) (QBasis n 1) ℂ)
      (Pi.single seed.init 1) s = _
    rw [Matrix.one_mulVec]
    simp [Pi.single_apply]
  let ei := Fintype.equivFin I
  have hx := tensor seed (Fintype.card I) (fun _ k => A (ei.symm k))
  rw [Nat.zero_add] at hx
  obtain ⟨W, B, e, hB⟩ := hx
  have hcard := Fintype.card_congr e
  have hW : W = (n * 2 * w) ^ Fintype.card I := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < n * 2 by omega)
    simpa [QBasis, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, Nat.mul_assoc] using hcard
  subst W
  let ef := Equiv.arrowCongr ei (Equiv.refl (QBasis n w))
  let E := e.trans (Equiv.prodCongr (Equiv.refl _) ef.symm)
  refine ⟨B, E, ?_⟩
  intro x s u
  change B.finalState x (e.symm (s, ef u)) = _
  rw [hB, hs]
  congr 1
  exact (Fintype.prod_equiv ei _ _ (fun i => by simp [ef, ei])).symm

/-- Marginalize independently retained raw outcomes to arbitrary finite labels. -/
theorem finite_product_labels (n w q : ℕ) (I L : Type)
    [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
    (A : I → QuantumAlgorithm n w q) (label : I → QBasis n w → L) (hn : 1 ≤ n) :
    ∃ (B : QuantumAlgorithm n ((n * 2 * w) ^ Fintype.card I) (Fintype.card I * q))
      (out : QBasis n ((n * 2 * w) ^ Fintype.card I) → I → L),
      (∀ (x : Fin n → Bool),
        (∑ v : I → L, ∑ z,
          if out z = v then Complex.normSq (B.finalState x z) else 0) = 1) ∧
      (∀ (x : Fin n → Bool) (v : I → L),
        (∑ z, if out z = v then Complex.normSq (B.finalState x z) else 0) =
          ∏ i, (∑ z, if label i z = v i then Complex.normSq ((A i).finalState x z)
            else 0)) := by
  classical
  obtain ⟨B, e, hB⟩ := raw_finite_product n w q I A hn
  let out := fun z i => label i ((e z).2 i)
  refine ⟨B, out, ?_, ?_⟩
  · intro x
    rw [Finset.sum_comm]
    simpa using finalState_normSq B x
  · intro x v
    calc
      _ = ∑ su : QBasis n 1 × (I → QBasis n w),
          (if su.1 = (⟨0, by omega⟩, false, 0) then (1 : ℝ) else 0) *
            (if (fun i => label i (su.2 i)) = v
              then ∏ i, Complex.normSq ((A i).finalState x (su.2 i)) else 0) := by
        apply Fintype.sum_equiv e
        intro z
        have hz := hB x (e z).1 (e z).2
        rw [e.symm_apply_apply] at hz
        rw [hz]
        by_cases hs : (e z).1 = (⟨0, by omega⟩, false, 0) <;>
          simp [out, hs, map_prod, mul_ite]
      _ = ∑ u : I → QBasis n w,
          if (fun i => label i (u i)) = v
            then ∏ i, Complex.normSq ((A i).finalState x (u i)) else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp [mul_ite]
      _ = _ := by
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl
        intro u _
        rw [Fintype.prod_ite_zero]
        simp only [funext_iff]

/-- The retained-product interface is already implied by the accepted list compiler. -/
theorem retained_product_from_library : ProductStatement := by
  classical
  intro n w q I J L _ _ _ _ _ A label hn
  have h := fun j => finite_product_labels n w q I L (A j) (label j) hn
  choose B out htotal hdist using h
  exact ⟨(n * 2 * w) ^ Fintype.card I, B, out, htotal, hdist⟩

end Submission.Obl.Quartic__addressed_comparisons
