import Mathlib

namespace Submission.Obl.Piccirillo__leeKnotHomologyDimension

open Module
open scoped BigOperators TensorProduct

variable {I J L K : Type*} [Field K]

/-- A matching with no off-diagonal entries gives a full-rank minor. -/
theorem card_le_rank_of_matching [Fintype J] [Fintype L] (A : Matrix I J K)
    (rows : L → I) (cols : L → J)
    (h : ∀ x y, A (rows x) (cols y) ≠ 0 ↔ x = y) : Nat.card L ≤ A.rank := by
  classical
  have hm : A.submatrix rows cols = Matrix.diagonal (fun x => A (rows x) (cols x)) := by
    ext x y
    by_cases he : x = y
    · subst x; simp
    · simp [Matrix.diagonal, he, not_ne_iff.mp (mt (h x y).mp he)]
  have hz (x : L) := (h x x).2 rfl
  have hr := Matrix.rank_submatrix_le A rows cols
  simpa [hm, Matrix.rank_diagonal, hz, Nat.card_eq_fintype_card, Fintype.card_subtype] using hr

/-- Deleting zero rows does not change the rank. -/
theorem rank_restrict_rows [Fintype J] [Finite I] (A : Matrix I J K) (P : I → Prop)
    (hA : ∀ i, ¬ P i → ∀ j, A i j = 0) :
    (A.submatrix (Subtype.val : Subtype P → I) id).rank = A.rank := by
  classical
  let := Fintype.ofFinite (Subtype P)
  refine (Matrix.rank_submatrix_le ..).antisymm ?_
  let E : Matrix I (Subtype P) K := fun i a => if a.val = i then 1 else 0
  let A' := A.submatrix (Subtype.val : Subtype P → I) id
  have hE : E * A' = A := by
    ext i j
    change (∑ a : Subtype P, (if a.val = i then (1 : K) else 0) * A a.val j) = A i j
    by_cases hi : P i
    · rw [Fintype.sum_eq_single (⟨i, hi⟩ : Subtype P) (fun a ha => by
        rw [ite_eq_right (fun he => ha (Subtype.ext he)), zero_mul])]
      simp
    · rw [hA i hi j]
      exact Finset.sum_eq_zero (fun a _ => by
        rw [ite_eq_right (fun (he : a.val = i) => hi (he ▸ a.property)), zero_mul])
  simpa only [hE] using Matrix.rank_mul_le_right E A'

/-- The ranks of successive maps fit in the complement of any coordinates
that have both a zero row in the incoming matrix and a zero outgoing column. -/
theorem rank_sum_le_complement [Fintype I] [Fintype J] [Fintype L]
    (B : Matrix L I K) (A : Matrix I J K) (P : I → Prop)
    (hBA : B * A = 0) (hA : ∀ i, ¬ P i → ∀ j, A i j = 0)
    (hB : ∀ i, ¬ P i → ∀ l, B l i = 0) : B.rank + A.rank ≤ Nat.card (Subtype P) := by
  classical
  let e := (Subtype.val : Subtype P → I)
  have hB' : (B.submatrix id e).rank = B.rank := by
    have he := rank_restrict_rows B.transpose P hB
    simpa only [← Matrix.transpose_submatrix, Matrix.rank_transpose] using he
  have hzero : B.submatrix id e * A.submatrix e id = 0 := by
    ext l j
    have hh := congrFun (congrFun hBA l) j
    simp only [Matrix.mul_apply, Matrix.zero_apply] at hh
    rw [← Fintype.sum_subtype_add_sum_subtype P] at hh
    have hz (i : {i // ¬P i}) : A i.val j = 0 := hA _ i.property j
    simpa [e, Matrix.mul_apply, hz, Matrix.submatrix_apply] using hh
  have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero hzero
  simpa only [hB', rank_restrict_rows A P hA, Nat.card_eq_fintype_card, e] using hr

/-- Extending a rational matrix to complex scalars preserves its rank. -/
theorem rank_complex [Fintype I] [Fintype J] (A : Matrix I J ℚ) :
    (A.map (algebraMap ℚ ℂ)).rank = A.rank := by
  classical
  let c := Pi.basisFun ℚ J
  let r := Pi.basisFun ℚ I
  let f := Matrix.toLin c r A
  have hf : LinearMap.toMatrix c r f = A := LinearMap.toMatrix_toLin _ _ _
  rw [← hf, ← LinearMap.toMatrix_baseChange ℂ]
  rw [Matrix.rank_eq_finrank_range_toLin _ (Algebra.TensorProduct.basis ℂ r)
      (Algebra.TensorProduct.basis ℂ c),
    Matrix.rank_eq_finrank_range_toLin _ r c, Matrix.toLin_toMatrix, Matrix.toLin_toMatrix]
  have hR : (f.baseChange ℂ).range = f.range.baseChange ℂ := by
    rw [← f.subtype_comp_rangeRestrict, LinearMap.baseChange_comp,
      LinearMap.range_comp, LinearMap.range_eq_top.mpr
        (LinearMap.baseChange_surjective ℂ f.surjective_rangeRestrict), Submodule.map_top,
      f.subtype_comp_rangeRestrict]
    rfl
  rw [hR, ← (Submodule.toBaseChange.toLinearEquiv ℂ f.range).finrank_eq, Module.finrank_baseChange]

end Submission.Obl.Piccirillo__leeKnotHomologyDimension
