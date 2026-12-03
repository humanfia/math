import Mathlib

/-
Adapted from: here:o003
Original proof by session x0004 in this LOT tree, obligation o003,
Submission/Obl/k4_multilinear_kakeya/SparseMoments.lean.
-/

namespace Submission.Lib.K4PolynomialGeometry

/-- A sparse vector is determined by as many power moments as its support has elements.
The support bound is needed only at the vector under consideration. -/
theorem eq_zero_of_sparse_moments {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing K] [IsDomain K] [DecidableEq K] {N : ℕ} (t : ι → K) (ht : Function.Injective t)
    (c : ι → K)
    (hcard : ((Finset.univ : Finset ι).filter (fun i => c i ≠ 0)).card ≤ N)
    (hmom : ∀ k : Fin N, (∑ i, c i * t i ^ (k : ℕ)) = 0) : c = 0 := by
  classical
  let s := (Finset.univ : Finset ι).filter (fun i => c i ≠ 0)
  let e : Fin s.card ≃ s := s.equivFin.symm
  have hs (k : Fin N) : (∑ i : s, c i * t i ^ (k : ℕ)) = 0 := by
    have hsum : (∑ i ∈ s, c i * t i ^ (k : ℕ)) = 0 := by
      calc
        (∑ i ∈ s, c i * t i ^ (k : ℕ)) = ∑ i, c i * t i ^ (k : ℕ) := by
          apply Finset.sum_subset (Finset.subset_univ s)
          intro i _ hi
          have hc : c i = 0 := by simpa [s] using hi
          simp [hc]
        _ = 0 := hmom k
    exact (Finset.sum_coe_sort s (fun i : ι => c i * t i ^ (k : ℕ))).trans hsum
  have hzero : (fun j : Fin s.card => c (e j)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (ht.comp (Subtype.val_injective.comp e.injective))
    intro k
    change (∑ j : Fin s.card, c (e j) * t (e j) ^ (k : ℕ)) = 0
    rw [e.sum_comp (fun i : s => c i * t i ^ (k : ℕ))]
    exact hs ⟨k, lt_of_lt_of_le k.isLt hcard⟩
  funext i
  by_cases hi : c i = 0
  · exact hi
  · let q : s := ⟨i, by simp [s, hi]⟩
    have h := congrFun hzero (e.symm q)
    simpa only [e.apply_symm_apply, Pi.zero_apply] using h

end Submission.Lib.K4PolynomialGeometry
