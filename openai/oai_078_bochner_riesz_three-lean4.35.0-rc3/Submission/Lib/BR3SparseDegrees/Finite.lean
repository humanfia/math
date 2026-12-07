import Mathlib

/-!
# Geometric weight-level selection

Adapted from: here:o144

This file promotes the accepted finite selection API from this tree's o030,
Submission/Obl/br3_weighted_graph_separation/Finite.lean, declarations
exists_weight_level_index and select_weight_level. The sparse-degree application
is original work in o144, x0527.
-/

namespace Submission.Lib.BR3SparseDegrees

theorem exists_weight_level_index {a w : ℝ} {N : ℕ}
    (ha : 0 < a) (ha1 : a < 1) (hw : a ^ N < w) (hw1 : w ≤ 1) :
    ∃ n : Fin N, a ^ (n.val + 1) < w ∧ w ≤ a ^ n.val := by
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one
    ((pow_pos ha N).trans hw) hw1 ha ha1
  have hn : n < N := by
    by_contra h
    have hh : a ^ n ≤ a ^ N := pow_le_pow_of_le_one ha.le ha1.le (Nat.le_of_not_gt h)
    exact (not_le_of_gt hw) (hhi.trans hh)
  exact ⟨⟨n, hn⟩, hlo, hhi⟩

/-- One geometric weight level retains at least `1/N` of any
score. The weights and the score may be different functions. -/
theorem select_weight_level {X : Type*} (S : Finset X) (w score : X → ℝ)
    {a : ℝ} {N : ℕ} (ha : 0 < a) (ha1 : a < 1) (hN : 0 < N)
    (hw : ∀ x ∈ S, a ^ N < w x ∧ w x ≤ 1) :
    ∃ (n : Fin N) (U : Finset X), U ⊆ S ∧
      (∀ x ∈ U, a ^ (n.val + 1) < w x ∧ w x ≤ a ^ n.val) ∧
      ∑ x ∈ S, score x ≤ (N : ℝ) * ∑ x ∈ U, score x := by
  classical
  let k (x : X) : Fin N := if hx : x ∈ S then
    (exists_weight_level_index ha ha1 (hw x hx).1 (hw x hx).2).choose
    else ⟨0, hN⟩
  have hk (x : X) (hx : x ∈ S) :
      a ^ ((k x).val + 1) < w x ∧ w x ≤ a ^ (k x).val := by
    simpa only [k, dite_eq_left hx] using
      (exists_weight_level_index ha ha1 (hw x hx).1 (hw x hx).2).choose_spec
  have hNreal : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have havg : ∑ _n : Fin N, ((∑ x ∈ S, score x) / N) = ∑ x ∈ S, score x := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hpart : ∑ n : Fin N, ∑ x ∈ S.filter (fun x => k x = n), score x =
      ∑ x ∈ S, score x := Finset.sum_fiberwise _ _ _
  have hnon : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨n, _, hn⟩ := Finset.exists_le_of_sum_le hnon (le_of_eq (havg.trans hpart.symm))
  refine ⟨n, S.filter (fun x => k x = n), Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxS, hxn⟩ := Finset.mem_filter.mp hx
    simpa only [hxn] using hk x hxS
  · exact (div_le_iff₀ (Nat.cast_pos.mpr hN)).mp hn |>.trans_eq (mul_comm _ _)


end Submission.Lib.BR3SparseDegrees
