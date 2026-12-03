/-
Actual planar populations from finite vertical energy padding.

Adapted from: here:o192
Own proofs by session x0732, first written under
Submission/Obl/br3_rw_upper_edge_fine_collision/ in commits
313dbec, 387199c and 7022cd7. No frozen obligation is assumed.
-/

import Mathlib

namespace Submission.Lib.BR3VerticalPadding

open scoped BigOperators

/-- A signed weight with a unit gap above zero has a positive dyadic class
retaining a logarithmic fraction of the signed total. -/
theorem exists_positive_weight_class {X : Type*} [DecidableEq X]
    (S : Finset X) (w : X → ℝ) (J : ℕ)
    (hgap : ∀ x ∈ S, 0 < w x → 1 ≤ w x)
    (hmax : ∀ x ∈ S, w x ≤ (2 : ℝ) ^ J)
    (htotal : 0 < ∑ x ∈ S, w x) :
    ∃ (U : Finset X) (j : ℕ), U ⊆ S ∧ U.Nonempty ∧ j ≤ J ∧
      (∀ x ∈ U, (2 : ℝ) ^ j ≤ w x ∧ w x < (2 : ℝ) ^ (j + 1)) ∧
      (∑ x ∈ S, w x) ≤ (J + 1 : ℕ) * (∑ x ∈ U, w x) := by
  classical
  let P := S.filter (fun x => 0 < w x)
  let level := fun x => Nat.findGreatest (fun j => (2 : ℝ) ^ j ≤ w x) J
  have hlevel (x : X) (hx : x ∈ P) :
      level x ≤ J ∧ (2 : ℝ) ^ level x ≤ w x ∧ w x < (2 : ℝ) ^ (level x + 1) := by
    have hxS := (Finset.mem_filter.mp hx).1
    have hxpos := (Finset.mem_filter.mp hx).2
    have hlo : (2 : ℝ) ^ level x ≤ w x :=
      Nat.findGreatest_spec (P := fun j => (2 : ℝ) ^ j ≤ w x)
        (Nat.zero_le J) (by simpa using hgap x hxS hxpos)
    have hle : level x ≤ J := Nat.findGreatest_le J
    refine ⟨hle, hlo, ?_⟩
    by_cases hj : level x < J
    · exact lt_of_not_ge (Nat.findGreatest_is_greatest
        (P := fun j => (2 : ℝ) ^ j ≤ w x)
        (Nat.lt_succ_self (level x)) (Nat.succ_le_of_lt hj))
    · have heq : level x = J := by omega
      rw [heq, pow_succ]
      have hp : (0 : ℝ) < 2 ^ J := by positivity
      linarith [hmax x hxS]
  let I := Finset.range (J + 1)
  let mass := fun j => ∑ x ∈ P.filter (fun x => level x = j), w x
  have hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨j, hj, hbest⟩ := I.exists_max_image mass hI
  let U := P.filter (fun x => level x = j)
  have hpositive : (∑ x ∈ S, w x) ≤ ∑ x ∈ P, w x := by
    apply Finset.sum_le_sum_of_subset_of_nonpos (Finset.filter_subset _ _)
    intro x hx hxP
    exact le_of_not_gt (fun hw => hxP (Finset.mem_filter.mpr ⟨hx, hw⟩))
  have hpartition : (∑ k ∈ I, mass k) = ∑ x ∈ P, w x := by
    apply Finset.sum_fiberwise_of_maps_to
    intro x hx
    exact Finset.mem_range.mpr (by have hh := (hlevel x hx).1; omega)
  have hmass : (∑ x ∈ S, w x) ≤ (J + 1 : ℕ) * (∑ x ∈ U, w x) := by
    calc
      _ ≤ ∑ x ∈ P, w x := hpositive
      _ = ∑ k ∈ I, mass k := hpartition.symm
      _ ≤ ∑ _k ∈ I, mass j := Finset.sum_le_sum (fun k hk => hbest k hk)
      _ = _ := by simp [I, U, mass]
  have hU : U.Nonempty := by
    by_contra hUne
    have hUempty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hUne
    simp only [hUempty, Finset.sum_empty, mul_zero] at hmass
    linarith
  refine ⟨U, j, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), hU,
    Nat.le_of_lt_succ (Finset.mem_range.mp hj), ?_, hmass⟩
  intro x hx
  obtain ⟨hxP, hlj⟩ := Finset.mem_filter.mp hx
  simpa only [hlj] using (hlevel x hxP).2

end Submission.Lib.BR3VerticalPadding
