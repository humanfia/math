-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Finset

noncomputable section

/-- Fill nonnegative capacities from the largest label downwards. There is
at most one partially filled capacity. -/
theorem exists_ordered_capacity_split (n : ℕ) (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (t : ℝ) (ht : 0 ≤ t) (hta : t ≤ ∑ i, a i) :
    ∃ u : Fin n → ℝ,
      (∀ i, 0 ≤ u i ∧ u i ≤ a i) ∧ (∑ i, u i) = t ∧
      ∀ i j, i < j → u i ≠ 0 → u j = a j := by
  induction n generalizing t with
  | zero =>
      have ht0 : t = 0 := le_antisymm (by simpa using hta) ht
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [ht0],
        fun i => Fin.elim0 i⟩
  | succ n ih =>
      let S : ℝ := ∑ i : Fin n, a i.succ
      have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => ha i.succ
      obtain ⟨v, hv, hvs, hvord⟩ := ih (fun i => a i.succ) (fun i => ha i.succ)
        (min t S) (le_min ht hS) (min_le_right _ _)
      let u : Fin (n + 1) → ℝ := Fin.cons (t - min t S) v
      have hu0 : 0 ≤ u 0 ∧ u 0 ≤ a 0 := by
        change 0 ≤ t - min t S ∧ t - min t S ≤ a 0
        constructor
        · exact sub_nonneg.mpr (min_le_left _ _)
        · have hta' : t ≤ a 0 + S := by simpa [Fin.sum_univ_succ, S] using hta
          by_cases h : t ≤ S
          · rw [min_eq_left h, sub_self]
            exact ha 0
          · rw [min_eq_right (le_of_not_ge h)]
            linarith
      have hu : ∀ i, 0 ≤ u i ∧ u i ≤ a i := by
        intro i
        refine Fin.cases hu0 (fun j => ?_) i
        exact hv j
      refine ⟨u, hu, ?_, ?_⟩
      · rw [Fin.sum_univ_succ]
        change t - min t S + (∑ i, v i) = t
        rw [hvs]
        ring
      · intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · intro j
          refine Fin.cases ?_ (fun j' => ?_) j
          · intro hij hi
            exact (lt_irrefl _ hij).elim
          · intro hij hi
            have hmin : min t S = S := by
              by_contra h
              have hle : t ≤ S := by
                by_contra hle
                exact h (min_eq_right (le_of_not_ge hle))
              exact hi (by simp [u, min_eq_left hle])
            have heq : ∑ k : Fin n, v k = ∑ k : Fin n, a k.succ :=
              hvs.trans hmin
            exact (Finset.sum_eq_sum_iff_of_le (fun k _ => (hv k).2)).mp heq
              j' (Finset.mem_univ j')
        · intro j
          refine Fin.cases ?_ (fun j' => ?_) j
          · intro hij hi
            exact (Fin.not_lt_zero _ hij).elim
          · intro hij hi
            exact hvord i' j' (Fin.succ_lt_succ_iff.mp hij) hi

/-- The noncrossing condition makes the ordered capacity split unique. -/
theorem ordered_capacity_split_unique {n : ℕ} (a u v : Fin n → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ a i) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ a i)
    (hue : ∀ i j, i < j → u i ≠ 0 → u j = a j)
    (hve : ∀ i j, i < j → v i ≠ 0 → v j = a j)
    (hsum : (∑ i, u i) = ∑ i, v i) : u = v := by
  have hle (u v : Fin n → ℝ)
      (hu : ∀ i, 0 ≤ u i ∧ u i ≤ a i) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ a i)
      (hue : ∀ i j, i < j → u i ≠ 0 → u j = a j)
      (hve : ∀ i j, i < j → v i ≠ 0 → v j = a j)
      (hsum : (∑ i, u i) = ∑ i, v i) (i : Fin n) : u i ≤ v i := by
    by_contra h
    have hi : v i < u i := lt_of_not_ge h
    have hui : u i ≠ 0 := ne_of_gt (lt_of_le_of_lt (hv i).1 hi)
    have hvi : v i < a i := hi.trans_le (hu i).2
    have hpoint (j : Fin n) : v j ≤ u j := by
      rcases lt_trichotomy j i with hji | rfl | hij
      · have hvj : v j = 0 := by
          by_contra hvj
          exact hvi.ne (hve j i hji hvj)
        rw [hvj]
        exact (hu j).1
      · exact hi.le
      · rw [hue i j hij hui]
        exact (hv j).2
    have hlt : (∑ j, v j) < ∑ j, u j :=
      Finset.sum_lt_sum (fun j _ => hpoint j) ⟨i, Finset.mem_univ i, hi⟩
    exact (ne_of_lt hlt) hsum.symm
  funext i
  exact le_antisymm (hle u v hu hv hue hve hsum i)
    (hle v u hv hu hve hue hsum.symm i)

end

end Submission.Lib.HS304CylindricalGeometry
