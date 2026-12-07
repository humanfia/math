-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Entries.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Disk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

private theorem select_label (i j : ℕ) (z : BasisState) (f : ℕ → ℤ) (xs : List ℕ) (hn : xs.Nodup) :
    sumAt (xs.filterMap (fun x => if f x = 0 then none else
      some ((BasisState.mk i j x).key, f x))) z.key =
    if z.left = i ∧ z.right = j ∧ z.label ∈ xs then f z.label else 0 := by
  have cons (k q : Key) (c : ℤ) (v : Chain) : sumAt ((k,c)::v) q =
      (if k = q then c else 0) + sumAt v q := rfl
  rcases z with ⟨l,r,y⟩
  induction xs with
  | nil => simp [sumAt]
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    specialize ih hn
    simp only [List.filterMap_cons, List.mem_cons]
    by_cases h : f x = 0
    · simp only [ite_eq_left h, ih]
      grind
    · simp only [ite_eq_right h, cons, ih, key_inj.eq_iff, BasisState.mk.injEq]
      grind

theorem pop_le_of_lt {x n : ℕ} (h : x < 2^n) : pop x ≤ n := by
  have sub : x.bitIndices.toFinset ⊆ Finset.range n := by
    intro j hj
    have hh := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hj)
    simp only [Finset.mem_range]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hh h)
  simpa only [Finset.card_range, List.toFinset_card_of_nodup Nat.bitIndices_nodup, pop]
    using Finset.card_le_card sub

/-- On a specified column, a closed surface contributes its single
monomial coefficient precisely when the source index and grading agree. -/
theorem Reader.surfaceRow_entry (R : Reader) (A B : Disk) (q : ℤ) (u v : Term)
    (b s y : ℕ) (factor : ℤ) (z : BasisState) :
    sumAt (R.surfaceRow A B q u v b s y factor) z.key =
      if z.left = u.src ∧ z.right = v.src ∧ R.grade A B z 0 q then
        factor*u.coeff*v.coeff * (R.shape (A.vertex u.src).matching b
          (B.vertex v.src).matching s).entry u.dots v.dots z.label y
      else 0 := by
  let a := A.vertex u.src
  let r := B.vertex v.src
  let size := R.count a.matching r.matching
  let deg := a.quantum + r.quantum + (size : ℤ) - q
  let S := R.shape a.matching b r.matching s
  let coeff := factor*u.coeff*v.coeff
  let f (x : ℕ) := if 2*(pop x : ℤ) = deg then coeff*S.entry u.dots v.dots x y else 0
  have row (ht : a.hom+r.hom = 0) (hq : 0 ≤ deg ∧ deg ≤ 2*(size : ℤ) ∧ deg%2 = 0) :
      R.surfaceRow A B q u v b s y factor =
        (List.range (2^size)).filterMap (fun x => if f x = 0 then none else
          some ((BasisState.mk u.src v.src x).key,f x)) := by
    unfold Reader.surfaceRow
    change (if a.hom+r.hom != 0 then [] else if _ then [] else _) = _
    simp only [ht, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    change (if decide (deg < 0) || decide (deg > 2*(size : ℤ)) || deg%2 != 0 then [] else _) = _
    simp only [not_lt.mpr hq.1, not_lt.mpr hq.2.1, hq.2.2, decide_false, Bool.false_or,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    apply List.filterMap_congr
    intro x _
    by_cases e : 2*(pop x : ℤ) = deg <;> simp [f,e,deg,size,S,coeff,a,r] at *
  have grad : R.grade A B ⟨u.src,v.src,z.label⟩ 0 q = true ↔
      a.hom+r.hom = 0 ∧ z.label < 2^size ∧ 2*(pop z.label : ℤ) = deg := by
    simp only [Reader.grade, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, a, r, size, deg]
    omega
  by_cases ht : a.hom + r.hom = 0
  · by_cases hq : 0 ≤ deg ∧ deg ≤ 2*(size : ℤ) ∧ deg%2 = 0
    · rw [row ht hq, select_label _ _ _ _ _ List.nodup_range]
      simp only [List.mem_range]
      rcases z with ⟨l,k,x⟩
      by_cases hl : l = u.src <;> by_cases hk : k = v.src <;> simp_all only [and_self,
        and_false, true_and, false_and, ite_false]
      subst l k
      simp only [f]
      split_ifs <;> simp_all [S,coeff,a,r]
    · have no : (decide (deg < 0) || decide (deg > 2*(size : ℤ)) || deg%2 != 0) = true := by
        simp; omega
      have empty : R.surfaceRow A B q u v b s y factor = [] := by
        unfold Reader.surfaceRow
        change (if a.hom+r.hom != 0 then [] else if _ then [] else _) = _
        simp only [ht, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact ite_eq_left no
      rw [empty]
      have noGrade : ¬ (z.left = u.src ∧ z.right = v.src ∧ R.grade A B z 0 q = true) := by
        rcases z with ⟨l,k,x⟩
        rintro ⟨rfl,rfl,g⟩
        obtain ⟨_,bound,hx⟩ := grad.mp g
        have le := pop_le_of_lt bound
        omega
      simp [noGrade,sumAt]
  · have empty : R.surfaceRow A B q u v b s y factor = [] := by
      simp [Reader.surfaceRow,a,r] at ht ⊢
      exact fun e => (ht e).elim
    rw [empty]
    have noGrade : ¬ (z.left = u.src ∧ z.right = v.src ∧ R.grade A B z 0 q = true) := by
      rcases z with ⟨l,k,x⟩
      rintro ⟨rfl,rfl,g⟩
      exact ht (grad.mp g).1
    simp [noGrade,sumAt]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
