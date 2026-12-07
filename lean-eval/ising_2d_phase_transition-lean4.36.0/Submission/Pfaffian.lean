import Mathlib

open scoped BigOperators Matrix

namespace Submission.Pfaffian

variable {R α : Type*} [CommRing R] [LinearOrder α]

/-- The Pfaffian expansion on a finite ordered set of indices.  The sign is
the cofactor sign obtained by pairing the least remaining index with `j`. -/
noncomputable def pfaffianOn (A : Matrix α α R) : Finset α → R
  | s =>
      if hs : s.Nonempty then
        let i := s.min' hs
        ∑ j : ↥(s.erase i),
          (-1 : R) ^ ((s.filter (· < j.1)).card + 1) * A i j.1 *
            pfaffianOn A ((s.erase i).erase j.1)
      else 1
termination_by s => s.card
decreasing_by
  exact (Finset.card_erase_lt_of_mem j.2).trans_le Finset.card_erase_le

@[simp]
theorem pfaffianOn_empty (A : Matrix α α R) : pfaffianOn A ∅ = 1 := by
  rw [pfaffianOn]
  simp

theorem pfaffianOn_eq_sum (A : Matrix α α R) {s : Finset α}
    (hs : s.Nonempty) :
    pfaffianOn A s =
      ∑ j : ↥(s.erase (s.min' hs)),
        (-1 : R) ^ ((s.filter (· < j.1)).card + 1) * A (s.min' hs) j.1 *
          pfaffianOn A ((s.erase (s.min' hs)).erase j.1) := by
  rw [pfaffianOn, dif_pos hs]

@[simp]
theorem pfaffianOn_singleton (A : Matrix α α R) (i : α) :
    pfaffianOn A {i} = 0 := by
  let h : ({i} : Finset α).Nonempty := Finset.singleton_nonempty i
  rw [pfaffianOn_eq_sum A h]
  have hmin : ({i} : Finset α).min' h = i := by simp
  rw [hmin]
  simp

/-- The Pfaffian of a finite matrix, using the ambient linear order. -/
noncomputable def pfaffian [Fintype α] (A : Matrix α α R) : R :=
  pfaffianOn A Finset.univ

end Submission.Pfaffian
