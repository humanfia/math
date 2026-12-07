-- Adapted from: here:o080
import Submission.Lib.GridMoveCalculus.CornerSplit

namespace Submission.Lib.GridMoveCalculus

open Equiv Submission.Lib.RectangularDiagrams

namespace Incidence

variable {C R : Type*} (D : Incidence C R) {n : ℕ+}

private theorem fresh_rank {m : ℕ} (s p q : Fin m) (hs : s ≠ p) (ht : s ≠ q) (ne : p ≠ q) :
    ∃ v : Fin (m+1), (v.val = s.val ∨ v.val = s.val+1) ∧
      noninterleaved v.val (skip v.val p.val) (skip v.val s.val) (skip v.val q.val) := by
  have h₁ := Fin.val_ne_iff.mpr hs
  have h₂ := Fin.val_ne_iff.mpr ht
  have h₃ := Fin.val_ne_iff.mpr ne
  by_cases sp : s.val < p.val <;> by_cases sq : s.val < q.val <;> by_cases pq : p.val < q.val
  all_goals first
    | refine ⟨s.castSucc, .inl rfl, ?_⟩
      simp only [Fin.val_castSucc, noninterleaved, skip]
      split_ifs <;> omega
    | refine ⟨s.succ, .inr rfl, ?_⟩
      simp only [Fin.val_succ, noninterleaved, skip]
      split_ifs <;> omega

private theorem compatible_of_colors (row : R ≃ Fin n.val) (a d : C) (b t : Bool)
    (h : noninterleaved (row (D.markRow b a)).val (row (D.markRow (!b) a)).val
      (row (D.markRow t d)).val (row (D.markRow (!t) d)).val) : D.compatible row a d := by
  cases b <;> cases t <;> simpa [markRow, compatible, noninterleaved, min_comm, max_comm] using h

private theorem swap_insert [DecidableEq C] (a d : C) (c : C ≃ Fin n.val) (u : Fin (n.val+1)) :
    (swap (some a) (some d)).trans (insertRank c u) = insertRank ((swap a d).trans c) u := by
  apply Equiv.ext
  rintro (_ | i)
  · simp [insertRank, swap_apply_def]
  · by_cases ha : i = a <;> by_cases hb : i = d <;> simp_all [insertRank, swap_apply_def]

private theorem last_adjacent (c : C ≃ Fin n.val) {a d : C} (next : (c a).val+1 = (c d).val) :
    (insertRank c (Fin.last _) (some a)).val + 1 =
    (insertRank c (Fin.last _) (some d)).val := by
  simpa [insertRank_some_val, skip, (c a).isLt, (c d).isLt] using next

private theorem exchange_through_split [DecidableEq C] (b : Bool) (a d : C)
    (c : C ≃ Fin n.val) (r : R ≃ Fin n.val) (v : Fin (n.val+1))
    (hv : v.val = (r (D.markRow b a)).val ∨ v.val = (r (D.markRow b a)).val+1)
    (path : let u := Fin.last n.val
      let E := D.split b a
      Relation.EqvGen Move (E.grid (n := n+1) (insertRank c u) (insertRank r v))
        (E.grid (n := n+1) ((swap (some a) (some d)).trans (insertRank c u)) (insertRank r v))) :
    Relation.EqvGen Move (D.grid c r) (D.grid ((swap a d).trans c) r) := by
  have pre := D.split_with_adjacent_row b a c r (Fin.last _) v hv
  have post := D.split_with_adjacent_row b a ((swap a d).trans c) r (Fin.last _) v hv
  dsimp only at path
  erw [swap_insert (n := n) a d c] at path
  exact .trans _ _ _ pre (.trans _ _ _ path (.symm _ _ post))

/-- Commuting columns with just one common endpoint. Split that endpoint on
the side making the intervals noninterleaved, commute, and reverse the split. -/
theorem exchange_one_end [DecidableEq C] (b : Bool) (a d : C)
    (c : C ≃ Fin n.val) (r : R ≃ Fin n.val) (next : (c a).val + 1 = (c d).val)
    (hit : D.markRow b a = D.markRow (!b) d) (other : D.markRow (!b) a ≠ D.markRow b d) :
    Relation.EqvGen Move (D.grid c r) (D.grid ((swap a d).trans c) r) := by
  have ne : d ≠ a := by rintro rfl; omega
  let s := D.markRow b a
  let p := D.markRow (!b) a
  let q := D.markRow b d
  have hp : s ≠ p := D.mark_ne b a
  have hq : s ≠ q := fun e => ne.symm ((D.markRow b).injective e)
  obtain ⟨v,hv,test⟩ := fresh_rank (r s) (r p) (r q)
    (r.injective.ne hp) (r.injective.ne hq) (r.injective.ne other)
  apply D.exchange_through_split b a d c r v hv
  apply Relation.EqvGen.rel
  apply Move.columns
  apply (D.split b a).exchange_column
  apply Exchange.adjacent _ _ (last_adjacent c next)
  apply (D.split b a).compatible_of_colors _ _ _ b (!b)
  simp only [Bool.not_not, mark_split, mark_split_other, trans_apply, swap_apply_right,
    swap_apply_of_ne_of_ne (Option.some_ne_none _) (mt Option.some.inj ne), optionCongr_apply,
    Option.map_none, Option.map_some, ← hit]
  change noninterleaved v.val (insertRank r v (some p)).val (insertRank r v (some s)).val
    (insertRank r v (some q)).val
  simpa only [insertRank_some_val] using test

/-- A common endpoint suffices even for the two columns of a rectangular
component. In the latter case a first split separates one pair of endpoints. -/
theorem exchange_shared_end [DecidableEq C] (b : Bool) (a d : C)
    (c : C ≃ Fin n.val) (r : R ≃ Fin n.val) (next : (c a).val + 1 = (c d).val)
    (hit : D.markRow b a = D.markRow (!b) d) :
    Relation.EqvGen Move (D.grid c r) (D.grid ((swap a d).trans c) r) := by
  by_cases other : D.markRow (!b) a = D.markRow b d
  · let v := (r (D.markRow b a)).castSucc
    have ne : d ≠ a := by rintro rfl; omega
    apply D.exchange_through_split b a d c r v (.inl rfl)
    apply (D.split b a).exchange_one_end (!b) _ _ _ _ (last_adjacent c next)
    · simp [mark_split, mark_split_other, other,
        swap_apply_of_ne_of_ne (Option.some_ne_none _) (mt Option.some.inj ne)]
    · simp [mark_split, mark_split_other]
  · exact D.exchange_one_end b a d c r next hit other

/-- Intervals are disjoint or nested, or the columns meet at a common mark level. -/
def weakCompatible (r : R ≃ Fin n.val) (a d : C) : Prop :=
  D.compatible r a d ∨ ∃ b, D.markRow b a = D.markRow (!b) d

theorem reorder_columns_with_ends (c d : C ≃ Fin n.val) (r : R ≃ Fin n.val)
    (ok : ∀ a b, c a < c b → d b < d a → D.weakCompatible r a b) :
    Relation.EqvGen Move (D.grid c r) (D.grid d r) := by
  classical
  have h := exchanges_of_inversions _ c d ok
  clear ok
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
  | rel rank _ e =>
    obtain ⟨a,b,next,good⟩ := e
    rcases good with strict | ⟨color,hit⟩
    · exact .rel _ _ (.columns (D.exchange_column r (.adjacent a b next strict)))
    · exact D.exchange_shared_end color a b rank r next hit

theorem reorder_rows_with_ends (c : C ≃ Fin n.val) (r s : R ≃ Fin n.val)
    (ok : ∀ a b, r a < r b → s b < s a → D.transpose.weakCompatible c a b) :
    Relation.EqvGen Move (D.grid c r) (D.grid c s) :=
  transpose_moves (D.transpose.reorder_columns_with_ends r s c ok)

end Incidence

end Submission.Lib.GridMoveCalculus
