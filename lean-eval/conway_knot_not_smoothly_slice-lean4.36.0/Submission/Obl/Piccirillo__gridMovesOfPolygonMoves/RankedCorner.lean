import Submission.Lib.GridMoveCalculus

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Set Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams

/-- Identification of column and row labels preserving both colored marks. -/
structure MarkEquiv {C R K S : Type*} (D : Incidence C R) (F : Incidence K S) where
  col : C ≃ K
  row : R ≃ S
  mark : ∀ b c, F.markRow b (col c) = row (D.markRow b c)

namespace MarkEquiv

variable {C R K S : Type*} {D : Incidence C R} {F : Incidence K S} (e : MarkEquiv D F)

theorem grid {n : ℕ+} (c : K ≃ Fin n.val) (r : S ≃ Fin n.val) :
    D.grid (e.col.trans c) (e.row.trans r) = F.grid c r := by
  apply eq_of_marks
  · rfl
  intro b
  rw [Incidence.marks_grid,Incidence.marks_grid]
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨e.col i,Prod.ext rfl (congrArg (fun a => (r a).val) (e.mark b i))⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨i,rfl⟩ := e.col.surjective i
    exact ⟨i,Prod.ext rfl (congrArg (fun a => (r a).val) (e.mark b i).symm)⟩

end MarkEquiv

/-- The order on the retained points characterizes the insertion of the
remaining point. This works for any source labeling and independent ranks. -/
theorem insertRank_of_kept_order {A : Type*} {n : ℕ} (r : A ≃ Fin n) (q : Option A ≃ Fin (n+1))
    (keeps : ∀ i j, r i < r j → q (some i)<q (some j)) : insertRank r (q none) = q := by
  classical
  let S := Finset.univ.erase (q none)
  have size : S.card=n := by simp [S,Finset.card_erase_of_mem]
  let f (i : Fin n) := q (some (r.symm i))
  have sm : StrictMono f := fun a b lt => keeps _ _ (by simpa using lt)
  have fm (i : Fin n) : f i ∈ S := by simp [f,S]
  have gm (i : Fin n) : (q none).succAbove i ∈ S := by
    simp [S,Fin.succAbove_ne]
  have agree := (Finset.orderEmbOfFin_unique size gm (Fin.strictMono_succAbove (q none))).trans
    (Finset.orderEmbOfFin_unique size fm sm).symm
  apply Equiv.ext
  rintro (_|i)
  · rfl
  · change (q none).succAbove (r i) = q (some i)
    simpa [f] using congrFun agree (r i)

/-- Two ranks are consecutive in the larger diagram. -/
def consecutiveRanks {n : ℕ} (i j : Fin n) : Prop := i.val+1=j.val ∨ j.val+1=i.val

private theorem adjacent_gap_of_consecutive {A : Type*} {n : ℕ} (r : A ≃ Fin n) (u : Fin (n+1))
    (a : A) (near : consecutiveRanks u (insertRank r u (some a))) :
    u.val = (r a).val ∨ u.val = (r a).val+1 := by
  unfold consecutiveRanks at near
  rw [insertRank_some_val] at near
  unfold skip at near
  split at near <;> omega

/-- A retained ranking, two added labels and a single split determine the
moves whenever one new label is adjacent to its old corner on that axis. -/
theorem moves_of_ranked_corner {C R K S : Type*} [DecidableEq C] (D : Incidence C R)
    (F : Incidence K S) (b : Bool) (a : C) (e : MarkEquiv (D.split b a) F)
    {n m : ℕ+} (c : C ≃ Fin n.val) (r : R ≃ Fin n.val)
    (d : K ≃ Fin m.val) (s : S ≃ Fin m.val)
    (cols : ∀ i j, c i<c j → d (e.col (some i))<d (e.col (some j)))
    (rows : ∀ i j, r i<r j → s (e.row (some i))<s (e.row (some j)))
    (near : consecutiveRanks (d (e.col none)) (d (e.col (some a))) ∨
      consecutiveRanks (s (e.row none)) (s (e.row (some (D.markRow b a))))) :
    Relation.EqvGen Move (D.grid c r) (F.grid d s) := by
  classical
  obtain rfl : n+1=m := by
    let : Fintype C := Fintype.ofEquiv _ c.symm
    have h := Fintype.card_congr (e.col.trans d)
    have base := Fintype.card_congr c
    apply Subtype.ext
    change n.val+1=m.val
    simpa [base] using h
  let u := d (e.col none)
  let v := s (e.row none)
  have hc : insertRank c u = e.col.trans d := insertRank_of_kept_order c (e.col.trans d) cols
  have hr : insertRank r v = e.row.trans s := insertRank_of_kept_order r (e.row.trans s) rows
  rw [← e.grid d s,← hc,← hr]
  rcases near with col | row
  · apply D.split_with_adjacent_column
    apply adjacent_gap_of_consecutive
    erw [hc]
    exact col
  · apply D.split_with_adjacent_row
    apply adjacent_gap_of_consecutive
    erw [hr]
    exact row

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
