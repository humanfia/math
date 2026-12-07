import Submission.Obl.Piccirillo__braidReadingOfGridMove.CornerRanks

namespace Submission.Obl.Piccirillo__braidReadingOfGridMove.Corner

open Submission.Lib.RectangularDiagrams

/-- Read a consecutive block of columns of a time-indexed word. -/
def readCols (f : ℕ → List ℤ) (s l : ℕ) := (List.ofFn fun i : Fin l => f (s+i.val)).flatten

private theorem read_ext {f g : ℕ → List ℤ} {s t l : ℕ}
    (h : ∀ i < l, f (s+i) = g (t+i)) : readCols f s l = readCols g t l := by
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  exact h i i.isLt

private theorem read_add (f : ℕ → List ℤ) (s l m : ℕ) :
    readCols f s (l+m) = readCols f s l ++ readCols f (s+l) m := by
  unfold readCols
  rw [List.ofFn_add, List.flatten_append]
  simp [Nat.add_assoc]

private theorem read_head (f : ℕ → List ℤ) (s l : ℕ) :
    readCols f s (l+1) = f s ++ readCols f (s+1) l := by
  unfold readCols
  rw [List.ofFn_succ, List.flatten_cons]
  simp [Nat.add_left_comm, Nat.add_comm]

private theorem read_at (f : ℕ → List ℤ) (m i : ℕ) (hi : i < m) :
    readCols f 0 m = readCols f 0 i ++ (f i ++ readCols f (i+1) (m-(i+1))) := by
  have e := read_add f 0 i ((m-(i+1))+1)
  rw [show i+((m-(i+1))+1) = m by omega, Nat.zero_add, read_head] at e
  exact e

def colWord (G : Grid) (j : ℕ) : List ℤ :=
  if h : j < G.size.val then G.columnWord ⟨j,h⟩ else []

theorem colWord_slot (G : Grid) (c : G.Slot) : colWord G c.val = G.columnWord c :=
  dite_eq_left c.isLt

theorem diagram_read (G : Grid) : G.diagram.word = readCols (colWord G) 0 G.size.val := by
  simp [Grid.diagram, readCols, List.flatMap_def, List.ofFn_eq_map, colWord]

variable {G H : Grid} (D : Data G H)

def Data.readOld (j : ℕ) := colWord H (skip D.u j)

theorem Data.read_emb (c : G.Slot) : D.readOld c.val = H.columnWord (D.col c) := by
  exact dite_eq_left (D.col c).isLt

theorem Data.trim : H.diagram.word = readCols D.readOld 0 G.size.val := by
  rw [diagram_read, read_at _ _ _ D.bound, colWord, dite_eq_left D.bound,D.extra_empty,List.nil_append]
  have e := read_add D.readOld 0 D.u (G.size.val-D.u)
  have size := D.size
  have ubd := D.bound
  rw [Nat.add_sub_of_le (by omega), Nat.zero_add] at e
  rw [e]
  apply congrArg₂ (· ++ ·)
  · exact read_ext (fun i hi => by simp [Data.readOld,skip,hi])
  · rw [show H.size.val - (D.u+1) = G.size.val - D.u by omega]
    exact read_ext (fun i _ => by simp [Data.readOld,skip,show ¬ D.u+i < D.u by omega, Nat.add_right_comm])

private theorem grow_right (n p : ℕ) (h : p ≤ n) :
    Grid.underpass p (n+1) = Grid.underpass p n ++ [-(n : ℤ)] := by
  simp only [Grid.underpass,ite_eq_left h,ite_eq_left (h.trans (Nat.le_succ n))]
  rw [show n+1-p = (n-p)+1 by omega,List.range'_1_concat]
  simp [Nat.add_sub_of_le h]

private theorem grow_left (n q : ℕ) (h : q ≤ n) :
    Grid.underpass (n+1) q = (n : ℤ) :: Grid.underpass n q := by
  unfold Grid.underpass
  rw [ite_eq_right (by omega : ¬ n+1 ≤ q), show n+1-q = (n-q)+1 by omega,List.range'_1_concat]
  by_cases eq : n=q
  · subst q; simp
  · simp [show ¬ n ≤ q by omega, List.reverse_append, Nat.add_sub_of_le h]

theorem Data.columns_same (h : H.index = G.index) (c : G.Slot) :
    H.columnWord (D.col c) = G.columnWord c := by
  unfold Grid.columnWord
  have rank (d : Bool) := D.rank_emb c d
  simp only [h,Nat.ne_add_one,and_false,↓reduceIte,Nat.add_zero] at rank
  exact congrArg₂ Grid.underpass (rank false) (rank true)

def splitLetter (n : ℕ) (a b : List ℤ) := ∃ p q : List ℤ, ∃ g : ℤ,
  g.natAbs = n ∧ a = p ++ q ∧ b = p ++ g :: q

private theorem read_insert (f g : ℕ → List ℤ) (n m i : ℕ) (hi : i < m)
    (same : ∀ j < m, j ≠ i → g j = f j) (at_i : splitLetter n (f i) (g i)) :
    splitLetter n (readCols f 0 m) (readCols g 0 m) := by
  obtain ⟨p,q,z,hz,hf,hg⟩ := at_i
  have ep : readCols g 0 i = readCols f 0 i :=
    read_ext (fun j hj => same _ (by omega) (by omega))
  have es : readCols g (i+1) (m-(i+1)) = readCols f (i+1) (m-(i+1)) :=
    read_ext (fun j hj => same _ (by omega) (by omega))
  refine ⟨readCols f 0 i ++ p, q ++ readCols f (i+1) (m-(i+1)),z,hz,?_,?_⟩
  · rw [read_at f m i hi,hf]; simp [List.append_assoc]
  · rw [read_at g m i hi,hg,ep,es]; simp [List.append_assoc]

include D in
theorem Data.columns_insert (hi : H.index = G.index+1) :
    splitLetter G.index G.diagram.word H.diagram.word := by
  obtain ⟨d,hd,hn⟩ : ∃ d : Bool, D.high d = D.r+1 ∧ D.high (!d) ≠ D.r+1 := by
    rcases D.pair with ⟨hx,ho⟩ | ⟨ho,hx⟩
    · exact ⟨false,ho,by simp [hx]⟩
    · exact ⟨true,hx,by simp [ho]⟩
  let t : G.Slot := ⟨D.r,by have := D.top; omega⟩
  let i := (row G d).symm t
  have pos (c : G.Slot) : (row G d c).val = D.r ↔ c = i :=
    ⟨fun e => (row G d).eq_symm_apply.mpr (Fin.ext e),
      fun e => e ▸ congrArg Fin.val ((row G d).apply_symm_apply t)⟩
  have old (c : G.Slot) : H.rank (D.col c) (row H (!d) (D.col c)) = G.rank c (row G (!d) c) := by
    rw [D.rank_emb,ite_eq_right (by tauto),Nat.add_zero]
  have done (c : G.Slot) (h : c ≠ i) : H.columnWord (D.col c) = G.columnWord c := by
    have hr := D.rank_emb c d
    rw [ite_eq_right (by have hh := (pos c).not.mpr h; tauto),Nat.add_zero] at hr
    have ho := old c
    cases d
    · exact congrArg₂ Grid.underpass hr ho
    · exact congrArg₂ Grid.underpass ho hr
  rw [diagram_read,D.trim]
  refine read_insert _ _ _ _ i.val i.isLt ?_ ?_
  · intro j hj ne
    let c : G.Slot := ⟨j,hj⟩
    exact (D.read_emb c).trans ((done c (fun e => ne (congrArg Fin.val e))).trans
      (colWord_slot G c).symm)
  · have eqr := (pos i).mpr rfl
    have ri := D.rank_emb i d
    rw [ite_eq_left ⟨eqr,hd,hi⟩,D.old_top_rank i d eqr] at ri
    have oi := D.old_top_rank i d eqr
    have ro := old i
    have old_read : colWord G i.val = G.columnWord i := dite_eq_left i.isLt
    rw [D.read_emb i,old_read]
    cases d
    · change H.rank (D.col i) (H.oRow (D.col i)) = G.index+1 at ri
      change H.rank (D.col i) (H.xRow (D.col i)) = G.rank i (G.xRow i) at ro
      change G.rank i (G.oRow i) = G.index at oi
      refine ⟨[],G.columnWord i,G.index,rfl,rfl,?_⟩
      simp only [Grid.columnWord,ri,ro,oi,List.nil_append]
      exact grow_left _ _ (G.rank_le ..)
    · change H.rank (D.col i) (H.xRow (D.col i)) = G.index+1 at ri
      change H.rank (D.col i) (H.oRow (D.col i)) = G.rank i (G.oRow i) at ro
      change G.rank i (G.xRow i) = G.index at oi
      refine ⟨G.columnWord i,[],-(G.index : ℤ),by simp,by simp,?_⟩
      simp only [Grid.columnWord,ri,ro,oi]
      exact grow_right _ _ (G.rank_le ..)

include D in
theorem Data.result : G.diagram = H.diagram ∨
    (H.index = G.index+1 ∧ splitLetter G.index G.diagram.word H.diagram.word) := by
  rcases D.index_cases with hi | hi
  · left
    have hw : H.diagram.word = G.diagram.word := by
      rw [D.trim,diagram_read]
      apply read_ext
      intro j hj
      let c : G.Slot := ⟨j,hj⟩
      rw [Nat.zero_add]
      exact (D.read_emb c).trans ((D.columns_same hi c).trans (colWord_slot G c).symm)
    exact congrArg₂ Submission.Lib.RibbonPresentation.Diagram.mk hi.symm hw.symm
  · exact Or.inr ⟨hi,D.columns_insert hi⟩

end Submission.Obl.Piccirillo__braidReadingOfGridMove.Corner
