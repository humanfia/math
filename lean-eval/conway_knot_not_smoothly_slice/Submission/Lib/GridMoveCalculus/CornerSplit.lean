-- Adapted from: here:o080
import Submission.Lib.GridMoveCalculus.RankedGrid

namespace Submission.Lib.GridMoveCalculus

open Equiv Submission.Lib.RectangularDiagrams

/-- Insert a new label at rank `u`, shifting the old labels past it. -/
def insertRank {A : Type*} {n : ℕ} (r : A ≃ Fin n) (u : Fin (n+1)) :
    Option A ≃ Fin (n+1) :=
  r.optionCongr.trans (finSuccEquiv' u).symm

theorem insertRank_none {A : Type*} {n : ℕ} (r : A ≃ Fin n) (u : Fin (n+1)) :
    insertRank r u none = u := rfl

theorem insertRank_some_val {A : Type*} {n : ℕ} (r : A ≃ Fin n) (u : Fin (n+1)) (a : A) :
    (insertRank r u (some a)).val = skip u.val (r a).val := by
  change (u.succAbove (r a)).val = _
  delta Fin.succAbove skip
  simp only [Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]

/-- The mark equalities for a corner replacement, without adjacency conditions. -/
def CornerMarks (G H : Grid) (b : Bool) (c r u v : ℕ) : Prop :=
  let embed := fun p : ℕ × ℕ => (skip u p.1, skip v p.2)
  H.marks b = insert (u, skip v r) (insert (skip u c, v) (embed '' (G.marks b \ {(c,r)}))) ∧
    H.marks (!b) = insert (u,v) (embed '' G.marks (!b))

namespace Incidence

variable {C R : Type*} (D : Incidence C R) {n : ℕ+}

def ofColors (b : Bool) (p q : C ≃ R) (sep : ∀ c, p c ≠ q c) : Incidence C R :=
  if b then ⟨p, q, sep⟩ else ⟨q, p, fun c => (sep c).symm⟩

theorem mark_ne (b : Bool) (c : C) : D.markRow b c ≠ D.markRow (!b) c := by
  cases b
  · exact (D.separate c).symm
  · exact D.separate c

/-- Split one incidence into a path of three incidences. The new row and
column are labeled `none`. -/
def split [DecidableEq C] (b : Bool) (a : C) : Incidence (Option C) (Option R) :=
  ofColors b ((swap none (some a)).trans (D.markRow b).optionCongr) (D.markRow (!b)).optionCongr
    (by
      intro i
      cases i with
      | none => simp
      | some c =>
        by_cases e : c = a
        · subst c; simp
        · simpa [swap_apply_of_ne_of_ne (Option.some_ne_none c) (mt Option.some.inj e)]
            using D.mark_ne b c)

theorem mark_split [DecidableEq C] (b : Bool) (a : C) :
    (D.split b a).markRow b = (swap none (some a)).trans (D.markRow b).optionCongr := by
  cases b <;> rfl

theorem mark_split_other [DecidableEq C] (b : Bool) (a : C) :
    (D.split b a).markRow (!b) = (D.markRow (!b)).optionCongr := by
  cases b <;> rfl

private theorem split_range {A P Q : Type*} (a : A) (f : A → P) (g : Option A → Q)
    (e : P → Q) (hf : Function.Injective f) (hg : ∀ i ≠ a, g (some i) = e (f i)) :
    Set.range g = insert (g none) (insert (g (some a)) (e '' (Set.range f \ {f a}))) := by
  ext p
  constructor
  · rintro ⟨_ | i, rfl⟩
    · exact .inl rfl
    by_cases h : i = a
    · exact .inr (.inl (h ▸ rfl))
    · exact .inr (.inr ⟨f i, ⟨⟨i, rfl⟩, fun eq => h (hf eq)⟩, (hg i h).symm⟩)
  · rintro (rfl | rfl | ⟨_, ⟨⟨i, rfl⟩, h⟩, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some a, rfl⟩
    · exact ⟨some i, hg i (fun eq => h (eq ▸ rfl))⟩

private theorem unsplit_range {A P Q : Type*} (f : A → P) (g : Option A → Q)
    (e : P → Q) (hg : ∀ i, g (some i) = e (f i)) :
    Set.range g = insert (g none) (e '' Set.range f) := by
  ext p
  constructor
  · rintro ⟨_ | i, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨f i, ⟨i,rfl⟩, (hg i).symm⟩
  · rintro (rfl | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some i, hg i⟩

theorem split_marks [DecidableEq C] (b : Bool) (a : C)
    (c : C ≃ Fin n.val) (r : R ≃ Fin n.val) (u v : Fin (n.val+1)) :
    CornerMarks (D.grid c r)
      ((D.split b a).grid (n := n+1) (insertRank c u) (insertRank r v))
      b (c a).val (r (D.markRow b a)).val u.val v.val := by
  let f (b : Bool) (i : C) := ((c i).val, (r (D.markRow b i)).val)
  let g (s : Bool) (i : Option C) :=
    ((insertRank c u i).val, (insertRank r v ((D.split b a).markRow s i)).val)
  let e (p : ℕ × ℕ) := (skip u.val p.1, skip v.val p.2)
  have hmark (s : Bool) : (D.grid c r).marks s = Set.range (f s) := D.marks_grid ..
  have hnew (s : Bool) : ((D.split b a).grid (n := n+1) (insertRank c u)
      (insertRank r v)).marks s = Set.range (g s) := (D.split b a).marks_grid ..
  constructor
  · rw [hmark, hnew, split_range a (f b) (g b) e]
    · simp only [g, mark_split, trans_apply, swap_apply_left, swap_apply_right,
        optionCongr_apply, Option.map_none, Option.map_some, insertRank_none, insertRank_some_val]
      rfl
    · exact fun i j eq => c.injective (Fin.ext (congrArg Prod.fst eq))
    · intro i hi
      simp [g, f, e, mark_split, swap_apply_of_ne_of_ne (Option.some_ne_none i)
        (mt Option.some.inj hi), insertRank_some_val]
  · rw [hmark, hnew, unsplit_range (f (!b)) (g (!b)) e]
    · simp [g, e, insertRank_none, mark_split_other]
    · intro i
      simp [g, f, e, mark_split_other, insertRank_some_val]

/-- Inserting adjacent levels in both axes realizes the frozen corner stabilization. -/
theorem split_stabilizes [DecidableEq C] (b : Bool) (a : C)
    (c : C ≃ Fin n.val) (r : R ≃ Fin n.val) (u v : Fin (n.val+1))
    (hu : u.val = (c a).val ∨ u.val = (c a).val+1)
    (hv : v.val = (r (D.markRow b a)).val ∨ v.val = (r (D.markRow b a)).val+1) :
    Stabilizes (D.grid c r)
      ((D.split b a).grid (n := n+1) (insertRank c u) (insertRank r v)) := by
  refine ⟨rfl, b, (c a).val, (r (D.markRow b a)).val, u.val, v.val, ?_, hu, hv,
    D.split_marks b a c r u v⟩
  rw [D.marks_grid]
  exact ⟨a,rfl⟩

end Incidence

end Submission.Lib.GridMoveCalculus

namespace Submission.Lib.GridMoveCalculus

open Equiv Submission.Lib.RectangularDiagrams

variable {C R : Type*} {n : ℕ+}

private theorem rank_insert_swap [DecidableEq C] (c : C ≃ Fin n.val) (a : C) :
    (swap none (some a)).trans (insertRank c (c a).castSucc) = insertRank c (c a).succ := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  cases i with
  | none =>
    simp [insertRank_some_val, insertRank_none, skip]
  | some i =>
    by_cases hi : i = a
    · subst i
      simp [insertRank_some_val, insertRank_none, skip]
    · have ne : (c i).val ≠ (c a).val := fun e => hi (c.injective (Fin.ext e))
      simp only [trans_apply, swap_apply_of_ne_of_ne (Option.some_ne_none i) (mt Option.some.inj hi),
        insertRank_some_val, Fin.val_succ, Fin.val_castSucc, skip]
      split <;> split <;> omega

namespace Incidence

variable (D : Incidence C R)

/-- Change only the names of the columns. -/
def pullColumns {A : Type*} (f : A ≃ C) : Incidence A R :=
  ⟨f.trans D.x, f.trans D.o, fun i => D.separate (f i)⟩

theorem grid_pullColumns {A : Type*} (f : A ≃ C) (c : C ≃ Fin n.val) (r : R ≃ Fin n.val) :
    (D.pullColumns f).grid (f.trans c) r = D.grid c r := by
  delta grid pullColumns
  congr 1 <;> apply Equiv.ext <;> intro i <;> simp

private theorem flip_split [DecidableEq C] (b : Bool) (a : C) :
    (D.split b a).pullColumns (swap none (some a)) = D.split (!b) a := by
  cases b <;> delta split ofColors pullColumns
  all_goals
    dsimp
    congr 1
    apply Equiv.ext
    intro i
    simp

/-- In a split column the two consecutive ranks can exchange which one is
called the original column, by switching the color of the split. -/
theorem split_flip_grid [DecidableEq C] (b : Bool) (a : C) (c : C ≃ Fin n.val)
    (r : Option R ≃ Fin (n.val+1)) :
    (D.split b a).grid (n := n+1) (insertRank c (c a).castSucc) r =
      (D.split (!b) a).grid (n := n+1) (insertRank c (c a).succ) r := by
  erw [← rank_insert_swap (n := n) c a, ← D.flip_split]
  exact ((D.split b a).grid_pullColumns (n := n+1) ..).symm

private theorem noninterleaved_of_short {a b c d : ℕ}
    (h : a+1 = b ∨ b+1 = a) (ha : a ≠ c ∧ a ≠ d) (hb : b ≠ c ∧ b ≠ d) :
    noninterleaved a b c d := by
  delta noninterleaved
  omega

private theorem noninterleaved_symm {a b c d : ℕ} (h : noninterleaved a b c d) :
    noninterleaved c d a b := by delta noninterleaved at *; tauto

/-- The new row is a unit interval in the column order. Every old row except
the two incident rows is compatible with it. -/
private theorem compatible_short [DecidableEq C] (b : Bool) (a : C) (c : C ≃ Fin n.val)
    (u : Fin (n.val+1)) (hu : u.val = (c a).val ∨ u.val = (c a).val+1) (z : R)
    (hz : z ≠ D.markRow b a) (hz' : z ≠ D.markRow (!b) a) :
    (D.split b a).transpose.compatible (n := n+1) (insertRank c u) none (some z) := by
  let s := insertRank c u
  have short : (s none).val + 1 = (s (some a)).val ∨
      (s (some a)).val + 1 = (s none).val := by
    simp only [s, insertRank_none, insertRank_some_val, skip]
    split <;> omega
  have o (e : C ≃ R) (he : z ≠ e a) : e.symm z ≠ a := fun h =>
    he ((e.apply_symm_apply z).symm.trans (congrArg e h))
  have nx (e : C ≃ R) : (s none).val ≠ (s (some (e.symm z))).val := by
    intro h
    exact (Option.some_ne_none _).symm (s.injective (Fin.ext h))
  have na (e : C ≃ R) (he : z ≠ e a) : (s (some a)).val ≠ (s (some (e.symm z))).val := by
    intro h
    exact o e he (Option.some.inj (s.injective (Fin.ext h))).symm
  cases b
  · change z ≠ D.o a at hz
    change z ≠ D.x a at hz'
    change noninterleaved _ _ _ _
    simp [split, ofColors, ← optionCongr_symm, transpose, markRow,
      swap_apply_of_ne_of_ne (Option.some_ne_none _) (mt Option.some.inj (o D.o hz))]
    exact noninterleaved_of_short short ⟨nx D.x, nx D.o⟩ ⟨na D.x hz', na D.o hz⟩
  · change z ≠ D.x a at hz
    change z ≠ D.o a at hz'
    change noninterleaved _ _ _ _
    simp [split, ofColors, ← optionCongr_symm, transpose, markRow,
      swap_apply_of_ne_of_ne (Option.some_ne_none _) (mt Option.some.inj (o D.x hz))]
    exact noninterleaved_of_short short.symm ⟨na D.x hz, na D.o hz'⟩ ⟨nx D.x, nx D.o⟩

private theorem some_lt_none {A : Type*} (r : A ≃ Fin n.val) (v : Fin (n.val+1)) (y : A) :
    insertRank r v (some y) < insertRank r v none ↔ (r y).val < v.val := by
  change (insertRank r v (some y)).val < v.val ↔ _
  rw [insertRank_some_val]
  delta skip
  split <;> omega

private theorem none_lt_some {A : Type*} (r : A ≃ Fin n.val) (v : Fin (n.val+1)) (y : A) :
    insertRank r v none < insertRank r v (some y) ↔ v.val ≤ (r y).val := by
  change v.val < (insertRank r v (some y)).val ↔ _
  rw [insertRank_some_val]
  delta skip
  split <;> omega

private theorem move_short_row [DecidableEq C] (b : Bool) (a : C)
    (c : C ≃ Fin n.val) (r : R ≃ Fin n.val) (u v w : Fin (n.val+1))
    (hu : u.val = (c a).val ∨ u.val = (c a).val+1)
    (fixed : ∀ s, (r (D.markRow s a)).val < v.val ↔ (r (D.markRow s a)).val < w.val) :
    Relation.EqvGen Move
      ((D.split b a).grid (n := n+1) (insertRank c u) (insertRank r v))
      ((D.split b a).grid (n := n+1) (insertRank c u) (insertRank r w)) := by
  apply (D.split b a).reorder_rows
  rintro (_ | y) (_ | z) h k
  · exact (lt_irrefl _ h).elim
  · have hz := (none_lt_some _ _ _).mp h
    have hz' := (some_lt_none _ _ _).mp k
    exact D.compatible_short b a c u hu z
      (by rintro rfl; exact hz.not_gt ((fixed b).mpr hz'))
      (by rintro rfl; exact hz.not_gt ((fixed (!b)).mpr hz'))
  · have hy := (some_lt_none _ _ _).mp h
    have hy' := (none_lt_some _ _ _).mp k
    apply noninterleaved_symm (D.compatible_short b a c u hu y _ _)
    · rintro rfl; exact hy'.not_gt ((fixed b).mp hy)
    · rintro rfl; exact hy'.not_gt ((fixed (!b)).mp hy)
  · change v.succAbove (r y) < v.succAbove (r z) at h
    change w.succAbove (r z) < w.succAbove (r y) at k
    exact (lt_asymm ((Fin.strictMono_succAbove v).lt_iff_lt.mp h)
      ((Fin.strictMono_succAbove w).lt_iff_lt.mp k)).elim

/-- Every gap in a linearly ordered pair abuts at least one of the two marked
levels. Move within the gap to a rank immediately before or after that level. -/
private theorem gap_end {m : ℕ} (a b : Fin m) (v : Fin (m+1)) :
    ∃ w : Fin (m+1),
      ((w.val = a.val ∨ w.val = a.val+1) ∨ (w.val = b.val ∨ w.val = b.val+1)) ∧
      (a.val < w.val ↔ a.val < v.val) ∧ (b.val < w.val ↔ b.val < v.val) := by
  by_cases av : a.val < v.val <;> by_cases bv : b.val < v.val <;> by_cases ab : a.val < b.val
  all_goals first
    | exact ⟨a.castSucc, .inl (.inl rfl), by simp only [Fin.val_castSucc]; omega⟩
    | exact ⟨a.succ, .inl (.inr rfl), by simp only [Fin.val_succ]; omega⟩
    | exact ⟨b.castSucc, .inr (.inl rfl), by simp only [Fin.val_castSucc]; omega⟩
    | exact ⟨b.succ, .inr (.inr rfl), by simp only [Fin.val_succ]; omega⟩

/-- Split a corner with the new column adjacent to its old column. The new
row can occupy any rank. -/
theorem split_with_adjacent_column [DecidableEq C] (b : Bool) (a : C)
    (c : C ≃ Fin n.val) (r : R ≃ Fin n.val) (u v : Fin (n.val+1))
    (hu : u.val = (c a).val ∨ u.val = (c a).val+1) :
    Relation.EqvGen Move (D.grid c r)
      ((D.split b a).grid (n := n+1) (insertRank c u) (insertRank r v)) := by
  obtain ⟨w, near, hp, hq⟩ := gap_end (r (D.markRow b a)) (r (D.markRow (!b) a)) v
  have fixed (s : Bool) : (r (D.markRow s a)).val < w.val ↔ (r (D.markRow s a)).val < v.val := by
    cases b <;> cases s <;> first | exact hp | exact hq
  apply Relation.EqvGen.trans _ _ _ ?_ (D.move_short_row b a c r u w v hu fixed)
  rcases near with hb | hb
  · exact .rel _ _ (.stabilize (D.split_stabilizes b a c r u w hu hb))
  rcases hu with e | e
  · have eq : u = (c a).castSucc := Fin.ext e
    subst u
    erw [D.split_flip_grid b a c (insertRank r w)]
    exact .rel _ _ (.stabilize (D.split_stabilizes (!b) a c r _ w (.inr rfl) hb))
  · have eq : u = (c a).succ := Fin.ext e
    subst u
    have flip := D.split_flip_grid (!b) a c (insertRank r w)
    simp only [Bool.not_not] at flip
    erw [← flip]
    exact .rel _ _ (.stabilize (D.split_stabilizes (!b) a c r _ w (.inl rfl) hb))

end Incidence

end Submission.Lib.GridMoveCalculus

namespace Submission.Lib.GridMoveCalculus

open Equiv Submission.Lib.RectangularDiagrams Set

private theorem range_inverse {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Set.range (fun r => (r.val, (p.symm r).val)) =
      Prod.swap '' Set.range (fun c => (c.val, (p c).val)) := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_, ⟨p.symm i,rfl⟩, by simp⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨p i, by simp⟩

theorem marks_transpose (G : Grid) (b : Bool) :
    G.transpose.marks b = Prod.swap '' G.marks b := by
  cases b
  · exact range_inverse G.oRow
  · exact range_inverse G.xRow

private theorem transpose_stabilizes {G H : Grid} (h : Stabilizes G H) :
    Stabilizes G.transpose H.transpose := by
  obtain ⟨sz, b, c, r, u, v, hit, hu, hv, changeMark, other⟩ := h
  refine ⟨sz, b, r, c, v, u, ?_, hv, hu, ?_, ?_⟩
  · rw [marks_transpose]
    exact ⟨(c,r),hit,rfl⟩
  · rw [marks_transpose, marks_transpose, changeMark]
    simp only [Set.image_insert_eq, Prod.swap_prod_mk, Set.image_image]
    rw [Set.insert_comm]
    congr 1
    congr 1
    ext p
    constructor
    · rintro ⟨x, ⟨hx,hne⟩, rfl⟩
      exact ⟨x.swap, ⟨⟨x,hx,rfl⟩, fun he => hne (congrArg Prod.swap he)⟩, rfl⟩
    · rintro ⟨_, ⟨⟨x,hx,rfl⟩,hne⟩, rfl⟩
      exact ⟨x, ⟨hx,fun he => hne (congrArg Prod.swap he)⟩,rfl⟩
  · rw [marks_transpose, marks_transpose, other]
    simp only [Set.image_insert_eq, Prod.swap_prod_mk, Set.image_image]
    rfl

theorem transpose_move {G H : Grid} (h : Move G H) : Move G.transpose H.transpose := by
  cases h with
  | columns h => exact .rows h
  | rows h => exact .columns h
  | stabilize h => exact .stabilize (transpose_stabilizes h)

theorem transpose_moves {G H : Grid} (h : Relation.EqvGen Move G H) :
    Relation.EqvGen Move G.transpose H.transpose := by
  induction h with
  | rel _ _ h => exact .rel _ _ (transpose_move h)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

namespace Incidence

variable {C R : Type*} (D : Incidence C R) {n : ℕ+}

private theorem symm_swap_option [DecidableEq C] [DecidableEq R] (p : C ≃ R) (a : C) :
    ((swap none (some a)).trans p.optionCongr).symm =
      (swap none (some (p a))).trans p.symm.optionCongr := by
  apply Equiv.ext
  rintro (_ | i)
  · simp [← optionCongr_symm]
  by_cases h : i = p a
  · subst i; simp [← optionCongr_symm]
  · have ne := mt p.symm_apply_eq.mp h
    simp [← optionCongr_symm, swap_apply_of_ne_of_ne (Option.some_ne_none _) (mt Option.some.inj ne),
      swap_apply_of_ne_of_ne (Option.some_ne_none i) (mt Option.some.inj h)]

theorem transpose_split [DecidableEq C] [DecidableEq R] (b : Bool) (a : C) :
    (D.split b a).transpose = D.transpose.split b (D.markRow b a) := by
  cases b <;> delta split ofColors transpose markRow
  all_goals
    dsimp
    congr 1
    exact symm_swap_option _ _

/-- The analogous corner split with arbitrary column rank and adjacent row rank. -/
theorem split_with_adjacent_row [DecidableEq C] (b : Bool) (a : C)
    (c : C ≃ Fin n.val) (r : R ≃ Fin n.val) (u v : Fin (n.val+1))
    (hv : v.val = (r (D.markRow b a)).val ∨ v.val = (r (D.markRow b a)).val+1) :
    Relation.EqvGen Move (D.grid c r)
      ((D.split b a).grid (n := n+1) (insertRank c u) (insertRank r v)) := by
  classical
  have h := D.transpose.split_with_adjacent_column b (D.markRow b a) r c v u hv
  erw [← D.transpose_split b a] at h
  exact transpose_moves h

end Incidence

end Submission.Lib.GridMoveCalculus
