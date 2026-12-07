import Submission.Lib.LeeMovieRank

namespace Submission.Obl.Piccirillo__leeRankCrossingSmoothing

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank

variable {d : Diagram}

/-- Delete the crossing at position j. Its two levels become a single level in
the diagram of the oriented smoothing. -/
def eraseCrossing (d : Diagram) (j : Crossing d) : Diagram :=
  ⟨d.strands, d.word.eraseIdx j.val⟩

theorem erase_length (j : Crossing d) :
    (eraseCrossing d j).word.length = d.word.length - 1 :=
  List.length_eraseIdx_of_lt j.isLt

private def nextIx (n k : ℕ) : ℕ := if k + 1 < n then k + 1 else 0

private def upIx (j k : ℕ) : ℕ := if k < j then k else k + 1

private def downIx (n j k : ℕ) : ℕ :=
  if k < j then k else if j < k then k - 1 else if j + 1 < n then j else 0

def nextRow (d : Diagram) (k : Crossing d) : Crossing d :=
  ⟨nextLevel k, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

private theorem nextRow_val (k : Crossing d) : (nextRow d k).val = nextIx d.word.length k.val := by
  change (k.val + 1) % d.word.length = _
  by_cases h : k.val + 1 < d.word.length
  · simp [nextIx, h, Nat.mod_eq_of_lt h]
  · have he : k.val + 1 = d.word.length := by have := k.isLt; omega
    simp [nextIx, he]

def keepRow (j : Crossing d) (k : Crossing (eraseCrossing d j)) : Crossing d :=
  ⟨upIx j.val k.val, by
    have hk := k.isLt
    have := erase_length j
    have := j.isLt
    unfold upIx
    split <;> omega⟩

def collapseRow (j : Crossing d) (h : 1 < d.word.length) (k : Crossing d) :
    Crossing (eraseCrossing d j) :=
  ⟨downIx d.word.length j.val k.val, by
    rw [erase_length]
    have := j.isLt
    have := k.isLt
    unfold downIx
    split_ifs <;> omega⟩

theorem keep_ne (j : Crossing d) (k : Crossing (eraseCrossing d j)) : keepRow j k ≠ j := by
  intro he
  have hh := Fin.val_eq_of_eq he
  change upIx j.val k.val = j.val at hh
  unfold upIx at hh
  split at hh <;> omega

theorem collapse_keep (j : Crossing d) (h : 1 < d.word.length) (k : Crossing (eraseCrossing d j)) :
    collapseRow j h (keepRow j k) = k := by
  apply Fin.ext
  change downIx _ _ (upIx _ _) = _
  unfold downIx upIx
  split_ifs <;> omega

theorem keep_collapse (j : Crossing d) (h : 1 < d.word.length) (k : Crossing d) :
    keepRow j (collapseRow j h k) = if k = j then nextRow d k else k := by
  apply Fin.ext
  by_cases he : k = j
  · subst k
    rw [ite_eq_left rfl, nextRow_val]
    change upIx _ (downIx _ _ _) = nextIx _ _
    unfold upIx downIx nextIx
    split_ifs <;> omega
  · rw [ite_eq_right he]
    change upIx _ (downIx _ _ _) = _
    have hn : k.val ≠ j.val := fun he' => he (Fin.ext he')
    unfold upIx downIx
    split_ifs <;> omega

theorem collapse_next (j : Crossing d) (h : 1 < d.word.length) (k : Crossing d) :
    collapseRow j h (nextRow d k) =
      if k = j then collapseRow j h k else nextRow _ (collapseRow j h k) := by
  apply Fin.ext
  have hk := k.isLt
  have hj := j.isLt
  by_cases he : k = j
  · subst k
    rw [ite_eq_left rfl]
    change downIx _ _ (nextRow d j).val = downIx _ _ _
    rw [nextRow_val]
    unfold downIx nextIx
    split_ifs <;> omega
  · rw [ite_eq_right he, nextRow_val]
    change downIx d.word.length j.val (nextRow d k).val =
      nextIx (eraseCrossing d j).word.length (downIx d.word.length j.val k.val)
    rw [nextRow_val, erase_length]
    have hn : k.val ≠ j.val := fun he' => he (Fin.ext he')
    unfold downIx nextIx
    split_ifs <;> omega

theorem keep_letter (j : Crossing d) (k : Crossing (eraseCrossing d j)) :
    d.word[keepRow j k] = (eraseCrossing d j).word[k] := by
  change d.word[upIx j.val k.val]'(keepRow j k).isLt = (d.word.eraseIdx j.val)[k.val]
  rw [List.getElem_eraseIdx]
  by_cases he : k.val < j.val <;> simp [upIx, he]

theorem keep_oriented (j : Crossing d) (k : Crossing (eraseCrossing d j)) :
    oriented d (keepRow j k) = oriented (eraseCrossing d j) k := by
  simp only [oriented, keep_letter]

theorem keep_atCrossing (j : Crossing d) (k : Crossing (eraseCrossing d j)) (i : Fin d.strands) :
    atCrossing (keepRow j k) i ↔
      atCrossing (d := eraseCrossing d j) k i := by
  simp only [atCrossing, keep_letter]

def restrictResolution {j : Crossing d} (s : Resolution d) : Resolution (eraseCrossing d j) :=
  fun k => s (keepRow j k)

def insertResolution (j : Crossing d) (h : 1 < d.word.length) (r : Bool)
    (t : Resolution (eraseCrossing d j)) : Resolution d :=
  fun k => if k = j then r else t (collapseRow j h k)

theorem restrict_insert (j : Crossing d) (h : 1 < d.word.length) (r : Bool)
    (t : Resolution (eraseCrossing d j)) :
    restrictResolution (j := j) (insertResolution j h r t) = t := by
  funext k
  simp [restrictResolution, insertResolution, keep_ne, collapse_keep]

theorem insert_restrict (j : Crossing d) (h : 1 < d.word.length) (s : Resolution d) :
    insertResolution j h (s j) (restrictResolution s) = s := by
  funext k
  by_cases he : k = j <;> simp [he, insertResolution, restrictResolution, keep_collapse]

/-- Descent from the nodes to circles is specified at each crossing by the two
vertical equalities (or the two horizontal equalities) and the unused strands. -/
def RowRelations {A : Type*} {d : Diagram} (s : Resolution d) (f : Node d → A) (k : Crossing d) :
    Prop :=
  (∀ i, s k = oriented d k ∨ ¬ atCrossing k i → f (k, i) = f (nextRow d k, i)) ∧
  (s k ≠ oriented d k → ∀ l r : Fin d.strands,
    l.val + 1 = d.word[k].natAbs → r.val = d.word[k].natAbs →
    f (k, l) = f (k, r) ∧ f (nextRow d k, l) = f (nextRow d k, r))

theorem relations_iff {A : Type*} {s : Resolution d} (f : Node d → A) :
    (∀ p q, joined s p q → f p = f q) ↔ ∀ k, RowRelations s f k := by
  constructor
  · intro H k
    constructor
    · intro i hi
      exact H _ _ ⟨k, Or.inl ⟨rfl, rfl, rfl, hi⟩⟩
    · intro hv l r hl hr
      exact ⟨H _ _ ⟨k, Or.inr ⟨hv, hl, hr, Or.inl ⟨rfl, rfl⟩⟩⟩,
        H _ _ ⟨k, Or.inr ⟨hv, hl, hr, Or.inr ⟨rfl, rfl⟩⟩⟩⟩
  · rintro H ⟨k₁, l⟩ ⟨k₂, r⟩ ⟨k, hd⟩
    rcases hd with ⟨hk₁, hk₂, he, hv⟩ | ⟨hv, hl, hr, hpos⟩
    · change k₁ = k at hk₁
      change k₂.val = (nextRow d k).val at hk₂
      change l = r at he
      subst k₁ r
      rw [Fin.ext hk₂]
      exact (H k).1 _ hv
    · rcases hpos with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · change k₁ = k at h₁
        change k₂ = k at h₂
        subst k₁ k₂
        exact ((H k).2 hv l r hl hr).1
      · change k₁.val = (nextRow d k).val at h₁
        change k₂.val = (nextRow d k).val at h₂
        rw [Fin.ext h₁, Fin.ext h₂]
        exact ((H k).2 hv l r hl hr).2

def keepNode (j : Crossing d) (p : Node (eraseCrossing d j)) : Node d :=
  (keepRow j p.1, p.2)

def collapseNode (j : Crossing d) (h : 1 < d.word.length) (p : Node d) :
    Node (eraseCrossing d j) := (collapseRow j h p.1, p.2)

theorem collapse_keep_node (j : Crossing d) (h : 1 < d.word.length) (p : Node (eraseCrossing d j)) :
    collapseNode j h (keepNode j p) = p := by
  cases p
  simp [collapseNode, keepNode, collapse_keep]

private theorem keep_collapse_value {A : Type*} {s : Resolution d} {f : Node d → A}
    {j : Crossing d} (h : 1 < d.word.length) (hv : s j = oriented d j)
    (hf : ∀ k, RowRelations s f k) (k : Crossing d) (i : Fin d.strands) :
    f (keepRow j (collapseRow j h k), i) = f (k, i) := by
  rw [keep_collapse]
  split_ifs with he
  · subst k
    exact ((hf j).1 i (Or.inl hv)).symm
  · rfl

private theorem keep_next_value {A : Type*} {s : Resolution d} {f : Node d → A}
    {j : Crossing d} (h : 1 < d.word.length) (hv : s j = oriented d j)
    (hf : ∀ k, RowRelations s f k) (k : Crossing (eraseCrossing d j)) (i : Fin d.strands) :
    f (keepRow j (nextRow _ k), i) = f (nextRow d (keepRow j k), i) := by
  have hh : collapseRow j h (nextRow d (keepRow j k)) = nextRow _ k := by
    rw [collapse_next, ite_eq_right (keep_ne j k), collapse_keep]
  rw [← hh]
  exact keep_collapse_value h hv hf _ _

private theorem relations_keep {A : Type*} {s : Resolution d} {f : Node d → A}
    {j : Crossing d} (h : 1 < d.word.length) (hv : s j = oriented d j)
    (hf : ∀ k, RowRelations s f k) :
    ∀ k, RowRelations (restrictResolution (j := j) s) (f ∘ keepNode j) k := by
  intro k
  constructor
  · intro i hi
    change f (keepRow j k, i) = f (keepRow j (nextRow _ k), i)
    apply Eq.trans _ (keep_next_value h hv hf k i).symm
    apply (hf (keepRow j k)).1
    rcases hi with h₁ | h₂
    · exact Or.inl (h₁.trans (keep_oriented j k).symm)
    · exact Or.inr ((keep_atCrossing j k i).not.mpr h₂)
  · intro hn l r hl hr
    have hnv : s (keepRow j k) ≠ oriented d (keepRow j k) := by
      simpa only [keep_oriented, restrictResolution] using hn
    have hh := (hf (keepRow j k)).2 hnv l r (hl.trans (congrArg Int.natAbs (keep_letter j k).symm))
      (hr.trans (congrArg Int.natAbs (keep_letter j k).symm))
    change f (keepRow j k, l) = f (keepRow j k, r) ∧
      f (keepRow j (nextRow _ k), l) = f (keepRow j (nextRow _ k), r)
    exact ⟨hh.1, (keep_next_value h hv hf k l).trans (hh.2.trans (keep_next_value h hv hf k r).symm)⟩

private theorem relations_collapse {A : Type*} {s : Resolution d} {j : Crossing d}
    {f : Node (eraseCrossing d j) → A} (h : 1 < d.word.length) (hv : s j = oriented d j)
    (hf : ∀ k, RowRelations (restrictResolution s) f k) :
    ∀ k, RowRelations s (f ∘ collapseNode j h) k := by
  intro k
  by_cases he : k = j
  · subst k
    constructor
    · intro i _
      change f (collapseRow j h j, i) = f (collapseRow j h (nextRow d j), i)
      rw [collapse_next, ite_eq_left rfl]
    · exact fun hn => (hn hv).elim
  · let u := collapseRow j h k
    have hu : keepRow j u = k := (keep_collapse j h k).trans (ite_eq_right he)
    have hword : d.word[k] = (eraseCrossing d j).word[u] :=
      (congrArg (fun k : Crossing d => d.word[k]) hu.symm).trans (keep_letter j u)
    have ho : oriented d k = oriented _ u :=
      (congrArg (oriented d) hu.symm).trans (keep_oriented j u)
    have ha (i : Fin d.strands) : atCrossing k i ↔ atCrossing (d := eraseCrossing d j) u i :=
      (congrArg (fun k : Crossing d => atCrossing k i) hu.symm).to_iff.trans (keep_atCrossing j u i)
    have hs : s k = restrictResolution s u := (congrArg s hu).symm
    have hnext : collapseRow j h (nextRow d k) = nextRow _ u :=
      (collapse_next j h k).trans (ite_eq_right he)
    constructor
    · intro i hi
      change f (u, i) = f (collapseRow j h (nextRow d k), i)
      rw [hnext]
      exact (hf u).1 i (by simpa only [hs, ho, ha] using hi)
    · intro hn l r hl hr
      change f (u, l) = f (u, r) ∧ f (collapseRow j h (nextRow d k), l) =
        f (collapseRow j h (nextRow d k), r)
      rw [hnext]
      exact (hf u).2 (by simpa only [hs, ho] using hn) l r
        (hl.trans (congrArg Int.natAbs hword)) (hr.trans (congrArg Int.natAbs hword))

private theorem circle_rows {s : Resolution d} : ∀ k, RowRelations s (circleOf s) k :=
  (relations_iff (circleOf s)).mp fun _ _ h => Quot.sound h

/-- Identifying the two levels across a vertical smoothing induces a bijection
on resolution circles. It includes circles which meet both strands of the band. -/
def smoothingCircles (j : Crossing d) (h : 1 < d.word.length) (s : Resolution d)
    (hv : s j = oriented d j) : Circle s ≃ Circle (restrictResolution (j := j) s) where
  toFun := Quot.lift (circleOf _ ∘ collapseNode j h)
    ((relations_iff _).mpr (relations_collapse h hv circle_rows))
  invFun := Quot.lift (circleOf _ ∘ keepNode j)
    ((relations_iff _).mpr (relations_keep h hv circle_rows))
  left_inv c := by
    induction c using Quot.inductionOn with
    | _ p => exact keep_collapse_value h hv circle_rows p.1 p.2
  right_inv c := by
    induction c using Quot.inductionOn with
    | _ p => exact congrArg (circleOf _) (collapse_keep_node j h p)

theorem smoothingCircles_node (j : Crossing d) (h : 1 < d.word.length) (s : Resolution d)
    (hv : s j = oriented d j) (p : Node d) :
    smoothingCircles j h s hv (circleOf s p) = circleOf _ (collapseNode j h p) := rfl

theorem smoothingCircles_keep (j : Crossing d) (h : 1 < d.word.length) (s : Resolution d)
    (hv : s j = oriented d j) (p : Node (eraseCrossing d j)) :
    (smoothingCircles j h s hv).symm (circleOf _ p) = circleOf s (keepNode j p) := rfl

end Submission.Obl.Piccirillo__leeRankCrossingSmoothing
