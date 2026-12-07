import Submission.Lib.GridBridgeMovies.BandOrder

namespace Submission.Lib.GridBridgeMovies.Bands

open Function Equiv Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams

variable {C R : Type*} {k : ℕ} (D : Incidence C R)

abbrev Track (C : Type*) := C × Bool
abbrev Values (C : Type*) (k : ℕ) := Fin (k+1) → Track C → ℝ

def topTrack (r : R) (s : Bool) : Track C := ((D.markRow s).symm r,s)

noncomputable def xScore (x : Values C k) : BandAxis C C k → ℝ
  | .inl c => key 0 (x 0 (c,true))
  | .inr (j,m) => key (j.val+1) (x j.succ m)

noncomputable def yScore (y : Values C k) : BandAxis R C k → ℝ
  | .inl r => key k (y (Fin.last k) (topTrack D r true))
  | .inr (j,m) => key j.val (y j.castSucc m)

def Bottom (x : Values C k) : Prop := ∀ m : Track C, x 0 (m.1,true) = x 0 m

def Top (y : Values C k) : Prop :=
  ∀ m : Track C, y (Fin.last k) (topTrack D (D.markRow m.2 m.1) true) = y (Fin.last k) m

theorem xScore_colAt {x : Values C k} (hx : Bottom x) (j : Fin (k+1)) (m : Track C) :
    xScore x (colAt j m) = key j.val (x j m) := by
  induction j using Fin.cases with
  | zero => simp [xScore,hx m]
  | succ j => simp [xScore]

theorem yScore_rowAt {y : Values C k} (hy : Top D y) (j : Fin (k+1)) (m : Track C) :
    yScore D y (rowAt D j m) = key j.val (y j m) := by
  induction j using Fin.lastCases with
  | last => simp [yScore,hy m]
  | cast j => simp [yScore]

/-- At a tied band, strict order in the opposite coordinate persists to
the neighboring band, or the strands actually use the same cap. -/
structure Regular (x y : Values C k) : Prop where
  bottom : Bottom x
  top : Top D y
  lowerCaps : ∀ c d, c ≠ d → x 0 (c,true) = x 0 (d,true) →
    apartCaps (fun s => y 0 (c,s)) (fun s => y 0 (d,s))
  upperCaps : ∀ r p, r ≠ p → y (Fin.last k) (topTrack D r true) = y (Fin.last k) (topTrack D p true) →
    apartCaps (fun s => x (Fin.last k) (topTrack D r s)) (fun s => x (Fin.last k) (topTrack D p s))
  colTie : ∀ (j : Fin k) (m n : Track C), m ≠ n → x j.succ m = x j.succ n →
    rowAt D j.succ m = rowAt D j.succ n ∨ agree (y j.castSucc m) (y j.castSucc n) (y j.succ m) (y j.succ n)
  rowTie : ∀ (j : Fin k) (m n : Track C), m ≠ n → y j.castSucc m = y j.castSucc n →
    colAt j.castSucc m = colAt j.castSucc n ∨ agree (x j.castSucc m) (x j.castSucc n) (x j.succ m) (x j.succ n)

private theorem col_low (j : Fin k) (m : Track C) :
    (diagram D k).markRow (!m.2) (.inr (j,m)) = rowAt D j.castSucc m := by
  rw [diagram_mark,mark_intermediate,rowAt_castSucc]

private theorem col_high (j : Fin k) (m : Track C) :
    (diagram D k).markRow m.2 (.inr (j,m)) = rowAt D j.succ m := by
  simpa only [diagram_mark,colAt_succ] using mark_colAt D j.succ m

private theorem tr_mark (s : Bool) :
    (diagram D k).transpose.markRow s = ((diagram D k).markRow s).symm := by cases s <;> rfl

private theorem row_low (j : Fin k) (m : Track C) :
    (diagram D k).transpose.markRow m.2 (.inr (j,m)) = colAt j.castSucc m := by
  rw [tr_mark,symm_apply_eq,diagram_mark,mark_colAt,rowAt_castSucc]

private theorem row_high (j : Fin k) (m : Track C) :
    (diagram D k).transpose.markRow (!m.2) (.inr (j,m)) = colAt j.succ m := by
  rw [tr_mark,symm_apply_eq,colAt_succ,diagram_mark,mark_intermediate]

theorem Regular.columns {x y : Values C k} (h : Regular D x y) (n : ℕ+) :
    (diagram D k).legalTies (n := n) (xScore x) (yScore D y) := by
  rintro (c | ⟨i,m⟩) (d | ⟨j,l⟩) ne tie r hr
  · have sep := h.lowerCaps c d (fun e => ne (congrArg Sum.inl e)) (key_injective 0 tie)
    apply weak_apart _ hr
    have val (a : C) (b : Bool) : yScore D y (((diagram D k).markRow b) (.inl a)) = key 0 (y 0 (a,b)) := by
      have hmark := mark_colAt D (0 : Fin (k+1)) (a,b)
      rw [colAt_zero] at hmark
      rw [diagram_mark,hmark,yScore_rowAt D h.top]
      rfl
    simp_rw [val]
    exact apartCaps_key sep 0
  · exact ((key_separated (Nat.zero_lt_succ j.val) _ _).ne tie).elim
  · exact ((key_separated (Nat.zero_lt_succ i.val) _ _).ne tie.symm).elim
  · have ij : j = i := Fin.ext (by have := band_of_key_eq tie; omega)
    subst j
    have ml : m ≠ l := fun e => ne (e ▸ rfl)
    rcases h.colTie i m l ml (key_injective _ tie) with he | ordered
    · apply weak_shared _ ne r (s := m.2) (t := l.2)
      simpa only [col_high] using he
    · apply weak_nested _ hr (!m.2) (!l.2)
      all_goals simp only [Bool.not_not,col_low,col_high,yScore_rowAt D h.top,Fin.val_castSucc,Fin.val_succ]
      · exact key_separated (Nat.lt_succ_self _) _ _
      · exact key_separated (Nat.lt_succ_self _) _ _
      · exact reverses _ ordered

theorem Regular.rows {x y : Values C k} (h : Regular D x y) (n : ℕ+) :
    (diagram D k).transpose.legalTies (n := n) (yScore D y) (xScore x) := by
  rintro (a | ⟨i,m⟩) (b | ⟨j,l⟩) ne tie c hc
  · have sep := h.upperCaps a b (fun e => ne (congrArg Sum.inl e)) (key_injective k tie)
    apply weak_apart _ hc
    have val (r : R) (s : Bool) : xScore x (((diagram D k).transpose.markRow s) (.inl r)) =
        key k (x (Fin.last k) (topTrack D r s)) := by
      have he : (diagram D k).transpose.markRow s (.inl r) = colAt (Fin.last k) (topTrack D r s) := by
        rw [tr_mark,symm_apply_eq,diagram_mark]
        have hm := mark_colAt D (Fin.last k) (topTrack D r s)
        simpa only [rowAt_last,topTrack,apply_symm_apply] using hm.symm
      rw [he,xScore_colAt h.bottom]; rfl
    simp_rw [val]
    exact apartCaps_key sep k
  · exact ((key_separated j.isLt _ _).ne tie.symm).elim
  · exact ((key_separated i.isLt _ _).ne tie).elim
  · have ij : j = i := Fin.ext (band_of_key_eq tie).symm
    subst j
    have ml : m ≠ l := fun e => ne (e ▸ rfl)
    rcases h.rowTie i m l ml (key_injective i.val tie) with he | ordered
    · apply weak_shared _ ne c (s := m.2) (t := l.2)
      simpa only [row_low] using he
    · apply weak_nested _ hc m.2 l.2
      all_goals simp only [row_low,row_high,xScore_colAt h.bottom,Fin.val_castSucc,Fin.val_succ]
      · exact key_separated (Nat.lt_succ_self _) _ _
      · exact key_separated (Nat.lt_succ_self _) _ _
      · exact reverses _ ordered

theorem moves_of_bands {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {x y : T → Values C k} (cx : ∀ i m, Continuous (fun t => x t i m))
    (cy : ∀ i m, Continuous (fun t => y t i m)) (reg : ∀ t, Regular D (x t) (y t))
    {u v : T} {n : ℕ+} {c d : BandAxis C C k ≃ Fin n.val} {r s : BandAxis R C k ≃ Fin n.val}
    (hc : Refines (xScore (x u)) c) (hd : Refines (xScore (x v)) d)
    (hr : Refines (yScore D (y u)) r) (hs : Refines (yScore D (y v)) s) :
    Relation.EqvGen Move ((diagram D k).grid c r) ((diagram D k).grid d s) := by
  apply (diagram D k).moves_of_continuous_scores (fun t => xScore (x t)) (fun t => yScore D (y t)) _ _
    (fun t => (reg t).columns D n) (fun t => (reg t).rows D n) hc hd hr hs
  · rintro (a | ⟨i,m⟩) <;> exact (continuous_key _).comp (cx _ _)
  · rintro (a | ⟨i,m⟩) <;> exact (continuous_key _).comp (cy _ _)

end Submission.Lib.GridBridgeMovies.Bands
