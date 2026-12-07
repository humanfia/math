import Submission.Lib.LeeTripleGrid.Strip

namespace Submission.Lib.LeeTripleGrid.Strip
open Submission.Lib.LeeMovieRank
open scoped Classical

variable (b : Strip)

def Far (k : b.Col) := ∀ l, k ≠ b.column l

/-- Edges on exterior nodes after replacing the strip by its boundary matching.
The last exterior row is the top of the strip, and row zero its bottom. -/
inductive OuterEdge (t : b.ExtRes) (u : Grid.Shape) : b.EPt → b.EPt → Prop
  | through (k : b.Col) (h : b.Far k) : OuterEdge t u (b.top,k) (b.bottom,k)
  | ports (p q : Grid.Port) (h : Grid.portClass u p = Grid.portClass u q) :
      OuterEdge t u (b.portNode p) (b.portNode q)
  | vertical (j : b.Tail) (k : b.Col)
      (h : t j = decide (b.w[j] < 0) ∨ ¬(k.val+1 = b.w[j].natAbs ∨ k.val = b.w[j].natAbs)) :
      OuterEdge t u (j.castSucc,k) (j.succ,k)
  | horizontal (j : b.Tail) (i k : b.Col) (h : t j ≠ decide (b.w[j] < 0))
      (hi : i.val+1 = b.w[j].natAbs) (hk : k.val = b.w[j].natAbs)
      (e : b.ERow) (he : e = j.castSucc ∨ e = j.succ) : OuterEdge t u (e,i) (e,k)

abbrev Body (t : b.ExtRes) (u : Grid.Shape) := Quot (b.OuterEdge t u)

def anchor {t : b.ExtRes} {u : Grid.Shape} (p : b.EPt) : b.Body t u := Quot.mk _ p

structure FullData {A : Type} (s : Bool) (v : Grid.Mask) (t : b.ExtRes) (f : b.Pt → A) : Prop where
  grid : ∀ r p q, Grid.edge s v r p q → f (b.gridNode p) = f (b.gridNode q)
  far : ∀ (r : Fin 3) k, b.Far k → f (b.gridLevel r.castSucc,k) = f (b.gridLevel r.succ,k)
  tail : ∀ j : b.Tail, Compatible b.w[j] (t j = decide (b.w[j] < 0))
    (fun k => f (b.frameNode (j.castSucc,k))) (fun k => f (b.frameNode (j.succ,k)))

theorem full_iff {A : Type} (s : Bool) (v : Grid.Mask) (t : b.ExtRes) (f : b.Pt → A) :
    (∀ p q, joined (b.bits s v t) p q → f p = f q) ↔ b.FullData s v t f := by
  refine (respects_iff (b.bits s v t) f).trans ?_
  have hl (r : Fin 3) :
      Compatible (b.diagram s).word[b.localRow r] (b.bits s v t (b.localRow r) = oriented (b.diagram s) (b.localRow r))
        (fun k => f (b.localRow r,k)) (fun k => f (next (d := b.diagram s) (b.localRow r),k)) ↔
      (∀ p q, Grid.edge s v r p q → f (b.gridNode p) = f (b.gridNode q)) ∧
      (∀ k, b.Far k → f (b.gridLevel r.castSucc,k) = f (b.gridLevel r.succ,k)) := by
    rw [b.bits_local,b.orient_local,b.next_local,← b.grid_before r]
    change Compatible (b.diagram s).word[(b.gridLevel r.castSucc).val] _ _ _ ↔ _
    rw [b.grid_before, b.get_local,← b.grid_before]
    exact b.local_compatible_iff s v r f
  have ht (r : b.Tail) :
      Compatible (b.diagram s).word[b.tailRow r] (b.bits s v t (b.tailRow r) = oriented (b.diagram s) (b.tailRow r))
        (fun k => f (b.tailRow r,k)) (fun k => f (next (d := b.diagram s) (b.tailRow r),k)) ↔
      Compatible b.w[r] (t r = decide (b.w[r] < 0))
        (fun k => f (b.frameNode (r.castSucc,k))) (fun k => f (b.frameNode (r.succ,k))) := by
    change Compatible (b.diagram s).word[(b.tailRow r).val]
      (_ = decide ((b.diagram s).word[(b.tailRow r).val] < 0)) _ _ ↔ _
    rw [b.bits_tail,b.get_tail,b.next_tail]
    simp only [frameNode,b.frame_before]
  constructor
  · exact fun h => ⟨fun r => ((hl r).mp (h _)).1,fun r => ((hl r).mp (h _)).2,
      fun r => (ht r).mp (h _)⟩
  · intro h
    exact b.rows (fun r => (hl r).mpr ⟨h.grid r,h.far r⟩) (fun r => (ht r).mpr (h.tail r))

theorem frame_top : b.frameLevel b.top = b.gridLevel 0 := by
  apply Fin.ext
  simp [frameLevel,top,gridLevel]

theorem frame_bottom : b.frameLevel b.bottom = b.gridLevel 3 := rfl

namespace FullData
variable {b} {A : Type} {s : Bool} {v : Grid.Mask} {t : b.ExtRes} {f : b.Pt → A}
variable (h : b.FullData s v t f)
include h

theorem far_to_top (l : Fin 4) (k : b.Col) (hk : b.Far k) :
    f (b.gridLevel l,k) = f (b.frameNode (b.top,k)) := by
  change _ = f (b.frameLevel b.top,k)
  rw [b.frame_top]
  have h₀ := h.far 0 k hk
  have h₁ := h.far 1 k hk
  have h₂ := h.far 2 k hk
  fin_cases l
  · rfl
  · exact h₀.symm
  · exact (h₀.trans h₁).symm
  · exact ((h₀.trans h₁).trans h₂).symm

theorem grid_trace (p : Grid.Point) :
    f (b.gridNode p) = f (b.gridNode (Grid.representative (Grid.trace s v p))) :=
  Grid.to_representative s v _ h.grid p

theorem outer : ∀ p q, b.OuterEdge t (Grid.shape s v) p q → f (b.frameNode p) = f (b.frameNode q) := by
  intro p q he
  cases he with
  | through k hk => exact (h.far_to_top 3 k hk).symm
  | ports p q he =>
    rw [← b.grid_port,← b.grid_port,h.grid_trace (Grid.atPort p),h.grid_trace (Grid.atPort q),
      Grid.trace_port,Grid.trace_port,he]
  | vertical j k he => exact (h.tail j).1 k he
  | horizontal j i k he hi hk e hem =>
    rcases hem with rfl | rfl
    · exact ((h.tail j).2 he i k hi hk).1
    · exact ((h.tail j).2 he i k hi hk).2

def descend : b.Body t (Grid.shape s v) → A :=
  Quot.lift (fun p => f (b.frameNode p)) h.outer

end FullData

theorem circleData (s : Bool) (v : Grid.Mask) (t : b.ExtRes) :
    b.FullData s v t (circleOf (b.bits s v t)) := (b.full_iff ..).mp (fun _ _ => Quot.sound)


def middle (i : Fin 2) : Fin 4 := ⟨i.val+1,by have := i.isLt; omega⟩

private theorem frame_val (e : b.ERow) : (b.frameLevel e).val =
    if e.val = b.w.length then 0 else e.val+3 := by
  change (e.val+3) % _ = _
  split_ifs with h
  · simp [h]
  · exact Nat.mod_eq_of_lt (by have := e.isLt; change e.val < b.w.length+1 at this; omega)

private theorem mid_val (i : Fin 2) : (b.gridLevel (middle i)).val = i.val+1 :=
  Nat.mod_eq_of_lt (by change i.val+1 < _; have := i.isLt; omega)

/-- The original rows partition into the exterior rows and the two interior rows. -/
private noncomputable def layout : b.ERow ⊕ Fin 2 ≃ b.Row :=
  Equiv.ofBijective (Sum.elim b.frameLevel (fun i => b.gridLevel (middle i))) ⟨by
    rintro (e | i) (f | j) he
    all_goals have hh := congrArg Fin.val he; simp only [Sum.elim_inl,Sum.elim_inr,frame_val,mid_val] at hh
    · exact congrArg Sum.inl (Fin.ext (by split_ifs at hh <;> omega))
    · have := j.isLt
      split_ifs at hh <;> omega
    · have := i.isLt
      split_ifs at hh <;> omega
    · exact congrArg Sum.inr (Fin.ext (by omega)),by
    intro r
    by_cases hr : r.val = 0
    · exact ⟨.inl b.top,Fin.ext (by change (b.frameLevel b.top).val = r.val; simp [frame_val,top,hr])⟩
    by_cases hl : r.val < 3
    · exact ⟨.inr ⟨r.val-1,by omega⟩,Fin.ext (by
        change (b.gridLevel (middle _)).val = r.val; rw [b.mid_val]; dsimp; omega)⟩
    · let e : b.ERow := ⟨r.val-3,by have := r.isLt; change r.val < b.w.length+3 at this; omega⟩
      refine ⟨.inl e, Fin.ext ?_⟩
      change (b.frameLevel e).val = _
      rw [b.frame_val]
      have := r.isLt
      change r.val < b.w.length+3 at this
      dsimp [e]
      split_ifs <;> omega⟩

private noncomputable def patch {A : Type} (f : b.EPt → A) (g : Grid.Point → A) (p : b.Pt) : A :=
  match b.layout.symm p.1 with
  | .inl e => f (e,p.2)
  | .inr i => if h : ∃ k, p.2 = b.column k then g (middle i,h.choose) else f (b.top,p.2)

private theorem patch_frame {A : Type} (f : b.EPt → A) (g : Grid.Point → A) (p : b.EPt) :
    b.patch f g (b.frameNode p) = f p := by
  have he : b.layout (.inl p.1) = b.frameLevel p.1 := rfl
  simp only [patch,frameNode,← he,Equiv.symm_apply_apply]

private theorem patch_mid {A : Type} (f : b.EPt → A) (g : Grid.Point → A) (i : Fin 2) (k : Fin 3) :
    b.patch f g (b.gridNode (middle i,k)) = g (middle i,k) := by
  have he : b.layout (.inr i) = b.gridLevel (middle i) := rfl
  simp only [patch,gridNode,← he,Equiv.symm_apply_apply]
  split_ifs with h
  · exact congrArg (fun l => g (middle i,l)) (b.col_inj h.choose_spec.symm)
  exact (h ⟨k,rfl⟩).elim

private theorem patch_mid_far {A : Type} (f : b.EPt → A) (g : Grid.Point → A) (i : Fin 2)
    (k : b.Col) (hk : b.Far k) : b.patch f g (b.gridLevel (middle i),k) = f (b.top,k) := by
  have he : b.layout (.inr i) = b.gridLevel (middle i) := rfl
  simp only [patch,← he,Equiv.symm_apply_apply,dite_eq_right (not_exists.mpr hk)]

def firstPort (k : Fin 3) : Grid.Port := ⟨k.val,by have := k.isLt; omega⟩
def lastPort (k : Fin 3) : Grid.Port := ⟨k.val+3,by have := k.isLt; omega⟩

private theorem port_ends (k : Fin 3) :
    Grid.atPort (firstPort k) = (0,k) ∧ Grid.atPort (lastPort k) = (3,k) := by fin_cases k <;> decide

private theorem patch_grid {A : Type} (f : b.EPt → A) (g : Grid.Point → A)
    (hp : ∀ p, g (Grid.atPort p) = f (b.portNode p)) (p : Grid.Point) :
    b.patch f g (b.gridNode p) = g p := by
  have ends (q : Grid.Port) : b.patch f g (b.gridNode (Grid.atPort q)) = g (Grid.atPort q) := by
    rw [b.grid_port,b.patch_frame,hp]
  rcases p with ⟨l,k⟩
  fin_cases l
  · change b.patch f g (b.gridNode (0,k)) = g (0,k)
    rw [← (port_ends k).1]; exact ends _
  · exact b.patch_mid f g 0 k
  · exact b.patch_mid f g 1 k
  · change b.patch f g (b.gridNode (3,k)) = g (3,k)
    rw [← (port_ends k).2]; exact ends _

private theorem patch_far {A : Type} (f : b.EPt → A) (g : Grid.Point → A)
    (l : Fin 4) (k : b.Col) (hk : b.Far k) (he : f (b.top,k) = f (b.bottom,k)) :
    b.patch f g (b.gridLevel l,k) = f (b.top,k) := by
  fin_cases l
  · exact b.frame_top ▸ b.patch_frame f g (b.top,k)
  · exact b.patch_mid_far f g 0 k hk
  · exact b.patch_mid_far f g 1 k hk
  · exact (b.patch_frame f g (b.bottom,k)).trans he.symm

/-- The circles are indexed by the boundary matching closed in the exterior,
together with the single free circle exactly in mask five. -/
abbrev CircleView (s : Bool) (v : Grid.Mask) (t : b.ExtRes) :=
  b.Body t (Grid.shape s v) ⊕ {_x : Unit // v = 5}

def gridView (s : Bool) (v : Grid.Mask) (t : b.ExtRes) (p : Grid.Point) : b.CircleView s v t :=
  match h : Grid.trace s v p with
  | some e => .inl (b.anchor (b.portNode e))
  | none => .inr ⟨(),Grid.free_of_trace s v p h⟩

theorem view_some {s : Bool} {v : Grid.Mask} (t : b.ExtRes) {p : Grid.Point} {e : Grid.Port}
    (h : Grid.trace s v p = some e) :
    b.gridView s v t p = .inl (b.anchor (b.portNode e)) := by
  unfold gridView
  split <;> simp_all

theorem view_none {s : Bool} {v : Grid.Mask} (t : b.ExtRes) {p : Grid.Point}
    (h : Grid.trace s v p = none) :
    b.gridView s v t p = .inr ⟨(),Grid.free_of_trace s v p h⟩ := by
  unfold gridView
  split <;> simp_all

theorem view_port (s : Bool) (v : Grid.Mask) (t : b.ExtRes) (p : Grid.Port) :
    b.gridView s v t (Grid.atPort p) = .inl (b.anchor (b.portNode p)) := by
  rw [b.view_some t (Grid.trace_port s v p)]
  exact congrArg Sum.inl (Quot.sound (.ports _ _ (Grid.class_idem _ _)))

def outerView (s : Bool) (v : Grid.Mask) (t : b.ExtRes) (p : b.EPt) : b.CircleView s v t :=
  .inl (b.anchor p)

noncomputable def nodeView (s : Bool) (v : Grid.Mask) (t : b.ExtRes) : b.Pt → b.CircleView s v t :=
  b.patch (b.outerView s v t) (b.gridView s v t)

theorem node_frame (s : Bool) (v : Grid.Mask) (t : b.ExtRes) (p : b.EPt) :
    b.nodeView s v t (b.frameNode p) = .inl (b.anchor p) := b.patch_frame _ _ p

theorem node_grid (s : Bool) (v : Grid.Mask) (t : b.ExtRes) (p : Grid.Point) :
    b.nodeView s v t (b.gridNode p) = b.gridView s v t p := b.patch_grid (b.outerView s v t) _ (b.view_port s v t) p

theorem node_far (s : Bool) (v : Grid.Mask) (t : b.ExtRes) (l : Fin 4) (k : b.Col) (hk : b.Far k) :
    b.nodeView s v t (b.gridLevel l,k) = .inl (b.anchor (b.top,k)) :=
  b.patch_far _ _ l k hk (congrArg Sum.inl (Quot.sound (.through k hk)))

private theorem viewData (s : Bool) (v : Grid.Mask) (t : b.ExtRes) : b.FullData s v t (b.nodeView s v t) where
  grid r p q he := by
    rw [b.node_grid,b.node_grid]
    have h := Grid.trace_edge s v r p q he
    cases hp : Grid.trace s v p with
    | some e => rw [b.view_some t hp,b.view_some t (h.symm.trans hp)]
    | none => rw [b.view_none t hp,b.view_none t (h.symm.trans hp)]
  far r k hk := by rw [b.node_far _ _ _ _ _ hk,b.node_far _ _ _ _ _ hk]
  tail j := by
    constructor
    · intro k h
      simp only [node_frame]
      exact congrArg Sum.inl (Quot.sound (.vertical j k h))
    · intro h i k hi hk
      constructor <;> simp only [node_frame] <;> apply congrArg Sum.inl <;> apply Quot.sound
      · exact .horizontal j i k h hi hk _ (Or.inl rfl)
      · exact .horizontal j i k h hi hk _ (Or.inr rfl)

def readCircle (s : Bool) (v : Grid.Mask) (t : b.ExtRes) : b.CircleView s v t → Circle (b.bits s v t) :=
  Sum.elim (b.circleData s v t).descend (fun _ => circleOf _ (b.gridNode Grid.bubblePoint))

theorem cover (p : b.Pt) : (∃ e, b.frameNode e = p) ∨ (∃ g, b.gridNode g = p) ∨
    ∃ (i : Fin 2) (k : b.Col), b.Far k ∧ (b.gridLevel (middle i),k) = p := by
  obtain ⟨r,k⟩ := p
  obtain ⟨e,rfl⟩ := b.layout.surjective r
  rcases e with e | i
  · exact Or.inl ⟨(e,k),rfl⟩
  by_cases h : ∃ a, k = b.column a
  · obtain ⟨a,rfl⟩ := h
    exact Or.inr (Or.inl ⟨(middle i,a),rfl⟩)
  exact Or.inr (Or.inr ⟨i,k,not_exists.mp h,rfl⟩)

noncomputable def circleChart (s : Bool) (v : Grid.Mask) (t : b.ExtRes) :
    Circle (b.bits s v t) ≃ b.CircleView s v t where
  toFun := Quot.lift (b.nodeView s v t) ((b.full_iff ..).mpr (b.viewData s v t))
  invFun := b.readCircle s v t
  left_inv := by
    refine Quot.ind ?_
    intro p
    change b.readCircle s v t (b.nodeView s v t p) = circleOf _ p
    rcases b.cover p with ⟨e,rfl⟩ | ⟨g,rfl⟩ | ⟨i,k,hk,rfl⟩
    · rw [b.node_frame]; rfl
    · rw [b.node_grid]
      have hh := (b.circleData s v t).grid_trace g
      cases h : Grid.trace s v g with
      | none =>
        rw [b.view_none t h]
        rw [h] at hh
        exact hh.symm
      | some e =>
        rw [b.view_some t h]
        change circleOf (b.bits s v t) (b.frameNode (b.portNode e)) = _
        rw [← b.grid_port]
        rw [h] at hh
        exact hh.symm
    · rw [b.node_far _ _ _ _ _ hk]
      exact ((b.circleData s v t).far_to_top (middle i) k hk).symm
  right_inv := by
    rintro (c | ⟨⟨⟩,hv⟩)
    · induction c using Quot.ind with
      | _ p => exact b.node_frame s v t p
    · subst v
      change b.nodeView s 5 t (b.gridNode Grid.bubblePoint) = _
      rw [b.node_grid,b.view_none t (Grid.trace_bubble s)]

theorem chart_node (s : Bool) (v : Grid.Mask) (t : b.ExtRes) (p : b.Pt) :
    b.circleChart s v t (circleOf _ p) = b.nodeView s v t p := rfl

end Submission.Lib.LeeTripleGrid.Strip
