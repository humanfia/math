import Submission.Lib.LeeTripleGrid

namespace Submission.Lib.LeeTripleEdges

open Submission.Lib.LeeTripleGrid Submission.Lib.LeeMovieRank
open scoped Classical

namespace LocalEdge

def Edge (r : Fin 3) (v u : Grid.Mask) : Prop :=
  Grid.bit v r = false ∧ Grid.bit u r = true ∧ ∀ k ≠ r, Grid.bit v k = Grid.bit u k

def Corner (s : Bool) (r : Fin 3) (p : Grid.Point) : Prop :=
  (p.1.val = r.val ∨ p.1.val = r.val+1) ∧
    (p.2.val = Grid.generator s r ∨ p.2.val = Grid.generator s r+1)

local instance (r : Fin 3) (v u : Grid.Mask) : Decidable (Edge r v u) := by unfold Edge; infer_instance
local instance (s : Bool) (r : Fin 3) (p : Grid.Point) : Decidable (Corner s r p) := by
  unfold Corner; infer_instance

set_option maxRecDepth 8192 in
/-- Arcs disjoint from the saddle have the very same boundary port in both
resolutions of the local grid. -/
theorem common_port : ∀ (s : Bool) (v u : Grid.Mask) (r : Fin 3), Edge r v u →
    ∀ p, (∀ q, Corner s r q → Grid.trace s v p ≠ Grid.trace s v q) →
      ∃ e, Grid.trace s v p = some e ∧ Grid.trace s u p = some e := by decide

theorem incident_iff (b : Strip) (s : Bool) (r : Fin 3) (p : b.Pt) :
    incident (d := b.diagram s) (b.localRow r) p ↔ ∃ q, Corner s r q ∧ b.gridNode q = p := by
  let g := Grid.generator s r
  have hg : g ≤ 1 := by unfold g Grid.generator; cases s ^^ decide (r = 1) <;> decide
  let i : Fin 3 := ⟨g,by omega⟩
  let k : Fin 3 := ⟨g+1,by omega⟩
  let val := (b.diagram s).word[(b.localRow r).val].natAbs
  have hh : val = b.left+g+1 :=
    (congrArg Int.natAbs (b.get_local s r)).trans rfl
  constructor
  · rintro ⟨hl,hk⟩
    change p.2.val+1 = val ∨ p.2.val = val at hk
    rw [hh] at hk
    obtain ⟨m,hm,hp⟩ : ∃ m : Fin 3, (m.val = g ∨ m.val = g+1) ∧ b.column m = p.2 := by
      rcases hk with hk | hk
      · exact ⟨i,Or.inl rfl,Fin.ext (by change b.left+g = _; omega)⟩
      · exact ⟨k,Or.inr rfl,Fin.ext (by change b.left+(g+1) = _; omega)⟩
    rcases hl with hl | hl
    · exact ⟨(r.castSucc,m),⟨Or.inl rfl,hm⟩,Prod.ext ((b.grid_before r).trans hl.symm) hp⟩
    · exact ⟨(r.succ,m),⟨Or.inr rfl,hm⟩,Prod.ext (Fin.ext hl.symm) hp⟩
  · rintro ⟨⟨l,m⟩,⟨hl,hm⟩,rfl⟩
    constructor
    · rcases hl with hl | hl
      · left
        exact (Fin.ext hl : l = r.castSucc) ▸ b.grid_before _
      · exact Or.inr ((Fin.ext hl : l = r.succ) ▸ rfl)
    · change b.left+m.val+1 = val ∨ b.left+m.val = val
      rw [hh]
      change m.val = g ∨ m.val = g+1 at hm
      omega

variable (b : Strip) (s : Bool) (r : Fin 3) {v u : Grid.Mask} {t t' : b.ExtRes}
variable (x : Circle (b.bits s v t) → Bool) (y : Circle (b.bits s u t') → Bool)

/-- On a local edge, comparing the labels away from the saddle only requires
testing exterior nodes. The corner classes themselves are read in the grid. -/
theorem local_agreement (he : Edge r v u) :
    (∀ p, (∀ q, incident (d := b.diagram s) (b.localRow r) q →
      circleOf (b.bits s v t) p ≠ circleOf _ q) →
      x (circleOf _ p) = y (circleOf _ p)) ↔
    ∀ e : b.EPt, (∀ q, Corner s r q →
      b.outerView s v t e ≠ b.gridView s v t q) →
      x (circleOf _ (b.frameNode e)) = y (circleOf _ (b.frameNode e)) := by
  let A := b.circleChart s v t
  let B := b.circleChart s u t'
  have mark (p : b.Pt) : (∀ q, incident (d := b.diagram s) (b.localRow r) q →
      circleOf (b.bits s v t) p ≠ circleOf _ q) ↔
      ∀ q, Corner s r q → b.nodeView s v t p ≠ b.gridView s v t q := by
    constructor
    · intro h q hq hh
      apply h (b.gridNode q) ((incident_iff ..).mpr ⟨q,hq,rfl⟩)
      apply A.injective
      simpa only [A,Strip.chart_node,Strip.node_grid] using hh
    · intro h q hq hh
      obtain ⟨g,hg,rfl⟩ := (incident_iff ..).mp hq
      apply h g hg
      simpa only [A,Strip.chart_node,Strip.node_grid] using congrArg A hh
  constructor
  · intro h e he
    apply h
    apply (mark _).mpr
    rw [b.node_frame]
    exact he
  · intro h p hp
    have hp := (mark p).mp hp
    obtain ⟨e,ha,hb⟩ : ∃ e : b.EPt, b.nodeView s v t p = b.outerView s v t e ∧
        b.nodeView s u t' p = b.outerView s u t' e := by
      rcases b.cover p with ⟨e,rfl⟩ | ⟨g,rfl⟩ | ⟨i,k,hk,rfl⟩
      · exact ⟨e,b.node_frame ..,b.node_frame ..⟩
      · rw [b.node_grid] at hp
        have hn (q : Grid.Point) (hc : Corner s r q) : Grid.trace s v g ≠ Grid.trace s v q := by
          intro hh
          apply hp q hc
          cases hg : Grid.trace s v g with
          | some a => rw [b.view_some t hg,b.view_some t (hh.symm.trans hg)]
          | none => rw [b.view_none t hg,b.view_none t (hh.symm.trans hg)]
        obtain ⟨a,ha,hb⟩ := common_port s v u r he g hn
        exact ⟨b.portNode a,(b.node_grid ..).trans (b.view_some t ha),
          (b.node_grid ..).trans (b.view_some t' hb)⟩
      · exact ⟨(b.top,k),b.node_far _ _ _ _ _ hk,b.node_far _ _ _ _ _ hk⟩
    have ha' : circleOf (b.bits s v t) p = circleOf (b.bits s v t) (b.frameNode e) :=
      A.injective (ha.trans (b.node_frame ..).symm)
    have hb' : circleOf (b.bits s u t') p = circleOf (b.bits s u t') (b.frameNode e) :=
      B.injective (hb.trans (b.node_frame ..).symm)
    rw [ha',hb']
    exact h e (ha ▸ hp)

/-- The boundary ports of the input circles incident to the saddle. -/
def Marked (s : Bool) (v : Grid.Mask) (r : Fin 3) (e : Grid.Port) : Prop :=
  ∃ p, Corner s r p ∧ Grid.trace s v p = some e

theorem clear_ports (e : b.EPt) :
    (∀ q, Corner s r q → b.outerView s v t e ≠ b.gridView s v t q) ↔
    ∀ a, Marked s v r a → b.anchor (t := t) (u := Grid.shape s v) e ≠ b.anchor (b.portNode a) := by
  constructor
  · rintro h a ⟨p,hp,hm⟩ he
    apply h p hp
    rw [b.view_some t hm]
    exact congrArg Sum.inl he
  · intro h p hc
    cases hp : Grid.trace s v p with
    | none => rw [b.view_none t hp]; exact Sum.inl_ne_inr
    | some e' =>
      rw [b.view_some t hp]
      exact (h e' ⟨p,hc,hp⟩).imp Sum.inl.inj

end LocalEdge

namespace ExteriorEdge

def Corner (b : Strip) (j : b.Tail) (e : b.EPt) : Prop :=
  (e.1 = j.castSucc ∨ e.1 = j.succ) ∧
    (e.2.val+1 = b.w[j].natAbs ∨ e.2.val = b.w[j].natAbs)

theorem incident_iff (b : Strip) (s : Bool) (j : b.Tail) (p : b.Pt) :
    incident (d := b.diagram s) (b.tailRow j) p ↔ ∃ e, Corner b j e ∧ b.frameNode e = p := by
  let g := (b.diagram s).word[(b.tailRow j).val]
  have hh : g = b.w[j] := b.get_tail s j
  constructor
  · rintro ⟨hl,hk⟩
    change p.2.val+1 = g.natAbs ∨ p.2.val = g.natAbs at hk
    rw [hh] at hk
    rcases hl with hl | hl
    · exact ⟨(j.castSucc,p.2),⟨Or.inl rfl,hk⟩,Prod.ext ((b.frame_before j).trans hl.symm) rfl⟩
    · exact ⟨(j.succ,p.2),⟨Or.inr rfl,hk⟩,
        Prod.ext ((b.next_tail s j).symm.trans (Fin.ext hl.symm)) rfl⟩
  · rintro ⟨⟨l,k⟩,⟨hl,hk⟩,rfl⟩
    constructor
    · change l = j.castSucc ∨ l = j.succ at hl
      rcases hl with rfl | rfl
      · exact Or.inl (b.frame_before _)
      · exact Or.inr (congrArg Fin.val (b.next_tail s j).symm)
    · change k.val+1 = g.natAbs ∨ k.val = g.natAbs
      rwa [hh]

variable (b : Strip) (s : Bool) (v : Grid.Mask) (j : b.Tail) {t t' : b.ExtRes}
variable (x : Circle (b.bits s v t) → Bool) (y : Circle (b.bits s v t') → Bool)

/-- For an exterior saddle, the unaffected labels are read on the exterior
nodes and on the free circle when present. -/
theorem exterior_agreement :
    (∀ p, (∀ q, incident (d := b.diagram s) (b.tailRow j) q →
      circleOf (b.bits s v t) p ≠ circleOf _ q) → x (circleOf _ p) = y (circleOf _ p)) ↔
    (∀ e : b.EPt, (∀ q, Corner b j q →
      b.anchor (t := t) (u := Grid.shape s v) e ≠ b.anchor q) →
      x (circleOf _ (b.frameNode e)) = y (circleOf _ (b.frameNode e))) ∧
    (v = 5 → x (circleOf _ (b.gridNode Grid.bubblePoint)) = y (circleOf _ (b.gridNode Grid.bubblePoint))) := by
  let A := b.circleChart s v t
  have mark (p : b.Pt) : (∀ q, incident (d := b.diagram s) (b.tailRow j) q →
      circleOf (b.bits s v t) p ≠ circleOf _ q) ↔
      ∀ e, Corner b j e → b.nodeView s v t p ≠ .inl (b.anchor e) := by
    constructor
    · intro h e he hh
      apply h (b.frameNode e) ((incident_iff ..).mpr ⟨e,he,rfl⟩)
      apply A.injective
      simpa only [A,Strip.chart_node,Strip.node_frame] using hh
    · intro h q hq hh
      obtain ⟨e,he,rfl⟩ := (incident_iff ..).mp hq
      apply h e he
      simpa only [A,Strip.chart_node,Strip.node_frame] using congrArg A hh
  constructor
  · intro h
    constructor
    · intro e he
      apply h
      apply (mark _).mpr
      rw [b.node_frame]
      exact fun q hq => (he q hq).imp Sum.inl.inj
    · rintro rfl
      apply h
      apply (mark _).mpr
      rw [b.node_grid,b.view_none t (Grid.trace_bubble s)]
      exact fun _ _ => Sum.inr_ne_inl
  · rintro ⟨h,hb⟩ p hp
    have hp := (mark p).mp hp
    have project (e : b.EPt)
        (hs : b.nodeView s v t p = .inl (b.anchor e))
        (ht : b.nodeView s v t' p = .inl (b.anchor e)) : x (circleOf _ p) = y (circleOf _ p) := by
      have es : circleOf (b.bits s v t) p = circleOf (b.bits s v t) (b.frameNode e) :=
        (b.circleChart s v t).injective (hs.trans (b.node_frame ..).symm)
      have et : circleOf (b.bits s v t') p = circleOf (b.bits s v t') (b.frameNode e) :=
        (b.circleChart s v t').injective (ht.trans (b.node_frame ..).symm)
      rw [es,et]
      apply h
      rw [hs] at hp
      exact fun q hq hh => hp q hq (congrArg Sum.inl hh)
    rcases b.cover p with ⟨e,rfl⟩ | ⟨g,rfl⟩ | ⟨i,k,hk,rfl⟩
    · exact project e (b.node_frame ..) (b.node_frame ..)
    · cases hm : Grid.trace s v g with
      | some e =>
        exact project (b.portNode e) ((b.node_grid ..).trans (b.view_some t hm))
          ((b.node_grid ..).trans (b.view_some t' hm))
      | none =>
        have hs := (b.circleData s v t).grid_trace g
        have ht := (b.circleData s v t').grid_trace g
        rw [hm] at hs ht
        rw [hs,ht]
        exact hb (Grid.free_of_trace s v g hm)
    · exact project (b.top,k) (b.node_far _ _ _ _ _ hk) (b.node_far _ _ _ _ _ hk)

end ExteriorEdge
end Submission.Lib.LeeTripleEdges
