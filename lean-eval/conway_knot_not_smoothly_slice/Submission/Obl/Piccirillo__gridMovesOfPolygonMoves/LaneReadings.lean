import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.FlatLanes
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.UnitFlipPlanes

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Set Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams

namespace SectionChart

theorem has_reading {V : Type*} [Fintype V] [Nonempty V] (A : SectionChart V) (b : Bool) :
    ∃ G, A.reads b G := by
  classical
  let : Nonempty A.cycle.Columns := A.cycle.columns_nonempty
  let n : ℕ+ := ⟨Fintype.card A.cycle.Columns,Fintype.card_pos⟩
  let base : A.cycle.Columns ≃ Fin n.val := Fintype.equivFin _
  obtain ⟨c,hc⟩ := exists_refinement base (fun i => A.score b i.val)
  obtain ⟨r,hr⟩ := exists_refinement (A.cycle.incidence.x.symm.trans base) (fun j => A.score (!b) j.val)
  exact ⟨_,n,c,r,hc,hr,rfl⟩

end SectionChart

namespace FlatLanes

variable {V : Type*} (P : FlatLanes V)

def Separated : Prop := ∀ b j, Function.Injective (fun v => axis b (P.point v j))

theorem unique (sep : P.Separated) (D : SlicedCycle V) {b : Bool} {G H : Grid}
    (g : (P.chart D).reads b G) (h : (P.chart D).reads b H) : G=H := by
  have single (t : Bool) : Function.Injective ((P.chart D).score t) := by
    intro i j eq
    change sliceScore (D.slice i) (axis t (P.point i.1 (D.slice i))) =
      sliceScore (D.slice j) (axis t (P.point j.1 (D.slice j))) at eq
    obtain ⟨plane,coord⟩ := (sliceScore_eq_iff ..).mp eq
    rw [plane] at coord
    exact D.node_eq_of_edge_slice (sep t _ coord) plane
  exact g.unique h ((single b).comp Subtype.val_injective) ((single (!b)).comp Subtype.val_injective)

def Moves (D E : SlicedCycle V) : Prop :=
  ∀ b G H, (P.chart D).reads b G → (P.chart E).reads b H → Relation.EqvGen Move G H

theorem Moves.symm {P : FlatLanes V} {D E : SlicedCycle V} (h : P.Moves D E) : P.Moves E D :=
  fun b G H g k => .symm _ _ (h b H G k g)

theorem Moves.trans [Fintype V] [Nonempty V] {P : FlatLanes V} {D E F : SlicedCycle V}
    (h : P.Moves D E) (k : P.Moves E F) : P.Moves D F := by
  intro b G H g dst
  obtain ⟨K,mid⟩ := (P.chart E).has_reading b
  exact .trans _ _ _ (h b G K g mid) (k b K H mid dst)

theorem moves_refl (sep : P.Separated) (D : SlicedCycle V) : P.Moves D D :=
  fun _ _ _ g h => (P.unique sep D g h) ▸ .refl _

variable [DecidableEq V] {D E : SlicedCycle V}

theorem moves_of_splice [Fintype V] [Nonempty V] (sep : P.Separated) {p : D.Node}
    (S : SectionSplice D E p) (order : (P.chart D).WithinOrder (P.chart E) S.keep)
    (lev : E.slice S.first=D.slice (D.perm p)) (band : E.slice S.first∈P.band)
    (u : P.Inside S.first.1) (v : P.Inside (S.keep (D.perm p)).1)
    (adj : P.index S.first.1+1=P.index (S.keep (D.perm p)).1 ∨ P.index (S.keep (D.perm p)).1+1=P.index S.first.1) :
    P.Moves D E := by
  have samen : E.slice S.first=E.slice (S.keep (D.perm p)) := lev.trans (S.slice _).symm
  let : Nonempty (P.chart D).cycle.Columns := D.columns_nonempty
  intro b G H g h
  obtain ⟨K,k,m⟩ := S.retract_chart (A := P.chart D) (B := P.chart E) b order lev
    (fun t w l mem => P.empty_pair E u v band samen adj t w l mem) h
  exact P.unique sep D g k ▸ m

def incident (v w : V) : Prop := (v=P.left ∧ w=P.mid) ∨ (v=P.mid ∧ w=P.right)

private theorem incident_indices {v w : V} (h : P.incident v w) :
    P.Inside v ∧ P.Inside w ∧ P.index v+1=P.index w := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Inside,P.lm,P.lr,P.mr]

theorem cap [Fintype V] [Nonempty V] (sep : P.Separated) {v : V} (h : CapStretch D E v)
    (adj : P.incident (D.next.symm v) v) (band : (D.level v:ℤ)∈P.band) : P.Moves D E := by
  let S := h.splice
  have tip : D.perm (CapStretch.incoming D v)=D.start v := CapStretch.incoming_end
  obtain ⟨prev,site,order⟩ := P.incident_indices adj
  have same (i : D.Node) : (S.keep i).1=i.1 := rfl
  have fst : S.first.1=D.next.symm v := rfl
  have dst : (S.keep (D.perm (CapStretch.incoming D v))).1=v := by rw [same,tip]; rfl
  apply P.moves_of_splice sep S _ h.splice_site _ (by rw [fst]; exact prev) (by rw [dst]; exact site) (.inl (by rwa [fst,dst]))
  · exact P.order_of_shift S.keep (S.labels.injective.comp Sum.inl_injective) S.slice
      (fun i => .inl (same i)) (.inl (fun i _ => by rw [same]; omega))
  · change E.slice h.first∈P.band
    rwa [h.first_slice]

theorem through_vertex (sep : P.Separated) {v : V} (h : ThroughShift D E v)
    (adj : P.incident (D.next.symm v) v) (band : (D.level v:ℤ)∈P.band) : P.Moves D E := by
  let word : ChartEquiv D.blank E.blank := ⟨h.nodes,h.map_perm,h.map_slice,fun _ => rfl⟩
  obtain ⟨prev,site,order⟩ := P.incident_indices adj
  have moved (i : D.Node) : (h.map i).1=i.1 ∨
      (i.1=v ∧ D.slice i=D.level v ∧ (h.map i).1=D.next.symm v) := by
    rw [h.map_edge]
    split
    · next tip =>
        have eq : i=D.start v := D.address_injective (Prod.ext tip.1 tip.2)
        exact .inr ⟨tip.1,(congrArg D.slice eq).trans (D.start_slice _),rfl⟩
    · exact .inl rfl
  have ranked : (P.chart D).WithinOrder (P.chart E) h.map := by
    apply P.order_of_shift _ h.map_injective h.map_slice
    · intro i
      rcases moved i with eq|⟨a,b,c⟩
      · exact .inl eq
      · exact .inr ⟨b ▸ band,a ▸ site,c ▸ prev⟩
    · apply Or.inl
      intro i _
      rcases moved i with eq|⟨a,_,c⟩ <;> first | rw [eq]; omega | rw [a,c]; omega
  intro b G H g k
  have eq := P.unique sep D g (reads_of_word (A := P.chart D) (B := P.chart E) word ranked k)
  exact eq ▸ .refl _

end FlatLanes

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
