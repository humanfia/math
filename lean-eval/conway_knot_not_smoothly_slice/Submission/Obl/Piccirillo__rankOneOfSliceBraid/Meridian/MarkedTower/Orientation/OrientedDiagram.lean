-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/OrientedDiagram.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/OrientedDiagram.lean.
-- Adapted from LOT o011, branch x0328, 712cc4e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/OrientedDiagram.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.FaceTurns

/-! The successor permutation of a finite transverse ordered double diagram.
A vertex is an ordered pair of source occurrences. Orientation is computed
from the original physical vertex positions on the mesh. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function LeanEval.KnotTheory Matrix
open scoped Matrix
open LeanEval.Topology.ClassificationOfSurfaces.Moise (TriangleMesh)

noncomputable section

structure MeshDiagram (M : TriangleMesh) (p : M.Vertex → R3) (V E : Type*) where
  place : V → R3
  faces : E → M.triangles × M.triangles
  a : E → V
  b : E → V
  different : ∀ e, a e ≠ b e
  transverse : ∀ e, TransversePair M p (faces e).1 (faces e).2
  first_mem : ∀ e, place (a e) ∈ pairHull M p (faces e)
  last_mem : ∀ e, place (b e) ∈ pairHull M p (faces e)

namespace MeshDiagram
variable {M : TriangleMesh} {p : M.Vertex → R3} {V E : Type*} (D : MeshDiagram M p V E)

def AtEnd (e : E) (x : V) := x = D.a e ∨ x = D.b e

def Across (e : E) (x y : V) := (x = D.a e ∧ y = D.b e) ∨ (x = D.b e ∧ y = D.a e)

def other (e : E) (x : V) : V := by classical exact if x = D.a e then D.b e else D.a e

theorem flip {e : E} {x y : V} (h : D.Across e x y) : D.Across e y x :=
  h.elim (fun v => Or.inr v.symm) (fun v => Or.inl v.symm)

theorem across_iff {e : E} {x y : V} : D.Across e x y ↔ D.AtEnd e x ∧ y = D.other e x := by
  classical
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨Or.inl rfl,by simp [other]⟩
    · exact ⟨Or.inr rfl,by simp [other,(D.different e).symm]⟩
  · rintro ⟨h,rfl⟩
    rcases h with h|h
    · exact Or.inl ⟨h,by simp [other,h]⟩
    · exact Or.inr ⟨h,by simp [other,h,(D.different e).symm]⟩

theorem mem_face {e : E} {x : V} (h : D.AtEnd e x) : D.place x ∈ pairHull M p (D.faces e) :=
  h.elim (fun eq => eq ▸ D.first_mem e) (fun eq => eq ▸ D.last_mem e)

def weight (e : E) (x y : V) :=
  meshChordSign M p (D.faces e).1 (D.faces e).2 (D.place x) (D.place y)

theorem weight_reverse (e : E) (x y : V) : D.weight e y x = -D.weight e x y := chordSign_reverse _ _ _ _

def chooseSign (pos : Bool) (r : ℝ) := if pos then 0 < r else r < 0

def Directed (pos : Bool) (x y : V) := ∃ e, D.Across e x y ∧ chooseSign pos (D.weight e x y)

/-- Just the unsigned local geometry: the two arcs' carrier triangles share
an edge in one sheet and a triangle in the other. -/
def TwoAt (x : V) : Prop :=
  ∃ e k : E, e ≠ k ∧ D.AtEnd e x ∧ D.AtEnd k x ∧ (∀ h, D.AtEnd h x → h = e ∨ h = k) ∧
    (FirstSheetTurn M p (D.faces e) (D.faces k) (D.place x) (D.place (D.other e x)) (D.place (D.other k x)) ∨
     FirstSheetTurn M p (D.faces e).swap (D.faces k).swap (D.place x) (D.place (D.other e x)) (D.place (D.other k x)))

private theorem select_unique {u v : V} {P Q : Prop} {R : V → Prop}
    (xor : (P ∧ ¬Q) ∨ (¬P ∧ Q)) (test : ∀ w, R w ↔ (w = u ∧ P) ∨ (w = v ∧ Q)) : ∃! w, R w := by
  rcases xor with ⟨hp,hq⟩|⟨hp,hq⟩
  · refine ⟨u,(test _).mpr (Or.inl ⟨rfl,hp⟩),fun w hw => ?_⟩
    exact ((test _).mp hw).elim And.left (fun bad => (hq bad.2).elim)
  · refine ⟨v,(test _).mpr (Or.inr ⟨rfl,hq⟩),fun w hw => ?_⟩
    exact ((test _).mp hw).elim (fun bad => (hp bad.2).elim) And.left

private theorem weights_at_ends {x : V} {e k : E} (he : D.AtEnd e x) (hk : D.AtEnd k x)
    (turn : FirstSheetTurn M p (D.faces e) (D.faces k) (D.place x) (D.place (D.other e x)) (D.place (D.other k x)) ∨
      FirstSheetTurn M p (D.faces e).swap (D.faces k).swap (D.place x) (D.place (D.other e x)) (D.place (D.other k x))) :
    OppositeSigns (D.weight e x (D.other e x)) (D.weight k x (D.other k x)) := by
  have mem {i : E} (hi : D.AtEnd i x) :=
    D.mem_face (D.across_iff.mp (D.flip (D.across_iff.mpr (And.intro hi (rfl : D.other i x = _))))).1
  exact signs_at_turn (D.transverse e) (D.transverse k) (D.mem_face he) (mem he)
    (D.mem_face hk) (mem hk) turn

theorem weight_ne {x y : V} {i : E} (star : D.TwoAt x) (ac : D.Across i x y) : D.weight i x y ≠ 0 := by
  obtain ⟨e,k,_,he,hk,all,turn⟩ := star
  obtain ⟨hi,rfl⟩ := D.across_iff.mp ac
  have opposite := D.weights_at_ends he hk turn
  rcases all i hi with rfl|rfl
  · exact opposite.elim (fun h => h.1.ne') (fun h => h.1.ne)
  · exact opposite.elim (fun h => h.2.ne) (fun h => h.2.ne')

theorem unique_direction {x : V} (star : D.TwoAt x) (pos : Bool) : ∃! y, D.Directed pos x y := by
  obtain ⟨e,k,_,he,hk,all,turn⟩ := star
  have trace {i : E} (hi : D.AtEnd i x) : D.Across i x (D.other i x) := (D.across_iff).mpr ⟨hi,rfl⟩
  have signs := D.weights_at_ends he hk turn
  apply select_unique (P := chooseSign pos (D.weight e x (D.other e x)))
    (Q := chooseSign pos (D.weight k x (D.other k x)))
    (u := D.other e x) (v := D.other k x)
  · cases pos <;> rcases signs with ⟨h,h'⟩|⟨h,h'⟩ <;> simp [chooseSign,h,h',h.le,h'.le]
  · intro y
    constructor
    · rintro ⟨i,ac,sign⟩
      obtain ⟨hi,rfl⟩ := D.across_iff.mp ac
      rcases all i hi with rfl|rfl
      · exact Or.inl ⟨rfl,sign⟩
      · exact Or.inr ⟨rfl,sign⟩
    · rintro (⟨rfl,sign⟩|⟨rfl,sign⟩)
      · exact ⟨e,trace he,sign⟩
      · exact ⟨k,trace hk,sign⟩

private theorem back (x y : V) : D.Directed true y x ↔ D.Directed false x y := by
  constructor
  · rintro ⟨e,h,w⟩
    refine ⟨e,D.flip h,?_⟩
    change D.weight e x y < 0
    change 0 < D.weight e y x at w
    rwa [D.weight_reverse e x y,neg_pos] at w
  · rintro ⟨e,h,w⟩
    refine ⟨e,D.flip h,?_⟩
    change 0 < D.weight e y x
    rwa [D.weight_reverse,neg_pos]

/-- A deck exchange reverses the directed permutation. Every directed
physical displacement has the positive normal-cross multiple required
to transport the two sheet frames around its cycle. -/
theorem signed_successor (stars : ∀ x, D.TwoAt x) (exchange : Equiv.Perm V) (swapEdge : E → E)
    (same : ∀ x, D.place (exchange x) = D.place x)
    (paired : ∀ e, D.faces (swapEdge e) = (D.faces e).swap)
    (exchange_ends : ∀ e, ({D.a (swapEdge e),D.b (swapEdge e)} : Set V) = {exchange (D.a e),exchange (D.b e)}) :
    ∃ next : Equiv.Perm V, (∀ x y, next x = y ↔ D.Directed true x y) ∧
      (∀ x, exchange (next x) = next.symm (exchange x)) ∧
      ∀ x, ∃ e, D.Across e x (next x) ∧ ∃ r : ℝ, 0 < r ∧
        physicalCoordinates (D.place (next x)) - physicalCoordinates (D.place x) =
        r • (orientedNormal (physicalFace M p (D.faces e).1) ⨯₃ orientedNormal (physicalFace M p (D.faces e).2)) := by
  have outgoing x := D.unique_direction (stars x) true
  have incoming x : ∃! z, D.Directed true z x := (existsUnique_congr (fun z => D.back x z)).mpr (D.unique_direction (stars x) false)
  choose n hn using fun x => (outgoing x).exists
  choose m hm using fun x => (incoming x).exists
  let next : Equiv.Perm V := ⟨n,m,fun x => (incoming _).unique (hm _) (hn x),fun x => (outgoing _).unique (hn _) (hm x)⟩
  have which (x y : V) : next x = y ↔ D.Directed true x y :=
    ⟨fun h => h ▸ hn x,fun h => (outgoing x).unique (hn x) h⟩
  have translated {e x y} (ac : D.Across e x y) : D.Across (swapEdge e) (exchange x) (exchange y) := by
    have eq := Set.pair_eq_pair_iff.mp (exchange_ends e)
    unfold Across at *
    rcases ac with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases eq with ⟨u,v⟩|⟨u,v⟩ <;> simp [u,v]
  refine ⟨next,which,?_,?_⟩
  · intro x
    apply next.injective
    rw [next.apply_symm_apply]
    obtain ⟨e,ac,pos⟩ := (which x (next x)).mp rfl
    apply (which _ _).mpr
    refine ⟨swapEdge e,translated (D.flip ac),?_⟩
    change 0 < meshChordSign M p _ _ _ _
    rw [same,same,paired]
    change 0 < chordSign (physicalFace M p (D.faces e).2) (physicalFace M p (D.faces e).1) (D.place (next x)) (D.place x)
    rw [chordSign_swap, chordSign_reverse _ _ (D.place x) (D.place (next x)),neg_neg]
    exact pos
  · intro x
    obtain ⟨e,ac,pos⟩ := (which x (next x)).mp rfl
    refine ⟨e,ac,positive_chord_direction ?_ ?_ pos⟩
    · simpa only [physicalFace_hull] using D.mem_face (D.across_iff.mp ac).1
    · simpa only [physicalFace_hull] using D.mem_face (D.across_iff.mp (D.flip ac)).1

end MeshDiagram
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets
