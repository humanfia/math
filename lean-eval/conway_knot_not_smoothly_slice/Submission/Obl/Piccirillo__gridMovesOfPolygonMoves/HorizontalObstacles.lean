import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.PhysicalCuts
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SegmentIsolation

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap

namespace CutGeometry

variable {V : Type*} (G : CutGeometry V)

theorem screen_edge (e : V) (s : ℝ) : screen (G.edge e s)=lineMap (screen (G.pos e)) (screen (G.pos (G.next e))) s := by
  simp only [edge,lineMap_apply_module,map_add,map_smul]

theorem height_edge (e : V) (s : ℝ) : G.normal (G.edge e s)=(1-s)*G.altitude e+s*G.altitude (G.next e) := by
  simp only [edge,lineMap_apply_module,map_add,map_smul,smul_eq_mul,altitude]

theorem injective_pos : Function.Injective G.pos := by
  intro v w eq
  let z : Ico (0:ℝ) 1 := ⟨0,by norm_num⟩
  have hit : (v,z)=(w,z) := G.embedded (by simpa only [z,lineMap_apply_zero] using eq)
  exact congrArg Prod.fst hit

/-- The unique plane intersection on the line carrying a sloped edge. -/
noncomputable def candidate (e : V) (h : ℝ) : ℝ × ℝ :=
  screen (G.edge e ((h-G.altitude e)/(G.altitude (G.next e)-G.altitude e)))

theorem candidate_at {e : V} (ne : G.altitude (G.next e)≠G.altitude e) {s h : ℝ}
    (height : G.normal (G.edge e s)=h) : G.candidate e h=screen (G.edge e s) := by
  rw [G.height_edge] at height
  have time : (h-G.altitude e)/(G.altitude (G.next e)-G.altitude e)=s := by
    apply (div_eq_iff (sub_ne_zero.mpr ne)).mpr
    linarith only [height]
  rw [candidate,time]

def crosses (e : V) (h : ℝ) : Prop := ∃ s∈Icc (0:ℝ) 1, G.normal (G.edge e s)=h

end CutGeometry

/-- The single level edge of the original embedded polygon at a critical
height. The two adjacent edges remain transverse. -/
structure FlatEdge {V : Type*} (G : CutGeometry V) (a : V) (h : ℝ) : Prop where
  source : G.altitude a=h
  target : G.altitude (G.next a)=h
  long : G.next (G.next a)≠a
  sloped : ∀ e, e≠a → G.altitude (G.next e)≠G.altitude e

namespace FlatEdge

variable {V : Type*} {G : CutGeometry V} {a : V} {h : ℝ} (F : FlatEdge G a h)

include F in
theorem next_ne : G.next a≠a := fun eq => F.long ((congrArg G.next eq).trans eq)

include F in
theorem prev_ne : G.next.symm a≠a := fun eq => F.next_ne ((congrArg G.next eq).symm.trans (G.next.apply_symm_apply _))

include F in
theorem far_ne : G.next.symm a≠G.next a := fun eq => F.long ((congrArg G.next eq).symm.trans (G.next.apply_symm_apply _))

def remote (e : V) : Prop := e≠G.next.symm a ∧ e≠a ∧ e≠G.next a

/-- Points of the other strands in the critical plane. -/
noncomputable def obstacles (G : CutGeometry V) (a : V) (h : ℝ) : Set (ℝ × ℝ) :=
  (fun e => G.candidate e h) '' {e | remote (G := G) (a := a) e ∧ G.crosses e h}

include F in
theorem disjoint_obstacles : Disjoint (obstacles G a h) (segment ℝ (screen (G.pos a)) (screen (G.pos (G.next a)))) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨v,⟨⟨vl,va,vb⟩,s,hs,at_s⟩,rfl⟩ inside
  rw [segment_eq_image_lineMap] at inside
  obtain ⟨t,ht,point⟩ := inside
  have height : G.normal (G.edge a t)=h := by rw [G.height_edge,F.source,F.target]; ring
  have eq := screen_height_ext G.transverse
    ((G.candidate_at (F.sloped v va) at_s).symm.trans (point.symm.trans (G.screen_edge a t).symm))
    (at_s.trans height.symm)
  rcases G.closed_incidence hs ht eq with hit|⟨hit,_,_⟩|⟨hit,_,_⟩
  · exact va hit
  · exact vl (G.next.eq_symm_apply.mpr hit)
  · exact vb hit.symm

/-- Both transverse coordinates order the critical edge increasingly and
put every other intersecting strand outside the endpoint interval. -/
structure Isolated {V : Type*} (G : CutGeometry V) (a : V) (h : ℝ) (A : PlaneBasis) : Prop where
  increasing : ∀ b, axis b (A.linear (screen (G.pos a)))<axis b (A.linear (screen (G.pos (G.next a))))
  outside : ∀ b e, remote (G := G) (a := a) e → G.crosses e h →
    axis b (A.linear (G.candidate e h))<axis b (A.linear (screen (G.pos a))) ∨
    axis b (A.linear (screen (G.pos (G.next a))))<axis b (A.linear (G.candidate e h))

include F in
theorem isolate [Finite V] {C : Set (ℝ × ℝ)} (count : C.Countable) : ∃ A : PlaneBasis,
    Isolated G a h A ∧ ∀ b, InjOn (fun p => axis b (A.linear p)) C := by
  have ne : screen (G.pos a)≠screen (G.pos (G.next a)) :=
    fun eq => F.next_ne (G.injective_pos (screen_height_ext G.transverse eq (F.source.trans F.target.symm))).symm
  obtain ⟨A,good⟩ := PlaneBasis.isolate_segment ne (Set.toFinite (s := {e | remote (G := G) (a := a) e ∧ G.crosses e h}) |>.image _)
    F.disjoint_obstacles count
  exact ⟨A,⟨fun b => (good b).2.1,fun b e away hit => (good b).2.2 _ ⟨e,⟨away,hit⟩,rfl⟩⟩,fun b => (good b).1⟩

end FlatEdge
end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
