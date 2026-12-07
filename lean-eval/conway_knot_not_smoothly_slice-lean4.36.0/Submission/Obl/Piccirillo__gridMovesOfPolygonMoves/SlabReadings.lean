import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.CriticalSlab
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.BasisSections

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap Classical Submission.Lib.RectangularDiagrams

namespace CriticalSlab

variable {V : Type*} (S : CriticalSlab V) (A : PlaneBasis) (N : ℕ+)
  (iso : FlatEdge.Isolated S.geometry S.edge (S.plane S.lower) A)

theorem candidate_before : S.geometry.candidate S.before (S.plane S.lower)=screen (S.geometry.pos S.edge) := by
  have finish : S.geometry.edge S.before 1=S.geometry.pos S.edge := by simp [CutGeometry.edge,before]
  exact (S.geometry.candidate_at (S.flat.sloped _ S.flat.prev_ne) ((congrArg S.geometry.normal finish).trans S.flat.source)).trans
    (congrArg screen finish)

theorem candidate_after : S.geometry.candidate S.after (S.plane S.lower)=screen (S.geometry.pos S.after) := by
  have start : S.geometry.edge S.after 0=S.geometry.pos S.after := lineMap_apply_zero _ _
  exact (S.geometry.candidate_at (S.flat.sloped _ S.flat.next_ne) ((congrArg S.geometry.normal start).trans S.flat.target)).trans
    (congrArg screen start)

theorem all_inside (e : V) (ne : e≠S.edge) (hit : S.geometry.crosses e (S.plane S.lower)) :
    S.inside A e=A.linear (S.geometry.candidate e (S.plane S.lower)) := by
  by_cases prev : e=S.before
  · rw [prev,S.inside_left,S.candidate_before]
  by_cases next : e=S.after
  · rw [next,S.inside_right,S.candidate_after]
  rw [S.inside_remote A ⟨prev,ne,next⟩,ite_eq_left hit]

include iso in
theorem within {s : ℝ} (hs : s∈Icc 0 1) (b : Bool) :
    axis b (A.linear (screen (S.geometry.edge S.edge s)))∈Icc (axis b (S.vertex A S.edge)) (axis b (S.vertex A S.after)) := by
  have map_line : A.linear (screen (S.geometry.edge S.edge s))=lineMap (S.vertex A S.edge) (S.vertex A S.after) s := by
    rw [S.geometry.screen_edge]
    simp only [lineMap_apply_module,map_add,map_smul,vertex,after]
  rw [map_line,axis_line]
  have diff : 0≤axis b (S.vertex A S.after)-axis b (S.vertex A S.edge) := sub_nonneg.mpr (iso.increasing b).le
  exact ⟨by nlinarith [mul_nonneg hs.1 diff],by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) diff]⟩

theorem represents {C : SectionChart V} (m : MeasuredSections S.geometry S.plane N C)
    (contained : ∀ p : C.cycle.Node, p.1=S.edge → C.cycle.slice p∈S.interval N) :
    (S.lanes A N iso).Represents (C.transformed A) where
  kept p valid := by
    change p.1≠S.edge ∨ C.cycle.slice p∉S.interval N at valid
    have ne : p.1≠S.edge := fun eq => valid.elim (fun n => n eq) (fun n => n (contained p eq))
    obtain ⟨s,hs,point,height⟩ := m.edge_point p
    have computed := congrArg A.linear ((S.geometry.candidate_at (S.flat.sloped p.1 ne) height).trans point.symm)
    change A.linear (C.point p)=S.point A N p.1 (C.cycle.slice p)
    by_cases band : C.cycle.slice p∈S.interval N
    · have atPlane := S.interpolated band
      have hit : S.geometry.crosses p.1 (S.plane S.lower) := ⟨s,hs,height.trans atPlane⟩
      rw [atPlane] at computed
      rw [S.on_plane A N band,S.all_inside A _ ne hit]
      exact computed.symm
    · rw [S.off_plane A N band]
      exact computed.symm
  between b p e band := by
    change p.1=S.edge at e
    change C.cycle.slice p∈S.interval N at band
    obtain ⟨s,hs,point,_⟩ := m.edge_point p
    change axis b (A.linear (C.point p))∈Icc (axis b (S.point A N S.before (C.cycle.slice p)))
      (axis b (S.point A N S.after (C.cycle.slice p)))
    rw [S.on_plane A N band,S.on_plane A N band,S.inside_left,S.inside_right,point,e]
    exact S.within A iso hs b

theorem reading [Fintype V] {C : SectionChart V} (m : MeasuredSections S.geometry S.plane N C)
    (contained : ∀ p : C.cycle.Node, p.1=S.edge → C.cycle.slice p∈S.interval N)
    (generic : ∀ b, InjOn (fun x => axis b (A.linear x)) (range C.point))
    {b : Bool} {G : Grid} (read : (C.transformed A).reads b G) :
    ((S.lanes A N iso).ranked.chart C.cycle).reads b G := by
  apply (S.represents A N iso m contained).ranked_reading _ read
  intro t p q plane eq
  exact m.separate p q plane (generic t (mem_range_self p) (mem_range_self q) eq)

end CriticalSlab
end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
