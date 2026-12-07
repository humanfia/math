import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.WallIndices

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap

theorem SlicedCycle.slice_half_open {V : Type*} (D : SlicedCycle V) (p : D.Node) :
    ((D.level p.1:ℤ) ≤ D.slice p ∧ D.slice p < D.level (D.next p.1)) ∨
    ((D.level (D.next p.1):ℤ) < D.slice p ∧ D.slice p ≤ D.level p.1) := by
  have bound := p.2.isLt
  by_cases up : D.level p.1<D.level (D.next p.1) <;>
    simp only [SlicedCycle.width,up,ite_true,ite_false,SlicedCycle.slice] at bound ⊢ <;> omega

namespace WallGeometry.Indices

variable {V : Type*} {P : WallGeometry V} (a : P.Indices)

/-- A label reaching the terminal vertex of an edge cannot share both the
physical position and the plane index with a label of another edge after
every extremum has been moved to the appropriate end of its height plateau. -/
private theorem unique_at_end (tight : a.Tight) (p q : a.cycle.Node)
    (plane : a.cycle.slice p=a.cycle.slice q) (endp : a.frame.fraction p=1)
    (hit : a.frame.sectionPoint p=a.frame.sectionPoint q) : p.1=q.1 := by
  let v := P.next p.1
  have prev : P.next.symm v=p.1 := P.next.symm_apply_apply p.1
  have endpos : a.frame.sectionPoint p=P.pos v := by
    rw [WallFrame.sectionPoint,endp,lineMap_apply_one]
    rfl
  rcases a.frame.edge_at_vertex q v (hit.symm.trans endpos) with begins|ends
  · let l := a.cycle.slice p
    have h1 := a.cycle.slice_half_open p
    have h2 := a.cycle.slice_half_open q
    change ((a.level p.1:ℤ)≤l ∧ l<a.level v) ∨ ((a.level v:ℤ)<l ∧ l≤a.level p.1) at h1
    change ((a.level q.1:ℤ)≤a.cycle.slice q ∧ a.cycle.slice q<a.level (P.next q.1)) ∨
      ((a.level (P.next q.1):ℤ)<a.cycle.slice q ∧ a.cycle.slice q≤a.level q.1) at h2
    rw [← plane] at h2
    change ((a.level q.1:ℤ)≤l ∧ l<a.level (P.next q.1)) ∨
      ((a.level (P.next q.1):ℤ)<l ∧ l≤a.level q.1) at h2
    rw [begins] at h2
    have pos : 0≤l := by omega
    let j := l.toNat
    have clk : (j:ℤ)=l := Int.toNat_of_nonneg pos
    have height : P.height (j:ℤ)=P.altitude v := by
      rw [clk]
      exact (a.frame.section_height p).symm.trans (congrArg P.normal endpos)
    obtain ⟨top,bottom⟩ := tight v j height
    rcases h1 with oldUp|oldDown <;> rcases h2 with newUp|newDown
    · omega
    · have high : P.localMax v := by
        refine ⟨?_,(a.lt_iff (P.sloped v)).mp (by omega)⟩
        rw [prev]
        exact (a.lt_iff (v := p.1) (w := v) (P.sloped p.1).symm).mp (by omega)
      have := top high
      omega
    · have low : P.localMin v := by
        refine ⟨?_,(a.lt_iff (P.sloped v).symm).mp (by omega)⟩
        rw [prev]
        exact (a.lt_iff (v := v) (w := p.1) (P.sloped p.1)).mp (by omega)
      have := bottom low
      omega
    · omega
  · exact (P.next.injective ends).symm

theorem tight_embedded (tight : a.Tight) : a.chart.Embedded := by
  intro p q plane eq
  change a.cycle.Node at p q
  have same := screen_height_ext P.transverse eq ((a.frame.section_height p).trans
    ((congrArg P.height plane).trans (a.frame.section_height q).symm))
  apply a.cycle.node_eq_of_edge_slice _ plane
  by_cases x : a.frame.fraction p=1
  · exact a.unique_at_end tight p q plane x same
  by_cases y : a.frame.fraction q=1
  · exact (a.unique_at_end tight q p plane.symm y same.symm).symm
  let t (p : a.cycle.Node) (hp : a.frame.fraction p≠1) : Ico (0:ℝ) 1 :=
    ⟨a.frame.fraction p,(a.frame.fraction_mem p).1,lt_of_le_of_ne (a.frame.fraction_mem p).2 hp⟩
  exact congrArg Prod.fst (P.embedded (a₁ := (p.1,t p x)) (a₂ := (q.1,t q y)) same)

end WallGeometry.Indices

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
