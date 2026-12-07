import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.WallClearance

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap Submission.Lib.RectangularDiagrams

namespace WallMovie

variable {V T : Type*} [PseudoMetricSpace T] (F : WallMovie V T) (S : Set T)
  (reg : ∀ t∈S, StrictMono (F.height t))

private theorem track_covers (a : S) (e : F.cycle.Node) :
    F.covers e.1 (((F.on S reg).ruler a).ordinal (((F.on S reg).ruler a).lowNode e)) := by
  let r := (F.on S reg).ruler a
  let p : r.cycle.Node := e
  have bounds := r.cycle.slice_half_open p
  have step := r.cycle.directed_slice_step p
  have sh := r.slice_eq_ordinal p
  have sh' := r.slice_eq_ordinal (r.cycle.perm p)
  change F.covers e.1 (r.ordinal (r.lowNode p))
  change ((r.cycle.level p.1≤_ ∧ _+1≤r.cycle.level (r.cycle.next p.1)) ∨
    (r.cycle.level (r.cycle.next p.1)≤_ ∧ _+1≤r.cycle.level p.1))
  by_cases up : r.cycle.level p.1 < r.cycle.level (r.cycle.next p.1)
  · simp only [up,ite_true] at step
    have rise : r.rises p := by unfold HeightRuler.rises; omega
    simp only [HeightRuler.lowNode,rise,ite_true]
    exact .inl (by omega)
  · simp only [up,ite_false] at step
    have fall : ¬r.rises p := by unfold HeightRuler.rises; omega
    simp only [HeightRuler.lowNode,fall,ite_false]
    exact .inr (by omega)

private theorem atHeight_eq (a : S) (e : F.cycle.Node) (t : S) (s : unitInterval) :
    ((F.on S reg).tracks a).atHeight e t s =
      F.bandPoint (((F.on S reg).ruler a).ordinal (((F.on S reg).ruler a).lowNode e)) e.1 t s := by
  let r := (F.on S reg).ruler t
  let p : r.cycle.Node := e
  let j := r.ordinal (r.lowNode p)
  refine (r.track_screen p 0 s).trans (congrArg screen ?_)
  obtain ⟨w,hw⟩ := r.subedge_on_edge 0 p (r.directedTime p s)
  have line := (r.onTrack_subedge p 0 s).trans hw
  exact line.trans (F.line_eq_of_height e.1 t w (F.slabHeight j t s)
    ((congrArg (F.normal t) line).symm.trans (r.track_height p 0 s)))

variable [CompactSpace T] [Nonempty T] [Fintype V]

theorem uniform_clearance (a : S) : ∃ ε > (0:ℝ), ((F.on S reg).tracks a).Clearance ε := by
  apply Tracks.clearance_of_pair
  intro e f
  let r := (F.on S reg).ruler a
  let j := r.ordinal (r.lowNode e)
  by_cases eq : r.ordinal (r.lowNode f)=j
  · have hf : F.covers f.1 j := eq ▸ F.track_covers S reg a f
    obtain ⟨ε,pos,work⟩ := F.pair_clearance j e.1 f.1 (F.track_covers S reg a e) hf
    refine ⟨ε,pos,fun _ t u z near => ?_⟩
    rw [F.atHeight_eq S reg a e t u,F.atHeight_eq S reg a f t u,
      F.atHeight_eq S reg a e t z,F.atHeight_eq S reg a f t z,eq]
    exact work t u z near
  · refine ⟨1,zero_lt_one,fun h => (eq ?_).elim⟩
    exact ((Nat.cast_inj (R := ℤ)).mp h).symm

variable [Nonempty V]

/-- The grids throughout a regular chamber reach a reading on its boundary
at every sufficiently fine common mesh, including when the chamber is open. -/
theorem moves_to_wall [PreconnectedSpace S] (a : S) {u : T} (hu : u∈closure S) :
    ∃ ε > (0:ℝ), ∀ N : ℕ+, 1/(N.val:ℝ)<ε → ∀ t : S, ∀ b,
      ∃ G : Grid, (F.indices N u).chart.reads b G ∧
        Relation.EqvGen Move (((F.on S reg).ruler t).grid N 0 b) G := by
  obtain ⟨ε,pos,clear⟩ := F.uniform_clearance S reg a
  refine ⟨ε,pos,fun N small t b => ?_⟩
  obtain ⟨z,hz⟩ := F.sample_near_wall S reg hu N b
  exact ⟨_,hz,(F.on S reg).moves_of_clearance a clear N small t z b⟩

end WallMovie

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
