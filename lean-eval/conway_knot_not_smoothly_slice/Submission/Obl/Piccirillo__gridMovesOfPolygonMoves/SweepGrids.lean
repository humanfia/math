import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.MeshPositions
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.Sampling

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams

namespace HeightRuler

variable {V : Type*} {M : CycleMovie V} (r : HeightRuler M)

private noncomputable def slicePoints (N : ℕ+) (parity : ℤ) :
    SectionPoints {p : (r.mesh N).Node // (r.mesh N).slice p%2=parity} unitInterval where
  level p := (r.mesh N).slice p.val
  point t p := r.meshPoint N t p.val
  continuous_point p := r.continuous_meshPoint N p.val
  unique t _ _ same eq := Subtype.ext (r.meshPoint_same_slice N t same eq)

/-- The concrete transverse samples of the spatial polygon family are a
sampling of its finite collection of straight coarse tracks. -/
noncomputable def sampling (N : ℕ+) : Sampling (r.mesh N).incidence r.tracks where
  col := r.slicePoints N 1
  row := r.slicePoints N 0
  band := meshBand N
  clock := meshClock N
  edge c b := if b then c.val.1 else ((r.mesh N).perm.symm c.val).1
  adjacent := (r.mesh N).incidence_adjacent
  edge_band c b := by
    cases b
    · have e := (r.mesh_segment N ((r.mesh N).perm.symm c.val)).1
      rw [Equiv.apply_symm_apply,min_comm] at e
      exact e
    · exact (r.mesh_segment N c.val).1
  on_col t c b := by
    cases b
    · have e := (r.mesh_segment N ((r.mesh N).perm.symm c.val)).2.2.1 t
      rw [Equiv.apply_symm_apply] at e
      exact e
    · exact (r.mesh_segment N c.val).2.1 t
  on_row t c b := by
    cases b
    · exact (r.mesh_segment N ((r.mesh N).perm.symm c.val)).2.1 t
    · exact (r.mesh_segment N c.val).2.2.1 t

theorem sampling_fine (N : ℕ+) {ε : ℝ} (h : 1/(N.val:ℝ) < ε) : (r.sampling N).Fine ε := by
  intro c b
  cases b
  · have d := (r.mesh_segment N ((r.mesh N).perm.symm c.val)).2.2.2
    rw [Equiv.apply_symm_apply,dist_comm] at d
    exact d.trans_lt h
  · exact (r.mesh_segment N c.val).2.2.2.trans_lt h

private theorem has_column [Nonempty V] (N : ℕ+) : Nonempty (r.mesh N).Columns := by
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  let p := (r.mesh N).start (r.cycle.start v)
  by_cases h : (r.mesh N).slice p%2=1
  · exact ⟨p,h⟩
  · exact ⟨(r.mesh N).perm p,by have := (r.mesh N).slice_step p; omega⟩

private noncomputable def size [Fintype V] [Nonempty V] (N : ℕ+) : ℕ+ :=
  ⟨Fintype.card (r.mesh N).Columns,Fintype.card_pos_iff.mpr (r.has_column N)⟩

private noncomputable def ranked {A : Type*} {n : ℕ} (base : A ≃ Fin n) (score : A → ℝ) : A ≃ Fin n :=
  (exists_refinement base score).choose

private theorem ranked_refines {A : Type*} {n : ℕ} (base : A ≃ Fin n) (score : A → ℝ) :
    Refines score (ranked base score) := (exists_refinement base score).choose_spec

/-- Rank the odd and even section points of the actual spatial link in a
uniformly subdivided family. The true axis selects the first screen coordinate. -/
noncomputable def grid [Fintype V] [Nonempty V] (N : ℕ+) (t : unitInterval) (s : Bool) : Grid :=
  let S := r.sampling N
  let base : (r.mesh N).Columns ≃ Fin (r.size N).val := Fintype.equivFin _
  (r.mesh N).incidence.grid (n := r.size N) (ranked base (S.col.score s t))
    (ranked ((r.mesh N).incidence.x.symm.trans base) (S.row.score (!s) t))

theorem grid_ranks [Fintype V] [Nonempty V] (N : ℕ+) (t : unitInterval) (s : Bool) :
    ∃ (n : ℕ+) (c : (r.mesh N).Columns ≃ Fin n.val) (q : (r.mesh N).Rows ≃ Fin n.val),
      Refines ((r.sampling N).col.score s t) c ∧ Refines ((r.sampling N).row.score (!s) t) q ∧
      r.grid N t s = (r.mesh N).incidence.grid c q :=
  ⟨_,_,_,ranked_refines _ _,ranked_refines _ _,rfl⟩

/-- A single positive mesh bound works for all pairs of times and for either
choice of transverse coordinate at the odd sections. -/
theorem fine_grids_equivalent [Fintype V] [Nonempty V] :
    ∃ ε > 0, ∀ (N : ℕ+), 1/(N.val:ℝ)<ε → ∀ t u s, Relation.EqvGen Move (r.grid N t s) (r.grid N u s) := by
  obtain ⟨ε,pos,clear⟩ := r.tracks_clearance
  refine ⟨ε,pos,fun N small t u s => ?_⟩
  exact (r.sampling N).grid_moves clear (r.sampling_fine N small) s
    (ranked_refines _ _) (ranked_refines _ _) (ranked_refines _ _) (ranked_refines _ _)

theorem exists_mesh_grids [Fintype V] [Nonempty V] :
    ∃ N : ℕ+, ∀ t u s, Relation.EqvGen Move (r.grid N t s) (r.grid N u s) := by
  obtain ⟨ε,pos,valid⟩ := r.fine_grids_equivalent
  obtain ⟨n,small⟩ := exists_nat_one_div_lt pos
  exact ⟨⟨n+1,Nat.succ_pos _⟩,valid _ (by change 1/((n+1:ℕ):ℝ)<ε; simpa only [Nat.cast_add_one] using small)⟩

end HeightRuler

/-- Every elementary straight sweep of the actual link has fine sampled grids
connected by grid moves throughout the sweep. -/
theorem LevelSweep.sampled_grids {A B : Set PLKnot} (h : LevelSweep A B) :
    ∃ (I : Type) (M : PolygonStages I) (F : Fintype M.Vertex) (ne : Nonempty M.Vertex),
      range (M.poly 0) = A ∧ range (M.poly 1) = B ∧
      ∃ N : ℕ+, ∀ t u s, let r := @coarseRuler M.Vertex M.cycles F
        Relation.EqvGen Move (@HeightRuler.grid M.Vertex M.cycles r F ne N t s) (@HeightRuler.grid M.Vertex M.cycles r F ne N u s) := by
  obtain ⟨I,M,fin,ha,hb⟩ := stages_of_sweep h
  let _ : Fintype I := Fintype.ofFinite _
  have poly : A.Nonempty := by cases h; exact insert_nonempty _ _
  have ne : Nonempty I := Set.range_nonempty_iff_nonempty.mp (ha ▸ poly)
  have nv := M.has_vertex
  exact ⟨I,M,inferInstance,nv,ha,hb,(coarseRuler M.cycles).exists_mesh_grids⟩

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
