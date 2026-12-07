import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.OrderedMovie

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap Submission.Lib.RectangularDiagrams

/-- One directed spatial configuration and one ordered collection of height
planes. The compressed grid depends only on these data at this time. -/
structure SliceFrame (V : Type*) where
  cycle : SlicedCycle V
  pos : V → R3
  embedded : Function.Injective (fun p : V × Ico (0:ℝ) 1 =>
    lineMap (pos p.1) (pos (cycle.next p.1)) p.2.val)
  normal : R3 →L[ℝ] ℝ
  transverse : normal depthAxis ≠ 0
  height : ℕ → ℝ
  increasing : StrictMono height
  at_vertex : ∀ v, height (cycle.level v) = normal (pos v)

namespace SliceFrame

variable {V : Type*}

theorem ext {A B : SliceFrame V} (cyc : A.cycle=B.cycle) (point : A.pos=B.pos)
    (normal : A.normal=B.normal) (levels : A.height=B.height) : A=B := by
  cases A
  cases B
  congr

def stationary (A : SliceFrame V) : OrderedMovie V Unit where
  cycle := A.cycle
  point _ := A.pos
  continuous_point _ := continuous_const
  embedded _ := A.embedded
  normal _ := A.normal
  transverse _ := A.transverse
  height _ := A.height
  continuous_height _ := continuous_const
  increasing _ := A.increasing
  at_vertex _ := A.at_vertex

noncomputable def grid [Fintype V] [Nonempty V] (A : SliceFrame V) (N : ℕ+) (b : Bool) : Grid :=
  (A.stationary.ruler ()).grid N 0 b

end SliceFrame

def OrderedMovie.frame {V T} [TopologicalSpace T] (F : OrderedMovie V T) (t : T) : SliceFrame V :=
  ⟨F.cycle,F.point t,F.embedded t,F.normal t,F.transverse t,F.height t,F.increasing t,F.at_vertex t⟩

def HeightRuler.frame {V : Type*} {M : CycleMovie V} (r : HeightRuler M) (t : unitInterval) : SliceFrame V where
  cycle := r.cycle
  pos := M.point t
  embedded := M.distinct t
  normal := M.height
  transverse := M.transverse
  height := r.height
  increasing := r.increasing
  at_vertex v := (r.vertex_height v).trans (M.stationary t v).symm

theorem HeightRuler.frame_grid {V : Type*} [Fintype V] [Nonempty V] {M : CycleMovie V}
    (r : HeightRuler M) (t : unitInterval) (N : ℕ+) (b : Bool) : (r.frame t).grid N b = r.grid N t b := rfl

theorem OrderedMovie.frame_grid {V T} [Fintype V] [Nonempty V] [TopologicalSpace T]
    (F : OrderedMovie V T) (t : T) (N : ℕ+) (b : Bool) :
    (F.frame t).grid N b = (F.ruler t).grid N 0 b := rfl

namespace SliceFrame

variable {V : Type*}

private def blend (t : unitInterval) (a b : ℝ) := (1-t.val)*a+t.val*b

private theorem blend_lt (t : unitInterval) {a b c d : ℝ} (ac : a<c) (bd : b<d) :
    blend t a b < blend t c d := by
  rcases t.property.1.eq_or_lt with eq|pos
  · simpa [blend,← eq] using ac
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ac.le (sub_nonneg.mpr t.property.2))
      (mul_lt_mul_of_pos_left bd pos)

private theorem blend_ne_zero (t : unitInterval) {a b : ℝ} (same : 0<a*b) : blend t a b ≠ 0 := by
  rcases mul_pos_iff.mp same with pos|neg
  · exact (by simpa [blend] using blend_lt t pos.1 pos.2 : 0 < blend t a b).ne'
  · exact (by simpa [blend] using blend_lt t neg.1 neg.2 : blend t a b < 0).ne

/-- Interpolate the slicing normal and the physical heights. An edge cannot
become horizontal within the chamber because it joins two different ranks. -/
noncomputable def turn (A B : SliceFrame V) (cyc : A.cycle=B.cycle) (point : A.pos=B.pos)
    (hemisphere : 0 < A.normal depthAxis * B.normal depthAxis) : OrderedMovie V unitInterval where
  cycle := A.cycle
  point _ := A.pos
  continuous_point _ := continuous_const
  embedded _ := A.embedded
  normal t := (1-t.val) • A.normal + t.val • B.normal
  transverse t := blend_ne_zero t hemisphere
  height t j := blend t (A.height j) (B.height j)
  continuous_height j := by unfold blend; fun_prop
  increasing t _ _ h := blend_lt t (A.increasing h) (B.increasing h)
  at_vertex t v := by
    change blend t (A.height (A.cycle.level v)) (B.height (A.cycle.level v)) =
      (1-t.val)*A.normal (A.pos v)+t.val*B.normal (A.pos v)
    rw [show B.height (A.cycle.level v)=B.normal (A.pos v) by rw [cyc,point,B.at_vertex],A.at_vertex]
    rfl

private theorem turn_from (A B : SliceFrame V) (cyc : A.cycle=B.cycle) (point : A.pos=B.pos)
    (he : 0 < A.normal depthAxis * B.normal depthAxis) : ((A.turn B cyc point he).frame 0) = A := by
  apply ext (A := (A.turn B cyc point he).frame 0) (B := A) rfl rfl
  · change (1-(0:ℝ)) • A.normal + (0:ℝ) • B.normal = _
    simp
  · funext j
    change blend 0 _ _ = A.height j
    simp [blend]

private theorem turn_to (A B : SliceFrame V) (cyc : A.cycle=B.cycle) (point : A.pos=B.pos)
    (he : 0 < A.normal depthAxis * B.normal depthAxis) : ((A.turn B cyc point he).frame 1) = B := by
  apply ext (A := (A.turn B cyc point he).frame 1) (B := B) cyc point
  · change (1-(1:ℝ)) • A.normal + (1:ℝ) • B.normal = _
    simp
  · funext j
    change blend 1 _ _ = B.height j
    simp [blend]

/-- Two height directions in the same chamber give equivalent grids for
every sufficiently fine common mesh. The physical planes may move freely
within the given vertex ordering. -/
theorem moves_in_chamber [Fintype V] [Nonempty V] (A B : SliceFrame V)
    (cyc : A.cycle=B.cycle) (point : A.pos=B.pos) (he : 0 < A.normal depthAxis * B.normal depthAxis) :
    ∃ ε > (0:ℝ), ∀ N : ℕ+, 1/(N.val:ℝ)<ε → ∀ b, Relation.EqvGen Move (A.grid N b) (B.grid N b) := by
  let F := A.turn B cyc point he
  obtain ⟨ε,pos,h⟩ := F.fine_grids 0
  refine ⟨ε,pos,fun N fine b => ?_⟩
  have src : F.frame 0 = A := turn_from A B cyc point he
  have dst : F.frame 1 = B := turn_to A B cyc point he
  rw [← src,← dst,OrderedMovie.frame_grid,OrderedMovie.frame_grid]
  exact h N fine 0 1 b

end SliceFrame

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
