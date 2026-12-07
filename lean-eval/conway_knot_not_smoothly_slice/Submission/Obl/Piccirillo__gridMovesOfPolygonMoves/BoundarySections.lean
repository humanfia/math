import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.WallCrossing

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap Submission.Lib.RectangularDiagrams
open scoped Topology

/-- Continuous coarse sections on the closure of a regular chamber. Edge
interpolation is in the normalized parameter between successive planes. -/
structure BoundarySections {V T : Type*} [TopologicalSpace T] {S : Set T} (M : OrderedMovie V S) where
  point : T → M.cycle.Node → ℝ × ℝ
  continuous_point : ∀ e, Continuous (fun t => point t e)
  agrees : ∀ (t : S) (e : M.cycle.Node), point t e=screen ((M.ruler t).sample 0 e)

namespace BoundarySections

variable {V T : Type*} [PseudoMetricSpace T] {S : Set T} {M : OrderedMovie V S}
  (C : BoundarySections M) (a : S)

noncomputable def tracks : Tracks M.cycle.Node T where
  band := (M.tracks a).band
  lo e t := C.point t ((M.ruler a).lowNode e)
  hi e t := C.point t ((M.ruler a).highNode e)
  cont_lo _ := C.continuous_point _
  cont_hi _ := C.continuous_point _

theorem agrees_at (e : M.cycle.Node) (t : S) (u : unitInterval) :
    (C.tracks a).atHeight e t u=(M.tracks a).atHeight e t u := by
  let l : M.cycle.Node := (M.ruler a).lowNode e
  let r : M.cycle.Node := (M.ruler a).highNode e
  exact congrArg₂ (fun x y : ℝ × ℝ => (1-u.val) • x+u.val • y) (C.agrees t l) (C.agrees t r)

/-- The fine points on the long original edges retain their ordinary
directed subdivision parameters even at the closing plane. -/
noncomputable def finePoint (N : ℕ+) (t : T) (p : ((M.ruler a).mesh N).Node) : ℝ × ℝ :=
  lineMap (C.point t p.1) (C.point t (M.cycle.perm p.1)) ((p.2.val:ℝ)/N.val)

theorem continuous_finePoint (N : ℕ+) (p : ((M.ruler a).mesh N).Node) :
    Continuous (fun t => C.finePoint a N t p) := by
  simp only [finePoint,lineMap_apply_module]
  exact ((continuous_const (y := 1-(p.2.val:ℝ)/N.val)).smul (C.continuous_point _)).add
    ((continuous_const (y := (p.2.val:ℝ)/N.val)).smul (C.continuous_point _))

theorem regular_point (N : ℕ+) (t : S) (p : ((M.ruler a).mesh N).Node) :
    C.finePoint a N t p=(M.ruler t).meshPoint N 0 p := by
  let e : M.cycle.Node := p.1
  let z := (p.2.val:ℝ)/N.val
  refine (congrArg₂ (fun x y : ℝ × ℝ => lineMap x y z) (C.agrees t e) (C.agrees t (M.cycle.perm e))).trans ?_
  simp only [HeightRuler.meshPoint,HeightRuler.subedge,lineMap_apply_module,map_add,map_smul]
  rfl

noncomputable def chart (N : ℕ+) (t : T) : SectionChart V :=
  ⟨(M.ruler a).flatCycle N,fun q => C.finePoint a N t (((M.ruler a).flatNodes N).symm q)⟩

theorem flatten_point (N : ℕ+) (t : T) (p : ((M.ruler a).mesh N).Node) :
    (C.chart a N t).point ((M.ruler a).flatten N p)=C.finePoint a N t p :=
  congrArg (C.finePoint a N t) (((M.ruler a).flatNodes N).symm_apply_apply p)

theorem regular_reading [Fintype V] [Nonempty V] (N : ℕ+) (t : S) (b : Bool) :
    (C.chart a N t).reads b ((M.ruler t).grid N 0 b) := by
  let r := M.ruler t
  let e : ChartEquiv (r.meshChart N 0) (C.chart a N t) := {
    nodes := (M.ruler a).flatNodes N
    perm := (M.ruler a).flatten_perm N
    slice := (M.ruler a).flatten_slice N
    point := fun p => (C.flatten_point a N t p).trans (C.regular_point a N t p) }
  exact (e.reads_iff b _).mp (r.rankedAt N 0 b)

theorem continuous_score (N : ℕ+) (u : T) (p : (C.chart a N u).cycle.Node) (b : Bool) :
    Continuous (fun t => (C.chart a N t).score b p) := by
  let e := ((M.ruler a).flatNodes N).symm p
  let j := ((M.ruler a).flatCycle N).slice p
  change Continuous (fun t => sliceScore j (axis b (C.finePoint a N t e)))
  cases b
  · exact (continuous_sliceScore j).comp (C.continuous_finePoint a N e).snd
  · exact (continuous_sliceScore j).comp (C.continuous_finePoint a N e).fst

theorem nearby [Fintype V] [Nonempty V] {u : T} (hu : u∈closure S) (N : ℕ+) (b : Bool) :
    ∃ t : S, (C.chart a N u).reads b ((M.ruler t).grid N 0 b) := by
  let D := (C.chart a N u).cycle
  let x (t : T) (p : D.Columns) := (C.chart a N t).score b p.val
  let y (t : T) (p : D.Rows) := (C.chart a N t).score (!b) p.val
  have close := eventually_rankedAt_limit D.incidence x y (x u) (y u)
    (fun p => (C.continuous_score a N u p.val b).continuousAt)
    (fun p => (C.continuous_score a N u p.val (!b)).continuousAt)
  obtain ⟨t,hs,ranks⟩ := ((mem_closure_iff_frequently.mp hu).and_eventually close).exists
  exact ⟨⟨t,hs⟩,ranks _ (C.regular_reading a N ⟨t,hs⟩ b)⟩

/-- When the limiting normalized segments are still disjoint, every
sufficiently fine regular grid reaches a reading of the boundary chart. -/
theorem moves_to_limit [CompactSpace T] [Nonempty T] [PreconnectedSpace S] [Fintype V] [Nonempty V]
    (regular : (C.tracks a).Regular) {u : T} (hu : u∈closure S) :
    ∃ ε > (0:ℝ), ∀ N : ℕ+, 1/(N.val:ℝ)<ε → ∀ b, ∃ G,
      (C.chart a N u).reads b G ∧ Relation.EqvGen Move ((M.ruler a).grid N 0 b) G := by
  obtain ⟨ε,pos,ok⟩ := (C.tracks a).exists_clearance regular
  have clear : (M.tracks a).Clearance ε := by
    intro e f band t p q near
    simpa only [C.agrees_at a e t p,C.agrees_at a f t p,C.agrees_at a e t q,C.agrees_at a f t q]
      using ok e f band t.val p q near
  refine ⟨ε,pos,fun N small b => ?_⟩
  obtain ⟨t,read⟩ := C.nearby a hu N b
  exact ⟨_,read,M.moves_of_clearance a clear N small a t b⟩

end BoundarySections

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
