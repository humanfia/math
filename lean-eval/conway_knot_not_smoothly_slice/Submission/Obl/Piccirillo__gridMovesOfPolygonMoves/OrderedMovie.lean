import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SweepGrids

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Set LeanEval.KnotTheory AffineMap Submission.Lib.RectangularDiagrams

/-- A continuous motion with a fixed ordering of vertex levels. The levels can
move and the slicing functional may change, provided it remains transverse to
the screen. Several vertices can occupy one prescribed level. -/
structure OrderedMovie (V T : Type*) [TopologicalSpace T] where
  cycle : SlicedCycle V
  point : T → V → R3
  continuous_point : ∀ v, Continuous (fun t => point t v)
  embedded : ∀ t, Function.Injective (fun p : V × Ico (0:ℝ) 1 =>
    lineMap (point t p.1) (point t (cycle.next p.1)) p.2.val)
  normal : T → R3 →L[ℝ] ℝ
  transverse : ∀ t, normal t depthAxis ≠ 0
  height : T → ℕ → ℝ
  continuous_height : ∀ j, Continuous (fun t => height t j)
  increasing : ∀ t, StrictMono (height t)
  at_vertex : ∀ t v, height t (cycle.level v) = normal t (point t v)

namespace OrderedMovie

variable {V T : Type*} [TopologicalSpace T] (M : OrderedMovie V T)

def snapshot (t : T) : CycleMovie V where
  next := M.cycle.next
  next_long := M.cycle.long
  point _ := M.point t
  continuous_point _ := continuous_const
  distinct _ := M.embedded t
  height := M.normal t
  transverse := M.transverse t
  stationary _ _ := rfl
  sloped v eq := M.cycle.sloped v ((M.increasing t).injective
    ((M.at_vertex t _).trans (eq.trans (M.at_vertex t v).symm)))

def ruler (t : T) : HeightRuler (M.snapshot t) :=
  ⟨M.cycle.level,M.height t,M.increasing t,M.at_vertex t⟩

private theorem continuous_sample (a : T) (e : M.cycle.Node) :
    Continuous (fun t => (M.ruler t).sample 0 e) := by
  let f (t : T) := (M.height t ((M.ruler a).ordinal e)-M.height t (M.cycle.level e.1)) /
    (M.height t (M.cycle.level (M.cycle.next e.1))-M.height t (M.cycle.level e.1))
  have cont : Continuous f :=
    ((M.continuous_height _).sub (M.continuous_height _)).div
      ((M.continuous_height _).sub (M.continuous_height _))
      (fun t => sub_ne_zero.mpr ((M.increasing t).injective.ne (M.cycle.sloped _)))
  change Continuous (fun t => lineMap (M.point t e.1) (M.point t (M.cycle.next e.1)) (f t))
  simp only [lineMap_apply_module]
  exact ((continuous_const.sub cont).smul (M.continuous_point _)).add (cont.smul (M.continuous_point _))

private theorem continuous_meshPoint (a : T) (N : ℕ+) (p : ((M.ruler a).mesh N).Node) :
    Continuous (fun t => (M.ruler t).meshPoint N 0 p) := by
  change Continuous (fun t => screen (lineMap ((M.ruler t).sample 0 p.1)
    ((M.ruler t).sample 0 (M.cycle.perm p.1)) ((p.2.val:ℝ)/N.val)))
  apply screen.continuous.comp
  simp only [lineMap_apply_module]
  exact ((continuous_const (y := 1-(p.2.val:ℝ)/N.val)).smul (M.continuous_sample a p.1)).add
    ((continuous_const (y := (p.2.val:ℝ)/N.val)).smul (M.continuous_sample a (M.cycle.perm p.1)))

noncomputable def tracks (a : T) : Tracks M.cycle.Node T where
  band := (M.ruler a).tracks.band
  lo e t := (M.ruler t).tracks.lo e 0
  hi e t := (M.ruler t).tracks.hi e 0
  cont_lo e := screen.continuous.comp (M.continuous_sample a ((M.ruler a).lowNode e))
  cont_hi e := screen.continuous.comp (M.continuous_sample a ((M.ruler a).highNode e))

theorem regular_tracks (a : T) : (M.tracks a).Regular := by
  let r := M.ruler a
  intro e f ne band
  have lo : r.ordinal (r.lowNode e) = r.ordinal (r.lowNode f) :=
    (Nat.cast_inj (R := ℤ)).mp band
  have hi : r.ordinal (r.highNode e) = r.ordinal (r.highNode f) :=
    (r.high_ordinal e).trans ((congrArg (·+1) lo).trans (r.high_ordinal f).symm)
  refine ⟨?_,?_,fun t => ((M.ruler t).tracks_regular e f ne band).2.2 0⟩
  · by_cases eq : r.lowNode e = r.lowNode f
    · exact .inl (fun t => congrArg (fun v => screen ((M.ruler t).sample 0 v)) eq)
    · exact .inr (fun t he => eq ((M.ruler t).screen_injective_on_slice 0 lo he))
  · by_cases eq : r.highNode e = r.highNode f
    · exact .inl (fun t => congrArg (fun v => screen ((M.ruler t).sample 0 v)) eq)
    · exact .inr (fun t he => eq ((M.ruler t).screen_injective_on_slice 0 hi he))

private noncomputable def points (a : T) (N : ℕ+) (i : ℤ) :
    SectionPoints {p : ((M.ruler a).mesh N).Node // ((M.ruler a).mesh N).slice p%2=i} T where
  level p := ((M.ruler a).mesh N).slice p.val
  point t p := (M.ruler t).meshPoint N 0 p.val
  continuous_point p := M.continuous_meshPoint a N p.val
  unique t _ _ lev eq := Subtype.ext ((M.ruler t).meshPoint_same_slice N 0 lev eq)

noncomputable def sampling (a : T) (N : ℕ+) : Sampling ((M.ruler a).mesh N).incidence (M.tracks a) where
  col := M.points a N 1
  row := M.points a N 0
  band := HeightRuler.meshBand N
  clock := HeightRuler.meshClock N
  edge := ((M.ruler a).sampling N).edge
  adjacent := ((M.ruler a).sampling N).adjacent
  edge_band := ((M.ruler a).sampling N).edge_band
  on_col t := ((M.ruler t).sampling N).on_col 0
  on_row t := ((M.ruler t).sampling N).on_row 0

/-- A common clearance suffices even for an open parameter interval. -/
theorem moves_of_clearance [PreconnectedSpace T] [Fintype V] [Nonempty V] (a : T)
    {ε : ℝ} (h : (M.tracks a).Clearance ε) (N : ℕ+) (small : 1/(N.val:ℝ)<ε) (t u : T) (s : Bool) :
    Relation.EqvGen Move ((M.ruler t).grid N 0 s) ((M.ruler u).grid N 0 s) := by
  obtain ⟨n,c,r,c₁,r₁,src⟩ := (M.ruler t).grid_ranks N 0 s
  obtain ⟨m,d,q,c₂,r₂,dst⟩ := (M.ruler u).grid_ranks N 0 s
  obtain rfl : n=m := by simpa using Fintype.card_congr (c.symm.trans d)
  rw [src,dst]
  exact (M.sampling a N).grid_moves h ((M.ruler a).sampling_fine N small) s c₁ c₂ r₁ r₂

section

variable {U : Type*} [PseudoMetricSpace U] [CompactSpace U] [PreconnectedSpace U] (F : OrderedMovie V U)
  [Fintype V] [Nonempty V]

/-- Any sufficiently fine common mesh gives equivalent grids at every pair
of times for which this ordered family is defined. The endpoint grids are
computed directly from their respective spatial positions and height data. -/
theorem fine_grids (a : U) : ∃ ε > (0:ℝ), ∀ N : ℕ+, 1/(N.val:ℝ)<ε → ∀ t u s,
    Relation.EqvGen Move ((F.ruler t).grid N 0 s) ((F.ruler u).grid N 0 s) := by
  have : Nonempty U := ⟨a⟩
  obtain ⟨ε,pos,h⟩ := (F.tracks a).exists_clearance (F.regular_tracks a)
  refine ⟨ε,pos,fun N small t u s => ?_⟩
  exact F.moves_of_clearance a h N small t u s

end

end OrderedMovie

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
