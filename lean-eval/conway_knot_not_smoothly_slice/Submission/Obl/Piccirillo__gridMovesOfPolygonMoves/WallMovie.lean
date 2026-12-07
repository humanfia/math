import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.FlatMesh
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.WallReadings

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open scoped Topology
open LeanEval.KnotTheory Set AffineMap Submission.Lib.RectangularDiagrams

/-- A motion allowing ordered physical planes to meet. The original polygon
edges stay transverse at the instant of a collision. -/
structure WallMovie (V T : Type*) [TopologicalSpace T] where
  cycle : SlicedCycle V
  point : T → V → R3
  continuous_point : ∀ v, Continuous (fun t => point t v)
  embedded : ∀ t, Function.Injective (fun p : V × Ico (0:ℝ) 1 =>
    lineMap (point t p.1) (point t (cycle.next p.1)) p.2.val)
  normal : T → R3 →L[ℝ] ℝ
  continuous_normal : Continuous normal
  transverse : ∀ t, normal t depthAxis≠0
  height : T → ℕ → ℝ
  continuous_height : ∀ j, Continuous (fun t => height t j)
  monotone : ∀ t, Monotone (height t)
  at_vertex : ∀ t v, height t (cycle.level v) = normal t (point t v)
  sloped : ∀ t v, normal t (point t (cycle.next v))≠normal t (point t v)

namespace WallMovie

variable {V T : Type*} [TopologicalSpace T] (F : WallMovie V T)

def on (S : Set T) (reg : ∀ t∈S, StrictMono (F.height t)) : OrderedMovie V S where
  cycle := F.cycle
  point t := F.point t
  continuous_point v := (F.continuous_point v).comp continuous_subtype_val
  embedded t := F.embedded t
  normal t := F.normal t
  transverse t := F.transverse t
  height t := F.height t
  continuous_height j := (F.continuous_height j).comp continuous_subtype_val
  increasing t := reg t t.property
  at_vertex t := F.at_vertex t

noncomputable def geometry (N : ℕ+) (t : T) : WallGeometry V where
  next := F.cycle.next
  long := F.cycle.long
  pos := F.point t
  embedded := F.embedded t
  normal := F.normal t
  transverse := F.transverse t
  height := interpolatePlanes (F.height t) N
  monotone := interpolatePlanes_mono (F.monotone t) N
  sloped := F.sloped t

def indices (N : ℕ+) (t : T) : (F.geometry N t).Indices where
  level v := F.cycle.level v*N.val
  represents v := by
    change interpolatePlanes (F.height t) N ((F.cycle.level v*N.val:ℕ):ℤ)=F.normal t (F.point t v)
    rw [Nat.cast_mul,interpolatePlanes_multiple,F.at_vertex t]

theorem candidate_continuous (N : ℕ+) (j : ℤ) (v : V) :
    Continuous (fun t => (F.geometry N t).candidate v j) := by
  let f (t : T) := (interpolatePlanes (F.height t) N j-F.height t (F.cycle.level v)) /
    (F.height t (F.cycle.level (F.cycle.next v))-F.height t (F.cycle.level v))
  have den (t : T) : F.height t (F.cycle.level (F.cycle.next v))-F.height t (F.cycle.level v)≠0 := by
    rw [F.at_vertex,F.at_vertex]
    exact sub_ne_zero.mpr (F.sloped t v)
  have ratio : Continuous f :=
    ((interpolatePlanes_continuous _ F.continuous_height N j).sub (F.continuous_height _)).div
      ((F.continuous_height _).sub (F.continuous_height _)) den
  have formula (t : T) : (F.geometry N t).candidate v j =
      screen (lineMap (F.point t v) (F.point t (F.cycle.next v)) (f t)) := by
    simp only [WallGeometry.candidate,WallGeometry.altitude,geometry,f,F.at_vertex]
  simp_rw [formula]
  apply screen.continuous.comp
  simp only [lineMap_apply_module]
  exact ((continuous_const.sub ratio).smul (F.continuous_point v)).add (ratio.smul (F.continuous_point _))

theorem score_continuous (N : ℕ+) (u : T) (b : Bool) (p : (F.indices N u).cycle.Node) :
    Continuous (fun t => (F.indices N t).chart.score b p) := by
  let j := (F.indices N u).cycle.slice p
  change Continuous (fun t => sliceScore j (axis b ((F.geometry N t).candidate p.1 j)))
  apply (continuous_sliceScore j).comp
  cases b
  · exact (F.candidate_continuous N j p.1).snd
  · exact (F.candidate_continuous N j p.1).fst

theorem regular_reading [Fintype V] [Nonempty V] (S : Set T) (reg : ∀ t∈S, StrictMono (F.height t))
    (t : S) (N : ℕ+) (b : Bool) :
    (F.indices N t).chart.reads b (((F.on S reg).ruler t).grid N 0 b) :=
  ((F.on S reg).ruler t).flat_reading N 0 b

/-- The actual grid at all sufficiently nearby regular times refines the
limiting chart, including when several physical planes coincide. -/
theorem near_wall [Fintype V] [Nonempty V] (S : Set T) (reg : ∀ t∈S, StrictMono (F.height t))
    (u : T) (N : ℕ+) (b : Bool) : ∀ᶠ t in 𝓝 u, ∀ h : t∈S,
      (F.indices N u).chart.reads b (((F.on S reg).ruler ⟨t,h⟩).grid N 0 b) := by
  let D := (F.indices N u).cycle
  let x (t : T) (p : D.Columns) := (F.indices N t).chart.score b p.val
  let y (t : T) (p : D.Rows) := (F.indices N t).chart.score (!b) p.val
  have ranked := eventually_rankedAt_limit D.incidence x y (x u) (y u)
    (fun p => (F.score_continuous N u b p.val).continuousAt)
    (fun p => (F.score_continuous N u (!b) p.val).continuousAt)
  filter_upwards [ranked] with t transport h
  exact transport _ (F.regular_reading S reg ⟨t,h⟩ N b)

theorem sample_near_wall [Fintype V] [Nonempty V] (S : Set T) (reg : ∀ t∈S, StrictMono (F.height t))
    {u : T} (hu : u∈closure S) (N : ℕ+) (b : Bool) :
    ∃ t : S, (F.indices N u).chart.reads b (((F.on S reg).ruler t).grid N 0 b) := by
  obtain ⟨t,hs,h⟩ := (mem_closure_iff_frequently.mp hu).and_eventually (F.near_wall S reg u N b) |>.exists
  exact ⟨⟨t,hs⟩,h hs⟩

end WallMovie

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
