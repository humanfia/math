import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.WallCrossing

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap Submission.Lib.RectangularDiagrams

namespace SliceFrame

/-- Link two physical frames at every sufficiently fine common resolution. -/
def Compatible {V W : Type*} [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
    (A : SliceFrame V) (B : SliceFrame W) : Prop :=
  ∃ ε > (0:ℝ), ∀ N : ℕ+, 1/(N.val:ℝ)<ε → ∀ b, Relation.EqvGen Move (A.grid N b) (B.grid N b)

namespace Compatible

variable {I J K : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype K] [Nonempty K]
  {A : SliceFrame I} {B : SliceFrame J} {C : SliceFrame K}

theorem refl (A : SliceFrame I) : A.Compatible A := ⟨1,zero_lt_one,fun _ _ _ => .refl _⟩

theorem symm (h : A.Compatible B) : B.Compatible A := by
  obtain ⟨ε,pos,go⟩ := h
  exact ⟨ε,pos,fun N small b => .symm _ _ (go N small b)⟩

theorem trans (h : A.Compatible B) (k : B.Compatible C) : A.Compatible C := by
  obtain ⟨ε,pos,first⟩ := h
  obtain ⟨δ,dpos,last⟩ := k
  exact ⟨min ε δ,lt_min pos dpos,fun N fine b => .trans _ _ _
    (first N (lt_min_iff.mp fine).1 b) (last N (lt_min_iff.mp fine).2 b)⟩

end Compatible
end SliceFrame

namespace WallGeometry

variable {V : Type*} (P : WallGeometry V)

theorem ext_data {P Q : WallGeometry V} (cycle : P.next=Q.next) (point : P.pos=Q.pos)
    (normal : P.normal=Q.normal) (planes : P.height=Q.height) : P=Q := by
  cases P
  cases Q
  congr

noncomputable def turn (s : ℝ) : WallGeometry V where
  next := P.next
  long := P.long
  pos v := spatialTurn P.normal s (P.pos v)
  embedded := by
    intro p q eq
    apply P.embedded
    apply spatialTurn_injective P.transverse s
    simpa only [spatialTurn_line] using eq
  normal := P.normal
  transverse := P.transverse
  height := P.height
  monotone := P.monotone
  sloped v := by simpa only [spatialTurn_height P.transverse] using P.sloped v

theorem turn_candidate (s : ℝ) (e : V) (j : ℤ) :
    (P.turn s).candidate e j=screenTurn s (P.candidate e j) := by
  simp only [candidate,altitude,turn,spatialTurn_height P.transverse,← spatialTurn_line,spatialTurn_screen]

theorem turn_generic [Finite V] (Q : ℕ+ → WallGeometry V) :
    ∃ s : ℝ, ∀ N, ((Q N).turn s).Generic := by
  let points (i : ℕ+ × V × ℤ) := (Q i.1).candidate i.2.1 i.2.2
  obtain ⟨s,_,good⟩ := generic_screen_turn (countable_range points) zero_lt_one
  refine ⟨s,fun N b p ⟨⟨v,j⟩,hp⟩ q ⟨⟨w,k⟩,hq⟩ eq => ?_⟩
  subst p
  subst q
  simp only [turn_candidate] at eq ⊢
  exact congrArg (screenTurn s) (good b (mem_range_self (f := points) (N,v,j))
    (mem_range_self (f := points) (N,w,k)) eq)

theorem moves_of_same [Fintype V] [Nonempty V] {P Q : WallGeometry V}
    (same : P=Q) (gen : P.Generic) (a : P.Indices) (d : Q.Indices) {b : Bool} {G H : Grid}
    (g : a.chart.reads b G) (h : d.chart.reads b H) : Relation.EqvGen Move G H := by
  subst Q
  exact Indices.wall_moves gen a d g h

end WallGeometry

namespace WallMovie

variable {V T : Type*} [TopologicalSpace T] (F : WallMovie V T)

noncomputable def turn (s : ℝ) : WallMovie V T where
  cycle := F.cycle
  point t v := spatialTurn (F.normal t) s (F.point t v)
  continuous_point v := continuous_spatialTurn_apply F.continuous_normal F.transverse continuous_const
    (F.continuous_point v)
  embedded t := by
    intro u v eq
    apply F.embedded t
    apply spatialTurn_injective (F.transverse t) s
    simpa only [spatialTurn_line] using eq
  normal := F.normal
  continuous_normal := F.continuous_normal
  transverse := F.transverse
  height := F.height
  continuous_height := F.continuous_height
  monotone := F.monotone
  at_vertex t v := (F.at_vertex t v).trans (spatialTurn_height (F.transverse t) _ _).symm
  sloped t v := by simpa only [spatialTurn_height (F.transverse t)] using F.sloped t v

theorem turn_geometry (s : ℝ) (N : ℕ+) (t : T) :
    (F.turn s).geometry N t=(F.geometry N t).turn s := rfl

theorem compatible_turn [Fintype V] [Nonempty V] (S : Set T) (reg : ∀ t∈S, StrictMono (F.height t))
    (s : ℝ) (t : S) :
    ((F.on S reg).frame t).Compatible (((F.turn s).on S reg).frame t) := by
  let A := (F.on S reg).frame t
  have eq : ((A.screen_movie s).frame 1) = (((F.turn s).on S reg).frame t) := by
    apply SliceFrame.ext (A := (A.screen_movie s).frame 1) (B := ((F.turn s).on S reg).frame t) rfl _ rfl rfl
    funext v
    change spatialTurn (F.normal t) ((1:ℝ)*s) (F.point t v)=spatialTurn (F.normal t) s (F.point t v)
    rw [one_mul]
  exact eq ▸ A.moves_to_screen_turn s

end WallMovie

namespace WallMovie

variable {V T U : Type*} [Fintype V] [Nonempty V]
  [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [PseudoMetricSpace U] [CompactSpace U] [Nonempty U]
  (F : WallMovie V T) (K : WallMovie V U) (S : Set T) (R : Set U)
  (fs : ∀ t∈S, StrictMono (F.height t)) (kr : ∀ t∈R, StrictMono (K.height t))
  [PreconnectedSpace S] [PreconnectedSpace R]

private theorem join_generic {u : T} {v : U} (hu : u∈closure S) (hv : v∈closure R)
    (same : ∀ N, F.geometry N u=K.geometry N v) (generic : ∀ N, (F.geometry N u).Generic)
    (a : S) (c : R) : ((F.on S fs).frame a).Compatible ((K.on R kr).frame c) := by
  obtain ⟨ε,pos,left⟩ := F.moves_to_wall S fs a hu
  obtain ⟨δ,dpos,right⟩ := K.moves_to_wall R kr c hv
  refine ⟨min ε δ,lt_min pos dpos,fun N small b => ?_⟩
  obtain ⟨G,hg,l⟩ := left N (lt_min_iff.mp small).1 a b
  obtain ⟨H,hh,r⟩ := right N (lt_min_iff.mp small).2 c b
  have mid := WallGeometry.moves_of_same (same N) (generic N) _ _ hg hh
  exact .trans _ _ _ l (.trans _ _ _ mid (.symm _ _ r))

/-- Join two chambers across a possibly multiple vertex-height collision.
The vertices may be assigned in different orders on either side. -/
theorem join {u : T} {v : U} (hu : u∈closure S) (hv : v∈closure R)
    (cycle : F.cycle.next=K.cycle.next) (point : F.point u=K.point v)
    (normal : F.normal u=K.normal v) (planes : F.height u=K.height v)
    (a : S) (c : R) : ((F.on S fs).frame a).Compatible ((K.on R kr).frame c) := by
  have same (N : ℕ+) : F.geometry N u=K.geometry N v :=
    WallGeometry.ext_data cycle point normal (congrArg (fun z => interpolatePlanes z N) planes)
  obtain ⟨s,good⟩ := WallGeometry.turn_generic (fun N => F.geometry N u)
  have move := join_generic (F.turn s) (K.turn s) S R fs kr hu hv
    (fun N => congrArg (fun P : WallGeometry V => P.turn s) (same N)) good a c
  exact ((F.compatible_turn S fs s a).trans move).trans (K.compatible_turn R kr s c).symm

end WallMovie

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
