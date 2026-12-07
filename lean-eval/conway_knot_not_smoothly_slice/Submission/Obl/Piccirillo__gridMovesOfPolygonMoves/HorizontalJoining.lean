import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SlabPlacements

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.CriticalSlab

open Set Submission.Lib.RectangularDiagrams

abbrev chamber := Ioi (0 : unitInterval)
def regularEnd : chamber := ⟨1,show (0:unitInterval)<1 from zero_lt_one⟩

/-- A regular chamber ending at the common singular polygon. -/
structure Approach {V : Type*} (S : CriticalSlab V) (D : SlicedCycle V) where
  movie : HorizontalMovie D S.edge unitInterval
  regular : ∀ t∈chamber, StrictMono (movie.frame t).height
  geometry : (movie.frame 0).geometry=S.geometry
  planes : (movie.frame 0).height=S.plane
  labels : S.Occupies 1 D

namespace Approach

variable {V : Type*} {S : CriticalSlab V} {D : SlicedCycle V} (L : S.Approach D)

def endpoint := (L.movie.on chamber L.regular).frame regularEnd

noncomputable def chart (N : ℕ+) := (L.movie.sections chamber L.regular).chart regularEnd N 0

theorem measured (N : ℕ+) : MeasuredSections S.geometry S.plane N (L.chart N) := by
  rw [←L.geometry,←L.planes]
  exact L.movie.measured chamber L.regular regularEnd 0 N

theorem occupies (N : ℕ+) : S.Occupies N (L.chart N).cycle := by
  have scale (v : V) (h : D.level v∈Icc (S.lower*(1:ℕ+).val) ((S.lower+1)*(1:ℕ+).val)) :
      (L.chart N).cycle.level v∈Icc (S.lower*N.val) ((S.lower+1)*N.val) := by
    have lo : S.lower≤D.level v := by simpa using h.1
    have hi : D.level v≤S.lower+1 := by simpa using h.2
    exact ⟨Nat.mul_le_mul_right _ lo,Nat.mul_le_mul_right _ hi⟩
  refine ⟨L.labels.next,scale _ L.labels.source,scale _ L.labels.target,fun v va vb => ?_⟩
  have h : D.level v<S.lower ∨ S.lower+1<D.level v := by simpa using L.labels.away v va vb
  exact h.imp (fun l => Nat.mul_lt_mul_of_pos_right l N.2) (fun r => Nat.mul_lt_mul_of_pos_right r N.2)

theorem reaches [Fintype V] [Nonempty V] (A : PlaneBasis) : ∃ ε > (0:ℝ), ∀ N : ℕ+, 1/(N.val:ℝ)<ε →
    ∀ b, ∃ G, ((L.chart N).transformed A).reads b G ∧ Relation.EqvGen Move (L.endpoint.grid N b) G := by
  let : PreconnectedSpace chamber := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  have meet : (0 : unitInterval)∈closure chamber := by
    rw [closure_Ioi' (show chamber.Nonempty from ⟨1,show (0 : unitInterval)<1 from zero_lt_one⟩)]
    exact (show (0:unitInterval)≤0 from le_rfl)
  exact L.movie.reaches A chamber L.regular regularEnd meet

end Approach

/-- Cross an isolated horizontal wall. One choice of transverse axes
serves both approaches and all subdivisions of the original polygon. -/
theorem join_approaches {V : Type*} [Fintype V] [Nonempty V] {S : CriticalSlab V} {D E : SlicedCycle V}
    (L : S.Approach D) (R : S.Approach E) (fixed : ∀ v, v≠S.edge → v≠S.after → D.level v=E.level v) :
    L.endpoint.Compatible R.endpoint := by
  let points (N : ℕ+) := range (L.chart N).point ∪ range (R.chart N).point
  have count (N : ℕ+) : (points N).Countable := (countable_range _).union (countable_range _)
  obtain ⟨A,iso,generic⟩ := S.flat.isolate (countable_iUnion count)
  obtain ⟨δ,δpos,left⟩ := L.reaches A
  obtain ⟨η,ηpos,right⟩ := R.reaches A
  refine ⟨min δ η,lt_min δpos ηpos,fun N fine b => ?_⟩
  obtain ⟨G,rg,fg⟩ := left N (lt_min_iff.mp fine).1 b
  obtain ⟨H,rh,fh⟩ := right N (lt_min_iff.mp fine).2 b
  have turn := S.join A N iso (L.occupies N) (R.occupies N)
    (fun v va vb => congrArg (·*N.val) (fixed v va vb)) (L.measured N) (R.measured N)
    (fun i => (generic i).mono (subset_iUnion points N)) rg rh
  exact .trans _ _ _ fg (.trans _ _ _ turn (.symm _ _ fh))

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.CriticalSlab
