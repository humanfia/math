import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.ReadingReparam
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.WallJoining

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Set LeanEval.KnotTheory
open Submission.Lib.OrientedPolygonMoves Submission.Lib.RectangularDiagrams
open Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap

/-- Changing the slicing direction in the hemisphere of the two-line grid. -/
def DirectionInvariant : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (A B : SliceFrame V),
    A.cycle.next = B.cycle.next → A.pos = B.pos →
    A.normal depthAxis < 0 → B.normal depthAxis < 0 → A.Compatible B

theorem exists_negative_height {S : Set R3} (hS : S.Countable) :
    ∃ f : R3 →L[ℝ] ℝ, f depthAxis < 0 ∧ InjOn f S := by
  let U := {f : R3 →L[ℝ] ℝ | f depthAxis < 0}
  have hopen : IsOpen U := isOpen_lt (ContinuousLinearMap.apply ℝ ℝ depthAxis).continuous continuous_const
  have witness : -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) ∈ U := by
    change (-1 : ℝ) < 0
    norm_num
  obtain ⟨f,hf,hn⟩ := (dense_separating_heights hS).exists_mem_open hopen ⟨_,witness⟩
  exact ⟨f,hn,hf⟩

theorem finite_vertices {L : Set PLKnot} (hL : L.Finite) : (vertexSet L).Finite :=
  hL.biUnion (fun P _ => P.vertices.finite_toSet)

namespace PolygonStages

variable {I : Type*}

/-- Read the original vertex lists as a fixed movie, with any height
that separates their vertices. -/
def stationaryFamily (P : I → PLKnot) (simple : ∀ i, (P i).IsSimple)
    (disjoint : ∀ i j, i ≠ j → Disjoint (P i).image (P j).image)
    (h : R3 →L[ℝ] ℝ) (hn : h depthAxis ≠ 0) (sep : InjOn h (vertexSet (range P))) : PolygonStages I where
  arity i := (P i).vertices.length
  poly _ := P
  length _ _ := rfl
  continuous_pos _ _ := continuous_const
  simple _ := simple
  disjoint _ := disjoint
  height := h
  transverse := hn
  stationary _ _ _ := rfl
  separates := sep

/-- Use the same labeled edges and polygon clocks at a single frame, changing
only the height functional. Keeping the arities lets the vertex labels agree
definitionally even when the lists were changing during the original movie. -/
def pause (M : PolygonStages I) (t : unitInterval)
    (h : R3 →L[ℝ] ℝ) (hn : h depthAxis ≠ 0) (sep : InjOn h (vertexSet (range (M.poly t)))) :
    PolygonStages I where
  arity := M.arity
  poly _ := M.poly t
  length _ := M.length t
  continuous_pos _ _ := continuous_const
  simple _ := M.simple t
  disjoint _ := M.disjoint t
  height := h
  transverse := hn
  stationary _ _ _ := rfl
  separates := sep

def negateHeight (M : PolygonStages I) : PolygonStages I :=
  { M with
    height := -M.height
    transverse := neg_ne_zero.mpr M.transverse
    stationary := fun t i k => congrArg Neg.neg (M.stationary t i k)
    separates := fun _ ha _ hb eq => M.separates ha hb (neg_injective eq) }

end PolygonStages

/-- A labeled polygon presentation at a specified time, with a ruler and a
normal pointing into the same hemisphere as the grid height. -/
structure PolygonReading (L : Set PLKnot) where
  I : Type
  stages : PolygonStages I
  finite : Fintype I
  inhabited : Nonempty stages.Vertex
  time : unitInterval
  link : range (stages.poly time) = L
  negative : stages.height depthAxis < 0
  ruler : HeightRuler stages.cycles

namespace PolygonReading

variable {L M : Set PLKnot}

scoped instance (A : PolygonReading L) : Fintype A.I := A.finite
scoped instance (A : PolygonReading L) : Nonempty A.stages.Vertex := A.inhabited

def frame (A : PolygonReading L) : SliceFrame A.stages.Vertex := A.ruler.frame A.time

theorem exists_of_link (hl : IsLink L) (ne : L.Nonempty) : Nonempty (PolygonReading L) := by
  classical
  let P (i : L) := i.val
  have rangeP : range P = L := Subtype.range_coe
  obtain ⟨f,hn,hf⟩ := exists_negative_height (finite_vertices hl.1).countable
  let S := PolygonStages.stationaryFamily P (fun i => hl.2.1 _ i.property)
    (fun i j diff => hl.2.2 i.property j.property (fun eq => diff (Subtype.ext eq))) f hn.ne
    (by rwa [rangeP])
  let : Fintype L := hl.1.fintype
  let : Nonempty L := nonempty_coe_sort.mpr ne
  exact ⟨⟨L,S,inferInstance,S.has_vertex,0,rangeP,hn,coarseRuler S.cycles⟩⟩

theorem nonempty_link (A : PolygonReading L) : L.Nonempty := by
  obtain ⟨v⟩ := A.inhabited
  rw [← A.link]
  exact ⟨_,mem_range_self v.1⟩

theorem compatible (inv : DirectionInvariant) (A : PolygonReading L) (B : PolygonReading M)
    (h : CarriesLink id L M) : A.frame.Compatible B.frame := by
  let VA := vertexSet (range (A.stages.poly A.time))
  let VB := vertexSet (range (B.stages.poly B.time))
  obtain ⟨f,neg,sep⟩ := exists_negative_height
    ((finite_vertices (finite_range (A.stages.poly A.time))).union
      (finite_vertices (finite_range (B.stages.poly B.time)))).countable
  let P := A.stages.pause A.time f neg.ne (sep.mono (subset_union_left (s := VA) (t := VB)))
  let Q := B.stages.pause B.time f neg.ne (sep.mono (subset_union_right (s := VA) (t := VB)))
  let : Nonempty P.Vertex := A.inhabited
  let : Nonempty Q.Vertex := B.inhabited
  obtain ⟨r,q,planes⟩ := exists_common_rulers P.cycles Q.cycles
  have first := inv _ A.frame (r.frame 0) rfl rfl A.negative neg
  have last := inv _ (q.frame 0) B.frame rfl rfl neg B.negative
  have middle : (r.frame 0).Compatible (q.frame 0) :=
    P.fine_grids_of_reparam Q r q 0 0 (by simpa only [P,Q,PolygonStages.pause,A.link,B.link] using h)
      rfl planes
  exact first.trans (middle.trans last)

private theorem identity_carries (L : Set PLKnot) : CarriesLink id L L :=
  ⟨fun p hp => ⟨p,hp,⟨OrderIso.refl _,fun _ => rfl,fun _ => rfl⟩⟩,fun p hp => ⟨p,hp,⟨OrderIso.refl _,fun _ => rfl,fun _ => rfl⟩⟩⟩

theorem compatible_self (inv : DirectionInvariant) (A B : PolygonReading L) :
    A.frame.Compatible B.frame := compatible inv A B (identity_carries _)

private def atStage {I : Type} [Fintype I] (Q : PolygonStages I) [Nonempty Q.Vertex]
    (t : unitInterval) (family : range (Q.poly t) = L) (neg : Q.height depthAxis < 0)
    (r : HeightRuler Q.cycles) : PolygonReading L :=
  ⟨I,Q,inferInstance,inferInstance,t,family,neg,r⟩

private theorem stage_compatible {I : Type} [Fintype I] (Q : PolygonStages I) [Nonempty Q.Vertex]
    (h₀ : range (Q.poly 0) = L) (h₁ : range (Q.poly 1) = M) (neg : Q.height depthAxis < 0)
    (r : HeightRuler Q.cycles) :
    (atStage Q 0 h₀ neg r).frame.Compatible (atStage Q 1 h₁ neg r).frame := by
  obtain ⟨ε,ep,good⟩ := r.fine_grids_equivalent
  refine ⟨ε,ep,fun N small b => ?_⟩
  change Relation.EqvGen Move ((r.frame 0).grid N b) ((r.frame 1).grid N b)
  rw [r.frame_grid,r.frame_grid]
  exact good N small 0 1 b

private theorem read_stage {I : Type} [Fintype I] [Nonempty I] (Q : PolygonStages I)
    (h₀ : range (Q.poly 0) = L) (h₁ : range (Q.poly 1) = M) (neg : Q.height depthAxis < 0) :
    ∃ (R : PolygonReading L) (S : PolygonReading M), R.frame.Compatible S.frame := by
  let : Nonempty Q.Vertex := Q.has_vertex
  let r := coarseRuler Q.cycles
  exact ⟨_,_,stage_compatible Q h₀ h₁ neg r⟩

/-- A constant-height sweep supplies actual readings on both sides. -/
theorem sweep {A B : Set PLKnot} (h : LevelSweep A B) :
    ∃ (R : PolygonReading A) (S : PolygonReading B), R.frame.Compatible S.frame := by
  classical
  obtain ⟨I,P,fin,ha,hb⟩ := stages_of_sweep h
  let : Fintype I := Fintype.ofFinite _
  have ne : A.Nonempty := by cases h; exact insert_nonempty _ _
  let : Nonempty I := range_nonempty_iff_nonempty.mp (ha ▸ ne)
  rcases lt_or_gt_of_ne P.transverse with neg|pos
  · exact read_stage P ha hb neg
  · exact read_stage P.negateHeight ha hb (neg_neg_of_pos pos)

private def Related (L M : Set PLKnot) : Prop :=
  (Nonempty (PolygonReading L) ↔ Nonempty (PolygonReading M)) ∧
  ∀ (A : PolygonReading L) (B : PolygonReading M), A.frame.Compatible B.frame

private theorem related_trans {K : Set PLKnot} (h : Related L M) (k : Related M K) :
    Related L K := by
  refine ⟨h.1.trans k.1,fun A B => ?_⟩
  obtain ⟨C⟩ := h.1.mp ⟨A⟩
  exact (h.2 A C).trans (k.2 C B)

private theorem related_of_carries (inv : DirectionInvariant) (hl : IsLink L) (hm : IsLink M)
    (h : CarriesLink id L M) : Related L M := by
  refine ⟨⟨?_,?_⟩,fun A B => compatible inv A B h⟩
  · rintro ⟨A⟩
    obtain ⟨P,hP⟩ := A.nonempty_link
    obtain ⟨Q,hQ,_⟩ := h.1 P hP
    exact exists_of_link hm ⟨Q,hQ⟩
  · rintro ⟨B⟩
    obtain ⟨Q,hQ⟩ := B.nonempty_link
    obtain ⟨P,hP,_⟩ := h.2 Q hQ
    exact exists_of_link hl ⟨P,hP⟩

theorem of_polygon_moves (inv : DirectionInvariant) (chain : Relation.EqvGen Step L M)
    (A : PolygonReading L) (B : PolygonReading M) : A.frame.Compatible B.frame := by
  suffices rel : Related L M from rel.2 A B
  clear A B
  induction chain with
  | rel L M h =>
    cases h with
    | reparam hl hm h => exact related_of_carries inv hl hm h
    | expand S P Q old _ hl hm triangle clearDisk =>
      obtain ⟨K,hk,s⟩ := expansion_level_sweep old hl hm triangle clearDisk
      obtain ⟨U,V,uv⟩ := sweep s
      have hK : IsLink K := U.link ▸ U.stages.is_link U.time
      refine related_trans (related_of_carries inv hl hK hk)
        ⟨⟨fun _ => ⟨V⟩, fun _ => ⟨U⟩⟩,fun A B => ?_⟩
      exact (compatible_self inv A U).trans (uv.trans (compatible_self inv V B))
  | refl => exact ⟨Iff.rfl,compatible_self inv⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm,fun A B => (ih.2 B A).symm⟩
  | trans _ _ _ _ _ h k => exact related_trans h k

end PolygonReading

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
