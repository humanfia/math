import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.PolygonalImage
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.GraphStraightening

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Filter LeanEval.KnotTheory
open Lib.PolygonalMoves Lib.OrientedPolygonMoves Lib.PolyhedralRegions
open Piccirillo__triangleMovesOfFinitePLLinkMap (carrier component_subset Realization)
open Piccirillo__rectangularLinkOfGridReading (finitePL_refl)
open scoped Topology

/-- Transfer one oriented move through a homeomorphism that is already
piecewise affine near the edges of both boundary links. -/
abbrev TriangleStepComparison :=
  ∀ (L M X Y : Set PLKnot) (h : R3 ≃ₜ R3), Step L M →
    (∀ x ∈ carrier L ∪ carrier M, AffineGerm h x) →
    IsLink X → IsLink Y → CarriesLink h L X → CarriesLink h M Y → PolygonalEquivalence X Y

private theorem valid_chain {L M : Set PLKnot} (h : Relation.EqvGen Step L M) :
    IsLink L ↔ IsLink M := by
  induction h with
  | rel _ _ step =>
    cases step with
    | reparam a b _ => exact ⟨fun _ => b,fun _ => a⟩
    | expand _ _ _ _ _ a b _ _ => exact ⟨fun _ => b,fun _ => a⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h k => exact h.trans k

/-- All the intermediate polygons of a finite triangle chain fit in one
finite graph. A single regularization of this graph serves at every step. -/
theorem chain_on_finite_graph (one : TriangleStepComparison) {L M : Set PLKnot}
    (r : Relation.EqvGen Step L M) (hL : IsLink L) :
    ∃ F : Finset (Set PLKnot), L ∈ F ∧ M ∈ F ∧ (∀ A ∈ F, IsLink A) ∧
      ∀ h : R3 ≃ₜ R3, (∀ A ∈ F, ∀ x ∈ carrier A, AffineGerm h x) →
      ∀ X Y, IsLink X → IsLink Y → CarriesLink h L X → CarriesLink h M Y → PolygonalEquivalence X Y := by
  classical
  induction r with
  | rel L M step =>
    refine ⟨{L,M},by simp,by simp,?_,?_⟩
    · intro A hA
      rcases Finset.mem_insert.mp hA with rfl | h
      · exact hL
      · exact (Finset.mem_singleton.mp h).symm ▸ (valid_chain (.rel L M step)).mp hL
    · intro h reg X Y
      exact one L M X Y h step (fun x hx => hx.elim (reg L (by simp) x) (reg M (by simp) x))
  | refl L =>
    exact ⟨{L},by simp,by simp,fun A ha => (Finset.mem_singleton.mp ha).symm ▸ hL,
      fun _ _ _ _ _ _ hx hy => same_polygonal_reading hx hy⟩
  | symm L M r ih =>
    obtain ⟨F,hL',hM,ok,move⟩ := ih ((valid_chain r).mpr hL)
    exact ⟨F,hM,hL',ok,fun h reg X Y hX hY hx hy => polygonal_symm (move h reg Y X hY hX hy hx)⟩
  | trans L M N a _ left right =>
    obtain ⟨F,al,am,af,left⟩ := left hL
    have hM := (valid_chain a).mp hL
    obtain ⟨G,_,bn,bg,right⟩ := right hM
    refine ⟨F ∪ G,Finset.mem_union_left _ al,Finset.mem_union_right _ bn,?_,?_⟩
    · intro A hA
      exact (Finset.mem_union.mp hA).elim (af A) (bg A)
    · intro h reg X Y hX hY hx hy
      have fr := fun A ha => reg A (Finset.mem_union_left G ha)
      have gr := fun A ha => reg A (Finset.mem_union_right F ha)
      obtain ⟨Z,hZ,mid⟩ := polygonal_image_of_germs h hM (fr M am)
      exact polygonal_trans (left h fr X Z hX hZ hx mid) (right h gr Z Y hZ hY mid hy)

/-- Move a polygonal link off any compact obstacle by a finite PL ambient
translation on its carrier. -/
theorem displace_link {L : Set PLKnot} (hL : IsLink L) {K : Set R3} (hK : IsCompact K) :
    ∃ D : Set PLKnot, IsLink D ∧ carrier D ⊆ Kᶜ ∧ PolygonalEquivalence L D := by
  obtain ⟨r,away⟩ := translated_outside hL.1 hK
  obtain ⟨v,big⟩ := NormedSpace.exists_lt_norm ℝ R3 r
  obtain ⟨k,_,pl,_,_,_,eq⟩ := relative_translation_path (fun t : ℝ => t • v)
    (continuous_id.smul continuous_const) (carrier_isCompact hL.1) isOpen_univ
    (fun _ _ _ => mem_univ _) 0 1
  let F := Realization.ofPL k pl
  refine ⟨F.poly '' L,F.link hL,?_,k,pl,?_,?_⟩
  · intro x hx
    obtain ⟨_,⟨P,hP,rfl⟩,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨z,hz,rfl⟩ := F.image P ▸ hx
    have zz := component_subset hP hz
    have kz : k z = z+v := by simpa using eq z zz
    exact kz.symm ▸ away v big z zz
  · exact fun P hp => ⟨F.poly P,mem_image_of_mem _ hp,F.oriented P⟩
  · rintro _ ⟨P,hp,rfl⟩
    exact ⟨P,hp,F.oriented P⟩

/-- A graph straightening and transfer across individual disks suffice for
comparison on a compactly supported link germ. The graph is chosen from an
actual finite chain between the source and a distant fixed copy. -/
theorem polygon_pair_of_graph_comparison (edges : SegmentStraightening) (one : TriangleStepComparison)
    {L M : Set PLKnot} (hL : IsLink L) (hM : IsLink M) (h : R3 ≃ₜ R3) (ch : CompactAmbient h)
    (near : ∀ x ∈ carrier L, AffineGerm h x) (carry : CarriesLink h L M) : PolygonalEquivalence L M := by
  classical
  obtain ⟨K,hK,off⟩ := ch
  obtain ⟨D,hD,away,move⟩ := displace_link hL hK
  obtain ⟨F,lF,dF,ok,transfer⟩ := chain_on_finite_graph one ((polygonal_iff_triangle_chain hL hD).mp move) hL
  let all := ⋃ A ∈ F, A
  have fin : all.Finite := F.finite_toSet.biUnion (fun A ha => (ok A ha).1)
  have sub (A) (ha : A ∈ F) : carrier A ⊆ carrier all := by
    intro x hx
    obtain ⟨P,hp,hx⟩ := mem_iUnion₂.mp hx
    exact component_subset (mem_iUnion₂.mpr ⟨A,ha,hp⟩) hx
  have mark := (compact_cut_segments (carrier_segments hL.1)).2.union (compact_cut_segments (carrier_segments hD.1)).2
  have reg : ∀ x ∈ carrier L ∪ carrier D, AffineGerm h x := by
    rintro x (hx|hx)
    · exact near x hx
    · exact (germ_of_PL finitePL_refl x).congr
        (Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds (away hx)) (fun _ hy => (off hy).symm))
  obtain ⟨g,_,agree,germs⟩ := straighten_polygonal_graph edges (carrier_segments fin) mark
    (union_subset (sub L lF) (sub D dF)) h ⟨K,hK,off⟩ reg
  have rep : CarriesLink id D D := ⟨fun P hp => ⟨P,hp,Lib.RibbonBoundary.carries_id _⟩,
    fun P hp => ⟨P,hp,Lib.RibbonBoundary.carries_id _⟩⟩
  have p := transfer g (fun A ha x hx => germs _ (sub A ha hx)) M D hM hD
    (carries_of_eq_on_carrier carry (agree.mono subset_union_left))
    (carries_of_eq_on_carrier rep (fun x hx => (agree (Or.inr hx)).trans (off (away hx))))
  exact polygonal_trans move (polygonal_symm p)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
