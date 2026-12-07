-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/GraphSaddleMovie.lean.
-- Adapted from o004/x0003 525c5ea, Submission/Obl/Piccirillo__rankOneOfSliceBraid/GraphSaddleMovie.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleChords

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Set Function Filter Topology LeanEval.KnotTheory
open Lib.RelativeGraphBraiding Lib.OrientedPolygonMoves Lib.PolygonMotion Lib.RibbonBoundary Lib.RibbonPresentation Lib.BraidBands
open Submission.Obl.Piccirillo__matchSplitRims (polygon_loop_range)
open SaddleReading.SaddleGerm
open scoped unitInterval

noncomputable section

/-- The already forward segments whose two marked ends stay fixed throughout
the relative braiding. -/
def markedSegments {κ : Type*} (a b : κ → R3) (V : Set R3) : Set R3 :=
  ⋃ i : {i // ForwardEdge (a i) (b i) ∧ a i ∈ V ∧ b i ∈ V}, segment ℝ (a i) (b i)

/-- Before the common exterior is braided, a polygon family follows its
directed edges and the specified straight local resolution chords. -/
structure PolygonResolution {κ : Type*} (a b : κ → R3) (O A : Set R3) (q : ℝ) (sw : Bool) (ι : Type*) where
  polygon : ι → PLKnot
  simple : ∀ i, (polygon i).IsSimple
  disjoint : Pairwise (fun i j => Disjoint (polygon i).image (polygon j).image)
  carrier : (⋃ i, (polygon i).image) = O ∪ projectiveTurn.H 1 '' A ∪ projectiveTurn.H 1 '' chordCarrier q sw
  pieces : ∀ i j, SaddlePiece a b q (vertex (polygon i) j) (vertex (polygon i) (j+1))

private def PolygonResolution.clocked {κ ι : Type*} {a b : κ → R3} {O A : Set R3} {q : ℝ} {sw : Bool}
    (L : PolygonResolution a b O A q sw ι) (H : TopAmbientIsotopy) (U : Set R3) (hq : q ∈ Ioo 0 (1/3:ℝ))
    (fix : EqOn (H.H 1) id U) (clocks : ∀ i, EdgeClock H (a i) (b i))
    (win : ∀ i j, projectiveTurn.H 1 '' (point q i j '' Icc 0 1) ⊆ U) : ClockedLink ι :=
  resolved_clocked_link a b U H fix clocks L.polygon L.simple L.disjoint
    (fun i j => (L.pieces i j).in_window hq win)

private theorem fixed_image {f : R3 → R3} {S T : Set R3} (fix : EqOn f id T) (sub : S ⊆ T) : f '' S = S :=
  ((fix.mono sub).image_eq).trans (image_id S)

/-- A simultaneous braiding of the common exterior of a normalized saddle.
The comparison is uniform for all sufficiently short pairs of resolving chords. -/
structure SaddleExterior {κ : Type*} (a b : κ → R3) (V O : Set R3) where
  H : TopAmbientIsotopy
  U : Set R3
  C : Set R3
  fix : EqOn (H.H 1) id U
  clocks : ∀ i, EdgeClock H (a i) (b i)
  marked : EqOn (H.H 1) id (markedSegments a b V)
  outside : projectiveTurn.H 1 '' C = H.H 1 '' O
  windows : ∀ᶠ q in 𝓝[>] (0:ℝ), q ∈ Ioo 0 (1/3:ℝ) ∧ DiskClear q C ∧
    ∀ i j, projectiveTurn.H 1 '' (point q i j '' Icc 0 1) ⊆ U

theorem saddle_exterior {κ : Type*} [Finite κ] {a b : κ → R3} {V W O : Set R3}
    (G : MarkedGraph a b V W) (marked : projectiveTurn.H 1 center ∈ W)
    (compact : IsCompact O) (apart : projectiveTurn.H 1 center ∉ O) : Nonempty (SaddleExterior a b V O) := by
  obtain ⟨H,U,ho,cover,fix,_,stay,clocks⟩ := braid_graph_clocks G
  have fix1 : EqOn (H.H 1) id U := fix (1:I)
  have mark := cover marked
  let C := projectiveTurn.H 1 ⁻¹' (H.H 1 '' O)
  let J := projectiveTurn.H 1
  have cj : Continuous J := projectiveTurn.continuous.uncurry_left 1
  have hj : Surjective J := RightInverse.surjective (projectiveTurn.inv_right 1)
  have closed : IsClosed C := (compact.image (H.continuous.uncurry_left 1)).isClosed.preimage cj
  have clear : SaddleReading.SaddleGerm.center ∉ C := by
    rintro ⟨x,hx,e⟩
    have he : H.H 1 x = H.H 1 (J center) := e.trans (fix1 mark).symm
    have eq : x = projectiveTurn.H 1 SaddleReading.SaddleGerm.center := LeftInverse.injective (H.inv_left 1) he
    exact apart (eq ▸ hx)
  have neigh : J ⁻¹' U ∈ 𝓝 SaddleReading.SaddleGerm.center := (ho.preimage cj).mem_nhds mark
  refine ⟨⟨H,U,C,fix1,clocks,?_,image_preimage_eq _ hj,?_⟩⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact stay (1:I) i.val i.property.1 i.property.2.1 i.property.2.2 hi
  · filter_upwards [admissible_windows closed clear neigh] with q window
    exact ⟨window.1,window.2.1,fun i j => image_subset_iff.mpr (window.2.2 i j)⟩

theorem SaddleExterior.carrier {κ : Type*} {a b : κ → R3} {V O A S : Set R3} {q : ℝ} {sw : Bool}
    (X : SaddleExterior a b V O) (win : ∀ i j, projectiveTurn.H 1 '' (point q i j '' Icc 0 1) ⊆ X.U)
    (arms : projectiveTurn.H 1 '' A ⊆ markedSegments a b V)
    (raw : S = O ∪ projectiveTurn.H 1 '' A ∪ projectiveTurn.H 1 '' chordCarrier q sw) :
    X.H.H 1 '' S = projectiveTurn.H 1 '' (X.C ∪ A ∪ chordCarrier q sw) := by
  have inU : projectiveTurn.H 1 '' chordCarrier q sw ⊆ X.U := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨t,⟨i,rfl⟩⟩ := mem_iUnion.mp hx
    exact win i _ (mem_image_of_mem _ (mem_image_of_mem _ t.property))
  rw [raw,image_union,image_union,fixed_image X.marked arms,fixed_image X.fix inU,← X.outside,
    image_union,image_union]

private theorem polygon_image {κ ι : Type*} {a b : κ → R3} {O A : Set R3} {q : ℝ} {sw : Bool}
    (L : PolygonResolution a b O A q sw ι) (H : TopAmbientIsotopy) (U : Set R3) (hq : q ∈ Ioo 0 (1/3:ℝ))
    (fix : EqOn (H.H 1) id U) (clocks : ∀ i, EdgeClock H (a i) (b i))
    (win : ∀ i j, projectiveTurn.H 1 '' (point q i j '' Icc 0 1) ⊆ U)
    :
    let M := L.clocked H U hq fix clocks win
    (⋃ i, range (M.curve i)) = H.H 1 '' (⋃ i, (L.polygon i).image) := by
  have each (i : ι) :
      range ((L.clocked H U hq fix clocks win).curve i) = H.H 1 '' (L.polygon i).image := by
    change range (H.H 1 ∘ loop (L.polygon i)) = _
    rw [range_comp]
    exact congrArg (H.H 1 '' ·) (polygon_loop_range (L.polygon i))
  dsimp only
  simp_rw [each]
  exact (image_iUnion ..).symm

/-- An embedded marked graph supporting the common exterior of two saddle
resolutions gives an actual one-band word movie for every sufficiently
short window. The hypotheses are on the original spatial polygons and graph;
their braiding, page configurations, disk scale and both words are produced. -/
theorem graph_saddle_movie {κ ι η : Type*} [Finite κ] [Fintype ι] [Fintype η]
    {a b : κ → R3} {V W O : Set R3} (G : MarkedGraph a b V W)
    (marked : projectiveTurn.H 1 center ∈ W) (compact : IsCompact O) (apart : projectiveTurn.H 1 center ∉ O) :
    ∀ᶠ q in 𝓝[>] (0:ℝ), q ∈ Ioo 0 (1/3:ℝ) ∧ ∀ A : Set R3, A ⊆ outerArms q →
      projectiveTurn.H 1 '' A ⊆ markedSegments a b V →
      ∀ (L : PolygonResolution a b O A q false ι) (M : PolygonResolution a b O A q true η),
        ∃ (m : ℕ) (w : List ℤ) (B : Band), WordValid (m+2) w ∧ B.Valid (m+2) ∧
          Movie ⟨m+2,w⟩ ⟨m+2,B.word++w⟩ 1 ∧
          LinkIsotopic (fun i => loop (L.polygon i)) (Lib.OrientedBraidClosure.component ⟨m+2,w⟩) ∧
          LinkIsotopic (fun j => loop (M.polygon j)) (Lib.OrientedBraidClosure.component ⟨m+2,B.word++w⟩) := by
  obtain ⟨X⟩ := saddle_exterior G marked compact apart
  filter_upwards [X.windows] with q window
  obtain ⟨hq,gap,win⟩ := window
  refine ⟨hq,fun A hA onMarked L M => ?_⟩
  let l := L.clocked X.H X.U hq X.fix X.clocks win
  let m := M.clocked X.H X.U hq X.fix X.clocks win
  obtain ⟨n,w,B,hw,hB,movie,left,right⟩ := one_band_of_saddle_carriers l m hq gap hA
    ((polygon_image L X.H X.U hq X.fix X.clocks win).trans (X.carrier win onMarked L.carrier))
    ((polygon_image M X.H X.U hq X.fix X.clocks win).trans (X.carrier win onMarked M.carrier))
  refine ⟨n,w,B,hw,hB,movie,?_,?_⟩
  · refine LinkIsotopic.trans ?_ left
    exact ⟨X.H,fun i => ⟨i,OrderIso.refl ℝ,fun _ => rfl,fun _ => rfl⟩,
      fun i => ⟨i,OrderIso.refl ℝ,fun _ => rfl,fun _ => rfl⟩⟩
  · refine LinkIsotopic.trans ?_ right
    exact ⟨X.H,fun i => ⟨i,OrderIso.refl ℝ,fun _ => rfl,fun _ => rfl⟩,
      fun i => ⟨i,OrderIso.refl ℝ,fun _ => rfl,fun _ => rfl⟩⟩

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
