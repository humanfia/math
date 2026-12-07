-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Geometry/PolygonalExterior.lean.
-- Adapted from this LOT tree, o030 at c6c4a31, Submission/Obl/Piccirillo__bandsOfPlanarRibbon/PolygonalExterior.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Geometry.FlatGaps
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Geometry.ExteriorFamily
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Geometry.ArcGraphs
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Geometry.ShearPL

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.PolyhedralWindows

open SpatialBands
open Set Function LeanEval.KnotTheory
open Submission.Lib.BandedUnlink Submission.Lib.RibbonSurface
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
open Submission.Obl.Piccirillo__inscribedPolygonRoundings (period period_pos)
open Submission.Lib.KnotMotion (parameter)
open Submission.Lib.PolygonRounding (composeIsotopies)
open Piccirillo__rectangularLinkOfGridReading (HasPieces)
open PolygonalArcs

noncomputable section

/-- Put all bands in their exact polyhedral positions. In the same ambient
isotopy, put each original marked rim gap into a directed polygonal chain. -/
theorem polygonal_exterior_map {d : ℕ} (B : Presentation d) (rev : Fin B.bands → Bool)
    (sh : TopAmbientIsotopy)
    (pl : ∀ {s t : ℝ} {f : ℝ → R3}, Pieces s t f → Pieces s t (sh.H 1 ∘ f))
    {ι : Type*} [Finite ι] (k : ι → Option (Fin d)) (a b : ι → ℝ)
    (order : ∀ i, a i < b i) (proper : ∀ i, b i < a i+1)
    (gap : ∀ i, RimGap B (k i) (a i) (b i))
    (apart : Pairwise fun i j => Disjoint (rimParameter (k i) '' Icc (a i) (b i))
      (rimParameter (k j) '' Icc (a j) (b j))) :
    ∃ H : TopAmbientIsotopy,
      (∀ i, ∀ p ∈ strip, H.H 1 (B.spatial (B.band i p)) = sh.H 1 (flat i (rev i) p)) ∧
      ∀ i, Pieces (a i*period) (b i*period)
        (fun t => H.H 1 (B.spatial (rimParameter (k i) (t/period)))) := by
  obtain ⟨A,place⟩ := flat_bands B rev
  let J (i : ι) := placedKnot B A (k i)
  let S := ⋃ i : Fin B.bands, patch i (rev i)
  let l (i : ι) := a i*period
  let r (i : ι) := b i*period
  have ord (i) : l i < r i := mul_lt_mul_of_pos_right (order i) period_pos
  have len (i) : r i < l i+period := by
    simpa [r,l,add_mul] using mul_lt_mul_of_pos_right (proper i) period_pos
  have ins {i : ι} {t : ℝ} (ht : t ∈ Icc (l i) (r i)) : t/period ∈ Icc (a i) (b i) :=
    ⟨(le_div_iff₀ period_pos).mpr ht.1,(div_le_iff₀ period_pos).mpr ht.2⟩
  have dis : Pairwise fun i j => Disjoint ((J i).curve '' Icc (l i) (r i)) ((J j).curve '' Icc (l j) (r j)) := by
    intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,eq⟩
    have spat := (show LeftInverse (A.Hinv 1) (A.H 1) from A.inv_left 1).injective eq
    have plane := ((SpatialBands.spatial_inj_spine B).mono (show rim d ⊆ SpatialBands.spine B from subset_union_left)) (rimParameter_mem (k j) _).2 (rimParameter_mem (k i) _).2 spat
    exact disjoint_left.mp (apart ne) (mem_image_of_mem _ (ins hs)) ⟨t/period,ins ht,plane⟩
  obtain ⟨P,offset,slope,M,_,fix,moves⟩ := ExteriorArcs.polygonalize_disjoint J l r ord len S
    (fun i => gap_clearance B A rev place (gap i)) dis 1 zero_lt_one
  let smoothMotion : TopAmbientIsotopy := ⟨A.H,A.Hinv,A.smooth.continuous,A.smooth_inv.continuous,A.inv_left,A.inv_right,A.start⟩
  let H := composeIsotopies (composeIsotopies smoothMotion M) sh
  refine ⟨H,?_,?_⟩
  · intro i p hp
    change sh.H 1 (M.H 1 (A.H 1 _)) = _
    rw [place i p hp]
    have fixed : M.H 1 (flat i (rev i) p) = flat i (rev i) p :=
      fix 1 (mem_iUnion_of_mem i (mem_image_of_mem _ hp) : flat i (rev i) p ∈ S)
    exact congrArg (sh.H 1) fixed
  · intro i
    let q := fun t => parameter (P i) t - (offset i + (t-l i) • slope i)
    have orig : Pieces (l i) (r i) q := corrected_pieces (P i) (l i) (r i) (offset i) (slope i)
    obtain ⟨T,hT⟩ := pl orig
    refine ⟨T,?_⟩
    intro t ht
    obtain ⟨p,hp,ep⟩ := hT t ht
    have hq : M.H 1 ((J i).curve t) = q t := by
      have moved := moves 1 i t ht
      change M.H 1 ((J i).curve t) = (J i).curve t + (1:ℝ) • (q t-(J i).curve t) at moved
      simpa only [one_smul,add_sub_cancel] using moved
    refine ⟨p,hp,?_⟩
    change sh.H 1 (M.H 1 ((J i).curve t)) = _
    exact (congrArg (sh.H 1) hq).trans ep

/-- Finite oriented polygonal chains for the standard saddle windows. -/
theorem polygonal_exterior {d : ℕ} (B : Presentation d) (rev : Fin B.bands → Bool)
    {ι : Type*} [Finite ι] (k : ι → Option (Fin d)) (a b : ι → ℝ)
    (order : ∀ i, a i < b i) (proper : ∀ i, b i < a i+1)
    (gap : ∀ i, RimGap B (k i) (a i) (b i))
    (apart : Pairwise fun i j => Disjoint (rimParameter (k i) '' Icc (a i) (b i))
      (rimParameter (k j) '' Icc (a j) (b j))) :
    ∃ H : TopAmbientIsotopy,
      (∀ i, ∀ p ∈ strip, H.H 1 (B.spatial (B.band i p)) = window i (rev i) p) ∧
      ∀ i, Nonempty (Chain (a i*period) (b i*period)
        (fun t => H.H 1 (B.spatial (rimParameter (k i) (t/period))))) := by
  obtain ⟨H,stripH,edges⟩ := polygonal_exterior_map B rev (shear B.bands)
    (fun p => p.map (shear_pieces _ 1))
    k a b order proper gap apart
  refine ⟨H,fun i p hp => (stripH i p hp).trans (shear_flat i (rev i) p hp),?_⟩
  intro i
  apply has_chain (mul_lt_mul_of_pos_right (order i) period_pos) _ (edges i)
  exact (H.continuous.uncurry_left 1).comp (B.smooth.continuous.comp
    ((rimParameter_continuous (k i)).comp (continuous_id.div_const period)))


end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.PolyhedralWindows
