-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/DiamondEmbedding.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.DiamondExterior
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Geometry.UnitChains
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.ExteriorGraph
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.MarkedDiamond
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.FlatPlacement

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands.DiamondPlacement

open Set Function LeanEval.KnotTheory
open Lib.BandedUnlink Lib.RibbonSurface Lib.RelativeGraphBraiding PolygonalArcs
open SpatialCircuitBraiding.BraidingEdge
open SpatialCircuitBraiding.SaddleReading.SaddleGerm

noncomputable section

variable {d : ℕ} {B : Presentation d} {L : Listing B} {j : Fin B.bands}
variable (A : DiamondPlacement L j) (T : Finset (Fin B.bands))

def exteriorCurve (e : ExteriorEdge j) := A.motion.H 1 ∘ B.spatial ∘ L.exteriorArc T j e

def subdivision : (e : ExteriorEdge j) → Chain 0 1 (A.exteriorCurve T e)
  | .inl q => A.gaps q
  | .inr q => singleOfLine _ (A.sides T q.val)

abbrev ExteriorCell := Σ e, Fin (A.subdivision T e).size

def start (c : A.ExteriorCell T) := A.exteriorCurve T c.1 ((A.subdivision T c.1).lo c.2)
def stop (c : A.ExteriorCell T) := A.exteriorCurve T c.1 ((A.subdivision T c.1).hi c.2)

private theorem pull {e g : ExteriorEdge j} {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (eq : A.exteriorCurve T e s = A.exteriorCurve T g t) :
    L.exteriorArc T j e s = L.exteriorArc T j g t :=
  spatial_inj_spine B (L.exterior_on_spine T j e hs) (L.exterior_on_spine T j g ht)
    (LeftInverse.injective (A.motion.inv_left 1) eq)

private theorem at_band {e : ExteriorEdge j} {t : ℝ} (ht : t ∈ Icc 0 1) {p : Plane}
    (hp : p ∈ strip) (eq : A.exteriorCurve T e t = flatStrip (reverseBandWindow B j) p) :
    (t = 0 ∨ t = 1) ∧ (p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1) := by
  apply L.exterior_band_contacts T j e ht hp
  exact spatial_inj_spine B (L.exterior_on_spine T j e ht)
    (Or.inr (mem_iUnion_of_mem j (mem_image_of_mem _ hp)))
    (LeftInverse.injective (A.motion.inv_left 1) (eq.trans (A.band p hp).symm))

/-- In the physical placement the exterior subdivision meets the selected
diamond exactly as required for its four directed spokes. -/
theorem diamond_exterior : DiamondExterior (A.start T) (A.stop T) (reverseBandWindow B j) := by
  constructor
  · apply embedded_chains
    · intro e s hs t ht eq
      exact L.exterior_simple T j e hs ht (A.pull T hs ht eq)
    · intro e g ne s hs t ht eq
      exact L.exterior_meets T j e g ne hs ht (A.pull T hs ht eq)
  · rintro x ⟨cx,⟨p,hp,rfl⟩⟩
    obtain ⟨⟨e,i⟩,hi⟩ := mem_iUnion.mp cx
    obtain ⟨t,ht,eq⟩ := (A.subdivision T e).image_cell i ▸ hi
    have h := A.at_band T ((A.subdivision T e).inside i ht) hp eq
    exact corner_of_coordinates _ h.2.1 h.2.2
  · rintro ⟨e,i⟩ x hx corner
    have inStrip : x ∈ flatStrip (reverseBandWindow B j) '' strip := by
      rcases corner with ⟨s,rfl⟩|⟨s,rfl⟩
      · exact flat_sector _ s true (subset_convexHull ℝ _ (by simp))
      · exact flat_sector _ true s (subset_convexHull ℝ _ (by simp))
    obtain ⟨p,hp,px⟩ := inStrip
    obtain ⟨t,ht,eq⟩ := (A.subdivision T e).image_cell i ▸ hx
    have h := (A.at_band T ((A.subdivision T e).inside i ht) hp (eq.trans px.symm)).1
    rcases h with rfl|rfl
    · exact Or.inl (eq.symm.trans (congrArg (A.exteriorCurve T e)
        (le_antisymm ((A.subdivision T e).bounds i).1 ht.1)))
    · exact Or.inr (eq.symm.trans (congrArg (A.exteriorCurve T e)
        (le_antisymm ht.2 ((A.subdivision T e).bounds i).2)))

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands.DiamondPlacement
