-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/FlatPlacement.lean.
-- Adapted from this LOT tree, o011/x0019 at f299c70, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/FlatPlacement.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.BandPlacement.FiniteRegions
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.DiamondCut

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm

open Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading

open Set Function LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.BandedUnlink Submission.Lib.RibbonSurface
open Submission.Lib.BraidSaddleMoves.SaddleBox (mk_ext)
open scoped ContDiff
noncomputable section

/-- A chosen spatial band in the actual disk-and-band presentation goes to the
standard marked flat square by one smooth ambient isotopy fixing its parameters. -/
theorem place_band {d : ℕ} (B : Presentation d) (j : Fin B.bands) (rev : Bool) :
    ∃ H : AmbientIsotopy, ∀ p ∈ strip, H.H 1 (B.spatial (B.band j p)) = flatStrip rev p := by
  let f (_ : Unit) : Plane → R3 := B.spatial ∘ B.band j
  let g (_ : Unit) := flatStrip rev
  have injF : Injective (fun z : Unit × ↥strip => f z.1 z.2) := by
    rintro ⟨i,p⟩ ⟨k,q⟩ e
    exact Prod.ext (Subsingleton.elim ..) (congrArg (fun z : Fin B.bands × ↥strip => z.2) (B.embeddedBands (a₁ := (j,p)) (a₂ := (j,q)) e))
  have injG : Injective (fun z : Unit × ↥strip => g z.1 z.2) := by
    rintro ⟨i,p⟩ ⟨k,q⟩ e
    exact Prod.ext (Subsingleton.elim ..) (Subtype.ext ((strip_inverse rev).injective e))
  have scale : ∀ r ∈ Icc (0:ℝ) 1, ∀ z ∈ strip, r • z ∈ strip := by
    rintro r hr ⟨u,v⟩ ⟨hu,hv⟩
    have each {t : ℝ} (h : t ∈ Icc 0 1) : r*t ∈ Icc 0 1 :=
      ⟨mul_nonneg hr.1 h.1,(mul_le_mul_of_nonneg_left h.2 hr.1).trans (by simpa using hr.2)⟩
    exact ⟨each hu,each hv⟩
  have df (_ : Unit) (x : Plane) (hx : x ∈ strip) : Injective (fderiv ℝ (f ()) x) := by
    dsimp only [f]
    rw [fderiv_comp x (B.smooth.differentiable (by simp) _) ((B.bandSmooth j).differentiable (by simp) _)]
    exact (B.immersion _ (B.bandLocation j x hx).1).comp (B.bandRegular j x hx)
  obtain ⟨H,e⟩ := BandPlacement.match_region_families (isCompact_Icc.prod isCompact_Icc)
    (show (0:Plane) ∈ strip from ⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩) scale f g (fun _ => B.smooth.comp (B.bandSmooth j))
    (fun _ => flat_smooth rev) injF injG df (fun _ x _ => flat_deriv rev x)
  exact ⟨H,e ()⟩

theorem corner_of_coordinates (rev : Bool) {p : Plane} (hx : p.1 = 0 ∨ p.1 = 1)
    (hy : p.2 = 0 ∨ p.2 = 1) : flatStrip rev p ∈ corners := by
  obtain ⟨x,y⟩ := p
  rcases hx with (rfl|rfl) <;> rcases hy with (rfl|rfl) <;> cases rev <;>
    first | (left; refine ⟨false,?_⟩; apply mk_ext <;> norm_num [input,sign,flatStrip,mkR3] <;> done)
          | (left; refine ⟨true,?_⟩; apply mk_ext <;> norm_num [input,sign,flatStrip,mkR3] <;> done)
          | (right; refine ⟨false,?_⟩; apply mk_ext <;> norm_num [output,sign,flatStrip,mkR3] <;> done)
          | (right; refine ⟨true,?_⟩; apply mk_ext <;> norm_num [output,sign,flatStrip,mkR3])

/-- The spatial exterior stays clear of the chosen diamond in its new
coordinates, including when other spatial bands pierce interiors of zero-handles. -/
theorem placed_clear {d : ℕ} (B : Presentation d) (j : Fin B.bands) {rev : Bool}
    (f : R3 → R3) (inj : Injective f) (placed : ∀ p ∈ strip, f (B.spatial (B.band j p)) = flatStrip rev p)
    {K : Set R3} (contact : ∀ p ∈ strip, B.spatial (B.band j p) ∈ K →
      (p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1)) : f '' K ∩ flatStrip rev '' strip ⊆ corners := by
  rintro _ ⟨⟨z,hz,eq⟩,⟨p,hp,rfl⟩⟩
  have pull := inj (eq.trans (placed p hp).symm)
  obtain ⟨x,y⟩ := contact p hp (pull ▸ hz)
  exact corner_of_coordinates rev x y

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm
