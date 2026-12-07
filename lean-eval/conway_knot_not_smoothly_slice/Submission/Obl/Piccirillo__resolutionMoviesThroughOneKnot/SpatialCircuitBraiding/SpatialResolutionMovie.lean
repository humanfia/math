-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SpatialResolutionMovie.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SpatialResolutionMovie.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.ResolvedCircuits
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.PhysicalSaddle

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Set Function LeanEval.KnotTheory
open Lib.DiskMeridians Lib.RibbonBoundary Lib.RibbonPresentation Lib.BraidBands
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass TubeCoords
open Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm
open scoped unitInterval

noncomputable section

def ClockedLink.sectionAt {ι : Type*} (L : ClockedLink ι) (t : ℝ) :=
  {x ∈ ⋃ i, range (L.curve i) | longitude (planar x) = phaseCircle t}

theorem ClockedLink.points_eq {ι : Type*} (L : ClockedLink ι) (t : ℝ) :
    L.points t = fiber '' L.sectionAt t := L.points_carrier t

/-- The actual two points of the spatial chords before the page-preserving
projectivity of the saddle model. -/
def chordSection (q : ℝ) (sw : Bool) (t : I) : Set R3 :=
  range (fun i : Bool => point q i (if sw then !i else i) t)

private theorem physical_smul (ε : ℝ) (x : R3) : projectFiber ε x = ε • fiber (projectiveTurn.H 1 x) := by
  rw [Complex.real_smul]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]; rfl
  · rw [Complex.im_ofReal_mul]; rfl

private theorem scaled_chord_section {ι : Type*} (L : ClockedLink ι) {q ε : ℝ} {sw : Bool}
    {t : I} {E : Set R3} (h : L.sectionAt (throughWindow q t) = projectiveTurn.H 1 '' (chordSection q sw t ∪ E)) :
    (fun z => ε • z) '' L.points (throughWindow q t) = inner q ε sw t ∪ projectFiber ε '' E := by
  rw [L.points_eq,h,image_image,image_image]
  have eq : (fun x : R3 => ε • fiber (projectiveTurn.H 1 x)) = projectFiber ε :=
    funext fun x => (physical_smul ε x).symm
  rw [eq,image_union,
    chordSection,← range_comp]
  rfl

private theorem chord_points_distinct {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (t : I) :
    fiber (projectiveTurn.H 1 (point q true true t)) ≠ fiber (projectiveTurn.H 1 (point q false false t)) := by
  have read (i : Bool) :
      (physicalChart q 1 hq.1 zero_lt_one).move 1 t (fiber (projectiveTurn.H 1 (point q i i t))) =
        (sign i : ℂ) := by
    have nonneg : 0 ≤ (point q i i t) 0 :=
      div_nonneg (by norm_num) (den_pos ⟨hq.1,by linarith [hq.2]⟩ t.property i).le
    have e := physical_read hq.1 (ε := 1) zero_lt_one t (point q i i t) nonneg rfl
    change (physicalChart q 1 hq.1 zero_lt_one).move 1 t (projectFiber 1 (point q i i t)) = _ at e
    rw [physical_smul,one_smul] at e
    exact e.trans (read_resolutions hq t.property i).1
  intro eq
  have e := (read true).symm.trans ((congrArg ((physicalChart q 1 hq.1 zero_lt_one).move 1 t) eq).trans (read false))
  norm_num [sign] at e

/-- A saddle between actual oriented spatial circuits gives a one-band
Artin movie once their common exterior and the two local chords have been
identified on the spatial pages. No configuration, labelling of exterior
sheets, strand number or disk-radius bound is an input. -/
theorem one_band_of_spatial_resolutions {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : ClockedLink ι) (M : ClockedLink κ) {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) {C : Set R3}
    (clear : DiskClear q C) (E : I → Set R3)
    (exterior : ∀ t, ∀ p ∈ E t, p ∈ C ∧ 0 ≤ p 0 ∧ p 1 = p 0*slope q t)
    (agree : ∀ t, L.sectionAt (aroundWindow q t) = M.sectionAt (aroundWindow q t))
    (sm : ∀ t, L.sectionAt (throughWindow q t) = projectiveTurn.H 1 '' (chordSection q false t ∪ E t))
    (sw : ∀ t, M.sectionAt (throughWindow q t) = projectiveTurn.H 1 '' (chordSection q true t ∪ E t)) :
    ∃ (m : ℕ) (w : List ℤ) (B : Band), WordValid (m+2) w ∧ B.Valid (m+2) ∧
      Movie ⟨m+2,w⟩ ⟨m+2,B.word++w⟩ 1 ∧
      LinkIsotopic (fun i => ⇑(L.curve i)) (Lib.OrientedBraidClosure.component ⟨m+2,w⟩) ∧
      LinkIsotopic (fun j => ⇑(M.curve j)) (Lib.OrientedBraidClosure.component ⟨m+2,B.word++w⟩) := by
  have common (t : I) : L.points (aroundWindow q t) = M.points (aroundWindow q t) := by
    rw [L.points_eq,M.points_eq,agree]
  have pt (i : Bool) : fiber (projectiveTurn.H 1 (point q i i (0:I))) ∈ L.points (throughWindow q 0) := by
    rw [L.points_eq,sm]
    exact mem_image_of_mem _ (mem_image_of_mem _ (Or.inl (mem_range_self i)))
  obtain ⟨ε,m,he,_,⟨F,G⟩⟩ := paired_circuit_pages L M ⟨_,common 0⟩
    ⟨_,_,pt true,_,pt false,chord_points_distinct hq 0⟩
  obtain ⟨w,B,hw,hB,movie,link₀,link₁⟩ := physical_saddle_movie hq he clear E exterior F.pages G.pages F.period G.period
    (fun t => F.eq_at G (common t)) (fun t => (F.exact_points _).trans (scaled_chord_section L (sm t)))
    (fun t => (G.exact_points _).trans (scaled_chord_section M (sw t))) F.disk G.disk
  exact ⟨m,w,B,hw,hB,movie,F.oriented.trans link₀,G.oriented.trans link₁⟩

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
