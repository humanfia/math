import Submission.Obl.Piccirillo__traceOfKirbyReductions.CuffFraming
import Submission.Obl.Piccirillo__traceOfKirbyReductions.RoundedFillings
import Submission.Obl.Piccirillo__surfaceParallelFillingsOfPants
import Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes
import Submission.Obl.Piccirillo__collarMoveAcrossCappedPants

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set LeanEval.KnotTheory
open Submission.Lib.PantsBlock Submission.Lib.KirbyBands Submission.Lib.ProjectedCurveSmoothing
open Submission.Lib.KnotTrace (TraceSpace)
open Submission.Lib.MarkedHandles (HandleAtlas redCircle)
open Submission.Piccirillo

noncomputable section

private theorem charts_for_admissible {J : Bool → Knot} {t : Bool → Tube} (ok : Admissible J t)
    (T : Set TraceSpace) : HandleAtlas J T ↔ Charts t T := by
  refine ⟨handleChartsWithPrescribedZeroTubes J t T ok,?_⟩
  rintro ⟨b,h,bc,hc,cov,bo,ho,sep,seam⟩
  exact ⟨t,b,h,ok.1,ok.2.1,ok.2.2,bc,hc,cov,bo,ho,sep,seam⟩

/-- Slide the moving handle between the two cuffs of a smooth chart. Both
sides present precisely the same subset of the trace space. -/
theorem atlas_iff_of_pants_chart (P : Chart) (links : ∀ i j : Fin 3, i < j →
    ZeroLinking (range (P.knot i).curve) (range (P.knot j).curve)) (T : Set TraceSpace) :
    HandleAtlas (pair P.knot 0) T ↔ HandleAtlas (pair P.knot 2) T := by
  have fill := surfaceParallelFillingsOfPants P links
  have ok (i : Fin 3) (hne : i ≠ 1) : Admissible (pair P.knot i) (pair P.tube i) := by
    refine ⟨?_,cuff_tubes_disjoint P hne,?_⟩
    · intro j
      cases j
      · exact cuff_zero_framing P i (fill i)
      · exact cuff_zero_framing P 1 (fill 1)
    · intro j
      cases j
      · exact cuff_tubes_clear P i
      · exact cuff_tubes_clear P 1
  have left := ok 0 (by decide)
  have right := ok 2 (by decide)
  apply (charts_for_admissible left T).trans
  apply Iff.trans _ (charts_for_admissible right T).symm
  exact Submission.Lib.KirbyReparam.charts_iff_of_reflected_move (t := pair P.tube 0) (t' := pair P.tube 2) rfl (collarMoveAcrossCappedPants P)
    left.2.1 right.2.1 (left.2.2 false) (right.2.2 false) T

/-- Jointly identifying a sufficiently small rounding of all four polygonal
components with a smooth pants chart realizes a zero-framed slide on T. -/
theorem atlas_iff_of_rounded_slide {r b g b' : Loop} (slide : Slide r b g b')
    (hb : Simple b) (hg : Simple g) (hb' : Simple b') :
    ∃ ε > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ ε → ∀ P : Chart,
      CarriesIn univ (fun i : Fin 4 => range (mollify φ (loopClock (![r,b,g,b'] i))))
        ![redCircle,range (P.knot 0).curve,range (P.knot 1).curve,range (P.knot 2).curve] →
      ∀ T : Set TraceSpace, HandleAtlas (pair P.knot 0) T ↔ HandleAtlas (pair P.knot 2) T := by
  obtain ⟨ε,hε,fill⟩ := slide_chart_fillings slide hb hg hb'
  exact ⟨ε,hε,fun φ small P carry => atlas_iff_of_pants_chart P (fill φ small P carry)⟩

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
