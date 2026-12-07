import Submission.Obl.Piccirillo__traceOfKirbyReductions.LabelledWindows
import Submission.Obl.Piccirillo__traceOfKirbyReductions.RoundedFillings

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set LeanEval.KnotTheory
open Submission.Lib.KirbyBands
open Submission.Lib.MarkedHandles (loopImage)
open Submission.Lib.KirbyMeridians (disjoint_loopImage)

noncomputable section

/-- The four ordered initial clocks have exactly the marked polygon images
required by the rectangular sweeps, including the two nonadjacent cuff labels. -/
def initial_slide_clocks {r b g b' : Loop} (hd : Diagram.Valid ⟨r,b,g⟩)
    (he : Diagram.Valid ⟨r,b',g⟩) (slide : Slide r b g b') :
    PolygonClocks (Fin.cons (loopImage r) ![loopImage b,loopImage g,loopImage b']) := by
  let p : Fin 4 → Loop := ![r,b,g,b']
  have simple (i) : Simple (p i) := by
    fin_cases i
    · exact hd.1
    · exact hd.2.1
    · exact hd.2.2.1
    · exact he.2.1
  have image (i) : loopImage (p i) = Fin.cons (α := fun _ => Set R3) (loopImage r) ![loopImage b,loopImage g,loopImage b'] i := by
    fin_cases i <;> rfl
  refine ⟨fun i => loopClock (p i),fun i => (loop_clock_data (simple i)).1,
    fun i => (loop_clock_data (simple i)).2.1,fun i => ((loop_clock_data (simple i)).2.2).trans (image i),?_⟩
  have rb := disjoint_loopImage hd.2.2.2.1
  have rg := disjoint_loopImage hd.2.2.2.2.1
  have bg := disjoint_loopImage hd.2.2.2.2.2
  have rb' := disjoint_loopImage he.2.2.2.1
  have b'g := disjoint_loopImage he.2.2.2.2.2
  have bb' := old_outer_disjoint slide hd.2.1
  intro i j neq
  fin_cases i <;> fin_cases j <;> first
    | exact (neq rfl).elim
    | exact rb | exact rb.symm | exact rg | exact rg.symm
    | exact bg | exact bg.symm | exact rb' | exact rb'.symm
    | exact b'g | exact b'g.symm | exact bb' | exact bb'.symm

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
