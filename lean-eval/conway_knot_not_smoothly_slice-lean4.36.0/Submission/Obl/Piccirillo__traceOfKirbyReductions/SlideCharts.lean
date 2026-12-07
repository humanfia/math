import Submission.Obl.Piccirillo__traceOfKirbyReductions.InitialSlideClocks
import Submission.Obl.Piccirillo__traceOfKirbyReductions.PantsRoundings
import Submission.Obl.Piccirillo__traceOfKirbyReductions.PhysicalPants

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.KirbyPants Submission.Lib.MarkedHandles
open Submission.Lib.KirbyIsotopy (loopImage_closure)

theorem rounded_pants_chart : RoundedSlideCharts := by
  intro r b g b' before after slide
  obtain ⟨E⟩ := embeddedPants_of_slide slide
  let p := initial_slide_clocks before after slide
  have closed : IsClosed (loopImage r) := loopImage_closure r ▸ isClosed_closure
  obtain ⟨ε,hε,sheet⟩ := rounded_pants_sheet (C := ![loopImage b,loopImage g,loopImage b']) E closed p
  refine ⟨ε,hε,fun φ small red => ?_⟩
  obtain ⟨G,D,smooth,inj,rank,apart,carry⟩ := sheet φ small
  exact chart_of_carried_sheet G smooth inj rank apart carry red

end Submission.Obl.Piccirillo__traceOfKirbyReductions
