-- Adapted from o134, session x0290, e963bbf, GridMovie.lean.
import Submission.Obl.Piccirillo__shearedGridToBraidClosure.GridBraid
import Submission.Obl.Piccirillo__shearedGridToBraidClosure.IntegerSubdivisions
import Submission.Obl.Piccirillo__shearedGridToBraidClosure.QuarterClosure
import Submission.Obl.Piccirillo__shearedGridToBraidClosure.Opening
import Submission.Obl.Piccirillo__shearedGridToBraidClosure.ColumnSpread
import Submission.Obl.Piccirillo__shearedGridToBraidClosure.ColumnReading
import Submission.Obl.Piccirillo__shearedGridToBraidClosure.Subdivisions

namespace Submission.Obl.Piccirillo__shearedGridToBraidClosure

open Submission.Lib KirbyBands KirbyMovieChecks LinearMovie
open Subdivisions IntegerTracks

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

local instance : NeZero ColumnSpread.samples.length := ⟨by decide +kernel⟩
local instance : NeZero ColumnReading.samples.length := ⟨by decide +kernel⟩

private theorem start_as_map (p : List Sample) (s t : ℕ) :
    startLoop (tracks p s t) = p.map (fun a => a.initial.point s) :=
  List.ofFn_getElem_eq_map p (fun a => a.initial.point s)

private theorem end_as_map (p : List Sample) (s t : ℕ) :
    endLoop (tracks p s t) = p.map (fun a => a.final.point t) :=
  List.ofFn_getElem_eq_map p (fun a => a.final.point t)

private theorem opening_eq : Opening.opened.rotate 36 = startLoop ColumnSpread.vertices := by
  rw [ColumnSpread.vertices, start_as_map]
  decide +kernel

private theorem spread_locus : locus (endLoop ColumnSpread.vertices) =
    locus (startLoop ColumnReading.vertices) := by
  rw [ColumnSpread.vertices, end_as_map, ColumnReading.vertices, start_as_map]
  have h := IntegerSubdivisions.locus_of_compact_match
    (s := ColumnSpread.dstScale) (t := ColumnReading.srcScale) (by decide) (by decide)
    (ColumnSpread.samples.map Sample.final) (ColumnReading.samples.map Sample.initial)
    (by decide +kernel)
  simpa only [List.map_map, Function.comp_def] using h

private theorem reading_locus : locus (endLoop ColumnReading.vertices) =
    locus (RationalBraid.closure 9 gridWord) := by
  rw [ColumnReading.vertices, end_as_map, ← QuarterClosure.vertices_eq 9 gridWord (by decide)]
  have h := IntegerSubdivisions.locus_of_compact_match
    (s := ColumnReading.dstScale) (t := 4) (by decide) (by decide)
    (ColumnReading.samples.map Sample.final) (QuarterClosure.vertices 9 gridWord)
    (by decide +kernel)
  simpa only [List.map_map, Function.comp_def] using h

/-- Open the nine backwards rows, spread each column into an interval of time,
and move its underpasses to the corresponding consecutive braid crossings. -/
theorem grid_to_closure : Steps ShearedBandGrid.polygon (RationalBraid.closure 9 gridWord) := by
  have e := (locus_rotate Opening.opened 36).symm.trans (congrArg locus opening_eq)
  exact Opening.opened_movie
    |>.tail ⟨Or.inl e,start_simple ColumnSpread.verified⟩
    |>.trans (movie ColumnSpread.verified)
    |>.tail ⟨Or.inl spread_locus,start_simple ColumnReading.verified⟩
    |>.trans (movie ColumnReading.verified)
    |>.tail ⟨Or.inl reading_locus,grid_closure_simple⟩

end Submission.Obl.Piccirillo__shearedGridToBraidClosure
