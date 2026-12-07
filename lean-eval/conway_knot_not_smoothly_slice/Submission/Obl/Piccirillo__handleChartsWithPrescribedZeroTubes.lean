import Mathlib
import ChallengeDeps
import Submission.Lib.KnotTrace
import Submission.Lib.MarkedHandles
import Submission.Lib.PantsBlock
import Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes.Assembly
import Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes.Logarithm
import Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes.Deform

open Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes
open Submission.Obl.Piccirillo__compressZeroFramingInCollar (tube_coordinates)
open Submission.Lib.PantsBlock (Admissible)

theorem Submission.Piccirillo.handleChartsWithPrescribedZeroTubes :
    ∀ (J : Bool → LeanEval.KnotTheory.Knot) (t : Bool → Submission.Lib.PantsBlock.Tube)
      (T : Set Submission.Lib.KnotTrace.TraceSpace), Submission.Lib.PantsBlock.Admissible J t →
      Submission.Lib.MarkedHandles.HandleAtlas J T → Submission.Lib.PantsBlock.Charts t T := by
  rintro J v T hv ⟨s,base,handle,fr,apart,clear,bc,hc,cov,bo,ho,disj,seam⟩
  have hs : Admissible J s := ⟨fr,apart,clear⟩
  apply charts_of_matches hs hv ⟨base,handle,bc,hc,cov,bo,ho,disj,seam⟩
  intro i
  obtain ⟨_,q,smooth,left⟩ := tube_coordinates (fr i)
  let d : RelativeTubes (Set.range (J i).curve) (s i) (v i) q :=
    ⟨regular_of_zero (fr i),regular_of_zero (hv.1 i),smooth,left⟩
  have log := transition_logarithm (J i) (s i) (v i) (fr i) (hv.1 i) q smooth left
  obtain ⟨a,b,path⟩ := d.deform_linear_path log
  exact ⟨a,b,match_through (room_open hs hv i) (core_in_room hs hv i) d.linearization_path path⟩
