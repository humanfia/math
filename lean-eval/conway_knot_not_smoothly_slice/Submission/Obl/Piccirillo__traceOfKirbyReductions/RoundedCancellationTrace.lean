import Submission.Obl.Piccirillo__traceOfKirbyReductions.RoundedCancellation
import Submission.Obl.Piccirillo__traceOfKirbyReductions.RoundingRepresentative
import Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation
import Submission.Obl.Piccirillo__existsZeroFraming

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.KirbyMeridians Submission.Lib.MarkedHandles
open Submission.Lib.ProjectedCurveSmoothing Submission.Lib.KnotTrace

/-- A terminal cancellation applies to the rounded link in the original physical
coordinates. The chosen survivor is an actual representative of its PL loop,
and its zero-trace and the marked atlas use precisely the same set T. -/
theorem rounded_cancellation_trace {r b g : Loop} (valid : Diagram.Valid ⟨r,b,g⟩)
    (cancel : Cancels r b g) :
    ∃ ε > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ ε → ∃ J : Bool → Knot,
      CarriesIn univ (fun i : Fin 3 => range (mollify φ (loopClock (![r,b,g] i))))
        ![redCircle,range (J false).curve,range (J true).curve] ∧
      Set.UnorientedTopAmbIsotopic (range (J true).curve) (loopImage g) ∧
      ∀ T : Set TraceSpace, HandleAtlas J T ↔ IsZeroTrace (J true) T := by
  obtain ⟨d,hd,ax⟩ := rounded_axial_cancellation valid cancel
  obtain ⟨reg,_,im⟩ := loop_clock_data valid.2.2.1
  obtain ⟨e,he,rep⟩ := representative_of_small_convolution reg
  refine ⟨min d e,lt_min hd he,?_⟩
  intro φ small
  obtain ⟨J,straight,carry,Φ,action⟩ := ax φ (small.trans (min_le_left ..))
  obtain ⟨Ψ,polygon⟩ := rep φ (small.trans (min_le_right ..))
  refine ⟨J,carry,⟨compIsotopy Ψ Φ,?_⟩,
    Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation.atlas_iff_of_axial
      Submission.Piccirillo.compressZeroFramingInCollar Submission.Piccirillo.placeDrillOnMeridianFiber
      Submission.Piccirillo.cancelHandleAtMeridianFiber straight (Submission.Piccirillo.existsZeroFraming _)⟩
  change (Ψ.H 1 ∘ Φ.H 1) '' range (J true).curve = _
  rw [image_comp,action,polygon,im]

end Submission.Obl.Piccirillo__traceOfKirbyReductions
