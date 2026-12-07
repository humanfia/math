import Submission.Obl.Piccirillo__traceOfKirbyReductions.Meridian
import Submission.Lib.KirbyMeridians.Shrink
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Ambient
import Submission.Obl.Piccirillo__sliceOfTraceEmbedding.Coordinates

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.MarkedHandles
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding (dilate)
open Submission.Obl.Piccirillo__inscribedPolygonRoundings (ambient_displacement)
open scoped ContDiff Topology unitInterval NNReal

noncomputable section

/-- Shrink the red triangle arbitrarily close to its unique piercing. The entire
crossing edge and both complementary polygonal components are fixed throughout. -/
theorem MeridianDisk.shrink {dot killed survivor : Loop} (m : MeridianDisk dot killed survivor)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (Φ : TopAmbientIsotopy), 0 < r ∧ r < ε ∧
      EqOn (Φ.H 1) (dilate m.center r) (convexHull ℝ ({m.a,m.b,m.c} : Set R3)) ∧
      ∀ t : unitInterval, EqOn (Φ.H t) id (loopImage killed ∪ loopImage survivor) := by
  obtain ⟨r,Φ,hr,he,move,fixed⟩ :=
    Submission.Lib.KirbyMeridians.MeridianDisk.shrink_of_displacement ambient_displacement m hε
  refine ⟨r,Φ,hr,he,fun x hx => (move hx).trans ?_,fixed⟩
  exact add_comm _ _

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
