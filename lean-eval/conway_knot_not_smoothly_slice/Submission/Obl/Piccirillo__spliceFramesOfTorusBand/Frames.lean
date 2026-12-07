import Submission.Lib.AnnularClaspData.Cancel
import Submission.Lib.AnnularClaspData.Movies
import Submission.Lib.ConwayTorusBand

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand

open Submission.Lib.KirbyBands Submission.Lib.KirbySplice
open Submission.Lib.AnnularClaspData Submission.Lib.AnnularClaspData.Hopf

/-- The colored path ends at the two immediate cancellation frames. -/
theorem frames_of_survivors
    (hc : (Diagram.mk red (onConwaySide.survivor 9) onConwaySide.fixed).Valid ∧
      Path ⟨red,onConwaySide.survivor 9,onConwaySide.fixed⟩
        ⟨red,onTwistedSide.fixed,onTwistedSide.survivor 9⟩)
    (h₀ : Relation.ReflTransGen (fun p q => IsotopyStep p q ∅ ∧ Simple q)
      (onConwaySide.survivor 9) (Submission.Lib.ConwayTorusBand.knot 0))
    (h₁ : Relation.ReflTransGen (fun p q => IsotopyStep p q ∅ ∧ Simple q)
      (onTwistedSide.survivor 9) (Submission.Lib.ConwayTorusBand.knot 1)) :
    ∃ d e : Diagram, d.Valid ∧ EndFrame d (Submission.Lib.ConwayTorusBand.knot 0) ∧
      Path d e ∧ EndFrame e (Submission.Lib.ConwayTorusBand.knot 1) :=
  ⟨_,_,hc.1,Or.inr ⟨cancel_conway_side,h₀⟩,hc.2,Or.inl ⟨cancel_twisted_side,h₁⟩⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand
