import Submission.Port.RealIrreducible
import Submission.Obl.wake_marked_germ_geometry.ProtectedExits
import Submission.Obl.repelling_equator_analytic_chart
import Submission.Obl.continued_equator_contains_critical_tail
import Submission.Obl.marked_germ_from_analytic_critical_arc

/-!
# The height-zero marked germ from o013's accepted children

o013's frozen statement (`EquatorGermStatement`) follows from its three accepted children:
o029 gives an analytic chart `σ` at `z` that is real on a tail of the repelling equator,
o030 continues that reality to the tail of the five-step critical orbit, and o031 turns an
analytic chart real on the critical tail into the marked germ.  This lets a direct proof of
o005 use o013 without waiting for o013's own integration.
-/

namespace Submission.Obl.wake_marked_germ_geometry

theorem equatorGermStatement_of_children : EquatorGermStatement := by
  intro c z Φ Ψ U R h1 h2 h3 h4 h5 h6 h7 hroot hAtt hRep h0 heq
  obtain ⟨σ, hσa, hσd, x₀, hx₀, hσr⟩ :=
    Submission.repelling_equator_analytic_chart c z Φ Ψ U R h1 h2 h3 h4 h5 h6 h7 hroot hAtt hRep
      h0 heq
  have htail := Submission.continued_equator_contains_critical_tail c z Φ Ψ U R σ x₀ h1 h2 h3
    h4 h5 h6 h7 hAtt hRep h0 hσa hσd hx₀ hσr
  exact Submission.marked_germ_from_analytic_critical_arc c z σ h2 h3 h7 hσa hσd htail

end Submission.Obl.wake_marked_germ_geometry
