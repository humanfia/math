import Submission.Obl.br3_critical_rate_exclusion_of_normal_strip_l2.Statement
import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2
import Submission.Obl.br3_critical_rate_exclusion_of_moving_coherence

set_option autoImplicit false

namespace Submission

theorem br3_critical_rate_exclusion_of_normal_strip_l2 :
    Obl.br3_critical_rate_exclusion_of_normal_strip_l2.Statement := by
  dsimp only [Obl.br3_critical_rate_exclusion_of_normal_strip_l2.Statement]
  intro hstrip htransport γ β hγ hγ1 hβ hβ1 hgrowth hleast hgap
  exact br3_critical_rate_exclusion_of_moving_coherence
    (br3_moving_strip_cell_coherence_of_normal_l2 hstrip)
    htransport γ β hγ hγ1 hβ hβ1 hgrowth hleast hgap

end Submission
