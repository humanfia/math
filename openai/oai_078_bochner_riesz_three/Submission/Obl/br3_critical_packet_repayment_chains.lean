import Mathlib
import ChallengeDeps
import Submission.Obl.br3_critical_packet_repayment_chains.Statement
import Submission.Obl.br3_continuous_normal_strip_l2
import Submission.Obl.br3_critical_rate_exclusion_of_normal_strip_l2

/-! The continuous strip estimate supplies the analytic premise of the finite
critical-rate exclusion. Its contradiction eliminates the chain conclusion. -/

set_option autoImplicit false

namespace Submission

theorem br3_critical_packet_repayment_chains :
    Obl.br3_critical_packet_repayment_chains.Statement := by
  unfold Obl.br3_critical_packet_repayment_chains.Statement
  dsimp only
  intro htransport gamma hgamma_pos hgamma_lt beta hbeta_nonneg hbeta_le
    hgrowth hleast hgap
  exact (br3_critical_rate_exclusion_of_normal_strip_l2
    br3_continuous_normal_strip_l2 htransport gamma beta
    hgamma_pos hgamma_lt hbeta_nonneg hbeta_le hgrowth hleast hgap).elim

end Submission
