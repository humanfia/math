/- Adapted from this LOT tree, o083 session x0307, commit 82e536d,
   Submission/Obl/br3_intermediate_packet_decomposition/Analytic.lean. Original attributions are retained below. -/
import Submission.Obl.br3_mixed_packet_decay_and_tails.Tails

namespace Submission.Obl.br3_mixed_packet_decay_and_tails

theorem analytic_package : MixedDecay ∧ TailBound :=
  ⟨DecayInterface.mixed_decay, Tails.tail_bound⟩

end Submission.Obl.br3_mixed_packet_decay_and_tails
