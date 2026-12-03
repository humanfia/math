-- Adapted from this LOT tree, o016, session x0179, commit f1f3ffc00ce9,
-- Submission/Obl/br3_measurable_oscillatory_of_ren_wang/BoxFourier.lean. Namespace and imports adapted.
/- The unit-box Fourier results are now accepted in o067.
Compatibility exports retain this session's earlier helper names. -/
import Submission.Obl.br3_reference_phase_root_fourier_frame.BoxFourier

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling.BoxFourier

export Submission.Obl.br3_reference_phase_root_fourier_frame.BoxFourier
  (box
   box_eq_pi
   measurableSet_box
   boxRep
   boxRep_mem
   boxRep_coe
   boxRep_eq
   measurePreserving_boxRep
   boxExp
   norm_boxExp
   mFourier_coe
   boxExp_neg
   lift
   integral_lift
   mFourierCoeff_lift
   memLp_lift
   hasSum_box_parseval
   hasSum_box_parseval_sq)

end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling.BoxFourier
