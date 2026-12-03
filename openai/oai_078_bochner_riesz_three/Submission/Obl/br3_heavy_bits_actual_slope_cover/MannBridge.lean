import Submission.Obl.br3_heavy_bits_actual_slope_cover.SharpMann
import Submission.Obl.br3_heavy_bits_actual_slope_cover.RobustPrefix

/-!
# The sharp Mann hypothesis, discharged

`SharpMann` (the anchored finite Mann inequality used by the profile cover)
follows from the inlined finite Dyson/Mann theorem `Mann.prefix_density_add`.
-/

namespace Submission.Obl.br3_heavy_bits_actual_slope_cover

open Submission.Lib.BR3ABCEnergy

theorem sharpMann : SharpMann := by
  intro S T α γ n hS0 hT0 _ _ hS hT
  have h := Mann.prefix_density_add n S T α γ hS0 hT0
    (fun k hk => by simpa only [Mann.count, Mann.initial, positivePrefix] using hS k hk)
    (fun k hk => by simpa only [Mann.count, Mann.initial, positivePrefix] using hT k hk)
  simpa only [Mann.count, Mann.initial, positivePrefix, min_comm] using h

end Submission.Obl.br3_heavy_bits_actual_slope_cover
