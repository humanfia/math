import Mathlib
import ChallengeDeps
import Submission.Lib.BraidLee
import Submission.Lib.LeeFiltered
import Submission.Obl.Piccirillo__leeBoundariesAreCycles
import Submission.Obl.Piccirillo__leeKnotHomologyDimension.Characters

/-!
# `Submission.Piccirillo.leeKnotHomologyDimension`

In colored coordinates, the nonisolated resolutions pair along a distinguished
crossing. The two isolated checkerboard colorings lie in degree zero. Apply
the resulting matrix rank identity to the rational cycles modulo boundaries.
-/

namespace Submission.Obl.Piccirillo__leeKnotHomologyDimension

open Submission.Lib.BraidLee Submission.Lib.LeeFiltered Module

noncomputable section

attribute [local instance] Submission.Lib.LeeFiltered.basisFintype

theorem dimension_of_rank_sum (b : KnotBraid) (hd : boundaries b ≤ cycles b)
    (hr : (inMatrix b).rank + (differential b 0).rank + 2 = Nat.card (Basis b 0)) :
    finrank ℚ (homology b) = 2 := by
  let B := boundaries b
  let Z := cycles b
  have hq := (B.mkQ.domRestrict Z).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
    ← Submodule.finrank_map_subtype_eq Z, Submodule.map_comap_subtype,
    inf_eq_right.mpr hd] at hq
  change finrank ℚ (homology b) + (inMatrix b).rank = finrank ℚ Z at hq
  have ho := (outgoingMap b).finrank_range_add_finrank_ker
  change (differential b 0).rank + finrank ℚ Z = finrank ℚ (Basis b 0 → ℚ) at ho
  rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at ho
  omega

end

end Submission.Obl.Piccirillo__leeKnotHomologyDimension

theorem Submission.Piccirillo.leeKnotHomologyDimension : ∀ b : Submission.Lib.BraidLee.KnotBraid, Module.finrank ℚ (Submission.Lib.LeeFiltered.homology b) = 2 := by
  intro b
  exact Submission.Obl.Piccirillo__leeKnotHomologyDimension.dimension_of_rank_sum b
    (Submission.Piccirillo.leeBoundariesAreCycles b)
    (Submission.Obl.Piccirillo__leeKnotHomologyDimension.graded_rank_sum b)
