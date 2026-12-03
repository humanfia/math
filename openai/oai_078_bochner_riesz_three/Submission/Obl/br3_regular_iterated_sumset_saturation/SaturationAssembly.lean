import Submission.Obl.br3_regular_iterated_sumset_saturation.Cardinality
import Submission.Obl.br3_regular_iterated_sumset_saturation.Branching
import Submission.Obl.br3_regular_iterated_sumset_saturation.SumLaw

namespace Submission.Obl.br3_regular_iterated_sumset_saturation

open Finset
open Submission.Lib.BR3Transport
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- Local entropy estimates on every positive prefix fiber give the sumset
saturation statement at fixed parameters. -/
theorem saturation_of_fiber_increments (m l t : ℕ) (B : Finset ℤ) (hB : B.Nonempty)
    (e K : ℝ) (he : 0 < e) (he1 : e < 1)
    (hK : K ≤ e * m * Real.log 2) (hdepth : 1 ≤ e * l)
    (hfiber : ∀ j : ℕ, 1 ≤ j → j < l → (∃ z : ℤ, 3 < (blockChildren B m l j z).card) →
      ∀ z : Fin t → ℤ, 0 < fiberMass (uniformProduct B t) (levelTag B m l j t) z →
        (m : ℝ) * Real.log 2 - K ≤
          Obs.ent (Obs.condLaw (uniformProduct B t) (levelTag B m l j t) z)
            (fun w => blockIndex m l j (sumObservation B t w)) -
          Obs.ent (Obs.condLaw (uniformProduct B t) (levelTag B m l j t) z)
            (fun w => blockIndex m l (j - 1) (sumObservation B t w))) :
    ∃ H : Finset ℕ, H ⊆ range l ∧
      (∀ j ∈ range l, j ∉ H → ∀ z : ℤ, ((blockChildren B m l j z).card : ℝ) ≤ 3) ∧
      (2 : ℝ) ^ ((1 - e) * m * H.card - e * m * l) ≤ (integerSumset B t).card := by
  classical
  let H := branchingLevels B m l
  have hH : H ⊆ range l := branchingLevels_subset B m l
  refine ⟨H, hH, fun j hj hjH z => children_le_three_outside B m l j hj hjH z, ?_⟩
  apply rpow_card_ge_of_block_increments (uniformProduct B t)
    (uniformProduct_nonneg B t) (uniformProduct_sum B hB t) (sumObservation B t)
    (integerSumset B t) (integerSumset_nonempty B hB t) (sumObservation_mem B t)
    m l H hH e K he he1 hK hdepth
  intro j hj hj0
  apply conditional_increment_ge (uniformProduct B t)
    (uniformProduct_nonneg B t) (uniformProduct_sum B hB t)
    (fun w => blockIndex m l j (sumObservation B t w))
    (fun w => blockIndex m l (j - 1) (sumObservation B t w))
    (levelTag B m l j t) ((m : ℝ) * Real.log 2 - K)
  intro z _ hz
  obtain ⟨hjrange, hbig⟩ := mem_filter.mp hj
  exact hfiber j (by omega) (mem_range.mp hjrange) hbig z hz

end Submission.Obl.br3_regular_iterated_sumset_saturation
