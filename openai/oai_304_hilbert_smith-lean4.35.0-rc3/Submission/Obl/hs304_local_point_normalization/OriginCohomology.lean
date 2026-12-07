import Submission.Obl.hs304_local_point_normalization.EuclideanPositiveCostalk
import Submission.Obl.hs304_local_point_normalization.CostalkTransport
import Submission.Obl.hs304_local_point_normalization.OriginBasicDegrees

set_option autoImplicit false

namespace Submission.Obl.hs304_local_point_normalization

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance originCalculationDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance originCalculationLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X

/-- The actual Euclidean-origin costalk vanishes off the dimension and
is a real line in the dimension. -/
theorem originLocalCohomology_all (n : ℕ) : OriginLocalCohomology n := by
  cases n with
  | zero => exact originLocalCohomology_zero
  | succ n =>
    have e := (CostalkTransport.originCostalkCoordinateEquiv (n + 1) ((n + 1 : ℕ) : ℤ)).trans
      (coordinateCostalkTopLine n)
    refine ⟨?_, by simpa using e.finrank_eq⟩
    intro k hk
    by_cases hneg : k < 0
    · exact originCostalk_negative (n + 1) k hneg
    · by_cases hzero : k = 0
      · subst k
        exact originCostalk_zero (n + 1) (by omega)
      · let p := k.toNat - 1
        have hcast : k = ((p + 1 : ℕ) : ℤ) := by dsimp [p]; omega
        rw [hcast] at hk ⊢
        letI := coordinateCostalk_positive_vanish (n + 1) p
          (by simpa only [Nat.cast_add, Nat.cast_one] using hk)
        exact (CostalkTransport.originCostalkCoordinateEquiv (n + 1)
          ((p + 1 : ℕ) : ℤ)).toEquiv.subsingleton

end

end Submission.Obl.hs304_local_point_normalization
