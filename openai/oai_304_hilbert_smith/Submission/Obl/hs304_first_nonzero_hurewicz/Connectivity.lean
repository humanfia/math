module

public import Mathlib

public section

namespace Submission.Obl.hs304_first_nonzero_hurewicz

/-- The vanishing hypothesis in degree one gives the usual simply connectedness instance. -/
theorem simplyConnected_of_pi_one {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (h : ∀ x : X, Subsingleton (HomotopyGroup.Pi 1 X x)) : SimplyConnectedSpace X := by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun x p => ?_⟩
  have hfg : Subsingleton (FundamentalGroup X x) :=
    ⟨fun a b => (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)).symm.injective
      ((h x).elim _ _)⟩
  exact Quotient.exact (@Subsingleton.elim (FundamentalGroup X x) hfg _ _)


end Submission.Obl.hs304_first_nonzero_hurewicz
