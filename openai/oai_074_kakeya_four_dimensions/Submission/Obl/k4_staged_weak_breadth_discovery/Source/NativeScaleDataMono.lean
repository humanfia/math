-- Ported by x1082 from this LOT tree, obligation o294 (k4_physical_row_packet_source), branch x1082 and the branches merged into it; namespace Submission.Obl.k4_physical_row_packet_source renamed to Submission.Obl.k4_staged_weak_breadth_discovery. Earlier provenance lines are kept below.
import Submission.Obl.k4_staged_weak_breadth_discovery.Source.NativeScaleData

set_option autoImplicit false

namespace Submission.Obl.k4_staged_weak_breadth_discovery.Source

noncomputable section

/-- A smaller path exponent uses the same numerical native choices
and all their already established mass bounds. -/
def NativeScaleData.restrict_sigma
    {q : NativeScaleDesign} {N sigma sigma' Kcensus stripWidth theta : ℝ} {T fine steps : ℕ}
    (native : NativeScaleData q N sigma T fine steps Kcensus stripWidth theta)
    (hN : 1 ≤ N) (hsigma : sigma' ≤ sigma) :
    NativeScaleData q N sigma' T fine steps Kcensus stripWidth theta :=
  { native with
    pre_charge := fun kappa hk hkn => native.pre_charge kappa hk
      (hkn.trans (Real.rpow_le_rpow_of_exponent_le hN hsigma))
    terminal_charge := fun kappa hk hkn => native.terminal_charge kappa hk
      (hkn.trans (Real.rpow_le_rpow_of_exponent_le hN hsigma))
    support_charge := fun kappa hk hkn => native.support_charge kappa hk
      (hkn.trans (Real.rpow_le_rpow_of_exponent_le hN hsigma)) }

end

end Submission.Obl.k4_staged_weak_breadth_discovery.Source
