import Submission.E8Complex

namespace Submission.E8Killing

def pairingInt (a b : E8RootSystem.Index) : ℤ :=
  E8RootSystem.dotInt (E8RootSystem.latticeRoot a) (E8RootSystem.latticeRoot b) / 4

theorem pairing_eq_int (a b : E8RootSystem.Index) :
    E8Complex.e8Pairing.pairing a b = (pairingInt a b : ℂ) := by
  exact E8Complex.pairing_eq_cast_ediv b a

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem pairing_sum_self_zero :
    ∑ a : E8RootSystem.Index,
      pairingInt a (E8RootSystem.simple 0) * pairingInt a (E8RootSystem.simple 0) =
        120 := by
  rfl

end Submission.E8Killing
