import Submission.Obl.Root.NormalizedWeakEnergy
import Submission.Obl.Root.NormalizedWeakRemainderBridge

/-! The unconditional normalized weak entropy remainder. -/

namespace Submission.Obl.Root

open WeakEntropyBridge

variable {m : ℕ}

/-- Every regular normalized weak transport satisfies the sharp remainder. -/
theorem weak_normalized_remainder [Nonempty (Fin m)] : HasNormalizedRemainder m := by
  intro V hV T
  obtain ⟨S,Z,K,Db,Df,hS,hmem,hchain,hr,hZ,hw,hSpectral⟩ := normalized_derivative_fields hV T
  exact normalized_transport_remainder hV T hr hZ hw hSpectral
    (normalized_weak_energy hV T hchain hr hZ hSpectral)

/-- The remainder in every positive dimension, in the form used by the root. -/
theorem all_weak_normalized_remainders (m : ℕ) (hm : 1 ≤ m) : HasNormalizedRemainder m := by
  letI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  exact weak_normalized_remainder

end Submission.Obl.Root
