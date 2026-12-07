import ChallengeDeps
import Submission.CharZero
import Submission.PositiveCharacteristic

open LeanEval.RepresentationTheory.AdoIwasawa

universe u v

variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L]

namespace Submission

theorem adoIwasawa [FiniteDimensional K L] :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (ρ : L →ₗ⁅K⁆ Module.End K V), Function.Injective ρ := by
  letI : CharP K (ringChar K) := ringChar.charP K
  by_cases hchar : ringChar K = 0
  · letI : CharP K 0 := CharP.congr (ringChar K) hchar
    letI : CharZero K := CharP.charP_to_charZero K
    exact adoCharZero
  · letI : Fact (Nat.Prime (ringChar K)) :=
      ⟨(CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hchar⟩
    exact PositiveCharacteristic.adoPositiveCharacteristic (p := ringChar K)

end Submission
