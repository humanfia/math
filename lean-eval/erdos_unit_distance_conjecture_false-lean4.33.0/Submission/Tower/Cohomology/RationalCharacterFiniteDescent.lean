import Submission.Tower.Cohomology.FiniteQuotientCharacterDescent
import Submission.Tower.Cohomology.RationalEndpointCoordinates

/-!
# Finite descent of characters modulo three

Every element of the exact character coordinate `X(G) / 3 X(G)` is the
pullback of an element at some finite quotient.  No fixed finite quotient is
asserted to detect all three-divisibility relations.
-/

namespace Submission.Tower.RationalCharacterFiniteDescent

open RationalCoefficientSequence
open RationalEndpointCoordinates
open FiniteQuotientCharacterDescent
open LocallyConstantHOne

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Elementwise finite-stage surjectivity for
`X(G) / 3 X(G)`, with the quotient and character factor retained. -/
theorem modThree_character_exists_finite_descent
    (x : ModN (Character G RatModInt) 3) :
    ∃ (χ : Character G RatModInt) (D : Descent G RatModInt χ),
      modThreeMap
          (characterPullback G RatModInt (G ⧸ (D.N : Subgroup G))
            (quotientHom G D.N)
            (continuous_quotientHom G D.N)).toAddMonoidHom
          (ModN.mkQ 3 D.quotientCharacter) = x := by
  obtain ⟨χ, hχ⟩ := Submodule.mkQ_surjective
    (LinearMap.range
      (LinearMap.lsmul ℤ (Character G RatModInt) (3 : ℤ))) x
  have hχ' : ModN.mkQ 3 χ = x := hχ
  obtain ⟨D⟩ := exists_descent G RatModInt χ
  refine ⟨χ, D, ?_⟩
  rw [modThreeMap_mkQ]
  change ModN.mkQ 3
      (characterPullback G RatModInt (G ⧸ (D.N : Subgroup G))
        (quotientHom G D.N) (continuous_quotientHom G D.N)
        D.quotientCharacter) = x
  rw [D.pullback_character]
  exact hχ'

end Submission.Tower.RationalCharacterFiniteDescent
