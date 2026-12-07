import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence

/-!
# Vanishing consequences in the group-cohomology long exact sequence

This file isolates the exact categorical step used for
`1 → Eˣ → J_E → C_E → 1`: if the preceding cohomology of the quotient
vanishes, the induced cohomology map from the subrepresentation is injective.
-/

namespace Submission.Tower.Cohomology

open CategoryTheory Limits

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- In a short exact sequence `0 → A → B → C → 0`, vanishing of
`Hⁿ(G,C)` makes the induced map `Hⁿ⁺¹(G,A) → Hⁿ⁺¹(G,B)` a
monomorphism. -/
theorem cohomology_map_mono_of_previous_quotient_isZero
    (X : ShortComplex (Rep k G)) (hX : X.ShortExact) (n : ℕ)
    (hquotient : IsZero (groupCohomology X.X₃ n)) :
    Mono (groupCohomology.map (MonoidHom.id G) X.f (n + 1)) := by
  let S :=
    groupCohomology.mapShortComplex₁ hX (i := n) (j := n + 1) rfl
  change Mono S.g
  exact (groupCohomology.mapShortComplex₁_exact hX rfl).mono_g
    (hquotient.eq_zero_of_src _)

/-- Degree-two specialization of
`cohomology_map_mono_of_previous_quotient_isZero`. -/
theorem hTwo_map_mono_of_hOne_quotient_isZero
    (X : ShortComplex (Rep k G)) (hX : X.ShortExact)
    (hquotient : IsZero (groupCohomology X.X₃ 1)) :
    Mono (groupCohomology.map (MonoidHom.id G) X.f 2) := by
  simpa using
    cohomology_map_mono_of_previous_quotient_isZero X hX 1 hquotient

end Submission.Tower.Cohomology
