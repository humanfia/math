import Submission.Tower.Cohomology.GaloisFieldUnitPullback
import Submission.Tower.Cohomology.GaloisRootClosure

/-!
# Finite Galois Kummer adjustment after Hilbert 90

This file closes the quantifier-sensitive field-theory step in the finite
cochain argument.  Starting from an `n`-torsion two-cocycle which is an
`Eˣ`-coboundary, finite Hilbert 90 first chooses its one power generator.
Only then do we construct a finite Galois overfield containing an `n`th root
of that generator.  Pullback to the overfield consequently has an
`n`-torsion-valued primitive.
-/

namespace Submission.Tower.Cohomology

variable (K E : Type) [Field K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [Normal K E] [CharZero K]

/-- A finite Galois overfield, chosen after finite Hilbert 90 exposes its
single generator, turns an `Eˣ`-primitive for an `n`-torsion two-cocycle into
an `n`-torsion-valued primitive after pullback. -/
theorem exists_torsion_fieldUnit_primitive_in_finiteGaloisRootClosure
    (n : ℕ) (hn : 0 < n)
    {c : Gal(E/K) × Gal(E/K) → Eˣ}
    {b : Gal(E/K) → Eˣ}
    (hb : ∀ g h, g • b h / b (g * h) * b g = c (g, h))
    (hc : ∀ g h, c (g, h) ^ n = 1) :
    let a := powerPrimitiveHilbert90Generator K E n hb hc
    let L := finiteGaloisRootClosure K E n hn a
    ∃ d : Gal(L/K) → Lˣ,
      (∀ s, d s ^ n = 1) ∧
      ∀ s t,
        s • d t / d (s * t) * d s =
          pullbackMulTwo (galoisRestrictionHom K E L)
            (fieldUnitInclusion E L) c (s, t) := by
  dsimp only
  exact exists_torsion_fieldUnit_primitive_of_power_generator
    K E
    (finiteGaloisRootClosure K E n hn
      (powerPrimitiveHilbert90Generator K E n hb hc))
    n hb
    (powerPrimitiveHilbert90Generator K E n hb hc)
    (powerPrimitiveHilbert90Generator_spec K E n hb hc)
    (chosenUnitRootInClosure K E n hn
      (powerPrimitiveHilbert90Generator K E n hb hc))
    (chosenUnitRootInClosure_spec K E n hn
      (powerPrimitiveHilbert90Generator K E n hb hc))

end Submission.Tower.Cohomology
