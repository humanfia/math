import Submission.Tower.Cohomology.MultiplicativeCochainPullback
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-!
# Restriction and field-unit inclusion in a finite Galois overfield

This file instantiates the abstract multiplicative pullback lemmas for a
normal field tower `K ⊆ E ⊆ L`.  Restriction of `K`-automorphisms of `L`
to `E` and inclusion `Eˣ → Lˣ` are equivariant.  Consequently, finite
Hilbert 90 and existence in `L` of the required roots turn an
`n`-torsion-valued two-cocycle which is an `Eˣ`-coboundary into an
`n`-torsion-valued coboundary after restriction to `Gal(L/K)`.
-/

namespace Submission.Tower.Cohomology

variable (K E L : Type) [Field K] [Field E] [Field L]
  [Algebra K E] [Algebra K L] [Algebra E L]
  [IsScalarTower K E L] [Normal K E]

/-- Restriction from the overfield's Galois group to the normal intermediate
field. -/
noncomputable def galoisRestrictionHom : Gal(L/K) →* Gal(E/K) :=
  AlgEquiv.restrictNormalHom E

/-- Inclusion of the intermediate field's unit group into the overfield's
unit group. -/
def fieldUnitInclusion : Eˣ →* Lˣ :=
  Units.map (algebraMap E L).toMonoidHom

/-- Field-unit inclusion is equivariant for restriction of Galois
automorphisms. -/
theorem fieldUnitInclusion_galoisRestrictionHom_smul
    (s : Gal(L/K)) (x : Eˣ) :
    fieldUnitInclusion E L (galoisRestrictionHom K E L s • x) =
      s • fieldUnitInclusion E L x := by
  apply Units.ext
  change
    algebraMap E L (galoisRestrictionHom K E L s (x : E)) =
      s (algebraMap E L (x : E))
  exact AlgEquiv.restrictNormal_commutes s E (x : E)

/-- Concrete finite-Kummer adjustment after Hilbert 90 has exposed its one
generator `a`.  A single chosen `n`th root of `a` in `L` suffices; no uniform
root-closedness hypothesis on the finite overfield is imposed. -/
theorem exists_torsion_fieldUnit_primitive_of_power_generator
    (n : ℕ) {c : Gal(E/K) × Gal(E/K) → Eˣ}
    {b : Gal(E/K) → Eˣ}
    (hb : ∀ g h, g • b h / b (g * h) * b g = c (g, h))
    (a : Eˣ) (ha : ∀ g, g • a / a = b g ^ n)
    (r : Lˣ) (hr : r ^ n = fieldUnitInclusion E L a) :
    ∃ d : Gal(L/K) → Lˣ,
      (∀ s, d s ^ n = 1) ∧
      ∀ s t,
        s • d t / d (s * t) * d s =
          pullbackMulTwo (galoisRestrictionHom K E L)
            (fieldUnitInclusion E L) c (s, t) := by
  exact exists_torsion_primitive_after_pullback
    (galoisRestrictionHom K E L) (fieldUnitInclusion E L)
    (fieldUnitInclusion_galoisRestrictionHom_smul K E L)
    n hb a ha r hr

variable [FiniteDimensional K E]

omit [Normal K E] in
/-- The single Hilbert-90 generator attached to the power of a primitive for
an `n`-torsion two-cocycle.  Exposing this element lets the subsequent finite
overfield depend on just that generator. -/
noncomputable def powerPrimitiveHilbert90Generator
    (n : ℕ) {c : Gal(E/K) × Gal(E/K) → Eˣ}
    {b : Gal(E/K) → Eˣ}
    (hb : ∀ g h, g • b h / b (g * h) * b g = c (g, h))
    (hc : ∀ g h, c (g, h) ^ n = 1) : Eˣ :=
  Classical.choose
    (groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units
      (fun g => b g ^ n) (pow_primitive_isMulCocycle₁ n hb hc))

omit [Normal K E] in
/-- Defining coboundary identity for
`powerPrimitiveHilbert90Generator`. -/
theorem powerPrimitiveHilbert90Generator_spec
    (n : ℕ) {c : Gal(E/K) × Gal(E/K) → Eˣ}
    {b : Gal(E/K) → Eˣ}
    (hb : ∀ g h, g • b h / b (g * h) * b g = c (g, h))
    (hc : ∀ g h, c (g, h) ^ n = 1)
    (g : Gal(E/K)) :
    g • powerPrimitiveHilbert90Generator K E n hb hc /
        powerPrimitiveHilbert90Generator K E n hb hc = b g ^ n :=
  Classical.choose_spec
    (groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units
      (fun g => b g ^ n) (pow_primitive_isMulCocycle₁ n hb hc)) g

/-- Convenience corollary which runs Hilbert 90 internally under the stronger
hypothesis that every possible generator has an `n`th root in the fixed
overfield.  The finite-overfield construction should normally use
`exists_torsion_fieldUnit_primitive_of_power_generator` after choosing the
single Hilbert-90 generator. -/
theorem exists_torsion_fieldUnit_primitive_of_uniform_roots
    (n : ℕ) {c : Gal(E/K) × Gal(E/K) → Eˣ}
    {b : Gal(E/K) → Eˣ}
    (hb : ∀ g h, g • b h / b (g * h) * b g = c (g, h))
    (hc : ∀ g h, c (g, h) ^ n = 1)
    (hroot : ∀ a : Eˣ,
      ∃ r : Lˣ, r ^ n = fieldUnitInclusion E L a) :
    ∃ d : Gal(L/K) → Lˣ,
      (∀ s, d s ^ n = 1) ∧
      ∀ s t,
        s • d t / d (s * t) * d s =
          pullbackMulTwo (galoisRestrictionHom K E L)
            (fieldUnitInclusion E L) c (s, t) := by
  apply exists_torsion_primitive_after_pullback_of_hilbert90
    (galoisRestrictionHom K E L) (fieldUnitInclusion E L)
    (fieldUnitInclusion_galoisRestrictionHom_smul K E L) n hb hc
  · intro z hz
    exact
      groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units
        z hz
  · exact hroot

end Submission.Tower.Cohomology
