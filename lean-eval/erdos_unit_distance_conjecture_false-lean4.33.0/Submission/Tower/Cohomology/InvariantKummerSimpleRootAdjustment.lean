import Submission.Tower.Cohomology.InvariantKummerSimpleRootNormal
import Submission.Tower.Cohomology.FiniteZModKummerAdjustment

/-!
# Kummer adjustment in the simple normal root span

For cubic Kummer classes the normal-closure detour in
`FiniteGaloisKummerAdjustment` is unnecessary.  This file reruns the checked
torsion-coboundary adjustment in `finiteRootSpan`; normality follows from the
invariance identity already supplied by the Hilbert--90 generator.
-/

namespace Submission.Tower.Cohomology

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable (K E : Type) [Field K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [IsGalois K E] [CharZero K]

private theorem three_pos : 0 < (3 : ℕ) := by omega

/-- A specified cubic power generator gives a literal `ZMod 3` primitive on
its simple root span.  This is the form needed after changing a Hilbert--90
generator by the quadratic anti-invariant adjustment. -/
theorem exists_zmod_primitive_in_finiteRootSpan_of_power_generator
    (ζ : K) (hζ : IsPrimitiveRoot ζ 3)
    {c : Gal(E/K) × Gal(E/K) → ZMod 3}
    {b : Gal(E/K) → Eˣ}
    (hb :
      letI :=
        LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
      ∀ g h, g • b h / b (g * h) * b g =
        zmodToFieldUnits K E 3 ζ hζ (c (g, h)))
    (a : Eˣ) (ha : ∀ g, g • a / a = b g ^ 3) :
    let hinv : ∀ g : Gal(E/K), ∃ u : Eˣ,
        Units.map g.toMonoidHom a / a = u ^ 3 := fun g => ⟨b g, ha g⟩
    let L := finiteRootSpan K E 3 three_pos a
    let hL := finiteRootSpan_isGalois_of_cube_invariant
      K E ζ hζ a hinv
    letI : IsGalois K L := hL
    ∃ d : Gal(L/K) → ZMod 3, ∀ s t,
      d t - d (s * t) + d s =
        pullbackZModTwo (galoisRestrictionHom K E L) c (s, t) := by
  dsimp only
  let cUnit : Gal(E/K) × Gal(E/K) → Eˣ :=
    fun gh ↦ zmodToFieldUnits K E 3 ζ hζ (c gh)
  let R := finiteRootSpan K E 3 three_pos a
  have hinv : ∀ g : Gal(E/K), ∃ u : Eˣ,
      Units.map g.toMonoidHom a / a = u ^ 3 :=
    fun g ↦ ⟨b g, ha g⟩
  let _ : IsGalois K R :=
    finiteRootSpan_isGalois_of_cube_invariant K E ζ hζ a hinv
  obtain ⟨d, hd, hdprim⟩ :=
    exists_torsion_fieldUnit_primitive_of_power_generator
      K E R 3 (c := cUnit) (b := b) hb a ha
      (chosenUnitRootInSpan K E 3 three_pos a)
      (chosenUnitRootInSpan_spec K E 3 three_pos a)
  apply exists_zmodCoboundary_of_torsion_fieldUnit_primitive
    K R 3 ζ hζ
    (pullbackZModTwo (galoisRestrictionHom K E R) c) d hd
  intro s t
  calc
    s • d t / d (s * t) * d s =
        pullbackMulTwo (galoisRestrictionHom K E R)
          (fieldUnitInclusion E R) cUnit (s, t) := hdprim s t
    _ = fieldUnitInclusion E R
          (zmodToFieldUnits K E 3 ζ hζ
            (c (galoisRestrictionHom K E R s,
              galoisRestrictionHom K E R t))) := rfl
    _ = zmodToFieldUnits K R 3 ζ hζ
          (pullbackZModTwo (galoisRestrictionHom K E R) c (s, t)) := by
      exact fieldUnitInclusion_zmodToFieldUnits K E R 3 ζ hζ _

/-- The Hilbert--90 power generator has the invariant Kummer class needed
for normality of its simple cubic root span. -/
theorem powerPrimitiveHilbert90Generator_cubeInvariant
    {c : Gal(E/K) × Gal(E/K) → Eˣ}
    {b : Gal(E/K) → Eˣ}
    (hb : ∀ g h, g • b h / b (g * h) * b g = c (g, h))
    (hc : ∀ g h, c (g, h) ^ 3 = 1) :
    ∀ σ : E ≃ₐ[K] E, ∃ u : Eˣ,
      Units.map σ.toMonoidHom
          (powerPrimitiveHilbert90Generator K E 3 hb hc) /
        powerPrimitiveHilbert90Generator K E 3 hb hc = u ^ 3 := by
  intro σ
  refine ⟨b σ, ?_⟩
  change σ • powerPrimitiveHilbert90Generator K E 3 hb hc /
      powerPrimitiveHilbert90Generator K E 3 hb hc = b σ ^ 3
  exact powerPrimitiveHilbert90Generator_spec K E 3 hb hc σ

/-- A field-unit primitive for a cubic-torsion cocycle becomes
cube-torsion-valued after pullback to the simple root span. -/
theorem exists_torsion_fieldUnit_primitive_in_finiteRootSpan
    (ζ : K) (hζ : IsPrimitiveRoot ζ 3)
    {c : Gal(E/K) × Gal(E/K) → Eˣ}
    {b : Gal(E/K) → Eˣ}
    (hb : ∀ g h, g • b h / b (g * h) * b g = c (g, h))
    (hc : ∀ g h, c (g, h) ^ 3 = 1) :
    let a := powerPrimitiveHilbert90Generator K E 3 hb hc
    let hinv := powerPrimitiveHilbert90Generator_cubeInvariant K E hb hc
    let L := finiteRootSpan K E 3 three_pos a
    let hL := finiteRootSpan_isGalois_of_cube_invariant
      K E ζ hζ a hinv
    letI : IsGalois K L := hL
    ∃ d : Gal(L/K) → Lˣ,
      (∀ s, d s ^ 3 = 1) ∧
      ∀ s t,
        s • d t / d (s * t) * d s =
          pullbackMulTwo (galoisRestrictionHom K E L)
            (fieldUnitInclusion E L) c (s, t) := by
  dsimp only
  let a := powerPrimitiveHilbert90Generator K E 3 hb hc
  have hinv := powerPrimitiveHilbert90Generator_cubeInvariant K E hb hc
  let _ : IsGalois K (finiteRootSpan K E 3 three_pos a) :=
    finiteRootSpan_isGalois_of_cube_invariant K E ζ hζ a hinv
  exact exists_torsion_fieldUnit_primitive_of_power_generator
    K E (finiteRootSpan K E 3 three_pos a) 3 hb a
    (powerPrimitiveHilbert90Generator_spec K E 3 hb hc)
    (chosenUnitRootInSpan K E 3 three_pos a)
    (chosenUnitRootInSpan_spec K E 3 three_pos a)

/-- Literal `ZMod 3` form of the preceding simple-span adjustment. -/
theorem exists_zmod_primitive_in_finiteRootSpan
    (ζ : K) (hζ : IsPrimitiveRoot ζ 3)
    {c : Gal(E/K) × Gal(E/K) → ZMod 3}
    {b : Gal(E/K) → Eˣ}
    (hb :
      letI :=
        LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
      ∀ g h, g • b h / b (g * h) * b g =
        zmodToFieldUnits K E 3 ζ hζ (c (g, h))) :
    let cUnit : Gal(E/K) × Gal(E/K) → Eˣ :=
      fun gh ↦ zmodToFieldUnits K E 3 ζ hζ (c gh)
    let hcUnit : ∀ g h, cUnit (g, h) ^ 3 = 1 :=
      fun g h ↦ zmodToFieldUnits_pow K E 3 ζ hζ (c (g, h))
    let a := powerPrimitiveHilbert90Generator K E 3 hb hcUnit
    let hinv := powerPrimitiveHilbert90Generator_cubeInvariant K E hb hcUnit
    let L := finiteRootSpan K E 3 three_pos a
    let hL := finiteRootSpan_isGalois_of_cube_invariant
      K E ζ hζ a hinv
    letI : IsGalois K L := hL
    ∃ d : Gal(L/K) → ZMod 3, ∀ s t,
      d t - d (s * t) + d s =
        pullbackZModTwo (galoisRestrictionHom K E L) c (s, t) := by
  dsimp only
  let cUnit : Gal(E/K) × Gal(E/K) → Eˣ :=
    fun gh ↦ zmodToFieldUnits K E 3 ζ hζ (c gh)
  have hcUnit : ∀ g h, cUnit (g, h) ^ 3 = 1 := fun g h ↦
    zmodToFieldUnits_pow K E 3 ζ hζ (c (g, h))
  let a := powerPrimitiveHilbert90Generator K E 3 hb hcUnit
  have hinv := powerPrimitiveHilbert90Generator_cubeInvariant K E hb hcUnit
  let _ : IsGalois K (finiteRootSpan K E 3 three_pos a) :=
    finiteRootSpan_isGalois_of_cube_invariant K E ζ hζ a hinv
  obtain ⟨d, hd, hdprim⟩ :=
    exists_torsion_fieldUnit_primitive_in_finiteRootSpan
      K E ζ hζ hb hcUnit
  apply exists_zmodCoboundary_of_torsion_fieldUnit_primitive
    K (finiteRootSpan K E 3 three_pos a) 3 ζ hζ
    (pullbackZModTwo
      (galoisRestrictionHom K E
        (finiteRootSpan K E 3 three_pos a)) c)
    d hd
  intro s t
  calc
    s • d t / d (s * t) * d s =
        pullbackMulTwo
          (galoisRestrictionHom K E
            (finiteRootSpan K E 3 three_pos a))
          (fieldUnitInclusion E
            (finiteRootSpan K E 3 three_pos a))
          cUnit (s, t) := hdprim s t
    _ = fieldUnitInclusion E
          (finiteRootSpan K E 3 three_pos a)
          (zmodToFieldUnits K E 3 ζ hζ
              (c (galoisRestrictionHom K E
                (finiteRootSpan K E 3 three_pos a) s,
              galoisRestrictionHom K E
                (finiteRootSpan K E 3 three_pos a) t))) := rfl
    _ = zmodToFieldUnits K
          (finiteRootSpan K E 3 three_pos a) 3 ζ hζ
          (pullbackZModTwo
            (galoisRestrictionHom K E
              (finiteRootSpan K E 3 three_pos a)) c (s, t)) := by
      exact fieldUnitInclusion_zmodToFieldUnits K E
        (finiteRootSpan K E 3 three_pos a) 3 ζ hζ _

end Submission.Tower.Cohomology
