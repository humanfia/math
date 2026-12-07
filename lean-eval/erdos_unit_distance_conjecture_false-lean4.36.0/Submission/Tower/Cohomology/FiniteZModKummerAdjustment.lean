import Submission.Tower.Cohomology.ZModFieldUnitBridge
import Submission.Tower.Cohomology.FiniteGaloisKummerAdjustment

/-!
# Finite `ZMod n` Kummer adjustment

This module composes finite Hilbert 90, the one-root finite Galois closure,
and the primitive-root coefficient bridge.  If a `ZMod n` two-cochain becomes
a field-unit coboundary, its pullback to a concrete finite Galois overfield is
already an explicit `ZMod n` coboundary.
-/

namespace Submission.Tower.Cohomology

set_option linter.style.haveILetI false

/-- Pullback of a `ZMod n` two-cochain along a group homomorphism. -/
def pullbackZModTwo {G H : Type*} [Group G] [Group H] {n : ℕ}
    (q : H →* G) (c : G × G → ZMod n) : H × H → ZMod n :=
  fun st ↦ c (q st.1, q st.2)

/-- Transport an explicit additive degree-two primitive across an
equivalence of acting groups. -/
theorem exists_zmod_primitive_transport_mulEquiv
    {G H : Type*} [Group G] [Group H] {n : ℕ}
    (e : G ≃* H) (c : G × G → ZMod n)
    (d : G → ZMod n)
    (hd : ∀ g h, d h - d (g * h) + d g = c (g, h)) :
    ∃ b : H → ZMod n, ∀ s t,
      b t - b (s * t) + b s = c (e.symm s, e.symm t) := by
  refine ⟨fun s ↦ d (e.symm s), ?_⟩
  intro s t
  simpa using hd (e.symm s) (e.symm t)

/-- The primitive-root coefficient character commutes with inclusion through
a field tower. -/
theorem fieldUnitInclusion_zmodToFieldUnits
    (K E L : Type) [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra K L] [Algebra E L]
    [IsScalarTower K E L]
    (n : ℕ) [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n)
    (a : ZMod n) :
    fieldUnitInclusion E L (zmodToFieldUnits K E n ζ hζ a) =
      zmodToFieldUnits K L n ζ hζ a := by
  apply Units.ext
  change algebraMap E L
      (algebraMap K E ζ ^ a.val) = algebraMap K L ζ ^ a.val
  rw [map_pow, IsScalarTower.algebraMap_apply K E L]

/-- If a `ZMod n` two-cochain becomes a field-unit coboundary, then after a
concrete finite Galois pullback it has a `ZMod n` primitive.  The overfield is
chosen only after Hilbert 90 has selected its single power generator. -/
theorem exists_zmod_primitive_in_finiteGaloisRootClosure
    (K E : Type) [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [Normal K E] [CharZero K]
    (n : ℕ) [NeZero n] (hn : 0 < n)
    (ζ : K) (hζ : IsPrimitiveRoot ζ n)
    {c : Gal(E/K) × Gal(E/K) → ZMod n}
    {b : Gal(E/K) → Eˣ}
    (hb :
      letI :=
        LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
      ∀ g h, g • b h / b (g * h) * b g =
        zmodToFieldUnits K E n ζ hζ (c (g, h))) :
    let cUnit : Gal(E/K) × Gal(E/K) → Eˣ :=
      fun gh ↦ zmodToFieldUnits K E n ζ hζ (c gh)
    let hcUnit : ∀ g h, cUnit (g, h) ^ n = 1 :=
      fun g h ↦ zmodToFieldUnits_pow K E n ζ hζ (c (g, h))
    let a := powerPrimitiveHilbert90Generator K E n hb hcUnit
    let L := finiteGaloisRootClosure K E n hn a
    ∃ d : Gal(L/K) → ZMod n, ∀ s t,
      d t - d (s * t) + d s =
        pullbackZModTwo (galoisRestrictionHom K E L) c (s, t) := by
  dsimp only
  let cUnit : Gal(E/K) × Gal(E/K) → Eˣ :=
    fun gh ↦ zmodToFieldUnits K E n ζ hζ (c gh)
  have hcUnit : ∀ g h, cUnit (g, h) ^ n = 1 := fun g h ↦
    zmodToFieldUnits_pow K E n ζ hζ (c (g, h))
  let a := powerPrimitiveHilbert90Generator K E n hb hcUnit
  let L := finiteGaloisRootClosure K E n hn a
  letI :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  obtain ⟨d, hd, hdprim⟩ :=
    exists_torsion_fieldUnit_primitive_in_finiteGaloisRootClosure
      K E n hn hb hcUnit
  apply exists_zmodCoboundary_of_torsion_fieldUnit_primitive
    K L n ζ hζ (pullbackZModTwo (galoisRestrictionHom K E L) c) d hd
  intro s t
  calc
    _ =
        pullbackMulTwo (galoisRestrictionHom K E L)
          (fieldUnitInclusion E L) cUnit (s, t) := hdprim s t
    _ = fieldUnitInclusion E L
          (zmodToFieldUnits K E n ζ hζ
            (c (galoisRestrictionHom K E L s,
              galoisRestrictionHom K E L t))) := rfl
    _ = zmodToFieldUnits K L n ζ hζ
          (pullbackZModTwo (galoisRestrictionHom K E L) c (s, t)) := by
      exact fieldUnitInclusion_zmodToFieldUnits K E L n ζ hζ _

end Submission.Tower.Cohomology
