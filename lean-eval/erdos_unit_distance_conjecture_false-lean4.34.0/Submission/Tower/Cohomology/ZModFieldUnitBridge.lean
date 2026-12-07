import Submission.External.CFT.LocalClassFieldTheory.ClassFormation.Valuation
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Finite Kummer coefficient bridge

A primitive `n`th root in a base field embeds `ZMod n` into the units of
every extension field.  This file records the exact Galois equivariance,
torsion, and degree-two cochain formulas used by the finite Kummer argument.
-/

namespace Submission.Tower.Cohomology

universe u

set_option linter.style.haveILetI false

/-- The image in `Eˣ` of a chosen primitive root in the base field `K`. -/
noncomputable def mappedPrimitiveRootUnit
    (K E : Type u) [Field K] [Field E] [Algebra K E]
    (n : ℕ) [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n) :
    Eˣ :=
  Units.map (algebraMap K E).toMonoidHom
    ((hζ.isUnit (NeZero.ne n)).unit)

theorem mappedPrimitiveRootUnit_isPrimitive
    (K E : Type u) [Field K] [Field E] [Algebra K E]
    (n : ℕ) [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n) :
    IsPrimitiveRoot (mappedPrimitiveRootUnit K E n ζ hζ) n := by
  exact (hζ.isUnit_unit (NeZero.ne n)).map_of_injective
    (Units.map_injective (FaithfulSMul.algebraMap_injective K E))

/-- The injective additive character `ZMod n → Eˣ` defined by a primitive
root in the base field. -/
noncomputable def zmodToFieldUnits
    (K E : Type u) [Field K] [Field E] [Algebra K E]
    (n : ℕ) [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n) :
    AddChar (ZMod n) Eˣ :=
  AddChar.zmodChar n
    (mappedPrimitiveRootUnit_isPrimitive K E n ζ hζ).pow_eq_one

theorem mappedPrimitiveRootUnit_fixed
    (K E : Type u) [Field K] [Field E] [Algebra K E]
    (n : ℕ) [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n)
    (g : Gal(E/K)) :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
    g • mappedPrimitiveRootUnit K E n ζ hζ =
      mappedPrimitiveRootUnit K E n ζ hζ := by
  letI :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
  rw [LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction_smul]
  apply Units.ext
  change g (algebraMap K E ζ) = algebraMap K E ζ
  exact g.commutes ζ

theorem zmodToFieldUnits_fixed
    (K E : Type u) [Field K] [Field E] [Algebra K E]
    (n : ℕ) [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n)
    (g : Gal(E/K)) (a : ZMod n) :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
    g • zmodToFieldUnits K E n ζ hζ a =
      zmodToFieldUnits K E n ζ hζ a := by
  letI :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
  rw [zmodToFieldUnits, AddChar.zmodChar_apply]
  rw [smul_pow', mappedPrimitiveRootUnit_fixed K E n ζ hζ g]

theorem zmodToFieldUnits_injective
    (K E : Type u) [Field K] [Field E] [Algebra K E]
    (n : ℕ) [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n) :
    Function.Injective (zmodToFieldUnits K E n ζ hζ) := by
  rw [AddChar.injective_iff]
  intro a ha
  exact ((AddChar.zmodChar_primitive_of_primitive_root n
    (mappedPrimitiveRootUnit_isPrimitive K E n ζ hζ)).zmod_char_eq_one_iff
      n a).mp ha

theorem zmodToFieldUnits_pow
    (K E : Type u) [Field K] [Field E] [Algebra K E]
    (n : ℕ) [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n)
    (a : ZMod n) :
    zmodToFieldUnits K E n ζ hζ a ^ n = 1 := by
  rw [zmodToFieldUnits, AddChar.zmodChar_apply]
  rw [← pow_mul, mul_comm, pow_mul,
    (mappedPrimitiveRootUnit_isPrimitive K E n ζ hζ).pow_eq_one,
    one_pow]

/-- The exponent in `ZMod n` of an `n`-torsion field unit relative to the
chosen primitive root. -/
noncomputable def torsionUnitExponent
    (K E : Type u) [Field K] [Field E] [Algebra K E]
    (n : ℕ) [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n)
    (x : Eˣ) (hx : x ^ n = 1) : ZMod n :=
  (Classical.choose
    ((mappedPrimitiveRootUnit_isPrimitive K E n ζ hζ).eq_pow_of_mem_rootsOfUnity
      ((mem_rootsOfUnity n x).mpr hx)) : ℕ)

theorem zmodToFieldUnits_torsionUnitExponent
    (K E : Type u) [Field K] [Field E] [Algebra K E]
    (n : ℕ) [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n)
    (x : Eˣ) (hx : x ^ n = 1) :
    zmodToFieldUnits K E n ζ hζ
        (torsionUnitExponent K E n ζ hζ x hx) = x := by
  rw [torsionUnitExponent, zmodToFieldUnits, AddChar.zmodChar_apply']
  exact (Classical.choose_spec
    ((mappedPrimitiveRootUnit_isPrimitive K E n ζ hζ).eq_pow_of_mem_rootsOfUnity
      ((mem_rootsOfUnity n x).mpr hx))).2

/-- A torsion-valued multiplicative primitive can be converted back into an
explicit `ZMod n` primitive.  The Galois action disappears because every
`n`th root of unity is a power of the root already contained in `K`. -/
theorem exists_zmodCoboundary_of_torsion_fieldUnit_primitive
    (K E : Type u) [Field K] [Field E] [Algebra K E]
    (n : ℕ) [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n)
    (c : Gal(E/K) × Gal(E/K) → ZMod n)
    (d : Gal(E/K) → Eˣ)
    (hd : ∀ s, d s ^ n = 1)
    (hb : ∀ s t,
      letI :=
        LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
      s • d t / d (s * t) * d s =
        zmodToFieldUnits K E n ζ hζ (c (s, t))) :
    ∃ b : Gal(E/K) → ZMod n, ∀ s t,
      b t - b (s * t) + b s = c (s, t) := by
  let b : Gal(E/K) → ZMod n := fun s ↦
    torsionUnitExponent K E n ζ hζ (d s) (hd s)
  refine ⟨b, ?_⟩
  intro s t
  apply zmodToFieldUnits_injective K E n ζ hζ
  have hspec (q : Gal(E/K)) :
      zmodToFieldUnits K E n ζ hζ (b q) = d q :=
    zmodToFieldUnits_torsionUnitExponent K E n ζ hζ (d q) (hd q)
  have hfixed :
      letI :=
        LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
      s • d t = d t := by
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
    rw [← hspec t]
    exact zmodToFieldUnits_fixed K E n ζ hζ s (b t)
  rw [AddChar.map_add_eq_mul, AddChar.map_sub_eq_div,
    hspec t, hspec (s * t), hspec s]
  rw [← hfixed]
  exact hb s t

/-- The coefficient character sends an additive two-cocycle with trivial
action to a multiplicative field-unit two-cocycle. -/
theorem zmodToFieldUnits_isMulCocycle₂
    (K E : Type u) [Field K] [Field E] [Algebra K E]
    (n : ℕ) [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n)
    (c : Gal(E/K) × Gal(E/K) → ZMod n)
    (hc : ∀ g h j,
      c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j)) :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
    groupCohomology.IsMulCocycle₂
      (fun gh ↦ zmodToFieldUnits K E n ζ hζ (c gh)) := by
  letI :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
  intro g h j
  calc
    zmodToFieldUnits K E n ζ hζ (c (g * h, j)) *
          zmodToFieldUnits K E n ζ hζ (c (g, h)) =
        zmodToFieldUnits K E n ζ hζ
          (c (g * h, j) + c (g, h)) := by
            rw [AddChar.map_add_eq_mul]
    _ = zmodToFieldUnits K E n ζ hζ
          (c (h, j) + c (g, h * j)) := congrArg _ (hc g h j)
    _ = zmodToFieldUnits K E n ζ hζ (c (h, j)) *
          zmodToFieldUnits K E n ζ hζ (c (g, h * j)) :=
        AddChar.map_add_eq_mul _ _ _
    _ = g • zmodToFieldUnits K E n ζ hζ (c (h, j)) *
          zmodToFieldUnits K E n ζ hζ (c (g, h * j)) := by
        rw [zmodToFieldUnits_fixed K E n ζ hζ g]

end Submission.Tower.Cohomology
