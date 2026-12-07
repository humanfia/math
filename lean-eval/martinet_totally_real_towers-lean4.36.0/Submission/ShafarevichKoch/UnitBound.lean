import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The cubic unit contribution to the finite Shafarevich--Koch bound

This file proves the elementary arithmetic endpoint used by the selected
node: a totally real cubic field has exactly nine unit classes modulo cubes.

The proof was reconstructed against the pinned Mathlib APIs after consulting
the compatibility example
`mathlib-internal` revision `7235be24afd6c227b2eb49d07d6e3007c6db1863`,
`Submission/Tower/ShafarevichUnits.lean`.  That snapshot file has no
standalone licence header, so it is treated as an API guide; the argument
below follows Steps 24--25 of the controller-approved natural proof.
-/

namespace Submission.ShafarevichKoch

open NumberField
open scoped NumberField

set_option maxHeartbeats 800000

noncomputable section

variable (F : Type*) [Field F] [NumberField F]

/-- The multiplicative unit group of a number field. -/
abbrev FieldUnits := (𝓞 F)ˣ

/-- Units with finite order. -/
abbrev TorsionFieldUnits := NumberField.Units.torsion F

/-- The torsion-free quotient of the unit group, written additively. -/
abbrev FreeFieldUnits := Additive (FieldUnits F ⧸ TorsionFieldUnits F)

local instance : Module ℤ (FreeFieldUnits F) :=
  AddCommGroup.toIntModule (FreeFieldUnits F)

/-- The additive quotient map from units to units modulo torsion. -/
def unitsToFreePart : Additive (FieldUnits F) →+ FreeFieldUnits F :=
  (QuotientGroup.mk' (TorsionFieldUnits F)).toAdditive

/-- Reduction of the free part of the unit group modulo three. -/
def unitsModThree : Additive (FieldUnits F) →+ ModN (FreeFieldUnits F) 3 :=
  (ModN.mkQ 3).comp (unitsToFreePart F)

/-- Multiplicative form of `unitsModThree`. -/
def unitsModThreeMul :
    FieldUnits F →* Multiplicative (ModN (FreeFieldUnits F) 3) :=
  (unitsModThree F).toMultiplicative

omit [NumberField F] in
theorem unitsModThreeMul_surjective :
    Function.Surjective (unitsModThreeMul F) := by
  intro x
  obtain ⟨q, hq⟩ := Submodule.mkQ_surjective
    (LinearMap.range (LinearMap.lsmul ℤ (FreeFieldUnits F) 3)) x.toAdd
  obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective (TorsionFieldUnits F) q.toMul
  refine ⟨u, ?_⟩
  change ModN.mkQ 3 (unitsToFreePart F (Additive.ofMul u)) = x.toAdd
  rw [show unitsToFreePart F (Additive.ofMul u) = q from congrArg Additive.ofMul hu]
  exact hq

/-- In odd degree, reduction of the free unit group modulo three has exactly
the cubes as its kernel.  The torsion remainder is `1` or `-1`, hence is
itself a cube. -/
theorem cubeRange_eq_unitsModThreeMul_ker
    (hodd : Odd (Module.finrank ℚ F)) :
    (powMonoidHom (α := FieldUnits F) 3).range =
      (unitsModThreeMul F).ker := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    rw [MonoidHom.mem_ker]
    change ModN.mkQ 3 (unitsToFreePart F (Additive.ofMul (v ^ 3))) = 0
    change ModN.mkQ 3 (3 • unitsToFreePart F (Additive.ofMul v)) = 0
    change (LinearMap.range (LinearMap.lsmul ℤ (FreeFieldUnits F) 3)).mkQ
      (3 • unitsToFreePart F (Additive.ofMul v)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨unitsToFreePart F (Additive.ofMul v), rfl⟩
  · intro hu
    rw [MonoidHom.mem_ker] at hu
    change ModN.mkQ 3 (unitsToFreePart F (Additive.ofMul u)) = 0 at hu
    have hu' : unitsToFreePart F (Additive.ofMul u) ∈
        LinearMap.ker
          (LinearMap.range (LinearMap.lsmul ℤ (FreeFieldUnits F) 3)).mkQ := hu
    rw [Submodule.ker_mkQ] at hu'
    obtain ⟨a, ha⟩ := hu'
    obtain ⟨v, hv⟩ := QuotientGroup.mk'_surjective
      (TorsionFieldUnits F) a.toMul
    have hva : unitsToFreePart F (Additive.ofMul v) = a :=
      congrArg Additive.ofMul hv
    have hquot : QuotientGroup.mk' (TorsionFieldUnits F) u =
        QuotientGroup.mk' (TorsionFieldUnits F) (v ^ 3) := by
      change unitsToFreePart F (Additive.ofMul u) =
        Additive.ofMul (QuotientGroup.mk' (TorsionFieldUnits F) (v ^ 3))
      rw [← ha, ← hva]
      simp [unitsToFreePart]
      rfl
    have htors : u * (v ^ 3)⁻¹ ∈ TorsionFieldUnits F := by
      apply (QuotientGroup.eq_one_iff
        (N := TorsionFieldUnits F) (u * (v ^ 3)⁻¹)).mp
      calc
        QuotientGroup.mk' (TorsionFieldUnits F) (u * (v ^ 3)⁻¹) =
            QuotientGroup.mk' (TorsionFieldUnits F) u *
              (QuotientGroup.mk' (TorsionFieldUnits F) (v ^ 3))⁻¹ := by simp
        _ = QuotientGroup.mk' (TorsionFieldUnits F) (v ^ 3) *
              (QuotientGroup.mk' (TorsionFieldUnits F) (v ^ 3))⁻¹ := by rw [hquot]
        _ = 1 := mul_inv_cancel _
    let z : TorsionFieldUnits F := ⟨u * (v ^ 3)⁻¹, htors⟩
    have hz : ((z : FieldUnits F) ^ 3) = z := by
      rcases NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank hodd z with
        h | h
      · simp [h]
      · rw [h]
        apply Units.ext
        change (-1 : 𝓞 F) ^ 3 = -1
        ring
    refine ⟨(z : FieldUnits F) * v, ?_⟩
    change ((z : FieldUnits F) * v) ^ 3 = u
    rw [mul_pow, hz]
    change (u * (v ^ 3)⁻¹) * v ^ 3 = u
    group

/-- Units modulo cubes are the reduction modulo three of the free unit
group whenever the number-field degree is odd. -/
def unitCubeQuotientEquivModThree
    (hodd : Odd (Module.finrank ℚ F)) :
    (FieldUnits F ⧸ (powMonoidHom (α := FieldUnits F) 3).range) ≃*
      Multiplicative (ModN (FreeFieldUnits F) 3) :=
  (QuotientGroup.quotientMulEquivOfEq
      (cubeRange_eq_unitsModThreeMul_ker F hodd)).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (unitsModThreeMul F) (unitsModThreeMul_surjective F))

/-- The cardinality of units modulo cubes in odd degree is three to the
Dirichlet unit rank. -/
theorem unitCubeQuotient_natCard
    (hodd : Odd (Module.finrank ℚ F)) :
    Nat.card (FieldUnits F ⧸ (powMonoidHom (α := FieldUnits F) 3).range) =
      3 ^ NumberField.Units.rank F := by
  calc
    Nat.card (FieldUnits F ⧸ (powMonoidHom (α := FieldUnits F) 3).range) =
        Nat.card (Multiplicative (ModN (FreeFieldUnits F) 3)) :=
      Nat.card_congr (unitCubeQuotientEquivModThree F hodd).toEquiv
    _ = Nat.card (ModN (FreeFieldUnits F) 3) :=
      Nat.card_congr Multiplicative.toAdd
    _ = 3 ^ Module.finrank ℤ (FreeFieldUnits F) :=
      ModN.natCard_eq (FreeFieldUnits F) 3
    _ = 3 ^ NumberField.Units.rank F := by
      rw [NumberField.Units.finrank_modTorsion]

/-- A totally real cubic field has exactly nine unit classes modulo cubes. -/
theorem cubic_unitCubeQuotient_natCard_eq_nine
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) :
    Nat.card (FieldUnits F ⧸ (powMonoidHom (α := FieldUnits F) 3).range) = 9 := by
  have hodd : Odd (Module.finrank ℚ F) := by
    rw [hcubic]
    decide
  rw [unitCubeQuotient_natCard F hodd]
  have hreal : NumberField.InfinitePlace.nrRealPlaces F = 3 := by
    rw [← NumberField.IsTotallyReal.finrank, hcubic]
  have hcomplex : NumberField.InfinitePlace.nrComplexPlaces F = 0 :=
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero F
  have hrank : NumberField.Units.rank F = 2 := by
    simp [NumberField.Units.rank,
      NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      hreal, hcomplex]
  rw [hrank]
  norm_num

/-! ## Linear form of the unit endpoint -/

/-- The cube quotient, written multiplicatively. -/
abbrev UnitCubeQuotient :=
  FieldUnits F ⧸ (powMonoidHom (α := FieldUnits F) 3).range

omit [NumberField F] in
theorem unitCubeQuotient_mul_comm (x y : UnitCubeQuotient F) :
    x * y = y * x :=
  mul_comm x y

noncomputable instance unitCubeQuotientCommGroup :
    CommGroup (UnitCubeQuotient F) :=
  QuotientGroup.Quotient.commGroup
    (powMonoidHom (α := FieldUnits F) 3).range

/-- The cube quotient, written additively. -/
abbrev UnitCubeQuotientAdd := Additive (UnitCubeQuotient F)

omit [NumberField F] in
theorem unitCubeQuotient_pow_three (x : UnitCubeQuotient F) : x ^ 3 = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective
    (powMonoidHom (α := FieldUnits F) 3).range x
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff
    (N := (powMonoidHom (α := FieldUnits F) 3).range) (u ^ 3)).mpr
  exact ⟨u, rfl⟩

noncomputable instance unitCubeQuotientAddModule :
    Module (ZMod 3) (UnitCubeQuotientAdd F) :=
  AddCommGroup.zmodModule fun (x : UnitCubeQuotientAdd F) ↦ by
    apply Additive.ext
    rw [toMul_nsmul, toMul_zero]
    exact unitCubeQuotient_pow_three F x.toMul

/-- The additive cube quotient has dimension two over `ZMod 3` for a
totally real cubic field. -/
theorem cubic_unitCubeQuotientAdd_finrank_eq_two
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) :
    Module.finrank (ZMod 3) (UnitCubeQuotientAdd F) = 2 := by
  have hodd : Odd (Module.finrank ℚ F) := by
    rw [hcubic]
    decide
  let e := unitCubeQuotientEquivModThree F hodd
  let _ : Finite (UnitCubeQuotient F) :=
    Finite.of_injective e.toEquiv e.injective
  let _ : Module.Finite (ZMod 3) (UnitCubeQuotientAdd F) :=
    Module.Finite.of_finite
  apply Nat.pow_right_injective (by decide : 2 ≤ 3)
  calc
    3 ^ Module.finrank (ZMod 3) (UnitCubeQuotientAdd F) =
        Nat.card (UnitCubeQuotientAdd F) :=
      by simpa using (Module.natCard_eq_pow_finrank
        (K := ZMod 3) (V := UnitCubeQuotientAdd F)).symm
    _ = Nat.card (UnitCubeQuotient F) := Nat.card_congr Additive.toMul
    _ = 9 := cubic_unitCubeQuotient_natCard_eq_nine F hcubic
    _ = 3 ^ 2 := by norm_num

/-! ## Characters of arbitrary unit quotients -/

/-- The quotient of the base-field units by an arbitrary subgroup. -/
abbrev UnitQuotient (N : Subgroup (FieldUnits F)) := FieldUnits F ⧸ N

/-- `ZMod 3`-valued additive characters of a unit quotient. -/
abbrev UnitQuotientCharacters (N : Subgroup (FieldUnits F)) :=
  Additive (UnitQuotient F N) →+ ZMod 3

local instance unitQuotientCharactersModule
    (N : Subgroup (FieldUnits F)) :
    Module (ZMod 3) (UnitQuotientCharacters F N) :=
  @AddMonoidHom.instModule (ZMod 3) (Additive (UnitQuotient F N)) (ZMod 3)
    inferInstance inferInstance inferInstance inferInstance

/-- A character of any quotient of the unit group kills cubes after being
pulled back to units, so it factors through the cube quotient. -/
def unitQuotientCharacterPullbackFun
    (N : Subgroup (FieldUnits F))
    (χ : UnitQuotientCharacters F N) :
    Module.Dual (ZMod 3) (UnitCubeQuotientAdd F) := by
  let qN : FieldUnits F →* UnitQuotient F N := QuotientGroup.mk' N
  let χm : UnitQuotient F N →* Multiplicative (ZMod 3) := χ.toMultiplicative
  let φ : FieldUnits F →* Multiplicative (ZMod 3) := χm.comp qN
  have hcube : (powMonoidHom (α := FieldUnits F) 3).range ≤ φ.ker := by
    rintro _ ⟨u, rfl⟩
    rw [MonoidHom.mem_ker]
    change χ (Additive.ofMul (qN (u ^ 3))) = 0
    change χ (3 • Additive.ofMul (qN u)) = 0
    rw [map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  exact ((AddEquiv.additiveMultiplicative (ZMod 3)).toAddMonoidHom.comp
    (QuotientGroup.lift
      (powMonoidHom (α := FieldUnits F) 3).range φ hcube).toAdditive).toZModLinearMap 3

omit [NumberField F] in
@[simp]
theorem unitQuotientCharacterPullbackFun_mk
    (N : Subgroup (FieldUnits F))
    (χ : UnitQuotientCharacters F N)
    (u : FieldUnits F) :
    unitQuotientCharacterPullbackFun F N χ
        (Additive.ofMul
          (QuotientGroup.mk'
            (powMonoidHom (α := FieldUnits F) 3).range u)) =
      χ (Additive.ofMul (QuotientGroup.mk' N u)) := by
  simp only [unitQuotientCharacterPullbackFun,
    AddMonoidHom.coe_toZModLinearMap, AddMonoidHom.comp_apply]
  rfl

/-- Pullback of quotient characters to cube-quotient characters. -/
def unitQuotientCharacterPullback
    (N : Subgroup (FieldUnits F)) :
    UnitQuotientCharacters F N →ₗ[ZMod 3]
      Module.Dual (ZMod 3) (UnitCubeQuotientAdd F) := by
  exact {
    toFun := unitQuotientCharacterPullbackFun F N
    map_add' χ ψ := by
      apply LinearMap.ext
      rintro ⟨u⟩
      change unitQuotientCharacterPullbackFun F N (χ + ψ)
          (Additive.ofMul (QuotientGroup.mk'
            (powMonoidHom (α := FieldUnits F) 3).range u)) =
        unitQuotientCharacterPullbackFun F N χ
            (Additive.ofMul (QuotientGroup.mk'
              (powMonoidHom (α := FieldUnits F) 3).range u)) +
          unitQuotientCharacterPullbackFun F N ψ
            (Additive.ofMul (QuotientGroup.mk'
              (powMonoidHom (α := FieldUnits F) 3).range u))
      simp only [unitQuotientCharacterPullbackFun_mk,
        AddMonoidHom.add_apply]
    map_smul' a χ := by
      apply LinearMap.ext
      rintro ⟨u⟩
      change unitQuotientCharacterPullbackFun F N (a • χ)
          (Additive.ofMul (QuotientGroup.mk'
            (powMonoidHom (α := FieldUnits F) 3).range u)) =
        a • unitQuotientCharacterPullbackFun F N χ
          (Additive.ofMul (QuotientGroup.mk'
            (powMonoidHom (α := FieldUnits F) 3).range u))
      simp only [unitQuotientCharacterPullbackFun_mk,
        AddMonoidHom.smul_apply]
  }

omit [NumberField F] in
theorem unitQuotientCharacterPullback_injective
    (N : Subgroup (FieldUnits F)) :
    Function.Injective (unitQuotientCharacterPullback F N) := by
  intro χ ψ h
  apply AddMonoidHom.ext
  rintro ⟨u⟩
  have hx := LinearMap.congr_fun h
    (Additive.ofMul
      (QuotientGroup.mk'
        (powMonoidHom (α := FieldUnits F) 3).range u))
  change unitQuotientCharacterPullbackFun F N χ
      (Additive.ofMul (QuotientGroup.mk'
        (powMonoidHom (α := FieldUnits F) 3).range u)) =
    unitQuotientCharacterPullbackFun F N ψ
      (Additive.ofMul (QuotientGroup.mk'
        (powMonoidHom (α := FieldUnits F) 3).range u)) at hx
  rw [unitQuotientCharacterPullbackFun_mk,
    unitQuotientCharacterPullbackFun_mk] at hx
  change χ (Additive.ofMul (QuotientGroup.mk' N u)) =
    ψ (Additive.ofMul (QuotientGroup.mk' N u))
  exact hx

/-- Every `ZMod 3`-valued character space of a quotient of the unit group
has dimension at most two over a totally real cubic base. -/
theorem cubic_unitQuotientCharacters_finrank_le_two
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3)
    (N : Subgroup (FieldUnits F)) :
    Module.finrank (ZMod 3) (UnitQuotientCharacters F N) ≤ 2 := by
  have hodd : Odd (Module.finrank ℚ F) := by
    rw [hcubic]
    decide
  let e := unitCubeQuotientEquivModThree F hodd
  let _ : Finite (UnitCubeQuotient F) :=
    Finite.of_injective e.toEquiv e.injective
  let _ : FiniteDimensional (ZMod 3) (UnitCubeQuotientAdd F) :=
    Module.Finite.of_finite
  calc
    Module.finrank (ZMod 3) (UnitQuotientCharacters F N) ≤
        Module.finrank (ZMod 3)
          (Module.Dual (ZMod 3) (UnitCubeQuotientAdd F)) :=
      LinearMap.finrank_le_finrank_of_injective
        (unitQuotientCharacterPullback_injective F N)
    _ = Module.finrank (ZMod 3) (UnitCubeQuotientAdd F) :=
      Subspace.dual_finrank_eq
    _ = 2 := cubic_unitCubeQuotientAdd_finrank_eq_two F hcubic

/-! ## The norm quotient -/

/-- The field norm restricted to algebraic-integer units. -/
def unitNorm
    (L : Type*) [Field L] [NumberField L] [Algebra F L] :
    FieldUnits L →* FieldUnits F :=
  Units.map (NumberField.RingOfIntegers.norm F)

omit [NumberField F] in
@[simp]
theorem unitNorm_coe
    (L : Type*) [Field L] [NumberField L] [Algebra F L]
    (u : FieldUnits L) :
    ((unitNorm F L u : FieldUnits F) : 𝓞 F) =
      NumberField.RingOfIntegers.norm F (u : 𝓞 L) :=
  rfl

/-- The subgroup of base units which are norms of top-field units. -/
def unitNormImage
    (L : Type*) [Field L] [NumberField L] [Algebra F L] :
    Subgroup (FieldUnits F) :=
  (unitNorm F L).range

/-- Additive `ZMod 3`-valued characters of the base-unit norm quotient. -/
abbrev UnitNormQuotientCharacters
    (L : Type*) [Field L] [NumberField L] [Algebra F L] :=
  UnitQuotientCharacters F (unitNormImage F L)

/-- The character group of the actual unit-norm quotient has dimension at
most two over a totally real cubic base. -/
theorem cubic_unitNormQuotientCharacters_finrank_le_two
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3)
    (L : Type*) [Field L] [NumberField L] [Algebra F L] :
    Module.finrank (ZMod 3) (UnitNormQuotientCharacters F L) ≤ 2 :=
  cubic_unitQuotientCharacters_finrank_le_two F hcubic (unitNormImage F L)

end

end Submission.ShafarevichKoch
