/-
This file isolates the elementary unit calculation in the totally-real cubic
specialization of Shafarevich's relation-rank bound.  It uses Mathlib's
Dirichlet unit theorem and its description of torsion units in odd degree;
no class-field-theory or cohomological input is assumed here.
-/

import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.GroupTheory.QuotientGroup.Basic

set_option maxHeartbeats 800000

namespace Submission.Tower.ShafarevichUnits

open NumberField
open scoped NumberField

variable (F : Type*) [Field F] [NumberField F]

abbrev UnitsGroup := (𝓞 F)ˣ
abbrev TorsionUnits := NumberField.Units.torsion F
abbrev FreeUnits := Additive (UnitsGroup F ⧸ TorsionUnits F)

/- The quotient of units by torsion already carries a canonical additive
group.  We choose its unique integer-module structure explicitly because the
quotient also inherits a competing scalar-action instance. -/
local instance intModuleFreeUnits : Module ℤ (FreeUnits F) :=
  AddCommGroup.toIntModule (FreeUnits F)

noncomputable def quotientByTorsionAdd :
    Additive (UnitsGroup F) →+ FreeUnits F :=
  (QuotientGroup.mk' (TorsionUnits F)).toAdditive

noncomputable def unitsToModThree :
    Additive (UnitsGroup F) →+ ModN (FreeUnits F) 3 :=
  (ModN.mkQ 3).comp (quotientByTorsionAdd F)

noncomputable def unitsToModThreeMul :
    UnitsGroup F →* Multiplicative (ModN (FreeUnits F) 3) :=
  (unitsToModThree F).toMultiplicative

omit [NumberField F] in
theorem unitsToModThreeMul_surjective :
    Function.Surjective (unitsToModThreeMul F) := by
  intro b
  obtain ⟨a, ha⟩ := Submodule.mkQ_surjective
    (LinearMap.range (LinearMap.lsmul ℤ (FreeUnits F) 3)) b.toAdd
  obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective
    (TorsionUnits F) a.toMul
  refine ⟨u, ?_⟩
  change ModN.mkQ 3 (quotientByTorsionAdd F (Additive.ofMul u)) = b.toAdd
  rw [show quotientByTorsionAdd F (Additive.ofMul u) = a from
    congrArg Additive.ofMul hu]
  change (LinearMap.range (LinearMap.lsmul ℤ (FreeUnits F) 3)).mkQ a = b.toAdd
  exact ha

/-- In odd degree, the kernel of reduction modulo three on the free part of
the unit group consists exactly of cubes.  The point is that the residual
torsion unit is `1` or `-1`, and both are cubes. -/
theorem cubeRange_eq_ker_unitsToModThreeMul
    (hodd : Odd (Module.finrank ℚ F)) :
    (powMonoidHom (α := UnitsGroup F) 3).range =
      (unitsToModThreeMul F).ker := by
  ext u
  constructor
  · rintro ⟨y, rfl⟩
    rw [MonoidHom.mem_ker]
    change ModN.mkQ 3
      (quotientByTorsionAdd F (Additive.ofMul (y ^ 3))) = 0
    change ModN.mkQ 3
      (3 • quotientByTorsionAdd F (Additive.ofMul y)) = 0
    change (LinearMap.range (LinearMap.lsmul ℤ (FreeUnits F) 3)).mkQ
      (3 • quotientByTorsionAdd F (Additive.ofMul y)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨quotientByTorsionAdd F (Additive.ofMul y), rfl⟩
  · intro hu
    rw [MonoidHom.mem_ker] at hu
    change ModN.mkQ 3
      (quotientByTorsionAdd F (Additive.ofMul u)) = 0 at hu
    have hu' : quotientByTorsionAdd F (Additive.ofMul u) ∈
        LinearMap.ker
          (LinearMap.range (LinearMap.lsmul ℤ (FreeUnits F) 3)).mkQ := hu
    rw [Submodule.ker_mkQ] at hu'
    obtain ⟨a, ha⟩ := hu'
    obtain ⟨qy, hqy⟩ := QuotientGroup.mk'_surjective
      (TorsionUnits F) a.toMul
    let y : UnitsGroup F := qy
    have haya : quotientByTorsionAdd F (Additive.ofMul y) = a := by
      exact congrArg Additive.ofMul hqy
    have hquot : QuotientGroup.mk' (TorsionUnits F) u =
        QuotientGroup.mk' (TorsionUnits F) (y ^ 3) := by
      change quotientByTorsionAdd F (Additive.ofMul u) =
        Additive.ofMul (QuotientGroup.mk' (TorsionUnits F) (y ^ 3))
      rw [← ha, ← haya]
      simp [quotientByTorsionAdd]
      rfl
    have ht : u * (y ^ 3)⁻¹ ∈ TorsionUnits F := by
      apply (QuotientGroup.eq_one_iff
        (N := TorsionUnits F) (u * (y ^ 3)⁻¹)).mp
      calc
        QuotientGroup.mk' (TorsionUnits F) (u * (y ^ 3)⁻¹) =
            QuotientGroup.mk' (TorsionUnits F) u *
              (QuotientGroup.mk' (TorsionUnits F) (y ^ 3))⁻¹ := by simp
        _ = QuotientGroup.mk' (TorsionUnits F) (y ^ 3) *
              (QuotientGroup.mk' (TorsionUnits F) (y ^ 3))⁻¹ := by rw [hquot]
        _ = 1 := mul_inv_cancel _
    let z : TorsionUnits F := ⟨u * (y ^ 3)⁻¹, ht⟩
    have hz3 : ((z : UnitsGroup F) ^ 3) = z := by
      rcases NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank
        hodd z with hz | hz
      · simp [hz]
      · rw [hz]
        apply Units.ext
        change (-1 : 𝓞 F) ^ 3 = -1
        ring
    refine ⟨(z : UnitsGroup F) * y, ?_⟩
    change ((z : UnitsGroup F) * y) ^ 3 = u
    rw [mul_pow, hz3]
    change (u * (y ^ 3)⁻¹) * y ^ 3 = u
    group

noncomputable def unitCubeQuotientEquivModN
    (hodd : Odd (Module.finrank ℚ F)) :
    (UnitsGroup F ⧸ (powMonoidHom (α := UnitsGroup F) 3).range) ≃*
      Multiplicative (ModN (FreeUnits F) 3) :=
  (QuotientGroup.quotientMulEquivOfEq
      (cubeRange_eq_ker_unitsToModThreeMul F hodd)).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (unitsToModThreeMul F) (unitsToModThreeMul_surjective F))

/-- For every odd-degree number field, the group of units modulo cubes has
cardinality `3` to the Dirichlet unit rank. -/
theorem unitCubeQuotient_natCard
    (hodd : Odd (Module.finrank ℚ F)) :
    Nat.card
        (UnitsGroup F ⧸ (powMonoidHom (α := UnitsGroup F) 3).range) =
      3 ^ NumberField.Units.rank F := by
  calc
    Nat.card
        (UnitsGroup F ⧸ (powMonoidHom (α := UnitsGroup F) 3).range) =
        Nat.card (Multiplicative (ModN (FreeUnits F) 3)) :=
      Nat.card_congr (unitCubeQuotientEquivModN F hodd).toEquiv
    _ = Nat.card (ModN (FreeUnits F) 3) :=
      Nat.card_congr Multiplicative.toAdd
    _ = 3 ^ Module.finrank ℤ (FreeUnits F) :=
      ModN.natCard_eq (FreeUnits F) 3
    _ = 3 ^ NumberField.Units.rank F := by
      rw [NumberField.Units.finrank_modTorsion]

/-- The unit contribution in the unramified `3`-Selmer calculation for a
totally real cubic field has exactly nine elements. -/
theorem cubicTotallyReal_unitCubeQuotient_natCard_eq_nine
    [IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) :
    Nat.card
        (UnitsGroup F ⧸ (powMonoidHom (α := UnitsGroup F) 3).range) = 9 := by
  have hodd : Odd (Module.finrank ℚ F) := by rw [hcubic]; decide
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

end Submission.Tower.ShafarevichUnits
