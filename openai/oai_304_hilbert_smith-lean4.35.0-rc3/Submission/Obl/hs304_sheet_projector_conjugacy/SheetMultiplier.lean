import Submission.Lib.HS304CharacterGeometry.Basic
import Submission.Lib.HS304TestTopology.RegionMultiplier
import Submission.Lib.HS304TestTopology.SheafMultiplier

set_option autoImplicit false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology

noncomputable section

/-- A finite character, evaluated on a multiple of the sheet label. No
injectivity assumption on the character is used. -/
def characterMultiplier {m : ℕ} {Z : Type*} [TopologicalSpace Z]
    (β : LocallyConstant Z (ZMod m))
    (χ : AddChar (ZMod m) Circle) (a : ZMod m) : LocallyConstant Z Circle :=
  β.map (fun b => χ (a * b))

/-- The multiplier follows the full finite character, including characters
with a nontrivial kernel. -/
theorem characterMultiplier_vadd {m : ℕ} {K Z : Type*} [AddGroup K]
    [TopologicalSpace Z] [AddAction K Z]
    (ρ : K →+ ZMod m) (β : LocallyConstant Z (ZMod m))
    (hβ : ∀ (b : K) (x : Z), β (b +ᵥ x) = β x + ρ b)
    (χ : AddChar (ZMod m) Circle) (a : ZMod m) (b : K) (x : Z) :
    characterMultiplier β χ a (b +ᵥ x) =
      χ (a * ρ b) * characterMultiplier β χ a x := by
  change χ (a * β (b +ᵥ x)) = χ (a * ρ b) * χ (a * β x)
  rw [hβ, mul_add, AddChar.map_add_eq_mul, mul_comm]

/-- Forgetting the subgroup target retains an actual additive character. -/
def circleCharacter {m p : ℕ}
    (χ : AddChar (ZMod m) (CommGroup.primaryComponent Circle p)) :
    AddChar (ZMod m) Circle where
  toFun b := χ b
  map_zero_eq_one' := congrArg Subtype.val (AddChar.map_zero_eq_one χ)
  map_add_eq_mul' b c := congrArg Subtype.val (AddChar.map_add_eq_mul χ b c)

section Chart

variable {j p : ℕ} [Fact p.Prime] (C : Chart j p)

local instance : AddAction (PadicInt p) C.W := C.action
local instance : AddAction (PadicInt p) (OnePoint C.W) := C.compactAction
local instance : ContinuousVAdd (PadicInt p) (OnePoint C.W) := C.continuousCompactAction

/-- Orbit translation fixes the quotient point. -/
theorem chart_orbitMap_vadd (b : PadicInt p) (x : OnePoint C.W) :
    C.orbitMap (b +ᵥ x) = C.orbitMap x := by
  exact Quotient.sound ⟨b, rfl⟩

/-- The actual invariant open region, with its inherited action. -/
abbrev sheetRegion (V : Set C.Orbit) : SubAddAction (PadicInt p) (OnePoint C.W) :=
  chartRegionAction C.orbitMap V (chart_orbitMap_vadd C)

/-- The actual finite-character multiplier on the compactified sheet region. -/
def regionCharacterMultiplier {k : ℕ} {V : Set C.Orbit}
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k)) : LocallyConstant (sheetRegion C V) Circle :=
  characterMultiplier
    (liftedRegionSheetLabel C.orbitMap V hinfty (chart_orbitMap_vadd C) β hβ)
    (circleCharacter χ) a

/-- Its complete equivariance law under the specified compactified action. -/
theorem regionCharacterMultiplier_vadd {k : ℕ} {V : Set C.Orbit}
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (heq : ∀ (b : PadicInt p) (w : C.W), C.orbitMap (OnePoint.some w) ∈ V →
      β (C.action.vadd b w) = β w + PadicInt.toZModPow k b)
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k)) (b : PadicInt p) (x : sheetRegion C V) :
    regionCharacterMultiplier C hinfty β hβ χ a (b +ᵥ x) =
      ((χ (a * PadicInt.toZModPow k b) : CommGroup.primaryComponent Circle p) : Circle) *
        regionCharacterMultiplier C hinfty β hβ χ a x := by
  apply characterMultiplier_vadd (PadicInt.toZModPow k).toAddMonoidHom
  exact liftedRegionSheetLabel_vadd C.orbitMap V hinfty (chart_orbitMap_vadd C)
    C.action_some (PadicInt.toZModPow k).toAddMonoidHom β hβ heq

end Chart
end
end Submission.Obl.hs304_sheet_projector_conjugacy
