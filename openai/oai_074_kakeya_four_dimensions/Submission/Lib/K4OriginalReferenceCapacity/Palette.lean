/-
Adapted from: here:o204
Native/OutputReferenceCapacity.lean, session x0749. Original-reference sound-box capacity.
-/
import Submission.Lib.K4OriginalReferenceCapacity.SoundBounds
import Submission.Lib.K4OutputReferenceMenus

/-! Sound whole-entry menus turn earlier full-reference floors into box
capacities. The accepted palette transfer then keeps the original common
palette factor alongside that box mass. -/

namespace Submission.Lib.K4OriginalReferenceCapacity

open MeasureTheory Set
open Submission.Lib.K4OutputReferenceMenus
open scoped BigOperators ENNReal

theorem output_reference_weight_capacity {Ω J I : Type*}
    [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) (E : J → Set Ω) (hE : ∀ j, MeasurableSet (E j))
    (hdisjoint : Pairwise (fun j j' => Disjoint (E j) (E j')))
    (menus : J → Finset I) (w : J → ENNReal) (δ : ENNReal)
    (hfloor : ∀ j, (menus j).Nonempty → δ * w j ≤ μ (E j))
    (Box : I → Set Ω) (hsound : ∀ j i, i ∈ menus j → E j ⊆ Box i) (i : I) :
    δ * outputReferenceWeight menus w i ≤ μ (Box i) := by
  classical
  let Q := Finset.univ.filter (fun j => i ∈ menus j)
  have hpair : (Q : Set J).Pairwise (fun j j' => Disjoint (E j) (E j')) := by
    intro j _ j' _ hne
    exact hdisjoint hne
  have hcap := sound_finite_reference_capacity μ E Q w δ (fun j _ => hE j) hpair
    (fun j hj => hfloor j ⟨i, (Finset.mem_filter.mp hj).2⟩) (Box i)
    (fun j hj => hsound j i (Finset.mem_filter.mp hj).2)
  simpa only [outputReferenceWeight, Q, Finset.sum_filter] using hcap

/-- This is a box-mass times ORIGINAL-palette numerator cap. Its floor
is on the earlier whole entries and contains no velocity-bin cardinality. -/
theorem output_reference_box_palette_cap {Ω J I V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace V] [Fintype J]
    (μ θ : Measure Ω) (hθ : θ ≤ μ)
    (E : J → Set Ω) (hE : ∀ j, MeasurableSet (E j))
    (hdisjoint : Pairwise (fun j j' => Disjoint (E j) (E j')))
    (state : Ω → I) (control : Ω → V) (π : Measure V)
    (menus : J → Finset I) (w : J → ENNReal) (C δ : ENNReal)
    (hδ0 : δ ≠ 0) (hδtop : δ ≠ ∞)
    (hcover : ∀ᵐ p ∂θ, ∃ j, p ∈ E j)
    (hmenu : ∀ᵐ p ∂θ, ∀ j, p ∈ E j → state p ∈ menus j)
    (hcap : ∀ j (A : Set V), MeasurableSet A →
      μ {p | p ∈ E j ∧ control p ∈ A} ≤ C * w j * π A)
    (hfloor : ∀ j, (menus j).Nonempty → δ * w j ≤ μ (E j))
    (Box : I → Set Ω) (hsound : ∀ j i, i ∈ menus j → E j ⊆ Box i)
    (i : I) (A : Set V) (hA : MeasurableSet A) :
    θ {p | state p = i ∧ control p ∈ A} ≤ (δ⁻¹ * C) * μ (Box i) * π A := by
  have hweight := output_reference_weight_capacity μ E hE hdisjoint menus w δ hfloor Box hsound i
  have hcancel := mul_le_mul' (le_refl δ⁻¹) hweight
  rw [← mul_assoc, ENNReal.inv_mul_cancel hδ0 hδtop, one_mul] at hcancel
  calc
    _ ≤ C * outputReferenceWeight menus w i * π A :=
      output_reference_palette_cap μ θ hθ E state control π menus w C hcover hmenu hcap i A hA
    _ ≤ C * (δ⁻¹ * μ (Box i)) * π A := mul_le_mul' (mul_le_mul' le_rfl hcancel) le_rfl
    _ = _ := by ac_rfl

end Submission.Lib.K4OriginalReferenceCapacity
