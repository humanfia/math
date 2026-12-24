import ChallengeDeps
import Mathlib.GroupTheory.FreeGroup.Basic
import Submission.Obl.TransferCylinderApproximation.Approximation
set_option linter.unusedVariables false

/-!
# `Submission.TransferCylinderApproximation`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.TransferCylinderApproximation`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/TransferCylinderApproximation/`
belong to this obligation.
-/

open MeasureTheory
namespace Submission.Obl.TransferCylinderApproximation

local instance : Countable (FreeGroup (Fin 100)) := by
  unfold FreeGroup
  infer_instance

theorem _root_.Submission.TransferCylinderApproximation : ∀ (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (ι : (FreeGroup (Fin 100)) →* Γ) (μ : MeasureTheory.Measure (Γ → unitInterval)) (_ : MulAction Γ (Γ → unitInterval)) (_ : MeasureTheory.IsProbabilityMeasure μ), (∀ (g : Γ) (x : (Γ → unitInterval)) (h : Γ), (g • x) h = x (g⁻¹ * h)) → FixedPrice.IsPMPAction Γ μ → ∀ (J : Subgroup (FreeGroup (Fin 100))) (a : FreeGroup (Fin 100)) (g₀ : ℕ → FreeGroup (Fin 100)) (L₀ : ℕ → Set (Γ → unitInterval)), (∀ i : ℕ, MeasurableSet (L₀ i)) → Filter.Eventually (fun x : (Γ → unitInterval) => Relation.EqvGen (fun h q : FreeGroup (Fin 100) => (∃ j : J, q = h * (j : FreeGroup (Fin 100))) ∨ ∃ i : ℕ, q = h * g₀ i ∧ (ι (h⁻¹) • x) ∈ L₀ i) 1 a) (MeasureTheory.ae μ) → ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (g : Fin m → FreeGroup (Fin 100)) (L : Fin m → Set (Γ → unitInterval)) (P : Set (Γ → unitInterval)) (F : Finset Γ), (∀ i : Fin m, MeasurableSet (L i)) ∧ MeasurableSet P ∧ (∀ (i : Fin m) (x y : (Γ → unitInterval)), (∀ h ∈ F, x h = y h) → (x ∈ L i ↔ y ∈ L i)) ∧ (∀ x y : (Γ → unitInterval), (∀ h ∈ F, x h = y h) → (x ∈ P ↔ y ∈ P)) ∧ (∑ i : Fin m, μ (L i)) + μ Pᶜ ≤ (∑' i : ℕ, μ (L₀ i)) + ENNReal.ofReal ε ∧ (∀ x : (Γ → unitInterval), x ∈ P → Relation.EqvGen (fun h q : FreeGroup (Fin 100) => (∃ j : J, q = h * (j : FreeGroup (Fin 100))) ∨ ∃ i : Fin m, q = h * g i ∧ (ι (h⁻¹) • x) ∈ L i) 1 a) := by
  classical
  intro Γ _ _ ι μ _ _ hshift hpmp J a g₀ L₀ hL₀ hpath ε hε
  let r : FreeGroup (Fin 100) → (Γ → unitInterval) → (Γ → unitInterval) :=
    fun h x => ι h⁻¹ • x
  have hr : ∀ h, MeasurePreserving (r h) μ μ := fun h => hpmp (ι h⁻¹)
  have hcoord : ∀ h, r h = fun x k => x (ι h * k) := by
    intro h
    funext x k
    dsimp [r]
    rw [hshift]
    simp
  obtain ⟨m, g, L, P, hL, hP, hcost, hreach⟩ :=
    finite_cylinder_certificate μ r hr (fun h k => ι h * k) hcoord
      J a g₀ L₀ hL₀ hpath (ENNReal.ofReal_pos.mpr hε)
  let D : Option (Fin m) → Set (Γ → unitInterval) := fun i => i.elim P L
  have hD : ∀ i, D i ∈ measurableCylinders (fun _ : Γ => unitInterval) := by
    intro i
    cases i with
    | none => exact hP
    | some i => exact hL i
  obtain ⟨F, hF⟩ := exists_common_cylinder_support D hD
  refine ⟨m, g, L, P, F, fun i => .of_mem_measurableCylinders (hL i),
    .of_mem_measurableCylinders hP, ?_, ?_, hcost, ?_⟩
  · intro i x y hxy
    exact hF (some i) x y hxy
  · intro x y hxy
    exact hF none x y hxy
  · exact hreach

end Submission.Obl.TransferCylinderApproximation
