import Submission.CutCauchyIteration

noncomputable section

namespace Submission.CutCauchyEnvironment

open Submission.FiniteAverage
open Submission.CutCauchyIteration
open Submission.CutCauchySchwarz

abbrev CoordinatePair (modulus : ℕ) := ZMod modulus × ZMod modulus

def iterationEnvironmentEquiv (modulus rounds : ℕ) (environment : Type*) :
    IterationEnvironment modulus rounds environment ≃
      environment × (Fin rounds → CoordinatePair modulus) := by
  induction rounds generalizing environment with
  | zero =>
      exact (Equiv.prodUnique environment
        (Fin 0 → CoordinatePair modulus)).symm
  | succ rounds induction =>
      exact (induction (environment := environment × CoordinatePair modulus)).trans
        (((Equiv.prodAssoc environment (CoordinatePair modulus)
          (Fin rounds → CoordinatePair modulus)).trans
            ((Equiv.refl environment).prodCongr
              (Fin.consEquiv fun _ : Fin (rounds + 1) => CoordinatePair modulus))))

lemma iterationEnvironment_card_eq (modulus rounds : ℕ) [NeZero modulus]
    (environment : Type*) [Fintype environment] :
    Fintype.card (IterationEnvironment modulus rounds environment) =
      Fintype.card (environment × (Fin rounds → CoordinatePair modulus)) :=
  Fintype.card_congr (iterationEnvironmentEquiv modulus rounds environment)

lemma typeAverage_iterationEnvironment_equiv
    {modulus rounds : ℕ} [NeZero modulus]
    {environment : Type*} [Fintype environment]
    (hEnvironment : 0 < Fintype.card environment)
    (function : IterationEnvironment modulus rounds environment → ℝ) :
    typeAverage (iterationEnvironment_card_pos hEnvironment) function =
      typeAverage (by
        rw [← iterationEnvironment_card_eq modulus rounds environment]
        exact iterationEnvironment_card_pos hEnvironment)
        (fun state : environment × (Fin rounds → CoordinatePair modulus) =>
          function ((iterationEnvironmentEquiv modulus rounds environment).symm state)) := by
  simpa only [Equiv.symm_apply_apply] using
    typeAverage_equiv (iterationEnvironment_card_pos hEnvironment)
    (by
      rw [← iterationEnvironment_card_eq modulus rounds environment]
      exact iterationEnvironment_card_pos hEnvironment)
    (iterationEnvironmentEquiv modulus rounds environment)
    (fun state => function
      ((iterationEnvironmentEquiv modulus rounds environment).symm state))

lemma typeAverage_iterationEnvironment_punit
    {modulus rounds : ℕ} [NeZero modulus]
    (function : IterationEnvironment modulus rounds PUnit → ℝ) :
    typeAverage (iterationEnvironment_card_pos (by simp : 0 < Fintype.card PUnit))
        function =
      typeAverage Fintype.card_pos
        (fun cube : Fin rounds → CoordinatePair modulus =>
          function ((iterationEnvironmentEquiv modulus rounds PUnit).symm
            (PUnit.unit, cube))) := by
  rw [typeAverage_iterationEnvironment_equiv (by simp : 0 < Fintype.card PUnit)]
  let hCube : 0 < Fintype.card (Fin rounds → CoordinatePair modulus) :=
    Fintype.card_pos
  let hProduct : 0 < Fintype.card
      (PUnit × (Fin rounds → CoordinatePair modulus)) := by
    rw [Fintype.card_prod]
    exact Nat.mul_pos (by simp) hCube
  change typeAverage hProduct (fun state :
      PUnit × (Fin rounds → CoordinatePair modulus) =>
        function ((iterationEnvironmentEquiv modulus rounds PUnit).symm state)) = _
  calc
    typeAverage hProduct (fun state :
        PUnit × (Fin rounds → CoordinatePair modulus) =>
          function ((iterationEnvironmentEquiv modulus rounds PUnit).symm state)) =
        typeAverage (by simp : 0 < Fintype.card PUnit) (fun unitValue =>
          typeAverage hCube (fun cube => function
            ((iterationEnvironmentEquiv modulus rounds PUnit).symm (unitValue, cube)))) := by
      exact typeAverage_product (by simp : 0 < Fintype.card PUnit) hCube
        (fun unitValue cube => function
          ((iterationEnvironmentEquiv modulus rounds PUnit).symm (unitValue, cube)))
    _ = typeAverage hCube (fun cube => function
          ((iterationEnvironmentEquiv modulus rounds PUnit).symm (PUnit.unit, cube))) := by
      simp [typeAverage]

lemma cutConfigurationAverage_zero
    {modulus : ℕ} [NeZero modulus] (hModulus : 0 < modulus)
    {environment : Type*} [Fintype environment]
    (hEnvironment : 0 < Fintype.card environment)
    (central : environment → (Fin 0 → ZMod modulus) → ℝ)
    (factors : CutFactorSystem 0 environment modulus) :
    cutConfigurationAverage hModulus hEnvironment central factors =
      typeAverage hEnvironment (fun environmentValue =>
        central environmentValue (fun index => Fin.elim0 index)) := by
  let hState : 0 < Fintype.card
      (environment × (Fin 0 → ZMod modulus)) := by
    rw [Fintype.card_prod]
    exact Nat.mul_pos hEnvironment Fintype.card_pos
  change typeAverage hState (fun state : environment × (Fin 0 → ZMod modulus) =>
      central state.1 state.2 * ∏ coordinate : Fin 0,
        factors coordinate state.1 state.2) = _
  calc
    typeAverage hState (fun state : environment × (Fin 0 → ZMod modulus) =>
        central state.1 state.2 * ∏ coordinate : Fin 0,
          factors coordinate state.1 state.2) =
        typeAverage hEnvironment (fun environmentValue =>
          typeAverage Fintype.card_pos (fun point : Fin 0 → ZMod modulus =>
            central environmentValue point * ∏ coordinate : Fin 0,
              factors coordinate environmentValue point)) := by
      exact typeAverage_product hEnvironment Fintype.card_pos
        (fun environmentValue point =>
          central environmentValue point * ∏ coordinate : Fin 0,
            factors coordinate environmentValue point)
    _ = typeAverage hEnvironment (fun environmentValue =>
          central environmentValue (fun index => Fin.elim0 index)) := by
      apply congrArg (typeAverage hEnvironment)
      funext environmentValue
      simp [typeAverage]
      congr 1

end Submission.CutCauchyEnvironment
