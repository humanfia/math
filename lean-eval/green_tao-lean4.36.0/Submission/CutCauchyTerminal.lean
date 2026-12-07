import Submission.CutCauchyEnvironment

noncomputable section

open scoped BigOperators

namespace Submission.CutCauchyTerminal

open Submission.CutCauchyIteration
open Submission.CutCauchyEnvironment
open Submission.CutCauchySchwarz

def pairValue {modulus : ℕ} (pair : CoordinatePair modulus) (copy : Fin 2) :
    ZMod modulus :=
  Fin.cases pair.1 (fun _ => pair.2) copy

@[simp] lemma pairValue_zero {modulus : ℕ} (pair : CoordinatePair modulus) :
    pairValue pair 0 = pair.1 := rfl

@[simp] lemma pairValue_one {modulus : ℕ} (pair : CoordinatePair modulus) :
    pairValue pair 1 = pair.2 := rfl

def selectedCubePoint {rounds modulus : ℕ}
    (cube : Fin rounds → CoordinatePair modulus)
    (selection : Fin rounds → Fin 2) : Fin rounds → ZMod modulus :=
  fun coordinate => pairValue (cube coordinate) (selection coordinate)

def prependSelectedCubePoint {remaining modulus : ℕ} :
    (rounds : ℕ) → (Fin rounds → CoordinatePair modulus) →
      (Fin rounds → Fin 2) → (Fin remaining → ZMod modulus) →
        Fin (remaining + rounds) → ZMod modulus
  | 0, _cube, _selection, tail => tail
  | rounds + 1, cube, selection, tail =>
      Fin.cons (pairValue (cube 0) (selection 0))
        (prependSelectedCubePoint rounds (fun coordinate => cube coordinate.succ)
          (fun coordinate => selection coordinate.succ) tail)

lemma selectedCubePoint_cons {rounds modulus : ℕ}
    (pair : CoordinatePair modulus)
    (cube : Fin rounds → CoordinatePair modulus) (copy : Fin 2)
    (selection : Fin rounds → Fin 2) :
    selectedCubePoint (Fin.cons pair cube) (Fin.cons copy selection) =
      Fin.cons (pairValue pair copy) (selectedCubePoint cube selection) := by
  funext coordinate
  refine Fin.cases rfl (fun tail => rfl) coordinate

lemma fintype_prod_finCons {rounds : ℕ} {index value : Type*}
    [Fintype index] [CommMonoid value]
    (function : (Fin (rounds + 1) → index) → value) :
    (∏ selection : Fin (rounds + 1) → index, function selection) =
      ∏ head : index, ∏ tail : Fin rounds → index,
        function (Fin.cons head tail) := by
  let equivalence : (Fin (rounds + 1) → index) ≃
      index × (Fin rounds → index) :=
    (Fin.consEquiv fun _ : Fin (rounds + 1) => index).symm
  calc
    (∏ selection : Fin (rounds + 1) → index, function selection) =
        ∏ state : index × (Fin rounds → index),
          function (Fin.cons state.1 state.2) := by
      exact Fintype.prod_equiv equivalence function
        (fun state => function (Fin.cons state.1 state.2))
        (fun selection => by
          congr 1
          exact (Fin.consEquiv fun _ : Fin (rounds + 1) => index).apply_symm_apply selection |>.symm)
    _ = ∏ head : index, ∏ tail : Fin rounds → index,
          function (Fin.cons head tail) :=
      Fintype.prod_prod_type _

theorem iteratedCentral_terminal_product
    {remaining modulus : ℕ} (rounds : ℕ) {environment : Type*}
    (central : environment → (Fin (remaining + rounds) → ZMod modulus) → ℝ)
    (environmentValue : environment)
    (cube : Fin rounds → CoordinatePair modulus)
    (tail : Fin remaining → ZMod modulus) :
    iteratedCentral rounds central
        ((iterationEnvironmentEquiv modulus rounds environment).symm
          (environmentValue, cube)) tail =
      ∏ selection : Fin rounds → Fin 2,
        central environmentValue
          (prependSelectedCubePoint rounds cube selection tail) := by
  induction rounds generalizing environment with
  | zero =>
      simp only [iteratedCentral, iterationEnvironmentEquiv, Fintype.prod_unique]
      congr 2
  | succ rounds induction =>
      let headPair := cube 0
      let tailCube : Fin rounds → CoordinatePair modulus := fun coordinate => cube coordinate.succ
      have hCube : cube = Fin.cons headPair tailCube := by
        funext coordinate
        refine Fin.cases rfl (fun tailCoordinate => rfl) coordinate
      rw [hCube]
      change iteratedCentral rounds (duplicatedCentral central)
          ((iterationEnvironmentEquiv modulus rounds
            (environment × CoordinatePair modulus)).symm
              ((environmentValue, headPair), tailCube)) tail = _
      rw [induction (environment := environment × CoordinatePair modulus)
        (central := duplicatedCentral central)
        (environmentValue := (environmentValue, headPair))
        (cube := tailCube)]
      simp only [duplicatedCentral]
      rw [Finset.prod_mul_distrib]
      rw [fintype_prod_finCons]
      rw [Fin.prod_univ_two]
      apply congrArg₂ (· * ·)
      · apply Fintype.prod_congr
        intro selection
        rfl
      · apply Fintype.prod_congr
        intro selection
        rfl

theorem iteratedCentral_terminal_product_zero
    {rounds modulus : ℕ} {environment : Type*}
    (central : environment → (Fin (0 + rounds) → ZMod modulus) → ℝ)
    (environmentValue : environment)
    (cube : Fin rounds → CoordinatePair modulus) :
    iteratedCentral (remaining := 0) rounds central
        ((iterationEnvironmentEquiv modulus rounds environment).symm
          (environmentValue, cube)) (fun index => Fin.elim0 index) =
      ∏ selection : Fin rounds → Fin 2,
        central environmentValue
          (prependSelectedCubePoint rounds cube selection
            (fun index => Fin.elim0 index)) := by
  exact iteratedCentral_terminal_product rounds central environmentValue cube
    (fun index => Fin.elim0 index)

end Submission.CutCauchyTerminal
