import Submission.E8CasimirCartan
import Submission.TensorRecurrenceData
import Submission.TensorDominantCertificate

namespace Submission.TensorDominant

open Submission.AmbientDominant

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Label := Fin 8 → Nat

/-- The dominant label attached to the `i`th checked tensor-square datum. -/
def label (i : Fin 40) : Label :=
  fun j => (TensorSquareData.datum i).labels[j]!

/-- Coordinatewise simple-root-order bound by twice `ω₁ + ω₈`. -/
def BelowDoubleHighest (l : Label) : Prop :=
  ∀ k : Fin 8,
    ∑ j : Fin 8, inverseCartan k j * l j ≤
      2 * (inverseCartan k 0 + inverseCartan k 7)

def inverseCoordinate (l : Label) (k : Fin 8) : Nat :=
  ∑ j : Fin 8, inverseCartan k j * l j

theorem inverseCartan_symm (i j : Fin 8) :
    inverseCartan i j = inverseCartan j i := by
  fin_cases i <;> fin_cases j <;> rfl

def doubleHighest : Fin 8 → Int :=
  ![2, 0, 0, 0, 0, 0, 0, 2]

theorem inverseCoordinate_sub_simpleRoots
    (highest current : Fin 8 → Int) (n : Fin 8 → Nat)
    (hcurrent : ∀ j,
      current j =
        highest j -
          ∑ i : Fin 8, (n i : Int) * CartanMatrix.E₈ i j)
    (k : Fin 8) :
    (∑ j : Fin 8,
        (inverseCartan j k : Int) * current j) + n k =
      ∑ j : Fin 8,
        (inverseCartan j k : Int) * highest j := by
  simp_rw [hcurrent]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  have hmatrix :
      ∑ j : Fin 8, (inverseCartan j k : Int) *
          (∑ i : Fin 8, (n i : Int) * CartanMatrix.E₈ i j) =
        n k := by
    rw [show
        (∑ j : Fin 8, (inverseCartan j k : Int) *
            (∑ i : Fin 8, (n i : Int) * CartanMatrix.E₈ i j)) =
          ∑ i : Fin 8, (n i : Int) *
            (∑ j : Fin 8,
              (inverseCartan j k : Int) * CartanMatrix.E₈ j i) by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have hsymm : CartanMatrix.E₈ i j = CartanMatrix.E₈ j i := by
        simpa using
          (congrFun (congrFun CartanMatrix.E₈_transpose i) j).symm
      rw [hsymm]
      ring]
    have hinverse (i : Fin 8) :
        ∑ j : Fin 8,
            (inverseCartan j k : Int) * CartanMatrix.E₈ j i =
          if k = i then 1 else 0 := by
      exact_mod_cast E8CasimirCartan.inverseCartan_mul_cartan k i
    simp_rw [hinverse]
    simp
  rw [hmatrix]
  omega

theorem below_of_sub_simpleRoots (l : Label) (n : Fin 8 → Nat)
    (hcurrent : ∀ j,
      (l j : Int) =
        doubleHighest j -
          ∑ i : Fin 8, (n i : Int) * CartanMatrix.E₈ i j) :
    BelowDoubleHighest l := by
  intro k
  have hcoordinate :=
    inverseCoordinate_sub_simpleRoots doubleHighest
      (fun j => (l j : Int)) n hcurrent k
  have hinv (j : Fin 8) :
      inverseCartan j k = inverseCartan k j :=
    inverseCartan_symm j k
  simp_rw [hinv] at hcoordinate
  have hdouble :
      ∑ j : Fin 8, (inverseCartan k j : Int) * doubleHighest j =
        (2 * (inverseCartan k 0 + inverseCartan k 7) : Nat) := by
    simp only [Fin.sum_univ_succ, doubleHighest]
    push_cast
    ring
  rw [hdouble] at hcoordinate
  have hcoordinateNat :
      (∑ j : Fin 8, inverseCartan k j * l j) + n k =
        2 * (inverseCartan k 0 + inverseCartan k 7) := by
    exact_mod_cast hcoordinate
  omega

theorem below_of_lower_of_below (highest current : Label)
    (n : Fin 8 → Nat)
    (hcurrent : ∀ j,
      (current j : Int) =
        highest j -
          ∑ i : Fin 8, (n i : Int) * CartanMatrix.E₈ i j)
    (hhighest : BelowDoubleHighest highest) :
    BelowDoubleHighest current := by
  intro k
  have hcoordinate :=
    inverseCoordinate_sub_simpleRoots
      (fun j => (highest j : Int))
      (fun j => (current j : Int)) n hcurrent k
  have hinv (j : Fin 8) :
      inverseCartan j k = inverseCartan k j :=
    inverseCartan_symm j k
  simp_rw [hinv] at hcoordinate
  have hcoordinateNat :
      (∑ j : Fin 8, inverseCartan k j * current j) + n k =
        ∑ j : Fin 8, inverseCartan k j * highest j := by
    exact_mod_cast hcoordinate
  exact le_trans (by omega) (hhighest k)

theorem mem_label_of_below (l : Label) (hbelow : BelowDoubleHighest l) :
    ∃ i : Fin 40, l = label i := by
  exact TensorDominantCertificate.mem_label_of_below l hbelow

theorem label_injective : Function.Injective label := by
  exact TensorDominantCertificate.label_injective

theorem label_below (i : Fin 40) : BelowDoubleHighest (label i) := by
  exact TensorDominantCertificate.label_below i

theorem label_eq_of_inverseCoordinate_le
    (i j : Fin 40)
    (hij : ∀ k : Fin 8,
      inverseCoordinate (label i) k ≤
        inverseCoordinate (label j) k)
    (hji : ∀ k : Fin 8,
      inverseCoordinate (label j) k ≤
        inverseCoordinate (label i) k) :
    i = j := by
  apply label_injective
  have hcoordinate (k : Fin 8) :
      inverseCoordinate (label i) k =
        inverseCoordinate (label j) k := by
    exact Nat.le_antisymm (hij k) (hji k)
  have hrecover (l : Label) (q : Fin 8) :
      ∑ k : Fin 8,
          (inverseCoordinate l k : Int) *
            CartanMatrix.E₈ k q =
        l q := by
    unfold inverseCoordinate
    push_cast
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      (∑ x_1 : Fin 8, ∑ x : Fin 8,
          ((inverseCartan x x_1 : Nat) : Int) *
              (l x_1 : Int) *
            (CartanMatrix.E₈ x q : Int)) =
          ∑ x_1 : Fin 8, (l x_1 : Int) *
            (∑ x : Fin 8,
              (inverseCartan x x_1 : Int) *
                CartanMatrix.E₈ x q) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = ∑ x_1 : Fin 8, (l x_1 : Int) *
          (if x_1 = q then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [show
          (∑ y : Fin 8,
              (inverseCartan y x : Int) *
                CartanMatrix.E₈ y q) =
            if x = q then 1 else 0 by
              exact_mod_cast
                E8CasimirCartan.inverseCartan_mul_cartan x q]
      _ = l q := by simp
  funext q
  have hsum := congrArg
    (fun f : Fin 8 → Nat =>
      ∑ k : Fin 8,
        (f k : Int) * CartanMatrix.E₈ k q)
    (funext hcoordinate)
  rw [hrecover, hrecover] at hsum
  exact_mod_cast hsum

end Submission.TensorDominant
