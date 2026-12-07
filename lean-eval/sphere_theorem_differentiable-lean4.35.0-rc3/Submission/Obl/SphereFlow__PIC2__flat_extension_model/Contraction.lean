import Submission.Obl.SphereFlow__PIC2__flat_extension_model.Basic

namespace Submission.Obl.SphereFlow__PIC2__flat_extension_model

open Finset

section
variable {K : Type*} [CommRing K] {n : ℕ}

abbrev CTensor (n : ℕ) (K : Type*) := Fin n → Fin n → Fin n → Fin n → K

def contract (R : CTensor n K) (x y z w : Fin n → K) : K :=
  ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * x i * y j * z k * w l

theorem contract_add₁ (R : CTensor n K) (x x' y z w : Fin n → K) :
    contract R (x+x') y z w = contract R x y z w + contract R x' y z w := by
  simp [contract, mul_add, add_mul, sum_add_distrib]

theorem contract_add₂ (R : CTensor n K) (x y y' z w : Fin n → K) :
    contract R x (y+y') z w = contract R x y z w + contract R x y' z w := by
  simp [contract, mul_add, add_mul, sum_add_distrib]

theorem contract_add₃ (R : CTensor n K) (x y z z' w : Fin n → K) :
    contract R x y (z+z') w = contract R x y z w + contract R x y z' w := by
  simp [contract, mul_add, add_mul, sum_add_distrib]

theorem contract_add₄ (R : CTensor n K) (x y z w w' : Fin n → K) :
    contract R x y z (w+w') = contract R x y z w + contract R x y z w' := by
  simp [contract, mul_add, add_mul, sum_add_distrib]

theorem contract_smul (R : CTensor n K) (x y z w : Fin n → K) (a b c d : K) :
    contract R (a • x) (b • y) (c • z) (d • w) = a*b*c*d*contract R x y z w := by
  simp only [contract, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro k _
  apply sum_congr rfl; intro l _
  ring

theorem contract_smul₁ (R : CTensor n K) (x y z w : Fin n → K) (a : K) :
    contract R (a • x) y z w = a * contract R x y z w := by
  simpa using contract_smul R x y z w a 1 1 1

theorem contract_smul₂ (R : CTensor n K) (x y z w : Fin n → K) (a : K) :
    contract R x (a • y) z w = a * contract R x y z w := by
  simpa [mul_comm] using contract_smul R x y z w 1 a 1 1

theorem contract_smul₃ (R : CTensor n K) (x y z w : Fin n → K) (a : K) :
    contract R x y (a • z) w = a * contract R x y z w := by
  simpa [mul_comm] using contract_smul R x y z w 1 1 a 1

theorem contract_smul₄ (R : CTensor n K) (x y z w : Fin n → K) (a : K) :
    contract R x y z (a • w) = a * contract R x y z w := by
  simpa [mul_comm] using contract_smul R x y z w 1 1 1 a

theorem contract_skew (R : CTensor n K)
    (hR : ∀ i j k l, R i j k l = -R j i k l) (x y z w : Fin n → K) :
    contract R x y z w = -contract R y x z w := by
  unfold contract
  rw [sum_comm]
  simp only [← sum_neg_distrib]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro k _
  apply sum_congr rfl; intro l _
  rw [hR i j k l]
  ring

theorem sum_exchange_pairs (f : Fin n → Fin n → Fin n → Fin n → K) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  calc
    _ = ∑ i, ∑ k, ∑ l, ∑ j, f i j k l := by
      apply sum_congr rfl; intro i _
      rw [sum_comm]
      apply sum_congr rfl; intro k _
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl; intro k _
      rw [sum_comm]

theorem contract_pair (R : CTensor n K)
    (hR : ∀ i j k l, R i j k l = R k l i j) (x y z w : Fin n → K) :
    contract R x y z w = contract R z w x y := by
  unfold contract
  rw [sum_exchange_pairs]
  apply sum_congr rfl; intro k _
  apply sum_congr rfl; intro l _
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  rw [hR i j k l]
  ring

theorem contract_cycle (R : CTensor n K) (x y z w : Fin n → K) :
    contract R y z x w = contract (fun i j k l => R j k i l) x y z w := by
  unfold contract
  calc
    _ = ∑ j, ∑ i, ∑ k, ∑ l, R j k i l * y j * z k * x i * w l := by
      apply sum_congr rfl; intro j _
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      apply sum_congr rfl; intro k _
      apply sum_congr rfl; intro l _
      ring

theorem contract_bianchi (R : CTensor n K)
    (hR : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (x y z w : Fin n → K) :
    contract R x y z w + contract R y z x w + contract R z x y w = 0 := by
  rw [contract_cycle R y z x w, contract_cycle R x y z w,
    contract_cycle (fun i j k l => R j k i l) x y z w]
  simp only [contract, ← sum_add_distrib]
  apply sum_eq_zero; intro i _
  apply sum_eq_zero; intro j _
  apply sum_eq_zero; intro k _
  apply sum_eq_zero; intro l _
  calc
    _ = (R i j k l + R j k i l + R k i j l) * x i * y j * z k * w l := by ring
    _ = 0 := by rw [hR]; ring

variable [IsDomain K] [CharZero K]

theorem contract_self (R : CTensor n K)
    (hR : ∀ i j k l, R i j k l = -R j i k l) (x z w : Fin n → K) :
    contract R x x z w = 0 := by
  have h := contract_skew R hR x x z w
  have h' : (2 : K) * contract R x x z w = 0 := by linear_combination h
  exact (mul_eq_zero.mp h').resolve_left two_ne_zero

theorem contract_combo (R : CTensor n K)
    (hR : ∀ i j k l, R i j k l = -R j i k l)
    (u v x y : Fin n → K) (a b c d : K) :
    contract R (a • u + b • v) (c • u + d • v) x y =
      (a*d-b*c) * contract R u v x y := by
  simp only [contract_add₁, contract_add₂, contract_smul₁, contract_smul₂,
    contract_self R hR]
  rw [contract_skew R hR v u x y]
  ring

end

end Submission.Obl.SphereFlow__PIC2__flat_extension_model
