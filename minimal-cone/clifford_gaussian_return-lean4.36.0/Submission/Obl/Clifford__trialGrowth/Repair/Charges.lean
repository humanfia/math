import Submission.Obl.Clifford__trialGrowth.Repair.Levels

/-! ## Add separately checked row bounds with a common denominator -/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.High
open Pack

def Charge (n k : ℕ) (l q : List ℤ) (a b : ℕ) :=
  layout k l q = true ∧ 2*k+q.length ≤ n+1 ∧
  (if k = 0 then 1 else 2) * amount k l q * b ≤ a * bit 720

def Subtotal (n k : ℕ) (L Q : List (List ℤ)) (a b : ℕ) :=
  validRows k L Q = true ∧ fitsDegree n k Q = true ∧ bill k L Q * b ≤ a * bit 720

variable {n k a b c : ℕ} {l q : List ℤ} {L Q : List (List ℤ)}

theorem includeRow (r : Charge n k l q a b) (s : Subtotal n (k+1) L Q c b) :
    Subtotal n k (l::L) (q::Q) (a+c) b := by
  refine ⟨?_,?_,?_⟩
  · rw [validRows,Bool.and_eq_true]
    exact ⟨r.1,s.1⟩
  · rw [fitsDegree,Bool.and_eq_true]
    exact ⟨by rw [decide_eq_true r.2.1,Bool.or_true],s.2.1⟩
  · rw [bill,add_mul,add_mul]
    exact Nat.add_le_add r.2.2 s.2.2

theorem tailRows (n : ℕ) (h : moment 0 0 k L * b ≤ a * bit 248) :
    Subtotal n k L [] a b := by
  have hb : bill k L [] = moment 0 0 k L * bit 472 := by cases L <;> rfl
  refine ⟨by cases L <;> rfl,rfl,?_⟩
  rw [hb,mul_right_comm,show bit 720 = bit 248 * bit 472 by decide +kernel,← mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem finishRows {u v : ℕ} (h : Subtotal n 0 L Q a b) (hb : 0 < b)
    (hs : a * v ≤ u * b) : validLevel n L Q u v := by
  refine ⟨h.1,h.2.1,?_⟩
  apply Nat.le_of_mul_le_mul_right _ hb
  rw [mul_right_comm,mul_right_comm u]
  exact (Nat.mul_le_mul_right v h.2.2).trans
    (by rw [mul_right_comm a]; exact Nat.mul_le_mul_right _ hs)

theorem includeChecked (r : checkRow k l q) (s : checkAll (k+1) L Q) :
    checkAll k (l::L) (q::Q) := by
  rw [checkAll,Bool.and_eq_true]
  exact ⟨r,s⟩

end Submission.Obl.Clifford__trialGrowth.Repair.High
