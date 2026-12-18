import Submission.Obl.Clifford__trialGrowth.Repair.Difference

/-! ## Relation to rectangular arrays with no Laurent weights -/
open Submission.Lib.CliffordAngular.Spectral (cheb)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Repair
open Series

def multiplicity (i : ℕ) : ℤ := if i = 0 then 1 else 2

theorem amplitude_eq (i : ℕ) : amplitude i = (multiplicity i : ℝ) := by
  simp [multiplicity,amplitude]

theorem tail_sum {n : ℕ} (f : Fin n → ℤ) (s : ℝ) (k : ℕ) :
    rest k ((List.ofFn f).map (Int.castRingHom ℝ)) s =
    ∑ i : Fin n, 2 * cheb (k+1+i.val) (2*s-1) * (f i:ℝ) := by
  induction n generalizing k with
  | zero => simp [rest]
  | succ n ih =>
    rw [Fin.sum_univ_succ,List.ofFn_succ,List.map_cons,rest,ih]
    simp only [Fin.val_zero,Fin.val_succ,Nat.add_zero,Int.coe_castRingHom]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show k+1+1+i.val = k+1+(i.val+1) by omega]

theorem row_sum {n : ℕ} (f : Fin n → ℤ) (s : ℝ) :
    scalar 0 (List.ofFn f) s =
    ∑ i : Fin n, (multiplicity i.val:ℝ) * cheb i.val (2*s-1) * (f i:ℝ) := by
  cases n with
  | zero => simp [scalar,repeatDiff,run,rest]
  | succ n =>
    rw [Fin.sum_univ_succ,List.ofFn_succ,scalar,repeatDiff,List.map_cons,run,
      List.tail_cons,List.headD_cons,tail_sum]
    congr 1
    · simp [multiplicity,cheb]
    apply Finset.sum_congr rfl
    intro i _
    simp [multiplicity,add_comm]

theorem columns_sum {m : ℕ} (f : Fin m → List ℤ) (s x : ℝ) (j : ℕ) :
    baseline j (List.ofFn f) (s,x) =
    ∑ i : Fin m, amplitude (j+i.val) * cheb (j+i.val) (2*x-1) * rawRow (f i) s := by
  induction m generalizing j with
  | zero => simp [baseline]
  | succ m ih =>
    rw [Fin.sum_univ_succ,List.ofFn_succ,baseline,ih]
    simp only [Fin.val_zero,Fin.val_succ,Nat.add_zero]
    refine congrArg₂ (·+·) rfl ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [show j+1+i.val = j+(i.val+1) by omega]

def rectangular {m n : ℕ} (b : ℕ) (B : Fin m → Fin n → ℤ) (p : Pt) :=
  (∑ j : Fin m, ∑ i : Fin n,
    (B j i : ℝ) * cheb j.val (2*p.2-1) * cheb i.val (2*p.1-1)) / 2^b

def coefficients {m n : ℕ} (C : Fin m → Fin n → ℤ) :=
  List.ofFn (fun j => List.ofFn (C j))

theorem rectangular_eq {m n : ℕ} {B C : Fin m → Fin n → ℤ} (b : ℕ)
    (h : ∀ j i, B j i = multiplicity j.val * multiplicity i.val * C j i) :
    table b (coefficients C) = rectangular b B := by
  funext ⟨s,x⟩
  rw [table,rectangular,div_left_inj₀ (by positivity : (2:ℝ)^b ≠ 0)]
  rw [← div_left_inj₀ (by positivity : (2:ℝ)^152 ≠ 0),← baseline_zero,coefficients,columns_sum,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp only [rawRow,row_sum,Nat.zero_add,amplitude_eq,h,Int.cast_mul]
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

end Submission.Obl.Clifford__trialGrowth.Repair
