import Submission.Obl.Clifford__trialGrowth.Repair.Check

/-! ## From packed digits to coefficients in the comparison polynomial -/
open Set
set_option autoImplicit false
set_option exponentiation.threshold 500
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Repair
open Series Tensor Pack

def factor := axis (1,0)+1

theorem factor_bound : Data factor 1 0 2 := by
  have h1 : Data (axis (1,0)) 1 0 1 :=
    Data.single ((mem_box ..).mpr ⟨le_rfl,le_rfl⟩) 1
  have h0 : Data (1 : Poly) 1 0 1 := by
    rw [AddMonoidAlgebra.one_def]
    exact Data.single ((mem_box ..).mpr ⟨Nat.zero_le _,le_rfl⟩) 1
  exact h1.add h0

theorem power_bound (i : ℕ) : Data (factor^i) i 0 (4^i) := by
  induction i with
  | zero =>
    rw [pow_zero,pow_zero,AddMonoidAlgebra.one_def]
    exact Data.single ((mem_box ..).mpr ⟨le_rfl,le_rfl⟩) 1
  | succ i ih =>
    rw [pow_succ',pow_succ']
    simpa only [Nat.add_comm 1 i,Nat.succ_eq_add_one,zero_add,← mul_assoc,Nat.reduceAdd,Nat.reduceMul] using
      factor_bound.mul ih

theorem code_factor (b w : ℕ) : enc b w factor = ((bit b + 1 : ℕ) : ℤ) := by
  rw [factor,axis,map_add,map_one,enc_single,loc,bit_eq]
  simp

theorem code_row (b w m : ℕ) (l : List ℤ) : enc b w (row m 0 l) = place b m l := by
  let f := (enc b w).toRingHom
  have hu : f (axis (1,0)) = (2:ℤ)^b := by
    change enc _ _ _ = _
    rw [axis,enc_single,loc]
    simp
  change f (row m 0 l) = _
  rw [row,repeatDiff,sym_map,hu,place_eq,List.map_map]
  congr 1
  change List.map (fun x : ℤ => f (x:Poly)) l = l
  simp

open Submission.Lib.CliffordAngular.Spectral (cheb)
open Finset

variable {s : ℝ}

theorem wave_nonzero (s : ℝ) : wave s ≠ 0 := Complex.exp_ne_zero _

theorem four_s (hs : s ∈ Icc (0:ℝ) 1) :
    (wave s + 1)^2 = (4*(s:ℂ)) * wave s := by
  have h := mode 1 s hs
  simp [cheb,Polynomial.Chebyshev.T_one] at h
  have hv := wave_nonzero s
  field_simp at h
  linear_combination -h

def radial (j : ℕ) (q : List ℤ) (s : ℝ) :=
  (4*s)^(2*j) * scalar 0 q s / (2:ℝ)^392

def rawRow (l : List ℤ) (s : ℝ) := scalar 0 l s / (2:ℝ)^152

theorem real_mode (hs : s ∈ Icc (0:ℝ) 1) (k : ℕ) :
    (wave s^k).re = cheb k (2*s-1) := by
  have h := mode k s hs
  rw [Complex.inv_eq_conj (by rw [norm_pow,norm_wave,one_pow])] at h
  have he := congrArg Complex.re h
  simp [Complex.mul_re,-map_pow] at he
  linarith

end Submission.Obl.Clifford__trialGrowth.Repair
