import Submission.Obl.Clifford__trialGrowth.Repair.Digits
import Submission.Obl.Clifford__trialGrowth.Repair.Trial

/-! ## Coefficient test at the higher precision

Use a common denominator of 2^720 for the exact compatible polynomial.
The quotient of angular mode j is stored at precision 268+4*j, then
expanded to this common denominator. Test the error against the 248-bit
rounded table by comparing all Laurent coefficients at once.
-/
open Set
open Submission.Lib.CliffordAngular.Spectral (cheb)
set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Submission.Obl.Clifford__trialGrowth.Repair.High
open Series Tensor Pack

def layout (j : ℕ) (l q : List ℤ) : Bool :=
  decide (j ≤ 113) &&
  decide (l.length ≤ 301) && l.all (fun x => x.natAbs ≤ bit 256) &&
  decide (2*j + q.length ≤ 301) && q.all (fun x => x.natAbs ≤ bit 728)

def checkRow (j : ℕ) (l q : List ℤ) : Bool :=
  layout j l q && check 1690 601 472
    (((bit 1692 + 1 : ℕ) : ℤ)^(4*j) * Digits.fast 1692 (300-2*j) q -
      (bit 472 : ℤ) * Digits.fast 1692 300 l)

def checkAll : ℕ → List (List ℤ) → List (List ℤ) → Bool
  | _,[],[] => true
  | j,l::L,q::Q => checkRow j l q && checkAll (j+1) L Q
  | _,_,_ => false

variable {j : ℕ} {l q : List ℤ} {L Q : List (List ℤ)}

theorem degree_test (h : checkAll j L Q) : fitsDegree 300 j Q := by
  induction Q generalizing j L with
  | nil => rfl
  | cons q Q ih =>
    cases L with
    | nil => simp [checkAll] at h
    | cons l L =>
      rw [checkAll,Bool.and_eq_true] at h
      rw [fitsDegree,Bool.and_eq_true]
      refine ⟨?_,ih h.2⟩
      have hh := h.1
      simp only [checkRow,layout,Bool.and_eq_true] at hh
      rw [hh.1.1.2,Bool.or_true]

theorem combine {R V : List (List ℤ)} (a : checkAll j L Q) (b : checkAll (j+L.length) R V) :
    checkAll j (L++R) (Q++V) := by
  induction L generalizing j Q with
  | nil =>
    cases Q
    · simpa using b
    · simp [checkAll] at a
  | cons l L ih =>
    cases Q with
    | nil => simp [checkAll] at a
    | cons q Q =>
      rw [checkAll,Bool.and_eq_true] at a
      rw [List.cons_append,List.cons_append,checkAll,Bool.and_eq_true]
      exact ⟨a.1,ih a.2 (by rw [List.length_cons] at b; rwa [show j+1+L.length=j+(L.length+1) by omega])⟩

noncomputable section

def deltaRow (j : ℕ) (l q : List ℤ) :=
  factor^(4*j) * row (300-2*j) 0 q - (bit 472 : ℤ) • row 300 0 l

theorem code (j : ℕ) (l q : List ℤ) :
    enc 1692 601 (deltaRow j l q) =
      ((bit 1692 + 1 : ℕ) : ℤ)^(4*j) * Digits.fast 1692 (300-2*j) q -
        (bit 472 : ℤ) * Digits.fast 1692 300 l := by
  rw [Digits.fast_eq,Digits.fast_eq,deltaRow,map_sub,map_mul,map_pow,code_factor,map_zsmul,code_row,code_row,zsmul_eq_mul,Int.cast_id]

theorem loose (ht : layout j l q) :
    j ≤ 113 ∧ l.length ≤ 301 ∧ q.length ≤ 300-2*j+1 ∧ Data (deltaRow j l q) 600 0 (2^1670) := by
  simp only [layout,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ht
  obtain ⟨⟨⟨⟨hj,hl⟩,hl'⟩,hh⟩,hq'⟩ := ht
  have hq : q.length ≤ 300-2*j+1 := by omega
  refine ⟨hj,hl,hq,?_⟩
  have ha : Data (row (300-2*j) 0 q) (2*(300-2*j)) 0 (2^748) := by
    refine (row_data 0 hq hq').widen le_rfl le_rfl ?_
    simp only [oneSize,diffSize,bit_eq,pow_zero,one_mul]
    have hh : 2*(300-2*j)+1 ≤ 601 := by omega
    exact le_trans (Nat.mul_le_mul hh (Nat.mul_le_mul_right _ hh)) (by decide +kernel)
  have hb : Data (row 300 0 l) 600 0 (2^276) := by
    refine (row_data (m := 300) 0 hl hl').widen le_rfl le_rfl ?_
    decide +kernel
  have h1 : Data (factor^(4*j) * row (300-2*j) 0 q) 600 0 (453*1*(4^452*2^748)) := by
    refine ((power_bound (4*j)).mul ha).widen (by omega) le_rfl ?_
    gcongr <;> omega
  exact (h1.sub (hb.smul (bit 472))).widen le_rfl le_rfl (by decide +kernel)

theorem valid (ht : checkRow j l q) :
    j ≤ 113 ∧ l.length ≤ 301 ∧ q.length ≤ 300-2*j+1 ∧ Data (deltaRow j l q) 600 0 (2^472) := by
  rw [checkRow,Bool.and_eq_true] at ht
  obtain ⟨hj,hl,hq,ha⟩ := loose ht.1
  refine ⟨hj,hl,hq,ha.refine (w := 601) (b := 1690) (by decide) (by decide) (by decide +kernel) ?_⟩
  rw [code]
  exact ht.2

variable {s : ℝ}

theorem eval_quotient (hs : s ∈ Icc (0:ℝ) 1) (hj : j ≤ 113) (hq : q.length ≤ 300-2*j+1) :
    eval (wave s) 1 (factor^(4*j) * row (300-2*j) 0 q) =
      wave s ^ 300 * ((4*s)^(2*j) * scalar 0 q s : ℝ) := by
  rw [map_mul,map_pow,eval_row _ hq hs,factor,axis,map_add,map_one,eval_single]
  push_cast
  simp only [pow_one,pow_zero,mul_one,one_mul]
  rw [show 4*j = 2*(2*j) by omega,pow_mul,four_s hs,mul_pow]
  have hh : wave s^(2*j) * wave s^(300-2*j) = wave s^300 := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  linear_combination (4*(s:ℂ))^(2*j) * (scalar 0 q s : ℂ) * hh

theorem delta_eval (ht : layout j l q) (hs : s ∈ Icc (0:ℝ) 1) :
    eval (wave s) 1 (deltaRow j l q) / wave s^300 =
      ((2:ℝ)^720 * (radial j q s / 2^328 - rawRow l s / 2^96) : ℝ) := by
  obtain ⟨hj,hl,hq,_⟩ := loose ht
  rw [deltaRow,map_sub,map_zsmul,zsmul_eq_mul,bit_eq,
    eval_quotient hs hj hq,eval_row (m := 300) 0 hl hs]
  rw [div_eq_iff (pow_ne_zero _ (wave_nonzero s))]
  delta radial rawRow
  push_cast
  ring

def index (i : ℕ) := if 300 ≤ i then i-300 else 300-i

theorem index_eval (hs : s ∈ Icc (0:ℝ) 1) (i : ℕ) :
    (wave s^i / wave s^300).re = cheb (index i) (2*s-1) := by
  rw [index]
  split_ifs with h
  · rw [div_eq_mul_inv,← pow_sub₀ _ (wave_nonzero s) h,real_mode hs]
  · rw [← inv_div,div_eq_mul_inv,← pow_sub₀ _ (wave_nonzero s) (le_of_not_ge h),
      Complex.inv_eq_conj (by rw [norm_pow,norm_wave,one_pow]),Complex.conj_re,real_mode hs]

open Finset

theorem comparison (ht : checkRow j l q) (hs : s ∈ Icc (0:ℝ) 1) :
    radial j q s / 2^328 - rawRow l s / 2^96 =
      ∑ i ∈ range 601, ((deltaRow j l q).coeff (i,0) : ℝ) / 2^720 * cheb (index i) (2*s-1) := by
  have he := congrArg Complex.re (delta_eval (Bool.and_eq_true_iff.mp ht).1 hs)
  rw [eval_box (valid ht).2.2.2.support,Tensor.box,sum_product] at he
  simp only [zero_add,range_one,sum_singleton,pow_zero,mul_one,Finset.sum_div,Complex.re_sum,
    mul_div_assoc,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero,
    index_eval hs,Complex.ofReal_re] at he
  rw [← mul_right_inj' (show (2:ℝ)^720 ≠ 0 by positivity),← he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end
end Submission.Obl.Clifford__trialGrowth.Repair.High
