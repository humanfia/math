import Submission.Obl.Clifford__trialGrowth.Repair.Moments
import Submission.Obl.Clifford__trialGrowth.Repair.High
import Submission.Obl.Clifford__trialGrowth.Repair.Stability

/-! ## Mixed derivatives of the rounding error -/
open Set Finset
open scoped ContDiff
set_option autoImplicit false
set_option exponentiation.threshold 1024
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Repair.High

variable {k : ℕ} {l q : List ℤ} {L Q : List (List ℤ)}

def component (k : ℕ) (l q : List ℤ) (i : ℕ) :=
  term (amplitude k * ((deltaRow k l q).coeff (i,0) : ℝ) / 2^720) (index i) k

def rowError (k : ℕ) (l q : List ℤ) (p : Pt) :=
  ∑ i ∈ range 601, component k l q i p

def error : ℕ → List (List ℤ) → List (List ℤ) → Pt → ℝ
  | k, l::L, q::Q, p => rowError k l q p + error (k+1) L Q p
  | _,_,_,_ => 0

theorem row_identity (ht : checkRow k l q) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (x : ℝ) :
    rowError k l q (s,x) =
      amplitude k * basis k x * (radial k q s / 2^328 - rawRow l s / 2^96) := by
  rw [comparison ht hs,rowError,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [component,term,basis]
  ring

theorem identity (h : checkAll k L Q) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (x : ℝ) :
    error k L Q (s,x) = pull (build k Q) (s,x) / 2^328 - baseline k L (s,x) / 2^96 := by
  induction Q generalizing k L with
  | nil =>
    cases L with
    | nil => simp [error,build,baseline,pull]
    | cons => simp [checkAll] at h
  | cons q Q ih =>
    cases L with
    | nil => simp [checkAll] at h
    | cons l L =>
      rw [checkAll,Bool.and_eq_true] at h
      rw [error,row_identity h.1 hs,ih h.2,build_pull,baseline]
      simp only [basis]
      ring

theorem component_bound (ht : checkRow k l q) (i j : ℕ) {n : ℕ} (hn : n ∈ range 601) :
    Estimate i j ((growth:ℝ)^(i+j) * (2/2^248)) (component k l q n) := by
  have ha : |amplitude k| ≤ 2 := by unfold amplitude; split <;> norm_num
  have hc : |((deltaRow k l q).coeff (n,0):ℝ)| ≤ (2:ℝ)^472 := by
    exact_mod_cast (valid ht).2.2.2.bound (n,0)
  have hm : |amplitude k * ((deltaRow k l q).coeff (n,0) : ℝ) / 2^720| ≤ 2 / (2:ℝ)^248 := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^720)]
    calc
      _ ≤ 2 * (2:ℝ)^472 / 2^720 := by gcongr
      _ = _ := by norm_num
  have h1 : 2*(index n : ℝ)^2 ≤ (growth:ℝ) := by
    have hn' := mem_range.mp hn
    have hi : index n ≤ 300 := by unfold index; split <;> omega
    exact_mod_cast (show 2*(index n)^2 ≤ growth from
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hi 2)).trans (by decide))
  have h2 : 2*(k:ℝ)^2 ≤ (growth:ℝ) := by
    exact_mod_cast (show 2*k^2 ≤ growth from
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (valid ht).1 2)).trans (by decide))
  refine (Estimate.basisTerm _ _ _).mono ?_
  rw [pow_add,mul_comm _ (2/(2:ℝ)^248),← mul_assoc]
  gcongr

theorem estimate (h : checkAll k L Q) (i j : ℕ) :
    Estimate i j ((L.length:ℝ) * 601 * ((growth:ℝ)^(i+j) * (2/2^248))) (error k L Q) := by
  induction Q generalizing k L with
  | nil =>
    cases L with
    | nil =>
      simp only [List.length_nil,Nat.cast_zero,zero_mul]
      exact Estimate.zero
    | cons => simp [checkAll] at h
  | cons q Q ih =>
    cases L with
    | nil => simp [checkAll] at h
    | cons l L =>
      rw [checkAll,Bool.and_eq_true] at h
      have hr := Estimate.sum (range 601) (component k l q)
        (fun _ => (growth:ℝ)^(i+j)*(2/2^248)) (fun _ hn => component_bound h.1 i j hn)
      refine (hr.add (ih h.2)).mono ?_
      simp only [sum_const,card_range,nsmul_eq_mul,List.length_cons,Nat.cast_add,
        Nat.cast_one,Nat.cast_ofNat]
      exact le_of_eq (by ring)

def trial (Q : List (List ℤ)) (p : Pt) := build 0 Q p / 2^328

theorem degree (h : checkAll 0 L Q) : Deg 300 (trial Q) :=
  (build_degree (degree_test h)).div _

theorem trial_smooth (h : checkAll 0 L Q) : ContDiff ℝ ∞ (pull (trial Q)) :=
  (degree h).smooth.comp (contDiff_fst.prodMk ((contDiff_fst.pow 2).mul contDiff_snd))

theorem table_smooth (L : List (List ℤ)) : ContDiff ℝ ∞ (table 248 L) :=
  (tableEstimate (i := 0) (j := 0) (b := 248) (L := L) (A := moment 0 0 0 L)
    (Nat.le_mul_of_pos_right _ (by positivity))).smooth

def tolerance : ℝ := 4/10^70

theorem error_bound (h : checkAll 0 L Q) (hl : L.length ≤ 114) (i j : ℕ) :
    Estimate i j ((growth:ℝ)^(i+j) * tolerance) (pull (trial Q) - table 248 L) := by
  refine ((estimate h i j).congr ((trial_smooth h).sub (table_smooth L)) ?_).mono ?_
  · rintro ⟨s,x⟩ hp
    rw [identity h hp.1,baseline_zero]
    simp only [pull,trial,table]
    ring
  · have hc : (L.length:ℝ)*601*(2/2^248) ≤ tolerance := by
      calc
        _ ≤ (114:ℝ)*601*(2/2^248) := by gcongr; exact_mod_cast hl
        _ ≤ _ := by norm_num [tolerance]
    rw [← mul_left_comm]
    exact mul_le_mul_of_nonneg_left hc (by positivity)

end Submission.Obl.Clifford__trialGrowth.Repair.High
