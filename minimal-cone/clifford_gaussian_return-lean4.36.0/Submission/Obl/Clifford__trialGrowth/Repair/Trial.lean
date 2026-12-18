import Submission.Obl.Clifford__trialGrowth.Repair.Packed
import Submission.Obl.Clifford__trialGrowth.Repair.Degree

/-! ## Compatible expansion on the physical triangle -/
open Set
open scoped ContDiff
open Submission.Lib.CliffordAngular.Spectral (cheb)
set_option autoImplicit false
set_option exponentiation.threshold 512
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Repair
open Series

variable {j : ℕ} {L Q : List (List ℤ)}

def amplitude (j : ℕ) := if j = 0 then (1:ℝ) else 2

def build : ℕ → List (List ℤ) → Pt → ℝ
  | _, [], _ => 0
  | j, q::Q, p => amplitude j * 4^(2*j) * homogeneous j p * scalar 0 q p.1 / 2^392 +
      build (j+1) Q p

def pull (G : Pt → ℝ) (p : Pt) := G (p.1,p.1^2*p.2)

theorem build_degree {n : ℕ} (h : fitsDegree n j Q) : Deg n (build j Q) := by
  induction Q generalizing j with
  | nil => exact (Deg.const _).mono (Nat.zero_le _)
  | cons q Q ih =>
    rw [fitsDegree,Bool.and_eq_true] at h
    have hh := ih h.2
    have hd : Deg (q.length-1) (fun p => scalar 0 q p.1) := by
      simpa only [scalar,repeatDiff,List.length_map] using run_degree (q.map (Int.castRingHom ℝ))
    cases q with
    | nil =>
      simp only [build,scalar,repeatDiff,List.map_nil,run,List.headD_nil,List.tail_nil,rest,
        add_zero,mul_zero,zero_div,zero_add]
      exact hh
    | cons a q =>
      have hq := h.1
      simp only [List.length_cons,List.isEmpty_cons,Bool.false_or,decide_eq_true_eq] at hq
      rw [List.length_cons] at hd
      have hr := ((((hom_degree j).scale (amplitude j * 4^(2*j))).mul hd).div ((2:ℝ)^392))
      exact (hr.add hh).mono (by omega)

theorem build_pull (j : ℕ) (q : List ℤ) (Q : List (List ℤ)) (s x : ℝ) :
    pull (build j (q::Q)) (s,x) =
      amplitude j * cheb j (2*x-1) * radial j q s + pull (build (j+1) Q) (s,x) := by
  simp only [pull,build,hom_formula,radial,mul_pow]
  ring

def baseline : ℕ → List (List ℤ) → Pt → ℝ
  | _, [], _ => 0
  | j, l::L, p => amplitude j * cheb j (2*p.2-1) * rawRow l p.1 + baseline (j+1) L p

theorem baseline_succ (L : List (List ℤ)) (j : ℕ) (s x : ℝ) :
    baseline (j+1) L (s,x) =
      rest j (L.map (fun l => scalar 0 l s)) x / 2^152 := by
  induction L generalizing j with
  | nil => simp [baseline,rest]
  | cons l L ih =>
    simp only [baseline,amplitude,show j+1 ≠ 0 by omega,ite_false,rawRow,List.map_cons,rest,ih]
    ring

theorem baseline_zero (L : List (List ℤ)) (s x : ℝ) :
    baseline 0 L (s,x) = func 0 0 L s x / 2^152 := by
  cases L with
  | nil => simp [baseline,func,repeatDiff,run,rest]
  | cons l L =>
    rw [baseline,baseline_succ]
    simp only [amplitude,ite_true,cheb,Int.natCast_zero,Polynomial.Chebyshev.T_zero,
      Polynomial.eval_one,one_mul,rawRow,func,repeatDiff,run,List.map_cons,List.headD_cons,List.tail_cons]
    ring

end Submission.Obl.Clifford__trialGrowth.Repair
