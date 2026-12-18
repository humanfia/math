import Submission.Obl.Clifford__trialRealJets.Values
import Submission.Lib.CliffordBernsteinFit.SimplexDeriv

/-! # Evaluation of the control net on all real arguments -/

open Filter Finset
open scoped ContDiff Topology
open Submission.Lib.CliffordBernsteinFit (model simplex value value_scale S model_smooth)
open Submission.Lib.CliffordEllipse.Ellipse (Space Plane emb left right bottom)
open Submission.Lib.CliffordAngular.Spectral (cheb)
open Submission.Obl.Clifford__trialGrowth.Repair (build build_degree build_pull pull amplitude radial)
open Submission.Obl.Clifford__trialGrowth.Repair.High (trial adjust)
open Submission.Obl.Clifford__trialGrowth.Repair.High.Level116 (data tested)
set_option maxRecDepth 16000
set_option autoImplicit false
set_option exponentiation.threshold 1024
noncomputable section
namespace Submission.Obl.Clifford__trialRealJets.Full

def modes : ℕ → ℕ → List (List ℤ)
  | _, 0 => []
  | m, n+1 => adjust 99 m (entry m) :: modes (m+1) n

theorem modes_eq : data = modes 0 54 := by rfl

def term (s z : ℝ) (i : ℕ) :=
  (mult i:ℝ) * s^(2*i) * evalRow s 0 (entry i) * cheb i (2*z^2-1)

theorem per_mode (s z : ℝ) {m : ℕ} (hm : m < 54) :
    amplitude m * cheb m (2*z^2-1) * radial m (adjust 99 m (entry m)) s / 2^328 =
      term s z m / 2^99 := by
  have hpow : (4:ℝ)^(2*m) * 2^(621-4*m) = 2^621 := by
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,← pow_mul,← pow_add,show 2*(2*m)+(621-4*m)=621 by omega]
  have hmult : amplitude m = (mult m:ℝ) := by
    simp [amplitude,mult,apply_ite]
  rw [term,radial,eval_adjust,mul_pow,hmult]
  calc
    _ = (mult m:ℝ) * s^(2*m) * evalRow s 0 (entry m) * cheb m (2*z^2-1) *
        (4^(2*m)*2^(621-4*m)) / 2^720 := by ring
    _ = _ := by rw [hpow]; ring

theorem mode_sum (s z : ℝ) {n m : ℕ} (hn : m+n ≤ 54) :
    pull (build m (modes m n)) (s,z^2) / 2^328 =
      (∑ i ∈ range n, term s z (m+i))/2^99 := by
  induction n generalizing m with
  | zero => simp [modes,pull,build]
  | succ n ih =>
    rw [modes,build_pull,add_div,per_mode s z (by omega),ih (by omega),sum_range_succ',
      add_div,add_comm (_ / (2:ℝ)^99),Nat.add_zero]
    congr 2
    exact sum_congr rfl fun i _ => by rw [show m+(i+1)=m+1+i by omega]

theorem point (s z : ℝ) :
    model D base (emb (s,s*z)) / R = (trial data (s,(s*z)^2) : ℂ) := by
  have a : left (emb (s,s*z)) = ↑(s*((1+z)/2)) := by
    change ((s:ℂ)+↑(s*z))/2 = _
    push_cast
    ring
  have b : right (emb (s,s*z)) = ↑(s*(1-(1+z)/2)) := by
    change ((s:ℂ)-↑(s*z))/2 = _
    push_cast
    ring
  have c : bottom (emb (s,s*z)) = ↑(1-s) := by
    change 1-(s:ℂ) = _
    push_cast
    rfl
  have he : trial data (s,(s*z)^2) = (∑ i ∈ range 54, term s z i) / 2^99 := by
    rw [mul_pow,modes_eq,trial]
    change pull (build 0 (modes 0 54)) (s,z^2) / 2^328 = _
    simpa only [Nat.zero_add] using mode_sum s z (m := 0) (n := 54) le_rfl
  have h : ∑ i ∈ range (D+1),
      value i (base i) ((1+z)/2) (1-(1+z)/2) * s^i * (1-s)^(D-i) =
      ∑ m ∈ range 54, term s z m := by
    calc
      _ = ∑ i ∈ range (D+1), ∑ m ∈ range 54,
            ((coeff i m : ℝ)*s^i*(1-s)^(D-i)) * cheb m (2*z^2-1) := by
        refine sum_congr rfl fun i hi => ?_
        rw [line_eval (Nat.le_of_lt_succ (mem_range.mp hi)),sum_mul,sum_mul]
        exact sum_congr rfl fun m _ => by ring
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun m hm => ?_
        rw [← sum_mul,radial_sum (mem_range.mp hm),term]
  rw [he,model,simplex,a,b,c]
  simp_rw [Complex.ofReal_mul,value_scale]
  rw [← h]
  simp only [S,R,Nat.cast_pow,Nat.cast_ofNat,value]
  push_cast
  ring

theorem identity (p : Plane) : model D base (emb p) / R = (trial data (p.1,p.2^2) : ℂ) := by
  obtain ⟨s,y⟩ := p
  have he (x : ℝ) (hx : x ≠ 0) : model D base (emb (x,y)) / R = (trial data (x,y^2) : ℂ) := by
    simpa only [mul_div_cancel₀ y hx] using point x (y/x)
  by_cases h : s = 0
  · subst s
    have h₁ : Continuous (fun x : ℝ => model D base (emb (x,y)) / (R:ℂ)) :=
      ((model_smooth D base).continuous.comp
        (emb.continuous.comp (continuous_id.prodMk continuous_const))).div_const _
    have hh : ContDiff ℝ ∞ (trial data) :=
      ((build_degree tested.2.1).div _).smooth
    have h₂ : Continuous (fun x : ℝ => (trial data (x,y^2) : ℂ)) :=
      Complex.continuous_ofReal.comp (hh.continuous.comp
        (continuous_id.prodMk continuous_const))
    exact tendsto_nhds_unique_of_eventuallyEq
      ((h₁.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ)))
      ((h₂.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono he)
  exact he s h

end Submission.Obl.Clifford__trialRealJets.Full
