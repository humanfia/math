import Submission.Lib.CliffordTrialSlope.Cover

/-! # Height inequalities on the real square -/

open Set Finset
open Submission.Lib.CliffordPacked
open Submission.Lib.CliffordJetWindow
open Submission.Lib.CliffordJetTable (base Fits)
open Submission.Lib.CliffordAngular.Angular (dr dt Function2)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordTrialSlope.Slope

variable {s x : ℝ} {t : M} {u : Point}

theorem lower {f : ℕ → M} {g : Fin 16 → ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (h : ∀ i : Fin 16, (f i.val).Has u (g i)) :
    (lo f : ℝ) ≤ (∑ i, g i * wave i.val x) * K := by
  have he : wave 0 x = 1 := by
    simp [wave,Submission.Lib.CliffordAngular.Spectral.cheb]
  have h₀ := (abs_le.mp (h 0).interval).1
  change -((f 0).tail:ℝ) ≤ g 0*K - ((f 0).head - (C:ℝ)) at h₀
  let v (i : Fin 16) := if i.val = 0 then 0 else (f i.val).top
  have hb : (∑ i : Fin 16, ((if i = 0 then g 0 * K else 0) - (v i : ℝ))) ≤
      ∑ i, g i * wave i.val x * K := by
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i = 0
    · subst i
      simp [he,v]
    have hu : |wave i.val x| ≤ 1 :=
      Polynomial.Chebyshev.abs_eval_T_real_le_one _ (angle hx)
    have hn : i.val ≠ 0 := fun e => hi (Fin.ext e)
    rw [ite_eq_right hi,zero_sub]
    have h' : |g i * wave i.val x| ≤ |g i| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hu
    have hv : v i = (f i.val).top := ite_eq_right hn
    rw [hv]
    have hl : |g i * wave i.val x * K| ≤ ((f i.val).top:ℝ) := by
      rw [abs_mul _ (K:ℝ),abs_of_pos Model.K_pos]
      exact (mul_le_mul_of_nonneg_right h' Model.K_pos.le).trans (h i).abs
    exact (abs_le.mp hl).1
  rw [sum_sub_distrib,sum_ite_eq',ite_eq_left (Finset.mem_univ _)] at hb
  rw [lo,total_eq,sum_mul]
  push_cast
  change ((f 0).head:ℝ) - C - (f 0).tail - ∑ i, (v i:ℝ) ≤ _
  linarith only [hb,h₀]

theorem angular_abs (ht : t.Has u s) (hx : x ∈ Icc (0:ℝ) 1) :
    |2*x*dt base (s,x)| * K ≤ angular t := by
  rw [base_x,polyX,angular,total_eq,mul_sum]
  push_cast
  refine ((mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) Model.K_pos.le).trans ?_)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hv := (trial_rep ht i).1.abs
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hx.1,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 2*1*(|trial i s| *((i.val:ℝ)^2*2))*K := by
      have := hx.2
      have := wave_d i.val hx
      gcongr
    _ = (|trial i s| *K)*(4*(i.val:ℝ)^2) := by ring
    _ ≤ _ := by gcongr

theorem radial_bounds (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    235/100 ≤ 3*base (s,x) - 2*|2*x*dt base (s,x)| ∧
    220/100 ≤ 4*base (s,x) - 6*|2*x*dt base (s,x)| ∧
    -(16/100) ≤ base (s,x) + 2*s*dr base (s,x) ∧ dr base (s,x) ≤ -(1/100) := by
  obtain ⟨t,u,ht,hc⟩ := verified hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := of_decide_eq_true hc
  have a : 235*(K:ℝ) ≤ (3*val t-2*angular t)*100 := by exact_mod_cast h₁
  have b : 220*(K:ℝ) ≤ (4*val t-6*angular t)*100 := by exact_mod_cast h₂
  have c : -(16*(K:ℝ)) ≤ (radial t:ℝ)*100 := by exact_mod_cast h₃
  have d : (K:ℝ) ≤ (decreasing t:ℝ)*100 := by exact_mod_cast h₄
  have hv : (val t:ℝ) ≤ base (s,x)*K := by
    rw [base_formula]
    exact lower hx (g := fun i => trial i s) (fun i => (trial_rep ht i).1)
  have hd : (decreasing t:ℝ) ≤ -(dr base (s,x))*K := by
    rw [base_r,polyR,← sum_neg_distrib]
    simp only [← neg_mul]
    exact lower hx (g := fun i => -deriv (trial i) s) (fun i => (trial_rep ht i).2.1.neg)
  have hr : (radial t:ℝ) ≤ (base (s,x)+2*s*dr base (s,x))*K := by
    rw [base_formula,base_r,poly,polyR,mul_sum,← sum_add_distrib]
    simp only [← mul_assoc,← add_mul]
    refine lower (u := u) hx (g := fun i => trial i s + 2*s*deriv (trial i) s) (fun i => ?_)
    have h := (ht.mul (trial_rep ht i).2.1).times 2
    rw [Nat.cast_ofNat,mul_comm _ (2:ℝ),← mul_assoc] at h
    exact (trial_rep ht i).1.add h
  have hx' := angular_abs ht hx
  refine ⟨?_,?_,?_,?_⟩ <;> apply le_of_mul_le_mul_right _ Model.K_pos <;> linarith


theorem gradient {F : Function2} (hf : Fits F) (hs : s ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) {τ : ℝ} (ht : τ ∈ Icc (0:ℝ) 1) :
    let a := F (s,x) + 2*x*dt F (s,x)
    let c := (F (s,x) + τ*(F (s,x)+2*s*dr F (s,x)))/2
    109/100 + |c-a| ≤ 2*a := by
  obtain ⟨e₀,e₁,e₂⟩ := hf s hs x hx
  obtain ⟨a,b,c,d⟩ := radial_bounds hs hx
  have h := (abs_le.mp (le_refl |2*x*dt base (s,x)|)).1
  have he : |2*x*(dt F (s,x)-dt base (s,x))| ≤ 2*1*(6/10^8) := by
    rw [abs_mul,abs_mul,abs_of_nonneg hx.1,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have := hx.2
    gcongr
  have e := (abs_le.mp he).1
  have hl : -(161/1000) ≤ F (s,x) + 2*s*dr F (s,x) := by
    linarith only [c,(abs_le.mp e₀).1,hs.2,
      mul_le_mul_of_nonneg_left (abs_le.mp e₁).1 hs.1]
  have hu : dr F (s,x) ≤ 0 := by linarith [(abs_le.mp e₁).2]
  have hv : -(161/1000) ≤ τ*(F (s,x)+2*s*dr F (s,x)) :=
    le_trans (by linarith only [ht.2] : -(161/1000) ≤ τ*(-(161/1000)))
      (mul_le_mul_of_nonneg_left hl ht.1)
  have hw : τ*(F (s,x)+2*s*dr F (s,x)) ≤ F (s,x) := by
    have hp : 0 ≤ F (s,x) := by linarith only [(abs_le.mp e₀).1,a,abs_nonneg (2*x*dt base (s,x))]
    exact (mul_le_mul_of_nonneg_left (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hs.1) hu)) ht.1).trans
      (mul_le_of_le_one_left hp ht.2)
  dsimp only
  rw [add_comm,← le_sub_iff_add_le,abs_le]
  constructor
  · linarith only [a,h,e,hv,(abs_le.mp e₀).1]
  · linarith only [b,h,e,hw,(abs_le.mp e₀).1]

end Submission.Lib.CliffordTrialSlope.Slope
