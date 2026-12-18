import Submission.Lib.CliffordEllipse
import Submission.Obl.Clifford__trialGrowth.Repair.Levels

/-! ## Complex continuation by comparison to consecutive projections

The chain only bounds errors on the real triangle. At each step the
growth estimate is applied at the larger of the two degrees.
-/
open Set Submission.Lib.CliffordEllipse.Ellipse
set_option autoImplicit false
set_option exponentiation.threshold 1024
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Repair

variable {n m : ℕ} {f : Pt → ℝ}

def Continues (P : Space → ℂ) (f : Pt → ℝ) :=
  ∀ s y : ℝ, P (s,y) = (f (s,y^2) : ℂ)

theorem Deg.extend (h : Deg n f) : ∃ P, Growth n P ∧ Continues P f := by
  induction h with
  | const a => exact ⟨_,Growth.const a,fun _ _ => rfl⟩
  | fst => exact ⟨_,Growth.fst,fun _ _ => rfl⟩
  | snd => exact ⟨_,Growth.snd.pow 2,fun _ _ => (Complex.ofReal_pow _ _).symm⟩
  | add _ _ p q =>
    obtain ⟨P,hP,eP⟩ := p
    obtain ⟨Q,hQ,eQ⟩ := q
    refine ⟨_,hP.add hQ,?_⟩
    intro s y
    dsimp only
    rw [eP,eQ,Complex.ofReal_add]
  | mul _ _ p q =>
    obtain ⟨P,hP,eP⟩ := p
    obtain ⟨Q,hQ,eQ⟩ := q
    refine ⟨_,hP.mul hQ,?_⟩
    intro s y
    dsimp only
    rw [eP,eQ,Complex.ofReal_mul]
  | mono _ h p =>
    obtain ⟨P,hP,eP⟩ := p
    exact ⟨P,hP.mono h,eP⟩

namespace High
open Series Tensor Pack

theorem exp_le (n : ℕ) : Real.exp (n * (7/20:ℝ)) ≤ (142/100:ℝ)^n := by
  have he : Real.exp (7/2560) ≤ 2560/2553 := by
    have e := Real.add_one_le_exp (-(7/2560))
    rw [Real.exp_neg] at e
    rw [le_div_iff₀ (by norm_num)]
    have w := mul_le_mul_of_nonneg_left e (Real.exp_pos (7/2560)).le
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at w
    linarith
  rw [Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  rw [show (7/20:ℝ) = (128:ℕ)*(7/2560:ℝ) by norm_num,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le he _).trans (by norm_num)

variable {ε δ M N : ℝ} {L : List (List ℤ)}

def AtLevel (L : List (List ℤ)) (m : ℕ) (ε M : ℝ) :=
  ∃ g P, Growth m P ∧ Continues P g ∧
    (∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1,
      |pull g (s,x) - table 248 L (s,x)| ≤ ε) ∧
    ∀ p ∈ tube (7/20), ‖P p‖ ≤ M

theorem start (h : validLevel 0 L [adjust 6 0 [105]] 122 100) :
    AtLevel L 0 (122/100) 2 := by
  have he : trial [adjust 6 0 [105]] = fun _ => 105/64 := by
    funext p
    norm_num [trial,adjust,build,scalar,run,repeatDiff,rest,amplitude,homogeneous,bit_eq]
  have h0 := testNear h (by decide)
  rw [he] at h0
  refine ⟨(fun _ => 105/64),_,Growth.const ((105/64:ℝ) : ℂ),fun _ _ => rfl,?_,?_⟩
  · simpa only [Nat.cast_ofNat] using h0
  · intro p _
    rw [Complex.norm_real,Real.norm_eq_abs]
    norm_num

theorem step (h : AtLevel L m ε M) (hd : Deg n f)
    (hf : ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, |pull f (s,x) - table 248 L (s,x)| ≤ δ)
    (hm : m ≤ n) (he : 0 < ε+δ) (hc : M + (ε+δ)*(142/100)^n ≤ N) :
    ∃ P, Growth n P ∧ Continues P f ∧ ∀ p ∈ tube (7/20), ‖P p‖ ≤ N := by
  obtain ⟨g,Q,hQ,eQ,hg,hb⟩ := h
  obtain ⟨P,hP,eP⟩ := hd.extend
  have ht : OnTriangle (fun p => P p - Q p) (ε+δ) := by
    intro s y hy hs
    have hs0 : 0 ≤ s := (abs_nonneg y).trans hy
    obtain ⟨x,hx,e⟩ : ∃ x ∈ Icc (0:ℝ) 1, y^2 = s^2*x := by
      rcases hs0.eq_or_lt with hzero|hpos
      · subst s
        exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [abs_nonpos_iff.mp hy]⟩
      · refine ⟨y^2/s^2,⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩,
          (mul_div_cancel₀ _ (by positivity : s^2 ≠ 0)).symm⟩
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
    dsimp only
    rw [eP,eQ,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,e,abs_sub_comm]
    refine (abs_sub_le _ (table 248 L (s,x)) _).trans (add_le_add (hg s ⟨hs0,hs⟩ x hx) ?_)
    rw [abs_sub_comm]
    exact hf s ⟨hs0,hs⟩ x hx
  refine ⟨P,hP,eP,fun p hp => ?_⟩
  have w := hP.compare hQ he ht (by norm_num) hb p hp
  rw [max_eq_left hm] at w
  exact w.trans ((add_le_add_right (mul_le_mul_of_nonneg_left (exp_le n) he.le) _).trans hc)

theorem nextLevel (h : AtLevel L m ε M) (k : NearTable L n δ)
    (hm : m ≤ n) (he : 0 < ε+δ) (hc : M + (ε+δ)*(142/100)^n ≤ N) :
    AtLevel L n δ N := by
  obtain ⟨f,hd,hf⟩ := k
  obtain ⟨P,hP,eP,hb⟩ := step h hd hf hm he hc
  exact ⟨f,P,hP,eP,hf,hb⟩

end High
end Submission.Obl.Clifford__trialGrowth.Repair
