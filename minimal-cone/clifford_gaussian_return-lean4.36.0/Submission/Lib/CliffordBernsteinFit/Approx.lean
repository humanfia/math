import Submission.Lib.CliffordBernsteinFit.Expansion
import Submission.Lib.CliffordBernsteinFit.Checks
import Submission.Lib.CliffordEllipse
import Submission.Lib.CliffordFixed
import Submission.Lib.CliffordTrialChart

/-! # Uniform approximation on the real triangle -/

open Set Finset
open Submission.Lib.CliffordJetWindow (accumulate)
open Submission.Lib.CliffordJetTable (B base)
open Submission.Lib.CliffordAngular.Spectral (cheb)
open Submission.Lib.CliffordEllipse.Ellipse (Space Plane emb left right bottom)
set_option autoImplicit false
set_option maxRecDepth 4000
noncomputable section
namespace Submission.Lib.CliffordBernsteinFit

def simplex {α : Type} [CommRing α] (n : ℕ) (a : Net) (x y w : α) :=
  ∑ i ∈ range (n+1), value i (a i) x y * w^(n-i)

def model (n : ℕ) (a : Net) (p : Space) : ℂ :=
  simplex n a (left p) (right p) (bottom p) / S

def proxy := model N c

theorem bin_eq {i n : ℕ} (hi : i ≤ n) : bin n i = n.choose i := by
  have he (m : ℕ) : factorial m = Nat.factorial m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.factorial_succ,← ih]
      rfl
  rw [bin,he,he,he,Nat.choose_eq_factorial_div_factorial hi]

theorem accumulated (f : ℕ → ℕ) (n : ℕ) :
    accumulate Nat.add 0 f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rw [range_zero,sum_empty]; rfl
  | succ n ih => rw [sum_range_succ,← ih]; rfl

theorem amplitude_loss (i : ℕ) :
    loss i = ∑ m : Fin 16, if 2*m.val ≤ i then 0 else (digit (radial m) i).natAbs := by
  unfold loss
  rw [accumulated,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun m _ => ?_
  rw [show Fin.ofNat 16 m.val = m from Fin.ext (Nat.mod_eq_of_lt m.isLt)]

theorem row_error {z : ℝ} (hz : |z| ≤ 1) {i : ℕ} (hi : i ≤ N) :
    |(∑ m : Fin 16, term i z m) - value i (c i) ((1+z)/2) (1-(1+z)/2)| ≤
      (13/10^10) * S * N.choose i := by
  have hl := of_decide_eq_true (Bool.and_eq_true_iff.mp (checked _ hi)).1
  rw [bin_eq hi] at hl
  have hl' : (10:ℝ)^10 * loss i ≤ 13 * S * N.choose i := by exact_mod_cast hl
  have h₁ : (loss i : ℝ) ≤ (13/10^10)*S*N.choose i := by linarith only [hl']
  apply le_trans _ h₁
  rw [row_ok hi z,← sum_sub_distrib,amplitude_loss,Nat.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro m _
  split
  · simp
  rw [sub_zero,term,abs_mul,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  apply mul_le_of_le_one_right (Nat.cast_nonneg _)
  apply Polynomial.Chebyshev.abs_eval_T_real_le_one
  have h := sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2
  exact abs_le.mpr ⟨by linarith [sq_nonneg z],by linarith⟩

theorem weight_sum {α : Type} [CommSemiring α] (n : ℕ) (x y : α) :
    ∑ i ∈ range (n+1), (n.choose i:α)*x^i*y^(n-i) = (x+y)^n := by
  rw [add_pow]
  exact sum_congr rfl fun i _ => by ring

theorem value_scale {α : Type} [CommRing α] (n : ℕ) (a : ℕ → ℤ) (t x y : α) :
    value n a (t*x) (t*y) = value n a x y * t^n := by
  rw [value,value,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_pow,mul_pow,show t^n = t^i*t^(n-i) by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]]
  ring

theorem base_eq (s z : ℝ) : base (s,z^2) =
    (∑ i ∈ range (N+1), (∑ m : Fin 16, term i z m)*s^i*(1-s)^(N-i)) / S := by
  unfold base
  simp only [S,Nat.cast_pow,Nat.cast_ofNat,sum_mul]
  rw [sum_comm (s := range (N+1))]
  refine congrArg (fun x : ℝ => x/2^44) ?_
  refine sum_congr rfl fun m _ => ?_
  have h := congrArg (fun r : ℝ => r * cheb m.val (2*z^2-1)) (radial_ok m s).2
  simp only [value,sum_mul] at h
  calc
    _ = ∑ k : Fin 36, (B m k:ℝ)*cheb k.val (2*s-1)*cheb m.val (2*z^2-1) :=
      sum_congr rfl fun k _ => by ring
    _ = _ := h.symm.trans (sum_congr rfl fun i _ => by unfold term; ring)

theorem proxy_real (s z : ℝ) :
    proxy (emb (s,s*z)) =
    (((∑ i ∈ range (N+1), value i (c i) ((1+z)/2) (1-(1+z)/2)*s^i*(1-s)^(N-i)) /
      (S:ℝ) : ℝ) : ℂ) := by
  have hl : left (emb (s,s*z)) = ↑(s*((1+z)/2)) := by
    change ((s:ℂ)+↑(s*z))/2 = _
    push_cast
    ring
  have hr : right (emb (s,s*z)) = ↑(s*(1-(1+z)/2)) := by
    change ((s:ℂ)-↑(s*z))/2 = _
    push_cast
    ring
  have hw : bottom (emb (s,s*z)) = ↑(1-s) := by
    change 1-(s:ℂ) = _
    push_cast
    rfl
  rw [proxy,model,simplex,hl,hr,hw]
  simp_rw [← value_scale]
  unfold value
  push_cast
  rfl

theorem real_comparison {s z : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hz : |z| ≤ 1) :
    ‖(base (s,z^2):ℂ) - proxy (emb (s,s*z))‖ ≤ 13/10^10 := by
  have hS : (0:ℝ) < S := by norm_num [S]
  rw [proxy_real,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,base_eq,
    ← sub_div,abs_div,abs_of_pos hS,div_le_iff₀ hS,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (N+1), (13/10^10*S) * ((N.choose i:ℝ)*s^i*(1-s)^(N-i)) := by
      refine sum_le_sum fun i hi => ?_
      rw [← sub_mul,← sub_mul,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hs.1 _),
        abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hs.2) _),← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (row_error hz (Nat.le_of_lt_succ (mem_range.mp hi)))
          (pow_nonneg hs.1 _)) (pow_nonneg (sub_nonneg.mpr hs.2) _)
    _ = _ := by rw [← mul_sum,weight_sum,add_sub_cancel,one_pow,mul_one]

open Submission.Lib.CliffordJetTable (Fits)
open Submission.Lib.CliffordFixed (G U)
open Submission.Lib.CliffordTrialChart (pull)
open Submission.Lib.CliffordEllipse.Ellipse (OnTriangle gauge)

theorem error {P : Space → ℂ} (hp : ∀ s y : ℝ, P (s,y) = (G (s,y):ℂ))
    (hf : Fits (pull U)) : OnTriangle (P-proxy) (15/10^10) := by
  intro s y hy hs
  have h0 := (abs_nonneg y).trans hy
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℝ, |z| ≤ 1 ∧ y = s*z := by
    rcases h0.eq_or_lt with h|h
    · exact ⟨0,by simp,by rw [mul_zero]; exact abs_nonpos_iff.mp (hy.trans h.ge)⟩
    · exact ⟨y/s,by rw [abs_div,abs_of_pos h,div_le_one h]; exact hy,
        (mul_div_cancel₀ _ h.ne').symm⟩
  have hz' : z^2 ≤ 1 := by simpa using sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2
  have hh := (hf s ⟨h0,hs⟩ _ ⟨sq_nonneg z,hz'⟩).1
  have eq : G (s,s*z) = pull U (s,z^2) := by
    change U (s,(s*z)^2) = U (s,s^2*z^2)
    rw [mul_pow]
  rw [Pi.sub_apply,hp,eq]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (base (s,z^2):ℂ) _).trans
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add hh (real_comparison (s := s) ⟨h0,hs⟩ hz)).trans (by norm_num)

/-- The size test is performed before normalizing the control net. -/
def Bounded (n : ℕ) (a : Net) (b : ℕ) : Prop :=
  ∀ i ≤ n, ∀ j ≤ i, (a i j).natAbs ≤ b * denom n i j

theorem tests {i j : ℕ} (hi : i ≤ N) (hj : j ≤ i) :
    low i j ∧ (i < N → first i j) ∧ (i < N-1 → second i j) := by
  have hh := and_entries (Bool.and_eq_true_iff.mp (checked i hi)).2 (Nat.lt_succ_of_le hj)
  simp only [Bool.and_eq_true, Bool.or_eq_true,decide_eq_true_eq] at hh
  exact ⟨hh.1.1,fun h => hh.1.2.resolve_left h.not_ge,fun h => hh.2.resolve_left h.not_ge⟩

theorem bounded : Bounded N c 3 ∧ Bounded (N-1) dc 5 ∧ Bounded (N-1) (dm N c) 5 ∧
    Bounded (N-2) d₂ 80 ∧ Bounded (N-2) mixed 80 ∧ Bounded (N-2) (dm (N-1) (dm N c)) 80 := by
  have h₁ (i) (hi : i ≤ N-1) (j) (hj : j ≤ i) :=
    of_decide_eq_true ((tests (i := i) (by unfold N at *; omega) hj).2.1 (by unfold N at *; omega))
  have h₂ (i) (hi : i ≤ N-2) (j) (hj : j ≤ i) :=
    of_decide_eq_true ((tests (i := i) (by unfold N at *; omega) hj).2.2 (by unfold N at *; omega))
  exact ⟨fun _ hi _ hj => of_decide_eq_true (tests hi hj).1,
    fun i hi j hj => (h₁ i hi j hj).1, fun i hi j hj => (h₁ i hi j hj).2,
    fun i hi j hj => (h₂ i hi j hj).1, fun i hi j hj => (h₂ i hi j hj).2.1,
    fun i hi j hj => (h₂ i hi j hj).2.2⟩

theorem Bounded.size {n b : ℕ} {a : Net} (h : Bounded n a b) (p : Space) :
    ‖model n a p‖ ≤ b * gauge p ^ n := by
  have hS : 0 < (S:ℝ) := by norm_num [S]
  rw [model,norm_div,Complex.norm_natCast,div_le_iff₀ hS,simplex]
  apply (norm_sum_le _ _).trans
  have he : b * gauge p ^ n * S =
      ∑ i ∈ range (n+1), ((b:ℝ) * S * n.choose i) *
        (‖left p‖ + ‖right p‖)^i * ‖bottom p‖^(n-i) := by
    delta Submission.Lib.CliffordEllipse.Ellipse.gauge
    rw [add_assoc,add_comm ‖bottom p‖,← weight_sum]
    simp only [mul_sum,sum_mul]
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  refine sum_le_sum fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [norm_mul,norm_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold value
  apply (norm_sum_le _ _).trans
  rw [← weight_sum,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hh := h i hi' j (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [denom,bin_eq hi',bin_eq (Nat.le_of_lt_succ (mem_range.mp hj))] at hh
  have hl : ((a i j).natAbs:ℝ) ≤ b * (S * (n.choose i:ℝ) * i.choose j) := by exact_mod_cast hh
  rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_intCast]
  rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (by positivity))
    (by positivity)).trans_eq (by ring)

end Submission.Lib.CliffordBernsteinFit
