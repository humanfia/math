import Submission.Lib.CliffordJetWindow.Caps
import Submission.Lib.CliffordRanges

/-! # Restoring the angular variable -/
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordAngular.Spectral (cheb cheb_smooth cheb_bound)
open Submission.Lib.CliffordJetTable (base Fits)
open Submission.Lib.CliffordWindowBounds (P)
open Set Finset
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordJetWindow

abbrev Family := Fin 16 → ℝ → ℝ

def poly (a : Family) (s x : ℝ) := ∑ i, a i s * wave i.val x
def polyR (a : Family) (s x : ℝ) := ∑ i, deriv (a i) s * wave i.val x
def polyX (a : Family) (s x : ℝ) := ∑ i, a i s * deriv (wave i.val) x

theorem base_formula (s x : ℝ) : base (s,x) = poly trial s x := by
  delta base poly trial series wave
  simp only [sum_mul,sum_div,Nat.cast_pow,Nat.cast_ofNat]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem P_formula (s z : ℝ) : P s z = poly reference s (z^2) := by
  unfold poly
  rw [Fin.sum_univ_add (a := 12) (b := 4)]
  have f (i : Fin 4) : reference (Fin.natAdd 12 i) s = 0 := by
    have h : ¬(Fin.natAdd 12 i).val < 12 := by simp
    simp only [reference,series,outer,h,↓reduceDIte,Int.cast_zero,zero_div,mul_zero,sum_const_zero]
  simp only [f,zero_mul,sum_const_zero,add_zero]
  delta P reference series wave
  simp only [sum_mul,sum_div,Nat.cast_ofNat]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [outer,dite_eq_left (show (Fin.castAdd 4 i).val < 12 from i.isLt)]
  change (_:ℝ) = cheb _ _ * ((Submission.Lib.CliffordWindow.coeff i j:ℝ)/1000000000) *
    cheb i.val _
  ring

theorem wave_diff (n : ℕ) : Differentiable ℝ (wave n) :=
  ((cheb_smooth n).differentiable (by simp)).comp
    ((differentiable_const _).mul differentiable_id |>.sub (differentiable_const _))

theorem series_diff {n d : ℕ} (c : Fin n → ℤ) : Differentiable ℝ (series c d) :=
  Differentiable.fun_sum fun i _ => (wave_diff i.val).mul_const _

theorem derivR {F : Function2} {r z : ℝ} (hf : DifferentiableAt ℝ F (r,z)) :
    HasDerivAt (fun t => F (t,z)) (dr F (r,z)) r :=
  hf.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r z))

theorem derivZ {F : Function2} {r z : ℝ} (hf : DifferentiableAt ℝ F (r,z)) :
    HasDerivAt (fun t => F (r,t)) (dt F (r,z)) z :=
  hf.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z r).prodMk (hasDerivAt_id' z))

theorem poly_r {a : Family} (h : ∀ i, Differentiable ℝ (a i)) (s x : ℝ) :
    HasDerivAt (fun t => poly a t x) (polyR a s x) s :=
  HasDerivAt.fun_sum fun i _ => (h i s).hasDerivAt.mul_const _

theorem poly_x (a : Family) (s x : ℝ) :
    HasDerivAt (poly a s) (polyX a s x) x :=
  HasDerivAt.fun_sum fun i _ => (wave_diff i.val x).hasDerivAt.const_mul _

theorem base_diff : Differentiable ℝ base := by
  rw [show base = fun p => poly trial p.1 p.2 from funext fun p => base_formula p.1 p.2]
  apply Differentiable.fun_sum
  exact fun i _ => ((series_diff _).comp differentiable_fst).mul
    ((wave_diff i.val).comp differentiable_snd)

theorem base_r (s x : ℝ) : dr base (s,x) = polyR trial s x := by
  have h := derivR (base_diff (s,x))
  simp only [base_formula] at h
  exact h.unique (poly_r (fun i => series_diff _) _ _)

theorem base_x (s x : ℝ) : dt base (s,x) = polyX trial s x := by
  have h := derivZ (base_diff (s,x))
  simp only [base_formula] at h
  exact h.unique (poly_x _ _ _)

theorem edge {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    s * base (s,1)^2 ≤ 985/1000 := by
  have h (n) : wave n 1 = 1 := by
    delta wave cheb
    rw [show (2:ℝ)*1-1 = 1 by norm_num,Polynomial.Chebyshev.T_eval_one]
  rw [base_formula]
  simp only [poly,h,mul_one]
  exact (uniform hs).2.2.2

theorem square {z : ℝ} (hz : |z| ≤ 1) : z^2 ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hz 2⟩

theorem angle {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |2*x-1| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem wave_d (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |deriv (wave n) x| ≤ n^2 * (2:ℝ) := by
  have he := (((cheb_smooth n).differentiable (by simp) (2*x-1)).hasDerivAt.comp_of_eq x
    (((hasDerivAt_id' x).const_mul 2).sub_const 1) rfl).deriv
  have h := cheb_bound n 1 (angle hx)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_one,Real.norm_eq_abs] at h
  change |deriv (cheb n ∘ fun t => 2*t-1) x| ≤ _
  rw [he,abs_mul,mul_one,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right h (by norm_num)

theorem modes (f : Fin 16 → ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |∑ i, f i * wave i.val x| ≤ ∑ i, |f i| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Polynomial.Chebyshev.abs_eval_T_real_le_one _ (angle hx))

theorem table {s z : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hz : |z| ≤ 1) :
    |base (s,z^2) - √(gain s) * poly reference (w s) (z^2)| ≤ 8/10^6 ∧
    |rate s * (base (s,z^2) + s * dr base (s,z^2) * 2) -
      √(gain s) * (1-w s) * (poly reference (w s) (z^2) +
        w s * polyR reference (w s) (z^2) * 2)| ≤ 94/10^6 ∧
    |(dt base (s,z^2) - √(gain s) * polyX reference (w s) (z^2)) * (2*z)| ≤
      94/10^6 := by
  obtain ⟨hv,hr,hx,_⟩ := uniform hs
  rw [base_formula,base_r,base_x]
  refine ⟨?_,?_,?_⟩
  · refine le_trans ?_ ((modes (vErr s) (square hz)).trans hv)
    apply le_of_eq
    congr 1
    simp only [poly,vErr,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  · refine le_trans ?_ ((modes (dErr s) (square hz)).trans hr)
    apply le_of_eq
    congr 1
    simp only [poly,polyR,dErr,mul_sum,sum_mul,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  · simp only [polyX,mul_sum,← sum_sub_distrib,sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans hx)
    rw [← mul_assoc (√_), ← sub_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (wave_d i.val (square hz)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hz (by norm_num)) (by positivity) (by positivity)).trans ?_
    delta vErr
    exact le_of_eq (by ring)

theorem fit_table {F : Function2} (hf : Fits F) {s z : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (hz : |z| ≤ 1) :
    |F (s,z^2) - √(gain s) * poly reference (w s) (z^2)| ≤ 9/10^6 ∧
    |rate s * (F (s,z^2) + s * dr F (s,z^2) * 2) -
      √(gain s) * (1-w s) * (poly reference (w s) (z^2) +
        w s * polyR reference (w s) (z^2) * 2)| ≤ 95/10^6 ∧
    |(dt F (s,z^2) - √(gain s) * polyX reference (w s) (z^2)) * (2*z)| ≤
      95/10^6 := by
  obtain ⟨hv,hr,hx⟩ := table hs hz
  obtain ⟨ev,er,ex⟩ := hf s hs _ (square hz)
  have hm {a b c : ℝ} (ha : |a| ≤ b) (hc : c ∈ Icc (0:ℝ) 1) :
      |c*a| ≤ b := by
    rw [abs_mul,abs_of_nonneg hc.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans ha
  refine ⟨?_,?_,?_⟩
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp hv,abs_le.mp ev]
  · have e₁ := hm ev (rate_mem hs)
    have e₂ := hm (hm er hs) (rate_mem hs)
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hr,abs_le.mp e₁,abs_le.mp e₂]
  · have e₁ : |z * (dt F (s,z^2) - dt base (s,z^2))| ≤ 6/10^8 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans ex
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hx,abs_le.mp e₁]

theorem sqrt_unit {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : √s ≤ 1 := by
  rw [Real.sqrt_le_iff]
  exact ⟨zero_le_one, by simpa using hs.2⟩

theorem fit_edge {F : Function2} (hf : Fits F) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    |√s * F (s,1)| ≤ 994/1000 := by
  have hb : |√s * base (s,1)| ≤ 993/1000 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs,mul_pow,Real.sq_sqrt hs.1]
    exact (edge hs).trans (by norm_num)
  have h := (hf s hs 1 ⟨zero_le_one,le_rfl⟩).1
  have he := (mul_le_of_le_one_left (abs_nonneg _) (sqrt_unit hs)).trans h
  rw [← abs_of_nonneg (Real.sqrt_nonneg s),← abs_mul,mul_sub] at he
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp hb]

end Submission.Lib.CliffordJetWindow
