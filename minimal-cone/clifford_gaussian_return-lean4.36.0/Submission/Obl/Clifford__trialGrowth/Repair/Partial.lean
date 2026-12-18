import Submission.Obl.Clifford__trialGrowth.Repair.Trial
import Submission.Lib.CliffordCenterDrive
import Submission.Lib.CliffordSlicePositive.Moment

/-! ## Derivatives of separable terms in the square expansion -/
open Set Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordAngular.Spectral (cheb cheb_smooth cheb_bound)
open Submission.Lib.CliffordCenterDrive (dr_perturb dt_perturb)
open Submission.Lib.CliffordAngularCenter (axis_dt)
open Submission.Lib.CliffordSlicePositive (hasDerivAt_fst)
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Repair

def part (i j : ℕ) (f : Function2) := dt^[j] (dr^[i] f)

theorem part_x (i j : ℕ) (f : Function2) : part i (j+1) f = dt (part i j f) :=
  Function.iterate_succ_apply' _ _ _

theorem part_s (i : ℕ) (f : Function2) : part (i+1) 0 f = dr (part i 0 f) :=
  Function.iterate_succ_apply' _ _ _

variable {f g : Function2}

theorem part_smooth (hf : ContDiff ℝ ∞ f) (i j : ℕ) : ContDiff ℝ ∞ (part i j f) := by
  induction j with
  | zero =>
    induction i with
    | zero => exact hf
    | succ i ih => rw [part_s]; exact dr_smooth ih
  | succ j ih => rw [part_x]; exact dt_smooth ih

theorem part_perturb (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a : ℝ) (i j : ℕ) :
    part i j (f+a • g) = part i j f + a • part i j g := by
  induction j with
  | zero =>
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [part_s,ih]
      exact dr_perturb (part_smooth hf _ _) (part_smooth hg _ _) _
  | succ j ih =>
    simp only [part_x,ih]
    exact dt_perturb (part_smooth hf _ _) (part_smooth hg _ _) _

abbrev unitSq : Set Pt := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

theorem part_eq (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : EqOn f g unitSq) (i j : ℕ) : EqOn (part i j f) (part i j g) unitSq := by
  have hu : UniqueDiffOn ℝ unitSq :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)
  have step (a b : ℕ) (hh : EqOn (part a b f) (part a b g) unitSq) :
      EqOn (fderiv ℝ (part a b f)) (fderiv ℝ (part a b g)) unitSq :=
    fun p hp => (hu p hp).eq
      ((part_smooth hf a b).differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt
      (((part_smooth hg a b).differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt.congr hh (hh hp))
  induction j with
  | zero =>
    induction i with
    | zero => exact h
    | succ i ih =>
      intro p hp
      rw [part_s,part_s,dr,dr,step i 0 ih hp]
  | succ j ih =>
    intro p hp
    rw [part_x,part_x,dt,dt,step i j ih hp]

def basis (n : ℕ) (s : ℝ) := cheb n (2*s-1)

theorem smooth_basis (n : ℕ) : ContDiff ℝ ∞ (basis n) :=
  (cheb_smooth n).comp (show ContDiff ℝ ∞ (fun s : ℝ => 2*s-1) by fun_prop)

theorem basis_le (i n : ℕ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    |iteratedDeriv i (basis n) s| ≤ (2*(n:ℝ)^2)^i := by
  have ha : ContDiff ℝ ∞ (fun u => cheb n (u-1)) := (cheb_smooth n).comp
    (show ContDiff ℝ ∞ (fun u : ℝ => u-1) by fun_prop)
  have h := cheb_bound n i (x := 2*s-1) (abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] at h
  unfold basis
  rw [iteratedDeriv_comp_const_mul (n := i) (ha.of_le (by simp)) (2:ℝ),
    iteratedDeriv_comp_sub_const]
  rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^i),mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_left h (by positivity)

def term (w : ℝ) (n m : ℕ) (p : Pt) := w * basis n p.1 * basis m p.2

theorem term_smooth (w : ℝ) (n m : ℕ) : ContDiff ℝ ∞ (term w n m) :=
  (contDiff_const.mul ((smooth_basis n).comp contDiff_fst)).mul
    ((smooth_basis m).comp contDiff_snd)

theorem part_term (w : ℝ) (n m i j : ℕ) :
    part i j (term w n m) =
      fun p => w * iteratedDeriv i (basis n) p.1 * iteratedDeriv j (basis m) p.2 := by
  have hd (k a : ℕ) (x : ℝ) : HasDerivAt (iteratedDeriv a (basis k))
      (iteratedDeriv (a+1) (basis k) x) x := by
    rw [iteratedDeriv_succ]
    exact ((smooth_basis k).differentiable_iteratedDeriv a (by exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top a)) x).hasDerivAt
  induction j with
  | zero =>
    induction i with
    | zero => simp only [iteratedDeriv_zero]; rfl
    | succ i ih =>
      rw [part_s]
      funext ⟨s,x⟩
      apply (hasDerivAt_fst (part_smooth (term_smooth _ _ _) _ _) s x).unique
      rw [ih]
      exact ((hd n i s).const_mul w).mul_const (iteratedDeriv 0 (basis m) x)
  | succ j ih =>
    rw [part_x]
    funext ⟨s,x⟩
    apply (axis_dt (part_smooth (term_smooth _ _ _) _ _) s x).unique
    rw [ih]
    exact (hd m j x).const_mul (w * iteratedDeriv i (basis n) s)

end Submission.Obl.Clifford__trialGrowth.Repair
