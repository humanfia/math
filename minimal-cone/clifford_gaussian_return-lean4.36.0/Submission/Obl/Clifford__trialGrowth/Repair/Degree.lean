import Submission.Obl.Clifford__trialGrowth.Series

/-! ## Polynomial degree in the two variables s and w=(s z)² -/
open Polynomial
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Repair

abbrev Pt := ℝ × ℝ

/-- Weight one for s and two for w. After w = y² this controls the
degree along any affine line in (s,y). -/
inductive Deg : ℕ → (Pt → ℝ) → Prop
  | const (a : ℝ) : Deg 0 (fun _ => a)
  | fst : Deg 1 Prod.fst
  | snd : Deg 2 Prod.snd
  | add {n m : ℕ} {f g : Pt → ℝ} :
      Deg n f → Deg m g → Deg (max n m) (fun p => f p + g p)
  | mul {n m : ℕ} {f g : Pt → ℝ} :
      Deg n f → Deg m g → Deg (n+m) (fun p => f p * g p)
  | mono {n m : ℕ} {f : Pt → ℝ} : Deg n f → n ≤ m → Deg m f

namespace Deg
variable {n m : ℕ} {f g : Pt → ℝ}

theorem smooth (h : Deg n f) : ContDiff ℝ ∞ f := by
  induction h with
  | const => exact contDiff_const
  | fst => exact contDiff_fst
  | snd => exact contDiff_snd
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | mono _ _ a => exact a

theorem line (h : Deg n f) (a b : ℝ[X]) (ha : a.natDegree ≤ 1) (hb : b.natDegree ≤ 2) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ t, p.eval t = f (a.eval t,b.eval t) := by
  induction h with
  | const c => exact ⟨C c,by simp, fun t => eval_C⟩
  | fst => exact ⟨a,ha,fun _ => rfl⟩
  | snd => exact ⟨b,hb,fun _ => rfl⟩
  | add _ _ p q =>
    obtain ⟨p,hp,ep⟩ := p
    obtain ⟨q,hq,eq⟩ := q
    exact ⟨p+q,(natDegree_add_le _ _).trans (max_le_max hp hq),by simp [ep,eq]⟩
  | mul _ _ p q =>
    obtain ⟨p,hp,ep⟩ := p
    obtain ⟨q,hq,eq⟩ := q
    exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),by simp [ep,eq]⟩
  | mono _ h p =>
    obtain ⟨p,hp,ep⟩ := p
    exact ⟨p,hp.trans h,ep⟩

theorem segment (h : Deg n f) (a b : Pt) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ t, p.eval t = f (a.1+t*b.1,(a.2+t*b.2)^2) := by
  have bd (u v : ℝ) : (C u+X*C v).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  obtain ⟨p,hp,ep⟩ := h.line _ ((C a.2+X*C b.2)^2) (bd a.1 b.1)
    (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left 2 (bd a.2 b.2)))
  exact ⟨p,hp,by simpa only [eval_pow,eval_add,eval_mul,eval_X,eval_C] using ep⟩

theorem dir (h : Deg n f) (v : Pt) : Deg n (fun p => fderiv ℝ f p v) := by
  induction h with
  | const a => simpa using (const (0:ℝ))
  | fst => simpa [fderiv_fst] using (const v.1).mono (Nat.zero_le 1)
  | snd => simpa [fderiv_snd] using (const v.2).mono (Nat.zero_le 2)
  | add h k a b =>
    simp only [fderiv_fun_add (h.smooth.differentiable (by simp) _)
      (k.smooth.differentiable (by simp) _),add_apply]
    exact a.add b
  | @mul n m _ _ h k a b =>
    simp only [fderiv_fun_mul (h.smooth.differentiable (by simp) _)
      (k.smooth.differentiable (by simp) _),add_apply,smul_apply,smul_eq_mul]
    exact ((h.mul b).add (k.mul a)).mono (by omega)
  | mono _ e a => exact a.mono e

theorem r (h : Deg n f) : Deg n (dr f) := h.dir _
theorem x (h : Deg n f) : Deg n (dt f) := h.dir _

theorem scale (h : Deg n f) (c : ℝ) : Deg n (fun p => c*f p) :=
  ((const c).mul h).mono (by omega)

theorem neg (h : Deg n f) : Deg n (fun p => -f p) := by simpa using h.scale (-1)

theorem sub (h : Deg n f) (k : Deg m g) : Deg (max n m) (fun p => f p-g p) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem div (h : Deg n f) (c : ℝ) : Deg n (fun p => f p/c) := by
  simpa only [div_eq_mul_inv,mul_comm c⁻¹] using h.scale c⁻¹

theorem pow (h : Deg n f) (k : ℕ) : Deg (n*k) (fun p => f p^k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul h

theorem congr (h : Deg n f) (he : ∀ p, f p = g p) : Deg n g := funext he ▸ h

end Deg

open Submission.Lib.CliffordAngular.Spectral (cheb)
open Polynomial.Chebyshev

theorem recur (n : ℕ) (u : ℝ) : cheb (n+2) u = 2*u*cheb (n+1) u - cheb n u := by
  simp only [cheb,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,T_add_two,eval_sub,eval_mul,
    eval_ofNat,eval_X]

theorem deg_cheb (n : ℕ) : Deg n (fun p => cheb n (2*p.1-1)) := by
  have h : Deg 1 (fun p => 2*p.1-1) := (Deg.fst.scale 2).sub (Deg.const _)
  induction n using Nat.twoStepInduction with
  | zero => simpa [cheb] using Deg.const 1
  | one => simpa [cheb] using h
  | more i hi hj =>
    simp_rw [recur]
    exact (((h.scale 2).mul hj).sub hi).mono (by omega)

def homogeneous : ℕ → Pt → ℝ
  | 0,_ => 1
  | 1,p => 2*p.2-p.1^2
  | n+2,p => 2*(2*p.2-p.1^2) * homogeneous (n+1) p - p.1^4 * homogeneous n p

theorem hom_degree (n : ℕ) : Deg (2*n) (homogeneous n) := by
  have h : Deg 2 (fun p => 2*p.2-p.1^2) := (Deg.snd.scale 2).sub (Deg.fst.pow 2)
  induction n using Nat.twoStepInduction with
  | zero => exact Deg.const _
  | one => exact h
  | more i hi hj => exact (((h.scale 2).mul hj).sub ((Deg.fst.pow 4).mul hi)).mono (by omega)

theorem hom_formula (n : ℕ) (s x : ℝ) :
    homogeneous n (s,s^2*x) = s^(2*n) * cheb n (2*x-1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [homogeneous,cheb]
  | one => simp [homogeneous,cheb]; ring
  | more i hi hj =>
    rw [homogeneous,hi,hj,recur]
    ring

open Series

theorem rest_degree (l : List ℝ) (k : ℕ) :
    Deg (k+l.length) (fun p => rest k l p.1) := by
  induction l generalizing k with
  | nil => exact (Deg.const 0).mono (Nat.zero_le _)
  | cons a l ih =>
    simp only [rest,List.length_cons]
    exact ((((deg_cheb (k+1)).scale 2).mul (Deg.const a)).add (ih (k+1))).mono (by omega)

theorem run_degree (l : List ℝ) :
    Deg (l.length-1) (fun p => run l p.1) :=
  ((Deg.const (l.headD 0)).add (rest_degree l.tail 0)).mono (by simp)

end Submission.Obl.Clifford__trialGrowth.Repair
