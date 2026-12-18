import Submission.Lib.CliffordRanges.Box
import Submission.Lib.CliffordWindow

/-! # Horner evaluation after translation to the center of an interval -/

open Submission.Lib.CliffordAngular.Spectral
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordRanges.Shift

def Covers (c : ℝ) : List Box → (ℝ → ℝ) → Prop
  | [], f => ∀ t, f t = 0
  | a::l, f => ∃ x g, a.Has x ∧ Covers c l g ∧ ∀ t, f t = x + (t-c) * g t

def plus : List Box → List Box → List Box
  | [], m => m
  | u::l, [] => u::l
  | u::l, v::m => (u.add v)::(plus l m)

def scale (k : ℤ) (l : List Box) := l.map (·.ztimes k)
def shift (a : Box) (l : List Box) :=
  plus (l.map (a.central.mul ·)) (Box.zero::l)

variable {c : ℝ} {l m : List Box} {f g : ℝ → ℝ}

theorem Covers.plus (h : Covers c l f) (k : Covers c m g) :
    Covers c (plus l m) (fun t => f t + g t) := by
  induction l generalizing m f g with
  | nil =>
    rw [Covers] at h
    simpa only [h, zero_add, Shift.plus] using k
  | cons u l ih =>
    cases m with
    | nil =>
      rw [Covers] at k
      simpa only [k,add_zero,Shift.plus] using h
    | cons v m =>
      rw [Covers] at h k
      obtain ⟨x,a,hx,ha,hfa⟩ := h
      obtain ⟨y,b,hy,hb,hgb⟩ := k
      rw [Shift.plus,Covers]
      exact ⟨x+y, _, hx.add hy, ih ha hb, fun t => by rw [hfa,hgb]; ring⟩

theorem Covers.scale (h : Covers c l f) (k : ℤ) :
    Covers c (scale k l) (fun t => f t * k) := by
  induction l generalizing f with
  | nil => simp [Covers] at h; simp [Shift.scale,Covers,h]
  | cons u l ih =>
    rw [Covers] at h
    obtain ⟨x,a,hx,ha,hfa⟩ := h
    rw [Shift.scale,List.map_cons,Covers]
    exact ⟨x*k,_, hx.ztimes k,ih ha, fun t => by rw [hfa]; ring⟩

theorem Covers.smul (h : Covers c l f) {a : Box} {x : ℝ} (hx : a.Has x) :
    Covers c (l.map (a.mul ·)) (fun t => x * f t) := by
  induction l generalizing f with
  | nil => simp [Covers] at h; simp [Covers,h]
  | cons u l ih =>
    rw [Covers] at h
    obtain ⟨y,b,hy,hb,hfb⟩ := h
    rw [List.map_cons,Covers]
    exact ⟨x*y,_,hx.mul hy,ih hb,fun t => by rw [hfb]; ring⟩

theorem Covers.shift {a : Box} (h : Covers a.mid l f) :
    Covers a.mid (shift a l) (fun t => t * f t) := by
  have hd : Covers a.mid (Box.zero::l) (fun t => (t-a.mid)*f t) := by
    rw [Covers]
    exact ⟨0,f,Box.zero_has,h,fun _ => (zero_add _).symm⟩
  have he := (h.smul a.central_has).plus hd
  rw [show (fun t => t*f t) = (fun t => a.mid*f t + (t-a.mid)*f t) by funext; ring]
  exact he

def rows (a : Box) : ℕ → List Box × List Box
  | 0 => ([Box.one], shift a [Box.one])
  | n+1 => let u := rows a n
           (u.2,plus (scale 2 (shift a u.2)) (scale (-1) u.1))

def chebRow (a : Box) (n : ℕ) := (rows a n).1

theorem chebRow_spec (a : Box) (n : ℕ) : Covers a.mid (chebRow a n) (cheb n) := by
  have one : Covers a.mid [Box.one] (fun _ => 1) := by
    rw [Covers]
    exact ⟨1, fun _ => 0, Box.one_has, by simp [Covers], by simp⟩
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [show cheb 0 = fun _ => 1 by funext; simp [cheb]]
    exact one
  | one =>
    rw [show cheb 1 = fun t => t * 1 by funext; simp [cheb]]
    exact one.shift
  | more n ih0 ih1 =>
    change Covers a.mid (plus (scale 2 (shift a (chebRow a (n+1))))
      (scale (-1) (chebRow a n))) _
    convert (ih1.shift.scale 2).plus (ih0.scale (-1)) using 1
    funext t
    delta cheb
    push_cast
    rw [Polynomial.Chebyshev.T_add_two]
    simp
    ring

/-- Simultaneous evaluation of the polynomial and its derivative. -/
def eval (x : Box) : List Box → Box × Box
  | [] => (Box.zero, Box.zero)
  | a::l =>
    let z := eval x l
    (a.add (x.mul z.1), z.1.add (x.mul z.2))

theorem Covers.eval {x : Box} {t : ℝ} (h : Covers c l f) (ht : x.Has (t-c)) :
    (eval x l).1.Has (f t) ∧ (eval x l).2.Has (deriv f t) ∧ DifferentiableAt ℝ f t := by
  induction l generalizing f with
  | nil =>
    rw [Covers] at h
    rw [show f = fun _ => 0 from funext h, Shift.eval,deriv_const]
    exact ⟨Box.zero_has,Box.zero_has,differentiableAt_const _⟩
  | cons u l ih =>
    rw [Covers] at h
    obtain ⟨y,b,hy,hb,hfb⟩ := h
    obtain ⟨v,d,e⟩ := ih hb
    have hd : HasDerivAt f (b t + (t-c) * deriv b t) t := by
      rw [show f = fun w => y + (w-c) * b w from funext hfb]
      simpa only [one_mul] using
        (((hasDerivAt_id' t).sub_const c).fun_mul e.hasDerivAt).const_add y
    rw [Shift.eval,hfb,hd.deriv]
    exact ⟨hy.add (ht.mul v),v.add (ht.mul d),hd.differentiableAt⟩

theorem double (n : ℕ) (t : ℝ) : cheb (n*2) t = cheb n (2*t^2-1) := by
  delta cheb
  push_cast
  rw [Polynomial.Chebyshev.T_mul, Polynomial.eval_comp, Polynomial.Chebyshev.T_two]
  simp

def combine : (n : ℕ) → (Fin n → List Box) → List Box
  | 0, _ => []
  | n+1, p => plus (p 0) (combine n fun i => p i.succ)

theorem combine_spec {n : ℕ} {p : Fin n → List Box} {F : Fin n → ℝ → ℝ}
    (h : ∀ i, Covers c (p i) (F i)) :
    Covers c (combine n p) (fun t => ∑ i, F i t) := by
  induction n with
  | zero => simp [combine,Covers]
  | succ n ih =>
    simp only [combine, Fin.sum_univ_succ]
    exact (h 0).plus (ih (p := fun i => p i.succ) (F := fun i => F i.succ)
      (fun i => h i.succ))

end Submission.Lib.CliffordRanges.Shift
