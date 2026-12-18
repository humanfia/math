-- Adapted from LOT o073, x0186 commit 87a7bdf, Clifford__triangleSliceOuter/Taylor/Columns.lean
import Submission.Obl.Clifford__triangleSliceInner.Taylor.Domain

/-! # Evaluation of the angular fields

Compute the coefficients at a fixed radial band first. The angular
subintervals can then reuse these values in the kernel. The second
Horner recurrence evaluates the first derivative at the same time.
-/
open Submission.Lib.CliffordPacked
open Submission.Obl.Clifford__triangleSliceInner.Road.Poly
set_option autoImplicit false
namespace Submission.Obl.Clifford__triangleSliceInner.Taylor

def dropColumn (f : Road.Grid) : Road.Grid :=
  ⟨f.u.tail, f.v.tail, f.w.tail, f.x.tail, f.y.tail⟩

def columns (f : Road.Grid) : ℕ :=
  max f.u.length (max f.v.length (max f.w.length (max f.x.length f.y.length)))

def atX (f : Road.Grid) (X : M) : M :=
  let term := fun p : Coeff => rat (p.headD 0) 100000000
  (term f.u).add (X.mul ((term f.v).add (X.mul ((term f.w).add
    (X.mul ((term f.x).add (X.mul (term f.y))))))))

noncomputable def atXVal (f : Road.Grid) (x : ℝ) : ℝ :=
  let term := fun p : Coeff => ((p.headD 0 : ℤ) : ℝ) / 100000000
  term f.u + x*(term f.v + x*(term f.w + x*(term f.x + x*term f.y)))

def prepare (X : M) : ℕ → Road.Grid → List M
  | 0, _ => []
  | n+1, f => atX f X :: prepare X n (dropColumn f)

def horner (Z : M) : List M → M × M
  | [] => (nat 0, nat 0)
  | c::l =>
    let h := horner Z l
    (c.add (Z.mul h.1), h.1.add (Z.mul h.2))

def finish (z : M) (h : M × M) : M × M := (h.1, h.2.mul (z.times 4))

def column (f : Road.Grid) (X z : M) : M × M :=
  finish z (horner (((sq z).times 2).sub (Model.one grid)) (prepare X (columns f) f))

attribute [local irreducible] Model.Has Model.mul Model.add Model.neg Model.sub Model.times Model.one Model.atom Model.frac nat rat sq

private theorem eval_split (p : Coeff) (t : ℝ) :
    eval t p = (p.headD 0 : ℤ) + t * eval t p.tail := by
  cases p <;> simp [eval]

theorem val_split (f : Road.Grid) (x t : ℝ) :
    f.val x t / 100000000 = atXVal f x + t * ((dropColumn f).val x t / 100000000) := by
  unfold Road.Grid.val
  rw [eval_split f.u,eval_split f.v,eval_split f.w,eval_split f.x,eval_split f.y]
  dsimp only [dropColumn,atXVal]
  ring

theorem atX_has (f : Road.Grid) {P : Point} {X : M} {x : ℝ} (hx : X.Has P x) :
    (atX f X).Has P (atXVal f x) := by
  have h (p : Coeff) : (rat (p.headD 0) 100000000).Has P ((p.headD 0 : ℤ) / (100000000 : ℝ)) := by
    simpa only [Nat.cast_ofNat] using rat_has P (p.headD 0) (show 0 < 100000000 by decide)
  exact (h f.u).add (hx.mul ((h f.v).add (hx.mul ((h f.w).add
    (hx.mul ((h f.x).add (hx.mul (h f.y))))))))

theorem horner_has {P : Point} {x t : ℝ} {X Z : M} (hx : X.Has P x) (ht : Z.Has P t)
    (f : Road.Grid) (n : ℕ) (hn : columns f ≤ n) :
    let H := horner Z (prepare X n f)
    H.1.Has P (f.val x t / 100000000) ∧
      ∃ d : ℝ, H.2.Has P d ∧ HasDerivAt (fun y => f.val x y / 100000000) d t := by
  induction n generalizing f with
  | zero =>
    simp only [columns,max_le_iff,Nat.le_zero,List.length_eq_zero_iff] at hn
    obtain ⟨hu,hv,hw,ha,hb⟩ := hn
    have h0 : (nat 0).Has P 0 := by simpa using nat_has P 0
    simp only [prepare,horner,Road.Grid.val,hu,hv,hw,ha,hb,eval,mul_zero,add_zero,zero_div]
    exact ⟨h0,0,h0,hasDerivAt_const t 0⟩
  | succ n ih =>
    have hn' : columns (dropColumn f) ≤ n := by
      simp only [columns,max_le_iff,dropColumn,List.length_tail] at hn ⊢
      omega
    obtain ⟨hv,d,hd,he⟩ := ih (dropColumn f) hn'
    rw [prepare,horner]
    refine ⟨?_,_,hv.add (ht.mul hd),?_⟩
    · rw [val_split]
      exact (atX_has f hx).add (ht.mul hv)
    · rw [show (fun y => f.val x y / 100000000) = (fun y => atXVal f x + y*((dropColumn f).val x y / 100000000)) from funext (val_split f x)]
      simpa only [one_mul] using ((hasDerivAt_id' t).fun_mul he).const_add (atXVal f x)

attribute [local irreducible] prepare horner columns dropColumn

private theorem change_arg (F : ℝ → ℝ) {t d : ℝ}
    (he : HasDerivAt F d (2*t^2-1)) :
    deriv (fun y => F (2*y^2-1)) t = d*(4*t) := by
  have h : HasDerivAt (fun y : ℝ => 2*y^2-1) (4*t) t := by
    convert ((((hasDerivAt_id' t).fun_pow 2).const_mul 2).sub_const 1) using 1
    norm_num
    ring
  exact (he.comp_of_eq t h rfl).deriv


theorem finish_has (F : ℝ → ℝ) {P : Point} {t : ℝ} {z : M}
    (hz : z.Has P t) {H : M × M} (h : H.1.Has P (F (2*t^2-1)) ∧
      ∃ d : ℝ, H.2.Has P d ∧ HasDerivAt F d (2*t^2-1)) :
    H.1.Has P (F (2*t^2-1)) ∧
    (H.2.mul (z.times 4)).Has P (deriv (fun y => F (2*y^2-1)) t) := by
  obtain ⟨hv,d,hd,he⟩ := h
  rw [change_arg F (t := t) he]
  exact ⟨hv, hd.mul (show (z.times 4).Has P (4*t) by
    simpa only [Nat.cast_ofNat] using hz.times_left 4)⟩

private theorem bundle {P : Point} {x y : ℝ} {v d : M} {h : M × M}
    (hv : v.Has P x ∧ d.Has P y) (he : h = (v,d)) :
    h.1.Has P x ∧ h.2.Has P y := by
  rw [he]; exact hv

theorem column_has (f : Road.Grid) {P : Point} {x t : ℝ} {X z : M}
    (hx : X.Has P x) (hz : z.Has P t) :
    (column f X z).1.Has P (f.atZ x t) ∧
    (column f X z).2.Has P (deriv (f.atZ x) t) := by
  have hZ : (((sq z).times 2).sub (Model.one grid)).Has P (2*t^2-1) := by
    simpa only [Nat.cast_ofNat] using ((sq_has hz).times_left 2).sub (Model.one_has grid P)
  unfold Road.Grid.atZ
  exact bundle (finish_has (fun y => f.val x y / 100000000) hz (horner_has hx hZ f (columns f) le_rfl)) rfl

end Submission.Obl.Clifford__triangleSliceInner.Taylor
