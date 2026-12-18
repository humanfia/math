import Submission.Lib.CliffordJetWindow.Arithmetic

/-! # Correctness of the one-dimensional Taylor models -/
open Submission.Lib.CliffordPacked
open Submission.Lib.CliffordAngular.Spectral (cheb)
open Polynomial.Chebyshev Finset
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordJetWindow

def wave (n : ℕ) (s : ℝ) := cheb n (2*s-1)
def series {n : ℕ} (c : Fin n → ℤ) (d : ℕ) (s : ℝ) :=
  ∑ j : Fin n, wave j.val s * ((c j : ℝ) / d)

def Dual.Rep (a : Dual) (u : Point) (f : ℝ → ℝ) (s : ℝ) : Prop :=
  a.v.Has u (f s) ∧ a.d.Has u (deriv f s) ∧ DifferentiableAt ℝ f s

variable {u : Point} {s x : ℝ} {a b c : Dual} {f g h : ℝ → ℝ} {t : M}

theorem unit_has (u : Point) : unit.Has u 1 := Model.one_has grid u
theorem nil_has (u : Point) : nilM.Has u 0 := Model.atom_has grid u (by simp)
theorem ratio_has (u : Point) (i : ℤ) {d : ℕ} (hd : 0 < d) :
    (ratio i d).Has u (i / (d:ℝ)) := by
  have he : (i.toNat:ℝ) - (-i).toNat = i := by
    exact_mod_cast (show (i.toNat:ℤ) - (-i).toNat = i by omega)
  simpa only [he] using! Model.frac_has grid u i.toNat (-i).toNat hd

theorem Dual.zero (u : Point) (s : ℝ) :
    (Dual.mk nilM nilM).Rep u (fun _ => 0) s :=
  ⟨nil_has u,by simpa only [(hasDerivAt_const s (0:ℝ)).deriv] using! nil_has u,
    differentiableAt_const _⟩

theorem Dual.Rep.plus (ha : a.Rep u f s) (hb : b.Rep u g s) :
    (a.plus b).Rep u (fun z => f z + g z) s := by
  have e := ha.2.2.hasDerivAt.fun_add hb.2.2.hasDerivAt
  exact ⟨ha.1.add hb.1, by rw [e.deriv]; exact ha.2.1.add hb.2.1, e.differentiableAt⟩

theorem Dual.Rep.byConst (ha : a.Rep u f s) (ht : t.Has u x) :
    (a.byConst t).Rep u (fun z => f z * x) s := by
  have e := ha.2.2.hasDerivAt.mul_const x
  exact ⟨ha.1.mul ht, by rw [e.deriv]; exact ha.2.1.mul ht, e.differentiableAt⟩

theorem Dual.Rep.combine (ha : a.Rep u f s) (hb : b.Rep u g s) (hc : c.Rep u h s) :
    (a.combine b c).Rep u (fun z => f z * g z * 2 - h z) s := by
  have e := ((ha.2.2.hasDerivAt.fun_mul hb.2.2.hasDerivAt).mul_const 2).fun_sub
    hc.2.2.hasDerivAt
  refine ⟨?_,?_,e.differentiableAt⟩
  · simpa only [Nat.cast_ofNat] using! (((ha.1.mul hb.1).times 2).sub hc.1)
  · rw [e.deriv]
    simpa only [Nat.cast_ofNat] using!
      ((((ha.2.1.mul hb.1).add (ha.1.mul hb.2.1)).times 2).sub hc.2.1)

theorem wave_double (n : ℕ) :
    wave n = fun z => wave (n-n/2) z * wave (n/2) z * 2 - wave (n%2) z := by
  funext z
  have h := congrArg (Polynomial.eval (2*z-1)) (T_mul_T ℝ (↑(n-n/2 : ℕ)) (↑(n/2 : ℕ)))
  rw [show (↑(n-n/2 : ℕ) : ℤ) + ↑(n/2 : ℕ) = n by omega,
      show (↑(n-n/2 : ℕ) : ℤ) - ↑(n/2 : ℕ) = ↑(n%2 : ℕ) by omega] at h
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_add] at h
  delta wave cheb
  linarith only [h]

theorem init_rep (ht : t.Has u s) {n : ℕ} (hn : n ≤ 1) :
    (atMostOne t n).Rep u (wave n) s := by
  interval_cases n
  · have h : wave 0 = fun _ => 1 := by funext x; simp [wave,cheb]
    rw [h]
    exact ⟨unit_has u,by rw [(hasDerivAt_const s (1:ℝ)).deriv]; exact nil_has u,
      differentiableAt_const _⟩
  · have h : wave 1 = fun z => 2*z-1 := by funext x; simp [wave,cheb]
    have hd := ((hasDerivAt_id' s).const_mul 2).sub_const 1
    rw [h]
    refine ⟨?_,?_,hd.differentiableAt⟩
    · simpa only [Nat.cast_ofNat] using! (ht.times_left 2).sub (unit_has u)
    · rw [hd.deriv]
      simpa only [atMostOne,init,ite_eq_right (show (1:ℕ) ≠ 0 by decide),Nat.cast_ofNat,one_mul,mul_one] using! (unit_has u).times 2

theorem basis_rep (ht : t.Has u s) {k n : ℕ} (hn : n ≤ k+1) :
    (basis t k n).Rep u (wave n) s := by
  induction k generalizing n with
  | zero => exact init_rep ht hn
  | succ k ih =>
    change (if n = k+2 then (basis t k (k+2-(k+2)/2)).combine (basis t k ((k+2)/2))
      (atMostOne t ((k+2)%2)) else basis t k n).Rep u (wave n) s
    split
    · subst n
      rw [wave_double (k+2)]
      exact (ih (by omega)).combine (ih (by omega)) (init_rep ht (by omega))
    · exact ih (by omega)

theorem accum_rep {A : ℕ → Dual} {F : ℕ → ℝ → ℝ}
    {n : ℕ} (hA : ∀ i < n, (A i).Rep u (F i) s) :
    (accumulate Dual.plus ⟨nilM,nilM⟩ A n).Rep u
      (fun z => ∑ i ∈ range n, F i z) s := by
  induction n with
  | zero =>
    simp only [range_zero,sum_empty]
    exact Dual.zero u s
  | succ n ih =>
    simp only [sum_range_succ]
    exact (ih (fun i hi => hA i (by omega))).plus (hA n (by omega))

theorem row_rep {n d : ℕ} [NeZero n] (C : Fin n → ℤ) (hn : n ≤ 36) (hd : 0 < d)
    (ht : t.Has u s) : (row C d t).Rep u (series C d) s := by
  let F := fun (i : ℕ) (z : ℝ) => wave i z * ((C (Fin.ofNat _ i) : ℝ) / d)
  have e : series C d = fun z => ∑ i ∈ range n, F i z := by
    funext z
    rw [← Fin.sum_univ_eq_sum_range (fun i => F i z)]
    simp only [series,F,Fin.ofNat_val_eq_self]
  rw [e]
  exact accum_rep (fun i hi => (basis_rep ht (by omega)).byConst (ratio_has u _ hd))

end Submission.Lib.CliffordJetWindow
