import Mathlib
namespace Submission.Obl.Mazur__x1_13_rational_abscissas
noncomputable section
open Polynomial
private abbrev Poly := Polynomial ℚ
/-- The coefficients of the thirteen reduced binary quadratic forms in the cycle.
The cross coefficient has degree three, and the two outer coefficients have
degree at most two. -/
private def leftCoeff : Fin 13 → Poly :=
  ![1, X*(X+1), X+1, X, (X+1)^2, X^2, X*(X+1), X*(X+1), X^2,
    (X+1)^2, X, X+1, X*(X+1)]
private def crossCoeff (i : Fin 13) : Poly :=
  X^3 + X^2 + (![1,1,-1,1,-1,-2*X-1,2*X+1,-2*X-1,2*X+1,-2*X-1,-1,1,-1] :
    Fin 13 → Poly) i
private def sign : Fin 13 → ℚ :=
  ![-1,-1,-1,-1,-1,1,-1,1,-1,-1,-1,-1,-1]
private def quotient : Fin 13 → Poly :=
  ![X^3+X^2+1, X, X^2, X^2+X, X-1, X+1, X, X, X+1, X-1, X^2+X, X^2, X]
private def rightCoeff (i : Fin 13) : Poly := C (sign (i-1)) * leftCoeff (i-1)
private def form (i : Fin 13) (u v : Poly) : Poly :=
  leftCoeff i * u^2 + crossCoeff i * u*v + rightCoeff i * v^2
private theorem sign_ne (i : Fin 13) : sign i ≠ 0 := by fin_cases i <;> decide
private theorem step_form (i : Fin 13) (u v : Poly) :
    form (i+1) (C (sign i)*v) (-(u + quotient i*v)) = C (sign i) * form i u v := by
  fin_cases i <;> norm_num [form,leftCoeff,crossCoeff,rightCoeff,sign,quotient,Fin.reduceFinMk]
    <;> ring
private theorem reverse_form (i : Fin 13) (u v : Poly) :
    form (1-i) v (C (sign (i-1))*u) = C (sign (i-1)) * form i u v := by
  fin_cases i <;> norm_num [form,leftCoeff,crossCoeff,rightCoeff,sign,Fin.reduceFinMk]
    <;> ring
private theorem left_small (i : Fin 13) : (leftCoeff i).natDegree ≤ 2 := by
  fin_cases i <;> norm_num [leftCoeff] <;> compute_degree
private theorem right_small (i : Fin 13) : (rightCoeff i).natDegree ≤ 2 := by
  simpa [rightCoeff,natDegree_C_mul (sign_ne _)] using left_small (i-1)
private theorem cross_degree (i : Fin 13) : (crossCoeff i).natDegree = 3 := by
  fin_cases i <;> norm_num [crossCoeff] <;> compute_degree!
private theorem quotient_cancels (i : Fin 13) :
    (crossCoeff i-leftCoeff i * quotient i).natDegree ≤ 2 := by
  fin_cases i <;> norm_num [crossCoeff,leftCoeff,quotient] <;> ring_nf <;> compute_degree!
/-- For a represented linear polynomial and a larger first coordinate, the
continued-fraction step cancels its leading term. -/
private theorem shorter {i : Fin 13} {u v : Poly} (hu : u ≠ 0) (hv : v ≠ 0)
    (hsize : v.natDegree ≤ u.natDegree) (hnorm : (form i u v).natDegree ≤ 1) :
    v.natDegree < u.natDegree ∧ (u+quotient i*v).natDegree < u.natDegree := by
  let q := leftCoeff i
  let p := crossCoeff i
  let r := rightCoeff i
  have hq : q ≠ 0 := by
    fin_cases i <;> norm_num [q,leftCoeff] <;> apply_rules [mul_ne_zero, X_ne_zero,
      X_add_C_ne_zero, pow_ne_zero]
  have hp : p ≠ 0 := fun h => by simpa [p,h] using cross_degree i
  have hm : (p*u*v).natDegree = 3 + u.natDegree + v.natDegree := by
    rw [natDegree_mul (mul_ne_zero hp hu) hv, natDegree_mul hp hu, cross_degree]
  have hrest : (form i u v - r*v^2).natDegree ≤ 2 + u.natDegree + v.natDegree := by
    refine (natDegree_sub_le _ _).trans (max_le (by omega) ?_)
    apply natDegree_mul_le.trans
    rw [natDegree_pow]
    have := right_small i
    change r.natDegree ≤ 2 at this
    omega
  have hqu : (q*u^2).natDegree = 3 + u.natDegree + v.natDegree := by
    rw [show q*u^2 = -(p*u*v) + (form i u v - r*v^2) by unfold form; dsimp [p,q,r]; ring]
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_neg, hm]
    rw [natDegree_neg, hm]
    omega
  rw [natDegree_mul hq (pow_ne_zero _ hu),natDegree_pow] at hqu
  have hsmall : q.natDegree ≤ 2 := left_small i
  have hlt : v.natDegree < u.natDegree := by omega
  refine ⟨hlt,?_⟩
  by_cases hz : u+quotient i*v = 0
  · rw [hz,natDegree_zero]; omega
  have hbound : (q*u*(u+quotient i*v)).natDegree ≤ 2+u.natDegree+v.natDegree := by
    rw [show q*u*(u+quotient i*v) = (form i u v - r*v^2) - (p - q*quotient i)*u*v by
      unfold form; dsimp [q,p,r]; ring]
    refine (natDegree_sub_le _ _).trans (max_le hrest ?_)
    apply natDegree_mul_le.trans
    apply Nat.add_le_add_right
    apply natDegree_mul_le.trans
    exact Nat.add_le_add_right (quotient_cancels i) _
  rw [natDegree_mul (mul_ne_zero hq hu) hz,natDegree_mul hq hu] at hbound
  omega
private theorem left_eval_ne (i : Fin 13) {x : ℚ} (h0 : x ≠ 0) (h1 : x ≠ -1) :
    (leftCoeff i).eval x ≠ 0 := by
  have h : x+1 ≠ 0 := by intro h; apply h1; linarith
  fin_cases i <;> simp [leftCoeff,h0,h]
private theorem no_square_factor {q u : Poly} {c x : ℚ} (hc : c ≠ 0)
    (hq : q.eval x ≠ 0) (he : q*u^2 = C c * (X-C x)) : False := by
  have he₀ := congrArg (eval x) he
  have hu : u.eval x = 0 := by simpa [hq] using he₀
  have he₁ := congrArg (fun f : Poly => (derivative f).eval x) he
  simp [derivative_mul,derivative_pow,hu] at he₁
  exact hc he₁.symm
private theorem ordered_descent (i : Fin 13) {u v : Poly} {x c : ℚ}
    (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hsize : v.natDegree ≤ u.natDegree)
    (he : form i u v = C c*(X-C x)) :
    ∃ (j : Fin 13) (a b : Poly) (d : ℚ), d ≠ 0 ∧ form j a b = C d*(X-C x) ∧
      max a.natDegree b.natDegree < max u.natDegree v.natDegree := by
  have h : (form i u v).natDegree ≤ 1 := by
    rw [he, natDegree_C_mul hc,natDegree_X_sub_C]
  obtain ⟨hv',hu'⟩ := shorter hu hv hsize h
  refine ⟨i+1,C (sign i)*v,-(u+quotient i*v),sign i*c,mul_ne_zero (sign_ne i) hc,?_,?_⟩
  · rw [step_form,he,map_mul,mul_assoc]
  · rw [natDegree_C_mul (sign_ne i),natDegree_neg,max_eq_left hsize]
    exact max_lt hv' hu'
private theorem form_linear_root {x c : ℚ} (i : Fin 13) (u v : Poly) (hc : c ≠ 0)
    (he : form i u v = C c * (X - C x)) : x = 0 ∨ x = -1 := by
  by_contra! hx
  let S (n : ℕ) := ∃ (j : Fin 13) (a b : Poly) (d : ℚ), d ≠ 0 ∧
    form j a b = C d*(X-C x) ∧ max a.natDegree b.natDegree = n
  have hex : ∃ n, S n := ⟨_,i,u,v,c,hc,he,rfl⟩
  classical
  obtain ⟨j,a,b,d,hd,hrep,hmin⟩ := Nat.find_spec hex
  have hq := left_eval_ne j hx.1 hx.2
  have hr : (rightCoeff j).eval x ≠ 0 := by
    simpa [rightCoeff] using mul_ne_zero (sign_ne (j-1)) (left_eval_ne (j-1) hx.1 hx.2)
  have ha : a ≠ 0 := by
    rintro rfl
    exact no_square_factor hd hr (by simpa [form] using hrep)
  have hb : b ≠ 0 := by
    rintro rfl
    exact no_square_factor hd hq (by simpa [form] using hrep)
  have impossible {j' : Fin 13} {a' b' : Poly} {d' : ℚ} (hd' : d' ≠ 0)
      (hrep' : form j' a' b' = C d'*(X-C x))
      (hlt : max a'.natDegree b'.natDegree < max a.natDegree b.natDegree) : False :=
    Nat.find_min hex (hmin ▸ hlt) ⟨j',a',b',d',hd',hrep',rfl⟩
  by_cases hord : b.natDegree ≤ a.natDegree
  · obtain ⟨_,_,_,_,h₁,h₂,h₃⟩ := ordered_descent _ hd ha hb hord hrep
    exact impossible h₁ h₂ h₃
  · let e := sign (j-1)
    have he' : e ≠ 0 := sign_ne _
    have hrep' : form (1-j) b (C e*a) = C (e*d)*(X-C x) := by
      rw [reverse_form,hrep,map_mul,mul_assoc]
    have hord' : (C e*a).natDegree ≤ b.natDegree := by
      rw [natDegree_C_mul he']; omega
    obtain ⟨_,_,_,_,h₁,h₂,h₃⟩ := ordered_descent _ (mul_ne_zero he' hd) hb
      (mul_ne_zero (C_ne_zero.mpr he') ha) hord' hrep'
    exact impossible h₁ h₂ (by simpa only [natDegree_C_mul he',max_comm] using h₃)
/-- The only linear polynomial norms on the affine sextic have root 0 or −1. -/
theorem linear_norm_root (x c : ℚ) (a b : Polynomial ℚ) (hc : c ≠ 0)
    (h : a^2 - (X^6+2*X^5+X^4+2*X^3+6*X^2+4*X+1)*b^2 = C c * (X - C x)) :
    x = 0 ∨ x = -1 := by
  apply form_linear_root 0 (a-(X^3+X^2+1)*b) (2*b) hc
  rw [← h]
  norm_num [form,leftCoeff,crossCoeff,rightCoeff,sign,Fin.reduceFinMk]
  ring
end
end Submission.Obl.Mazur__x1_13_rational_abscissas
