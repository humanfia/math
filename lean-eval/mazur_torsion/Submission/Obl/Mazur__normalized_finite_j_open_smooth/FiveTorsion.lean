import Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveMap
import Submission.Obl.Mazur__five_dvd_j_den_of_large_prime_point.Coordinates
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveMap
open Submission.Obl.Mazur__five_dvd_j_den_of_large_prime_point Polynomial
/-- The duplication law and the addition laws for (2P,P) and (3P,2P)
give the polynomial formula for the abscissa of 5P. -/
theorem mul_five_formula {R : Type*} [CommRing R] {a b x y t l : R}
    (h₂ : 4*(x^3+a*x+b)*y = (x^2-a)^2-8*b*x)
    (h₃ : (y-x)^2*(t+x) = 2*(y+x)*(y*x+a)+4*b)
    (h₅ : (t-y)^2*(l+x) = 2*(t+y)*(t*y+a)+4*b) :
    num a b x 1 = l * den a b x 1 := by
  let g := cubic a b x 1
  let e := tangent a x 1
  let u := three a b x 1
  let v := four a b x 1
  let w := five a b x 1
  let d := y-x
  let f := t-x
  have hu : u = 12*x*g-e^2 := rfl
  have hv : v = 2*(e*u-8*g^2) := rfl
  have hw : w = 16*g^2*v-u^3 := rfl
  have hd : 4*g*d = -u := by
    rw [hu]
    dsimp [g,e,d,cubic,tangent]
    linear_combination h₂
  have hdf : d^2*f = 4*g+2*e*d := by
    dsimp [g,e,d,f,cubic,tangent]
    linear_combination h₃
  have hf : u^2*f = -4*g*v := by
    calc
      u^2*f = (4*g)^2*(d^2*f) := by
        rw [show (4*g)^2*(d^2*f) = (4*g*d)^2*f by ring, hd]
        ring
      _ = -4*g*v := by rw [hdf, hv]; linear_combination 8*g*e*hd
  have hdiff : 4*g*u^2*(f-d) = -w := by
    rw [hw]
    linear_combination 4*g*hf - u^2*hd
  have hl : (f-d)^2*(l-x) = f*(3*d^2+2*e+12*x*d+2*d*f) := by
    dsimp [d,f,e,tangent]
    linear_combination h₅ - h₃
  have hs : 16*g^2*u*(3*d^2+2*e+12*x*d+2*d*f) = w-v^2 := by
    calc
      _ = 3*u^3+32*e*g^2*u-48*g*x*u^2+32*g^2*v := by
        linear_combination (3*u*(4*g*d-u)+48*g*x*u+8*g*u*f)*hd - 8*g*hf
      _ = w-v^2 := by
        rw [hw, hv]
        linear_combination 4*u^2*hu
  have heq : w^2*(l-x) = (w-v^2)*(u*(-4*g*v)) := by
    calc
      w^2*(l-x) = (4*g*u^2)^2*((f-d)^2*(l-x)) := by
        rw [show (4*g*u^2)^2*((f-d)^2*(l-x)) = (4*g*u^2*(f-d))^2*(l-x) by ring, hdiff]
        ring
      _ = (16*g^2*u*(3*d^2+2*e+12*x*d+2*d*f))*(u*(u^2*f)) := by rw [hl]; ring
      _ = _ := by rw [hs,hf]
  change x*w^2 - 4*g*u*v*(w-v^2) = l*(1*w^2)
  linear_combination -heq
variable {G R : Type*} [AddCommGroup G] [CommRing R] {a b : R} {x : G → R}
theorem num_eq_abscissa_mul_den (h : AbscissaRelations a b x) {P : G}
    (hP : 5 < addOrderOf P) : num a b (x P) 1 = x (5 • P) * den a b (x P) 1 := by
  have hn (i : ℕ) (hi : 0 < i) (hi' : i ≤ 5) : i • P ≠ 0 :=
    nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  have h1 : P ≠ 0 := by simpa using hn 1 (by decide) (by decide)
  have h2 := hn 2 (by decide) (by decide)
  have h3 := hn 3 (by decide) (by decide)
  have h5 := hn 5 (by decide) (by decide)
  have hd := h.double P h1 (by simpa [two_nsmul] using h2)
  have h₃ := (h.neighbors (2 • P) P h2 h1 (by simpa [two_nsmul] using h1)
    (by convert h3 using 1; abel)).1
  have h₅ := (h.neighbors (3 • P) (2 • P) h3 h2 (by convert h1 using 1; abel)
    (by convert h5 using 1; abel)).1
  rw [show P+P = 2 • P by abel] at hd
  rw [show 2 • P + P = 3 • P by abel, show 2 • P-P = P by abel] at h₃
  rw [show 3 • P + 2 • P = 5 • P by abel, show 3 • P-2 • P = P by abel] at h₅
  exact mul_five_formula hd h₃ h₅
/-- The homogeneous iterates compute the abscissa of the corresponding multiple. -/
theorem eval_orbit_torsion (h : AbscissaRelations a b x) {P : G} {p : ℕ} (hp : p.Prime)
    (hp5 : 5 < p) (hP : addOrderOf P = p) (n : ℕ) :
    (orbit a b n).1.eval (x P) = x ((5^n : ℕ) • P) * (orbit a b n).2.eval (x P) := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    let t := (orbit a b n).2.eval (x P)
    let Q := (5^n : ℕ) • P
    have hc : p.Coprime 5 := hp.coprime_iff_not_dvd.mpr (fun hh => by
      have := Nat.le_of_dvd (by decide : 0 < 5) hh
      omega)
    have ho : addOrderOf Q = p := by
      rw [show Q = (5^n : ℕ) • P from rfl, addOrderOf_nsmul' _ (by positivity), hP,
        (hc.pow_right n).gcd_eq_one, Nat.div_one]
    have hN := (homogeneous_pair a b (x Q) 1 t).1
    have hD := (homogeneous_pair a b (x Q) 1 t).2
    have hq : (5^(n+1) : ℕ) • P = 5 • Q := by rw [pow_succ,mul_nsmul]
    have hr := num_eq_abscissa_mul_den h (P := Q) (ho ▸ hp5)
    change (evalRingHom (x P)) (num _ _ _ _) = _ * (evalRingHom (x P)) (den _ _ _ _)
    simp only [map_num,map_den,coe_evalRingHom,eval_C,ih,hq]
    change num a b (x Q*t) t = x (5 • Q) * den a b (x Q*t) t
    simp only [mul_one] at hN hD
    rw [mul_comm (x Q) t, hN,hD,hr]
    ring
/-- Fermat's theorem makes every prime-order abscissa a periodic point. -/
theorem isRoot_of_prime_torsion (h : AbscissaRelations a b x) {P : G} {p : ℕ}
    (hp : p.Prime) (hp5 : 5 < p) (hP : addOrderOf P = p) :
    (periodicPolynomial a b (p-1)).IsRoot (x P) := by
  have hc : p.Coprime 5 := hp.coprime_iff_not_dvd.mpr (fun hh => by
    have := Nat.le_of_dvd (by decide : 0 < 5) hh
    omega)
  have hm : (5^(p-1) : ℕ) • P = P := by
    calc
      _ = 1 • P := nsmul_eq_nsmul_iff_modEq.mpr (by
        rw [hP, ← Nat.totient_prime hp]
        exact Nat.ModEq.pow_totient hc.symm)
      _ = P := one_nsmul P
  simp [Polynomial.IsRoot, periodicPolynomial, eval_orbit_torsion h hp hp5 hP, hm]
end Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveMap
