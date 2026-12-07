import Mathlib
noncomputable section
namespace Submission.Lib.LevelEighteenQuotient
open Polynomial
private theorem no_rational_cubic_root (r : ℚ) : r^3-3*r+1 ≠ 0 := by
  intro h
  let f : ℤ[X] := X^3-3*X+1
  obtain ⟨k,ek,_⟩ := exists_integer_of_is_root_of_monic (p := f) (r := r)
    (by dsimp [f]; monicity!) (by simpa [f, map_ofNat] using h)
  change r = (k : ℚ) at ek
  rw [ek] at h
  have hi : k^3-3*k+1 = 0 := by exact_mod_cast h
  have he : (k : ZMod 2)^3-3*k+1 = 0 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 2) hi
  exact (by decide : ∀ t : ZMod 2, t^3-3*t+1 ≠ 0) _ he
private theorem no_rational_quartic_root (r : ℚ) : r^4-6*r^3-15*r^2-13*r-3 ≠ 0 := by
  intro h
  let f : ℤ[X] := X^4-6*X^3-15*X^2-13*X-3
  obtain ⟨k,ek,_⟩ := exists_integer_of_is_root_of_monic (p := f) (r := r)
    (by dsimp [f]; monicity!) (by simpa [f, map_ofNat] using h)
  change r = (k : ℚ) at ek
  rw [ek] at h
  have hi : k^4-6*k^3-15*k^2-13*k-3 = 0 := by exact_mod_cast h
  have he : (k : ZMod 5)^4-6*k^3-15*k^2-13*k-3 = 0 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 5) hi
  exact (by decide : ∀ t : ZMod 5, t^4-6*t^3-15*t^2-13*t-3 ≠ 0) _ he
def cubic : ℚ[X] := X^3-3*X+1
theorem cubic_irreducible : Irreducible cubic := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show cubic.natDegree = 3 by dsimp [cubic]; compute_degree!]
    decide
  · intro x
    simpa [cubic, Polynomial.IsRoot] using no_rational_cubic_root x
scoped instance : Fact (Irreducible cubic) := ⟨cubic_irreducible⟩
abbrev CubicField := AdjoinRoot cubic
variable {K : Type*} [Field K] [CharZero K] {z : K}
private theorem coefficients_eq_zero (hz : z^3-3*z+1=0) (a b c : ℚ)
    (h : (a : K)+b*z+c*z^2=0) : a=0 ∧ b=0 ∧ c=0 := by
  let f : ℚ[X] := C a + C b * X + C c * X^2
  have hmin := minpoly.eq_of_irreducible_of_monic (x := z) cubic_irreducible
    (by simpa [cubic, map_ofNat] using hz) (by dsimp [cubic]; monicity!)
  have hd := minpoly.dvd ℚ z (p := f) (by simpa [f, map_ofNat] using h)
  rw [← hmin] at hd
  have hf : f = 0 := by
    by_contra hh
    have := Polynomial.natDegree_le_of_dvd hd hh
    have : f.natDegree ≤ 2 := by dsimp [f]; compute_degree
    have : cubic.natDegree = 3 := by dsimp [cubic]; compute_degree!
    omega
  have ce (i : ℕ) := congrArg (fun p : ℚ[X] => p.coeff i) hf
  exact ⟨by simpa [f,coeff_C_mul,coeff_X] using ce 0,
    by simpa [f,coeff_C_mul,coeff_X] using ce 1,
    by simpa [f,coeff_C_mul,coeff_X] using ce 2⟩
/-- If the indicated elliptic curve over the cyclic cubic field has only
its cuspidal abscissas, the sextic has only its two rational affine
abscissas. The polynomial test lists the three orbits under cubic conjugation. -/
theorem level18_of_cubic_abscissas (hz : z^3-3*z+1=0)
    (hell : ∀ X Y : K, Y^2+(3*X-2)*Y=X^3 →
      X=0 ∨ X^3-18*X^2+24*X-8=0 ∨ X^3-12*X-8=0 ∨ X^3-3*X+1=0)
    (x y : ℚ) (he : y^2=x^6+2*x^5+5*x^4+10*x^3+10*x^2+4*x+1) :
    x=0 ∨ x = -1 := by
  let L := z*x+z^2+z-2
  let D := x^2+x+1
  have hD : 0 < D := by dsimp [D]; nlinarith [sq_nonneg (2*x+1)]
  have hL : L ≠ 0 := by
    intro h
    have h' : ((-2 : ℚ) : K) + ((x+1 : ℚ) : K)*z + ((1 : ℚ) : K)*z^2 = 0 := by
      dsimp only [L] at h
      push_cast
      linear_combination h
    exact one_ne_zero (coefficients_eq_zero hz _ _ _ h').2.2
  let T := (D : K)/L^2
  let V := 3*(y : K)/L^3
  have eqn : V^2 = 8*T^3+9*T^2-6*T+1 := by
    have e : (y : K)^2=(x : K)^6+2*x^5+5*x^4+10*x^3+10*x^2+4*x+1 := by exact_mod_cast he
    clear hell
    dsimp only [T,V]
    field_simp [hL]
    dsimp only [D,L]
    push_cast
    rw [e]
    clear * - hz
    grind only
  rcases hell (2*T) (V-3*T+1) (by linear_combination eqn) with h | h | h | h
  · have : (D : K) ≠ 0 := by exact_mod_cast hD.ne'
    exact (mul_ne_zero (by norm_num) (div_ne_zero this (pow_ne_zero _ hL)) h).elim
  · clear hell
    dsimp only [T] at h
    field_simp [hL] at h
    dsimp only [D,L] at h
    push_cast at h
    have h' : (72 : K)*x*(x+1)*(x^3-3*x-1)=0 := by
      linear_combination (norm := (clear * - hz; grind only)) h
    have hh : (72 : ℚ)*x*(x+1)*(x^3-3*x-1)=0 := by exact_mod_cast h'
    have hn : x^3-3*x-1 ≠ 0 := fun e => no_rational_cubic_root (-x) (by linear_combination -e)
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hn) with e | e
    · exact Or.inl ((mul_eq_zero.mp e).resolve_left (by norm_num))
    · exact Or.inr (by linarith)
  · clear hell
    dsimp only [T] at h
    field_simp [hL] at h
    dsimp only [D,L] at h
    push_cast at h
    let a := 216*x^5+648*x^4+1224*x^3+864*x^2+648*x-144
    let b := 72*D*(x^4-6*x^3-15*x^2-13*x-3)
    let c := -72*D*(2*x^4+5*x^3+9*x^2+10*x+1)
    have h' : (a : K)+b*z+c*z^2=0 := by
      dsimp only [a,b,c,D]
      push_cast
      linear_combination (norm := (clear * - hz; grind only)) h
    have hb := (coefficients_eq_zero hz a b c h').2.1
    exact (mul_ne_zero (mul_ne_zero (by norm_num) hD.ne') (no_rational_quartic_root x) hb).elim
  · clear hell
    dsimp only [T] at h
    field_simp [hL] at h
    dsimp only [D,L] at h
    push_cast at h
    let a := 9*x^6+36*x^5+63*x^4+108*x^3+72*x^2+18*x-9
    let b := -9*D^2*(2*x+1)
    let c := -9*D^2*x*(x+2)
    have h' : (a : K)+b*z+c*z^2=0 := by
      dsimp only [a,b,c,D]
      push_cast
      linear_combination (norm := (clear * - hz; grind only)) h
    obtain ⟨_,hb,hc⟩ := coefficients_eq_zero hz a b c h'
    have hn : -9*D^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hD.ne')
    have e := (mul_eq_zero.mp hb).resolve_left hn
    have ex : x = -1/2 := by linarith
    dsimp only [c] at hc
    rw [ex] at hc
    exact (mul_ne_zero (mul_ne_zero hn (by norm_num)) (by norm_num) hc).elim
theorem root_relation : (AdjoinRoot.root cubic)^3-3*AdjoinRoot.root cubic+1=0 := by
  have he := AdjoinRoot.aeval_eq (f := cubic) cubic |>.trans (AdjoinRoot.mk_self)
  change aeval (AdjoinRoot.root cubic) (X^3-3*X+1 : ℚ[X]) = 0 at he
  simpa only [map_add,map_one,map_sub,map_mul,map_pow,map_ofNat,aeval_X] using he
/-- The rational elliptic quotient, in a model with a rational flex at the origin. -/
def curve (K : Type*) [Field K] : WeierstrassCurve K := ⟨3,0,-2,0,0⟩
private theorem curve_elliptic : (curve K).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero]
  norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
private abbrev Coefficients := ℤ × ℤ × ℤ
private def value (z : K) (v : Coefficients) : K := v.1+v.2.1*z+v.2.2*z^2
private theorem value_injective (hz : z^3-3*z+1=0) : Function.Injective (value z) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  have hh := coefficients_eq_zero hz ((a-d : ℤ) : ℚ) ((b-e : ℤ) : ℚ) ((c-f : ℤ) : ℚ) (by
    push_cast; dsimp only [value] at h; linear_combination h)
  have : a-d = 0 ∧ b-e = 0 ∧ c-f = 0 := by exact_mod_cast hh
  congr 1 <;> congr 1 <;> omega
private def xTable : Fin 10 → Coefficients :=
  ![(0,0,0),(0,1,0),(-2,0,1),(2,-1,-1),(0,-2,0),(4,0,-2),(-4,2,2),
    (2,-4,2),(-2,6,4),(18,-2,-6)]
private def yTable : Fin 10 → Coefficients :=
  ![(0,0,0),(1,0,0),(1,0,0),(1,0,0),(4,0,0),(4,0,0),(4,0,0),
    (4,-12,6),(-8,18,12),(52,-6,-18)]
private def row (i : Fin 10 × Bool) : Coefficients × Coefficients :=
  let x := xTable i.1
  let y := yTable i.1
  (x, if i.2 then (2-3*x.1-y.1,-3*x.2.1-y.2.1,-3*x.2.2-y.2.2) else y)
private theorem row_injective : Function.Injective row := by decide
private theorem rows_on_curve (hz : z^3-3*z+1=0) (i : Fin 10 × Bool) :
    let X := value z (row i).1
    let Y := value z (row i).2
    Y^2+(3*X-2)*Y=X^3 := by
  rcases i with ⟨i,b⟩
  fin_cases i <;> cases b <;> norm_num [row,value,xTable,yTable,Matrix.cons_val] <;> grind only
private theorem rows_abscissas (hz : z^3-3*z+1=0) (i : Fin 10 × Bool) :
    let X := value z (row i).1
    X=0 ∨ X^3-18*X^2+24*X-8=0 ∨ X^3-12*X-8=0 ∨ X^3-3*X+1=0 := by
  rcases i with ⟨i,b⟩
  fin_cases i <;> norm_num [row,value,xTable,Matrix.cons_val] <;> grind only
private theorem quotient_point {x y : K} (h : y^2+(3*x-2)*y=x^3) :
    (curve K).toAffine.Nonsingular x y := by
  let := curve_elliptic (K := K)
  apply WeierstrassCurve.Affine.equation_iff_nonsingular.mp
  rw [WeierstrassCurve.Affine.equation_iff]
  change y^2+3*x*y+(-2)*y = x^3+0*x^2+0*x+0
  linear_combination h
private def marked (hz : z^3-3*z+1=0) : Option (Fin 10 × Bool) → (curve K).toAffine.Point
  | none => .zero
  | some i => .some _ _ (quotient_point (rows_on_curve hz i))
private theorem marked_injective (hz : z^3-3*z+1=0) : Function.Injective (marked hz) := by
  intro i j hij
  match i,j with
  | none,none => rfl
  | none,some _ | some _,none => contradiction
  | some i,some j =>
    have h := WeierstrassCurve.Affine.Point.some.inj hij
    exact congrArg some (row_injective (Prod.ext (value_injective hz h.1) (value_injective hz h.2)))
/-- The 21 displayed points on the cubic-field quotient account for every
point if its Mordell–Weil group has cardinality 21. -/
theorem level18_of_card_eq (hz : z^3-3*z+1=0) (hc : Nat.card (curve K).toAffine.Point = 21)
    (x y : ℚ) (he : y^2=x^6+2*x^5+5*x^4+10*x^3+10*x^2+4*x+1) :
    x=0 ∨ x = -1 := by
  have := Nat.finite_of_card_ne_zero (by omega : Nat.card (curve K).toAffine.Point ≠ 0)
  have hs := ((marked_injective hz).bijective_of_nat_card_le (by rw [hc, Nat.card_eq_fintype_card]; decide)).2
  apply level18_of_cubic_abscissas hz _ x y he
  intro X Y h
  obtain ⟨i, hi⟩ := hs (.some X Y (quotient_point h))
  cases i with
  | none => contradiction
  | some i =>
    exact (WeierstrassCurve.Affine.Point.some.inj hi).1 ▸ rows_abscissas hz i
end Submission.Lib.LevelEighteenQuotient
