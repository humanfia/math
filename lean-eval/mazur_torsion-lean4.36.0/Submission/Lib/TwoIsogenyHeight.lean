import Submission.Lib.TwoDescentArithmetic
import Submission.Lib.RationalTwoIsogeny.Basic
namespace Submission.Lib.TwoIsogenyHeight
open Submission.Lib.TwoDescentArithmetic Submission.Lib.RationalTwoIsogeny
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
private theorem height_four (x : ℚ) : ratHeight (4*x) ≤ 4*ratHeight x := by
  have h := Height.mulHeight₁_mul_le (4 : ℚ) x
  simp only [← cast_ratHeight] at h
  rw [show ratHeight 4 = 4 by decide] at h
  exact_mod_cast h
/-- The composite of the isogeny and its dual acts on x as multiplication
by two followed by the coordinate scaling x ↦ 4x. -/
theorem dual_composite_x (a b : ℚ) {x y : ℚ} (h : (twoModel a b).toAffine.Nonsingular x y)
    (hx : x ≠ 0) (hu : x+a+b/x ≠ 0) :
    let u := x+a+b/x
    u+(-2*a)+(a^2-4*b)/u = 4*(some x y h + some x y h).xRep 0 := by
  let u := x+a+b/x
  have he := (twoModel_equation ..).mp h.1
  have hux : u*x = x^2+a*x+b := by dsimp only [u]; field_simp
  have hyx : y^2 = u*x^2 := by linear_combination he - x*hux
  have hy : y ≠ 0 := fun hy => (mul_ne_zero hu (pow_ne_zero 2 hx)) (by rw [← hyx,hy]; norm_num)
  have hn : y ≠ (twoModel a b).toAffine.negY x y := by
    simp only [negY, twoModel, zero_mul, sub_zero]
    exact fun e => hy (by linarith)
  have hd := congrFun (xRep_add_self_of_Y_ne h hn) 0
  change _ = _ / _ at hd
  rw [den_duplication_eq h.1] at hd
  change u+(-2*a)+(a^2-4*b)/u = _
  rw [hd]
  simp only [twoModel, b₄,b₆,b₈,zero_mul,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),sub_zero]
  rw [mul_pow,hyx]
  have hu' : u ≠ 0 := hu
  field_simp [u, hx]
  linear_combination 4*(u*x + x^2+a*x+b - 2*a*x)*hux
/-- A finite-order point satisfies an explicit height bound depending only on
the integral model. This follows by maximizing the x-height on rational torsion
and applying the two degree-two height inequalities to the maximizer. -/
theorem torsion_height_le (a b : ℤ) (hb : b ≠ 0) (hD : a^2-4*b ≠ 0) (M : ℤ) (hM : 1 ≤ M)
    (h₁ : (|a|+|b|+2)*|b| < (M+1)^2)
    (h₂ : 4*((|a|+|b|+2)*|b|)^2 *
      ((|-2*a|+|a^2-4*b|+2)*|a^2-4*b|) < (M+1)^3)
    (P : (twoModel (a : ℚ) b).toAffine.Point) (ht : IsOfFinAddOrder P) :
    ratHeight (P.xRep 0) ≤ M := by
  let W := twoModel (a : ℚ) b
  let : W.IsElliptic := twoModel_isElliptic (by exact_mod_cast hb) (by exact_mod_cast hD)
  let G := AddCommGroup.torsion W.toAffine.Point
  have : Finite G := finite_torsion
  obtain ⟨Z,_,hmax⟩ := (Set.univ : Set G).exists_max_image
    (fun Z : G => ratHeight (Z.val.xRep 0)) Set.finite_univ Set.univ_nonempty
  apply le_trans (hmax (⟨P,ht⟩ : G) trivial)
  obtain ⟨Z,hZ⟩ := Z
  dsimp only at hmax ⊢
  rcases Z with _ | ⟨x,y,h⟩
  · exact hM
  change ratHeight x ≤ M
  by_cases hx : x = 0
  · subst x; exact hM
  let c := (|a|+|b|+2)*|b|
  let d := (|-2*a|+|a^2-4*b|+2)*|a^2-4*b|
  let u := x + a + b/x
  have hh := height_two_isogeny a b hb hx
  change ratHeight x ^ 2 ≤ c * ratHeight u at hh
  by_contra! hbig
  have hhx : (M+1)^2 ≤ (ratHeight x)^2 := by gcongr; omega
  by_cases hu : u = 0
  · rw [hu,show ratHeight 0 = 1 by decide,mul_one] at hh
    exact h₁.not_ge (hhx.trans hh)
  have hh' := height_two_isogeny (-2*a) (a^2-4*b) hD hu
  push_cast at hh'
  rw [dual_composite_x (a : ℚ) (b : ℚ) h hx hu] at hh'
  let X := (some x y h + some x y h).xRep 0
  change ratHeight u ^ 2 ≤ d * ratHeight (4*X) at hh'
  have hX : ratHeight X ≤ ratHeight x :=
    hmax (⟨some x y h + some x y h,G.add_mem hZ hZ⟩ : G) trivial
  have hcc : 0 ≤ c := by dsimp only [c]; positivity
  have hdd : 0 ≤ d := by dsimp only [d]; positivity
  have h4 : ratHeight x ^ 4 ≤ c^2 * (d * (4*ratHeight x)) := calc
    _ = (ratHeight x ^ 2)^2 := by ring
    _ ≤ (c * ratHeight u)^2 := by gcongr
    _ = c^2 * ratHeight u^2 := mul_pow .. 
    _ ≤ _ := by gcongr; exact hh'.trans (mul_le_mul_of_nonneg_left
                  ((height_four X).trans (by gcongr)) hdd)
  have hh3 : ratHeight x ^ 3 ≤ 4*c^2*d := by
    apply le_of_mul_le_mul_right (a := ratHeight x)
    · linear_combination h4
    · omega
  have hcube : (M+1)^3 ≤ ratHeight x ^ 3 := by gcongr; omega
  exact h₂.not_ge (hcube.trans hh3)
/-- A bounded rational-point calculation reduces to a finite square test on the
integer numerator and the square root of the reduced denominator. -/
theorem x_mem_of_bounded_square_test (a b : ℤ) (H V : ℕ) (hV : H < (V+1)^2)
    (L : Finset ℚ)
    (test : ∀ i : Fin (2*H+1), ∀ j : Fin (V+1),
      let m : ℤ := (i.val : ℤ) - H
      let v : ℤ := j.val
      0 < v → IsSquare (m^3+a*m^2*v^2+b*m*v^4) → (m : ℚ)/v^2 ∈ L)
    {x y : ℚ} (h : y^2 = x^3+a*x^2+b*x) (hH : ratHeight x ≤ H) : x ∈ L := by
  obtain ⟨v,hv,hn,hy⟩ := cubic_denominators a b 0 (x := x) (y := y) (by simpa using h)
  have hm : |x.num| ≤ (H : ℤ) := (le_max_left ..).trans hH
  have hd : (x.den : ℤ) ≤ H := (le_max_right ..).trans hH
  have hv' : v < V+1 := by
    have hle : v^2 ≤ H := hn ▸ (by exact_mod_cast hd : x.den ≤ H)
    by_contra! hg
    exact hV.not_ge ((Nat.pow_le_pow_left hg 2).trans hle)
  let i : Fin (2*H+1) := ⟨(x.num + H).toNat, by have := abs_le.mp hm; omega⟩
  let j : Fin (V+1) := ⟨v,hv'⟩
  have hnum : (i.val : ℤ)-H = x.num := by dsimp only [i]; have := abs_le.mp hm; omega
  have htest := test i j
  dsimp only at htest
  rw [hnum] at htest
  have hx' : x = (x.num : ℚ)/v^2 := by simpa only [hn,Nat.cast_pow] using x.num_div_den.symm
  have hsq : IsSquare (x.num^3+a*x.num^2*(v : ℤ)^2+b*x.num*(v : ℤ)^4) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨y*(v : ℚ)^3,?_⟩
    push_cast
    rw [hx'] at h
    have hvq : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
    field_simp at h
    linear_combination -h
  rw [hx']
  exact_mod_cast htest (by exact_mod_cast hv : 0 < (j.val : ℤ)) hsq
end Submission.Lib.TwoIsogenyHeight
