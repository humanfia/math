import Submission.Obl.Mazur__exclude_odd_composite_orders.DescentTwentyOne
import Submission.Obl.Mazur__exclude_odd_composite_orders.LevelTwentyOne
import Submission.Lib.TwoIsogenyHeight
namespace Submission.Obl.Mazur__exclude_odd_composite_orders
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Submission.Lib.RationalTwoIsogeny Submission.Lib.TwoDescentArithmetic
open Submission.Lib.TwoIsogenyHeight
private def cover21 (m n : ℕ) : ℤ :=
  ((m : ℤ)^2+9*(n : ℤ)^2)*((m : ℤ)^2+16*(n : ℤ)^2)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem small_cover21 : ∀ m n : Fin 157, m.val ≠ 0 → n.val ≠ 0 →
    (cover21 m n).sqrt ^ 2 ≠ cover21 m n := by decide +kernel
private theorem square_x_zero {x y : ℚ} (h : curveTwentyOne.toAffine.Nonsingular x y)
    (hs : IsSquare x) : x = 0 := by
  let : Finite curveTwentyOne.toAffine.Point := finite_twentyOne
  have hH := torsion_height_le 25 144 (by decide) (by decide) (156^2)
    (by decide) (by decide) (by decide) (some x y h) (isOfFinAddOrder_of_finite _)
  change ratHeight x ≤ 156^2 at hH
  obtain ⟨q,hq⟩ := hs
  rw [← sq] at hq
  by_contra hx
  have hq₀ : q ≠ 0 := by rintro rfl; simp_all
  have hpow := Height.mulHeight₁_pow q 2
  rw [← hq, ← cast_ratHeight, ← cast_ratHeight, ← Int.cast_pow, Int.cast_inj] at hpow
  have hbound : ratHeight q ≤ 156 := by nlinarith
  have hm : (q.num.natAbs : ℤ) ≤ 156 := (Int.abs_eq_natAbs q.num) ▸ (le_max_left ..).trans hbound
  have hden : (q.den : ℤ) ≤ 156 := (le_max_right ..).trans hbound
  have hv : (q.den : ℚ) ≠ 0 := by positivity
  have he := (twoModel_equation ..).mp h.1
  have he' : (y/q)^2 = (q^2+9)*(q^2+16) := by
    rw [hq] at he
    field_simp [hq₀]
    linear_combination he
  have hs : IsSquare (cover21 q.num.natAbs q.den) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨(y/q)*q.den^2,?_⟩
    unfold cover21
    rw [← Int.abs_eq_natAbs, sq_abs]
    push_cast
    rw [← sq, mul_pow, he']
    rw [← (eq_div_iff hv).mp q.num_div_den.symm]
    ring
  obtain ⟨z,hz⟩ := hs
  have hn := (Int.exists_mul_self _).mp ⟨z,hz.symm⟩
  apply small_cover21 ⟨q.num.natAbs,by omega⟩ ⟨q.den,by omega⟩
    (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq₀)) q.den_ne_zero
  simpa only [pow_two] using hn
/-- The rational abscissas on `y² = x(x+9)(x+16)`. A nonvertical
double has square abscissa; the only square abscissa is zero. -/
theorem abscissas_twentyOne (x y : ℚ) (he : y^2 = x*(x+9)*(x+16)) :
    x ∈ ({0,-9,-16,12,-12} : Finset ℚ) := by
  let : curveTwentyOne.IsElliptic := elliptic_twentyOne
  have h : curveTwentyOne.toAffine.Nonsingular x y := equation_iff_nonsingular.mp <|
    (twoModel_equation ..).mpr (by linear_combination he)
  by_cases hy : y = 0
  · rw [hy] at he
    have hf : x*(x+9)*(x+16) = 0 := by linarith
    rcases mul_eq_zero.mp hf with hf|hf
    · rcases mul_eq_zero.mp hf with hf|hf <;> simp <;> grind
    · simp; grind
  have hn : y ≠ curveTwentyOne.toAffine.negY x y := by
    simp only [negY,twoModel,zero_mul,sub_zero]
    exact fun e => hy (by linarith)
  let X := curveTwentyOne.toAffine.addX x x (curveTwentyOne.toAffine.slope x x y y)
  have hd := congrFun (xRep_add_self_of_Y_ne h hn) 0
  rw [add_self_of_Y_ne hn] at hd
  change X = _ / _ at hd
  rw [den_duplication_eq h.1] at hd
  have hX : X = ((x^2-144)/(2*y))^2 := by
    rw [hd]
    simp only [twoModel,b₄,b₆,b₈]
    field_simp [hy]
    ring
  have hh := nonsingular_add h h (fun e => hn e.2)
  have hz := square_x_zero hh (show IsSquare X from ⟨_,by simpa only [sq] using hX⟩)
  change X = 0 at hz
  have hnum : x^2-144 = 0 := (div_eq_zero_iff.mp
    (sq_eq_zero_iff.mp (hX ▸ hz))).resolve_right (mul_ne_zero (by norm_num) hy)
  have : (x-12)*(x+12) = 0 := by linear_combination hnum
  rcases mul_eq_zero.mp this with hh|hh <;> simp <;> grind
theorem order_ne_twentyOne (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point) :
    addOrderOf P ≠ 21 := by
  intro ho
  obtain ⟨u,v,he,hn⟩ := level_twentyOne E P ho
  exact hn (abscissas_twentyOne u v he)
end Submission.Obl.Mazur__exclude_odd_composite_orders
