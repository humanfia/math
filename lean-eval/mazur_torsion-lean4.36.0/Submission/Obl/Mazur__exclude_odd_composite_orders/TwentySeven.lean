import Submission.Obl.Mazur__exclude_odd_composite_orders.Nine
import Submission.Obl.Mazur__exclude_odd_composite_orders.Flex
import Submission.Obl.Mazur__exclude_odd_composite_orders.ConsecutiveCubes
namespace Submission.Obl.Mazur__exclude_odd_composite_orders
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Submission.Lib.TateNormalForm
/-- On the normal form for `Q = 3P` of order nine, moving the flex `3Q`
to the origin gives `y(Q) = (d(d-1))²`.  Divisibility of `Q` by three
therefore contradicts Fermat's theorem for exponent three. -/
theorem order_ne_twentySeven (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point) :
    addOrderOf P ≠ 27 := by
  intro hP
  let Q := 3 • P
  have hQ : addOrderOf Q = 9 := by
    dsimp only [Q]
    rw [addOrderOf_nsmul' P (by decide : 3 ≠ 0), hP]
    decide
  have hn {k : ℕ} (h₀ : 0 < k) (hk : k < 9) : k • Q ≠ 0 := by
    intro he
    have h := addOrderOf_dvd_iff_nsmul_eq_zero.mpr he
    exact Nat.not_dvd_of_pos_of_lt h₀ hk (hQ ▸ h)
  obtain ⟨b,c,hb,hE,e,he⟩ := exists_tate_normal_form E Q
    (by simpa using hn (by decide : 0 < 1) (by decide)) (hn (by decide) (by decide))
    (hn (by decide) (by decide))
  have hT : addOrderOf (tatePoint b c hb) = 9 := (e.addOrderOf_eq _).symm.trans (he ▸ hQ)
  obtain ⟨d,hd₀,hd₁,hc,hb'⟩ := tate_nine_parameters hT
  let C : VariableChange ℚ := ⟨1,c,d^2-1,b-c⟩
  let W := C • tateCurve b c
  let s := d*(d-1)
  have ha₂ : W.a₂ = 0 := by simp [W,variableChange_a₂,C,hb',hc,tateCurve]; ring
  have ha₄ : W.a₄ = 0 := by simp [W,variableChange_a₄,C,hb',hc,tateCurve]; ring
  have ha₆ : W.a₆ = 0 := by simp [W,variableChange_a₆,C,hb',hc,tateCurve]; ring
  have h : W.toAffine.Nonsingular (-c) (s^2) := by
    apply equation_iff_nonsingular.mp
    rw [equation_iff]
    simp only [WeierstrassCurve.toAffine, ha₂, ha₄, ha₆]
    simp [W,variableChange_a₁,variableChange_a₃,C,hb',hc,s,tateCurve]
    ring
  let f := (variableChangePointEquiv C (tateCurve b c)).trans e
  have hf : f (some _ _ h) = Q := by
    apply Eq.trans _ he
    apply congrArg e
    change variableChangePointEquiv C (tateCurve b c) (some _ _ h) = _
    rw [variableChangePointEquiv_some, tatePoint, some.injEq]
    constructor <;> simp [C,hb',hc,s]; ring
  have htr : 3 • f.symm P = some _ _ h := by apply f.injective; simp [hf,Q]
  have hdouble : 2 • (3 • f.symm P) ≠ 0 := by
    intro heq
    apply hn (by decide : 0 < 2) (by decide)
    simpa [Q] using congrArg f heq
  have hcn : -c ≠ 0 := by
    rw [hc]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hd₀) (sub_ne_zero.mpr hd₁))
  obtain ⟨k,hk⟩ := flex_triple_cube ha₂ ha₄ ha₆ htr hdouble hcn
  have hs : s ≠ 0 := mul_ne_zero hd₀ (sub_ne_zero.mpr hd₁)
  apply consecutive_product_ne_cube hd₀ hd₁ (k^2/s)
  change s = (k^2/s)^3
  field_simp [hs]
  calc
    s^4 = (s^2)^2 := by ring
    _ = _ := by rw [hk]; ring
end Submission.Obl.Mazur__exclude_odd_composite_orders
