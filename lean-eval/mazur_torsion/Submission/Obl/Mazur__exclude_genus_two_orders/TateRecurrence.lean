import Submission.Lib.TateNormalForm
namespace Submission.Obl.Mazur__exclude_genus_two_orders
open Submission.Lib.TateNormalForm
open WeierstrassCurve.Affine.Point
/-- Entry `k` is the Tate coefficient `b` divided by the abscissa of `(k+2)P`. -/
structure ReciprocalSequence (N : ℕ) where
  f : ℕ → ℚ
  start : f 0 = 1
  nonzero (k : ℕ) : k + 3 < N → f k ≠ 0
  sub_one_ne (k : ℕ) : k + 5 < N → f (k+1) - 1 ≠ 0
  step (k : ℕ) : k + 6 < N →
    f k * (f (k+1) - 1) = f (k+3) * (f (k+2) - 1)
  reflect (i j : ℕ) : (i+2) + (j+2) = N → f i = f j
private theorem abscissa_product {b c x y : ℚ} (hx : x ≠ 0)
    (hz : (tateStep b c (x,y)).1 ≠ 0)
    (he : y^2 + (1-c)*x*y - b*y = x^3 - b*x^2) :
    x * (tateStep b c (tateStep b c (x,y))).1 * (tateStep b c (x,y)).1^2 =
      b^2 * (b - (tateStep b c (x,y)).1) := by
  let z := b*y/x^2
  change z ≠ 0 at hz
  change x * (b * (b - (y/x + 1-c)*z) / z^2) * z^2 = b^2 * (b-z)
  rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hz)]
  dsimp only [z]
  linear_combination (norm := (field_simp [hx]; ring1)) -(b^2/x^2) * he
theorem exists_reciprocal_sequence (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point) {N : ℕ} (hN : addOrderOf P = N) (h : 3 < N) :
    Nonempty (ReciprocalSequence N) := by
  obtain ⟨b,c,hb,_,hord⟩ := exists_tate_point_of_order E P hN h
  let q := tateCoords b c
  let f (k : ℕ) := b / (q k).1
  have hx (k : ℕ) (hk : k+3 < N) : (q k).1 ≠ 0 :=
    tateCoords_x_ne_zero hb k (by omega)
  have hf (k : ℕ) (hk : k+3 < N) : f k ≠ 0 := div_ne_zero hb (hx k hk)
  have product (k : ℕ) (hk : k+5 < N) :
      f k * f (k+2) * f (k+1) * (f (k+1)-1) = b := by
    obtain ⟨hs,_⟩ := tateCoords_spec (c := c) hb k (by omega)
    have he := ((tateCurve b c).toAffine.equation_iff _ _).mp hs.1
    change (q k).2^2 + (1-c)*(q k).1*(q k).2 + -b*(q k).2 =
      (q k).1^3 + -b*(q k).1^2 + 0*(q k).1 + 0 at he
    have hp : (q k).1 * (q (k+2)).1 * (q (k+1)).1^2 = b^2 * (b - (q (k+1)).1) :=
      abscissa_product (hx k (by omega)) (hx (k+1) (by omega)) (by linear_combination he)
    have h₀ := hx k (by omega)
    have h₁ := hx (k+1) (by omega)
    have h₂ := hx (k+2) (by omega)
    dsimp only [f]
    linear_combination (norm := (field_simp [h₀,h₁,h₂]; ring1))
      -(b/((q k).1 * (q (k+2)).1 * (q (k+1)).1^2)) * hp
  refine ⟨⟨f, div_self hb, hf, ?_, ?_, ?_⟩⟩
  · intro k hk he
    have hp := product k hk
    rw [he, mul_zero] at hp
    exact hb hp.symm
  · intro k hk
    have h₁ := hf (k+1) (by omega)
    have h₂ := hf (k+2) (by omega)
    apply mul_right_cancel₀ (mul_ne_zero h₁ h₂)
    linear_combination product k (by omega) - product (k+1) (by omega)
  · intro i j hij
    obtain ⟨hi,hei⟩ := tateCoords_spec (c := c) hb i (by omega)
    obtain ⟨hj,hej⟩ := tateCoords_spec (c := c) hb j (by omega)
    have hsum : (i+2) • tatePoint b c hb + (j+2) • tatePoint b c hb = 0 := by
      rw [← add_nsmul, hij, ← hord]
      exact addOrderOf_nsmul_eq_zero _
    rw [hei, hej] at hsum
    have he := (some.inj (eq_neg_of_add_eq_zero_left hsum)).1
    exact congrArg (fun x : ℚ => b / x) he
end Submission.Obl.Mazur__exclude_genus_two_orders
