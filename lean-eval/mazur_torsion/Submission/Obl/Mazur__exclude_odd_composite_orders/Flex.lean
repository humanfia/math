import Mathlib
namespace Submission.Obl.Mazur__exclude_odd_composite_orders
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
section
variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve.Affine F}
variable (h₂ : W.a₂ = 0) (h₄ : W.a₄ = 0) (h₆ : W.a₆ = 0)
include h₂ h₄ h₆
/-- The two points above zero on a model with a flex at the origin are
annihilated by three. -/
private theorem flex_three {y : F} (h : W.Nonsingular 0 y) :
    3 • some 0 y h = 0 := by
  have origin (h₀ : W.Nonsingular 0 0) : 3 • some 0 0 h₀ = 0 := by
    have hn := (nonsingular_zero.mp h₀).2
    have hb : W.a₃ ≠ 0 := hn.resolve_right (not_not.mpr h₄)
    have hy : (0 : F) ≠ W.negY 0 0 := by simpa [negY] using hb
    have hm : W.slope 0 0 0 0 = 0 := by simp [slope_of_Y_ne rfl hy, h₄]
    have hd : some 0 0 h₀ + some 0 0 h₀ = -some 0 0 h₀ := by
      rw [add_self_of_Y_ne hy, neg_some, some.injEq]
      simp [addY, hm, h₂]
    rw [show 3 = 2+1 by decide, succ_nsmul, two_nsmul, hd, neg_add_cancel]
  have he : y*(y+W.a₃) = 0 := by
    linear_combination (norm := (simp [h₆]; ring)) (W.equation_iff 0 y).mp h.1
  rcases mul_eq_zero.mp he with hy | hy
  · subst y
    exact origin h
  · have hy' : W.negY 0 y = 0 := by unfold negY; linear_combination -hy
    have hn := (W.nonsingular_neg 0 y).mpr h
    rw [hy'] at hn
    have hneg : -some 0 y h = some 0 0 hn := by
      rw [neg_some, some.injEq]
      exact ⟨rfl,hy'⟩
    rw [← neg_eq_zero, ← smul_neg, hneg, origin]
/-- In the quotient of the multiplicative group by cubes the ordinate
multiplies under addition, when all three abscissas are nonzero. -/
private theorem flex_add {x u z y v w : F}
    {hp : W.Nonsingular x y} {hq : W.Nonsingular u v} {hr : W.Nonsingular z w}
    (hs : some x y hp + some u v hq = some z w hr)
    (hx : x ≠ 0) (hu : u ≠ 0) (hz : z ≠ 0) :
    ∃ k : F, w = y*v*k^3 := by
  have hn : ¬(x = u ∧ y = W.negY u v) := by
    rintro ⟨he, hf⟩
    rw [add_of_Y_eq he hf] at hs
    cases hs
  let m := W.slope x u y v
  let s := y-m*x
  have hv : v = s+m*u := by
    rcases eq_or_ne x u with he | he
    · subst u
      rw [← Y_eq_of_Y_ne hp.1 hq.1 rfl (fun h => hn ⟨rfl,h⟩)]
      dsimp only [s]; ring
    · dsimp only [s,m]
      rw [slope_of_X_ne he]
      field_simp [sub_ne_zero.mpr he]
      ring
  rw [add_some hn] at hs
  obtain ⟨hz',hw⟩ := some.inj hs
  change W.addX x u m = z at hz'
  change W.addY x u y m = w at hw
  have hw' : W.negY z w = s + m*z := by
    rw [← hw, addY, ← hz', negY_negY]
    unfold negAddY s
    ring
  have hc := W.addPolynomial_slope hp.1 hq.1 hn
  rw [addPolynomial_eq, Cubic.prod_X_sub_C_eq, neg_inj, Cubic.toPoly_injective] at hc
  change (Cubic.mk 1 (-(m^2)-W.a₁*m+W.a₂)
    (2*x*m^2+(W.a₁*x-2*y-W.a₃)*m+(-W.a₁*y+W.a₄))
    (-(x^2)*m^2+(2*x*y+W.a₃*x)*m-(y^2+W.a₃*y-W.a₆))) = _ at hc
  rw [h₂,h₄,h₆,hz', Cubic.mk.injEq] at hc
  obtain ⟨_,hB,hC,hD⟩ := hc
  have hD' : x*u*z = s*(s+W.a₃) := by
    dsimp only [s]
    linear_combination hD
  have hsn : s ≠ 0 := by
    intro hh
    exact mul_ne_zero (mul_ne_zero hx hu) hz (by simpa [hh] using hD')
  have hprod : y*v*W.negY z w = s^3 := by
    rw [hw',hv]
    have hy : y = s+m*x := by dsimp only [s]; ring
    nth_rw 1 [hy]
    dsimp only [s]
    linear_combination (y-m*x)^2*m*hB - (y-m*x)*m^2*hC + m^3*hD
  have he : w * W.negY z w = -z^3 := by
    unfold negY
    linear_combination (norm := (simp [h₂,h₄,h₆]; ring)) -(W.equation_iff z w).mp hr.1
  refine ⟨-z/s, ?_⟩
  field_simp [hsn]
  linear_combination -(w*hprod) + y*v*he
/-- Tripling on a model `y² + a₁xy + a₃y = x³` gives a cube as its
ordinate if neither the triple nor its double is zero. -/
theorem flex_triple_cube {P : W.Point} {z w : F} {hr : W.Nonsingular z w}
    (hs : 3 • P = some z w hr) (hd : 2 • (3 • P) ≠ 0) (hz : z ≠ 0) :
    ∃ k : F, w = k^3 := by
  have h₃ : 3 • P ≠ 0 := hs ▸ some_ne_zero _
  obtain ⟨x,y,hp,hP⟩ : ∃ (x y : F) (hp : W.Nonsingular x y), P = some x y hp := by
    cases P with
    | zero => exact (h₃ (nsmul_zero _)).elim
    | some => exact ⟨_,_,_,rfl⟩
  have hx : x ≠ 0 := by
    rintro rfl
    exact h₃ (hP ▸ flex_three h₂ h₄ h₆ hp)
  have h₆P : 3 • (2 • P) ≠ 0 := by rwa [smul_comm]
  obtain ⟨u,v,hq,hQ⟩ : ∃ (u v : F) (hq : W.Nonsingular u v), 2 • P = some u v hq := by
    cases hQ : 2 • P with
    | zero => exact (h₆P (hQ ▸ nsmul_zero _)).elim
    | some => exact ⟨_,_,_,rfl⟩
  have hu : u ≠ 0 := by
    rintro rfl
    exact h₆P (hQ ▸ flex_three h₂ h₄ h₆ hq)
  obtain ⟨a,ha⟩ := flex_add h₂ h₄ h₆
    (show some x y hp + some x y hp = some u v hq by rw [← hP, ← two_nsmul, hQ]) hx hx hu
  obtain ⟨b,hb⟩ := flex_add h₂ h₄ h₆
    (show some u v hq + some x y hp = some z w hr by rw [← hQ, ← hP, ← succ_nsmul, hs]) hu hx hz
  exact ⟨y*a*b, by rw [hb,ha]; ring⟩
end
end Submission.Obl.Mazur__exclude_odd_composite_orders
