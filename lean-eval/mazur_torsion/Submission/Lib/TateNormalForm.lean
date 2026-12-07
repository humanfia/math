import Submission.Lib.TateNormalForm.Basic
namespace Submission.Lib.TateNormalForm
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable {F : Type*} [Field F]
/-- One step of addition by the marked point on Tate normal form. Its argument
is an affine point whose x-coordinate is nonzero. -/
def tateStep (b c : F) (q : F × F) : F × F :=
  let x := b * q.2 / q.1 ^ 2
  (x, b - (q.2 / q.1 + 1 - c) * x)
/-- The coordinates of (k+2)P, starting at 2P = (b,bc). The recurrence agrees
with the group law as long as k+2 is less than the order of P. -/
def tateCoords (b c : F) : ℕ → F × F
  | 0 => (b, b*c)
  | k+1 => tateStep b c (tateCoords b c k)
variable [DecidableEq F] {b c : F} (hb : b ≠ 0)
private theorem double_tate_point :
    ∃ h : (tateCurve b c).toAffine.Nonsingular b (b*c),
      2 • tatePoint b c hb = some b (b*c) h := by
  let W := (tateCurve b c).toAffine
  have hn : (0 : F) ≠ W.negY 0 0 := by simpa [W, tateCurve] using Ne.symm hb
  have hs : W.slope 0 0 0 0 = 0 := by rw [slope_of_Y_ne rfl hn]; simp [W, tateCurve]
  have hx : W.addX 0 0 (W.slope 0 0 0 0) = b := by rw [hs]; simp [W, tateCurve]
  have hy : W.addY 0 0 0 (W.slope 0 0 0 0) = b*c := by rw [hs]; simp [addY, W, tateCurve]; ring
  have h := nonsingular_add (tate_nonsingular b c hb) (tate_nonsingular b c hb)
    (fun he => hn he.2)
  refine ⟨(congrArg₂ W.Nonsingular hx hy).mp h, ?_⟩
  rw [two_nsmul, tatePoint, add_self_of_Y_ne hn, some.injEq]
  exact ⟨hx,hy⟩
private theorem tate_point_step {x y : F} (h : (tateCurve b c).toAffine.Nonsingular x y)
    (hx : x ≠ 0) :
    ∃ h' : (tateCurve b c).toAffine.Nonsingular (tateStep b c (x,y)).1 (tateStep b c (x,y)).2,
      some x y h + tatePoint b c hb = some _ _ h' := by
  let W := (tateCurve b c).toAffine
  let l := W.slope x 0 y 0
  have hs : l = y / x := by simp [l, slope_of_X_ne hx]
  have he := (W.equation_iff x y).mp h.1
  change y^2 + (1-c)*x*y + -b*y = x^3 + -b*x^2 + 0*x + 0 at he
  have hX : W.addX x 0 l = (tateStep b c (x,y)).1 := by
    simp only [addX, hs, W, tateCurve, tateStep, sub_zero]
    field_simp
    linear_combination he
  have hY : W.addY x 0 y l = (tateStep b c (x,y)).2 := by
    unfold addY negAddY
    rw [hX, hs]
    simp only [negY, W, tateCurve, tateStep]
    field_simp
    ring
  have h' := nonsingular_add h (tate_nonsingular b c hb) (fun he => hx he.1)
  refine ⟨hX ▸ hY ▸ h', ?_⟩
  rw [tatePoint, add_of_X_ne hx, some.injEq]
  exact ⟨hX,hY⟩
private theorem tate_x_ne_zero {n : ℕ} (hn : 1 < n)
    (hn' : n + 1 < addOrderOf (tatePoint b c hb)) {x y : F}
    {h : (tateCurve b c).toAffine.Nonsingular x y}
    (he : n • tatePoint b c hb = some x y h) : x ≠ 0 := by
  intro hx
  let P := tatePoint b c hb
  rcases (X_eq_iff (h₁ := h) (h₂ := tate_nonsingular b c hb)).mp hx with hh | hh
  · have heq : n • P = 1 • P := (he.trans hh).trans (one_nsmul _).symm
    have hmod := nsmul_inj_mod.mp heq
    change n + 1 < addOrderOf P at hn'
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  · have heq : (n+1) • P = 0 := by rw [succ_nsmul, show n • P = -P from he.trans hh, neg_add_cancel]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hn' (addOrderOf_dvd_iff_nsmul_eq_zero.mpr heq)
theorem tateCoords_spec (k : ℕ) (hk : k+2 < addOrderOf (tatePoint b c hb)) :
    ∃ h : (tateCurve b c).toAffine.Nonsingular (tateCoords b c k).1 (tateCoords b c k).2,
      (k+2) • tatePoint b c hb = some _ _ h := by
  induction k with
  | zero => exact double_tate_point hb
  | succ k ih =>
    obtain ⟨h, he⟩ := ih (by omega)
    have hx := tate_x_ne_zero hb (by omega : 1 < k+2) hk he
    obtain ⟨h', he'⟩ := tate_point_step hb h hx
    exact ⟨h', by rw [show k+1+2 = (k+2)+1 by omega, succ_nsmul, he]; exact he'⟩
/-- The recurrence denominators are nonzero before reaching the negative of
the marked point. -/
theorem tateCoords_x_ne_zero (k : ℕ) (hk : k+3 < addOrderOf (tatePoint b c hb)) :
    (tateCoords b c k).1 ≠ 0 := by
  obtain ⟨_, he⟩ := tateCoords_spec (c := c) hb k (by omega)
  exact tate_x_ne_zero hb (by omega) hk he
/-- At exact even order N = 2(k+2), the middle multiple is a point of order two. -/
theorem tate_even_order_equation {k : ℕ} (hN : addOrderOf (tatePoint b c hb) = 2*(k+2)) :
    let q := tateCoords b c k
    2*q.2 + (1-c)*q.1 - b = 0 := by
  let P := tatePoint b c hb
  obtain ⟨h, he⟩ := tateCoords_spec (c := c) hb k (by omega)
  have hm : (k+2) • P + (k+2) • P = 0 := by
    rw [← add_nsmul, ← two_mul, ← hN]; exact addOrderOf_nsmul_eq_zero _
  change (k+2) • P = _ at he
  rw [he] at hm
  have hy := (some.inj (show some _ _ h = -some _ _ h from eq_neg_of_add_eq_zero_left hm)).2
  change (tateCoords b c k).2 = -(tateCoords b c k).2 - (1-c)*(tateCoords b c k).1 - -b at hy
  dsimp only
  linear_combination hy
/-- At exact odd order N = 2(k+2)+1, adjacent middle multiples have the same
x-coordinate, giving x³ = by. -/
theorem tate_odd_order_equation {k : ℕ} (hN : addOrderOf (tatePoint b c hb) = 2*(k+2)+1) :
    let q := tateCoords b c k
    q.1 ^ 3 = b * q.2 := by
  let P := tatePoint b c hb
  obtain ⟨h, he⟩ := tateCoords_spec (c := c) hb k (by omega)
  obtain ⟨h', he'⟩ := tateCoords_spec (c := c) hb (k+1) (by omega)
  have hm : (k+1+2) • P + (k+2) • P = 0 := by
    rw [← add_nsmul, show k+1+2+(k+2) = 2*(k+2)+1 by omega, ← hN]; exact addOrderOf_nsmul_eq_zero _
  change (k+2) • P = _ at he
  change (k+1+2) • P = _ at he'
  rw [he', he] at hm
  have hx := (some.inj (eq_neg_of_add_eq_zero_left hm)).1
  change b*(tateCoords b c k).2 / (tateCoords b c k).1^2 = (tateCoords b c k).1 at hx
  have hn := tate_x_ne_zero hb (show 1 < k+2 by omega) (by omega) he
  dsimp only
  linear_combination - (div_eq_iff (pow_ne_zero 2 hn)).mp hx
/-- An order obstruction can be proved on Tate normal form at its marked
point, with both coefficients rational whenever the original point is. -/
theorem exists_tate_point_of_order (E : WeierstrassCurve F) [E.IsElliptic]
    (P : E.toAffine.Point) {N : ℕ} (hN : addOrderOf P = N) (h : 3 < N) :
    ∃ (b c : F) (hb : b ≠ 0), (tateCurve b c).IsElliptic ∧ addOrderOf (tatePoint b c hb) = N := by
  have hn {k : ℕ} (hk : 0 < k) (hk' : k < N) : k • P ≠ 0 := fun he =>
    Nat.not_dvd_of_pos_of_lt hk hk' (hN ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr he)
  obtain ⟨b,c,hb,hell,e,he⟩ := exists_tate_normal_form E P
    (by simpa using hn (k := 1) (by decide) (by omega)) (hn (by decide) (by omega))
    (hn (by decide) (by omega))
  exact ⟨b,c,hb,hell,(e.addOrderOf_eq _).symm.trans (he ▸ hN)⟩
end Submission.Lib.TateNormalForm
