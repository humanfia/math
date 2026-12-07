import Submission.Lib.VeluSevenChart.ChartAlgebra
namespace Submission.Lib.VeluSevenChart
variable {K : Type*} [Field K]
namespace Quad
def atX (x : K) (p : Quad K) := p.a + p.b*x + p.c*x^2
private theorem at_step {r : Quad K} {x : K} (hr : x^3 = r.a + r.b*x + r.c*x^2)
    (q : K) (p : Quad K) : (step r q p).atX x = (x-q)*p.atX x := by
  unfold step atX
  linear_combination -p.c*hr
private theorem at_factors {r : Quad K} {x : K} (hr : x^3 = r.a + r.b*x + r.c*x^2)
    (qs : List K) (p : Quad K) : (factors r qs p).atX x =
      (qs.map (fun q => x-q)).prod * p.atX x := by
  induction qs generalizing p with
  | nil => simp [factors]
  | cons q qs ih =>
    rw [show factors r (q::qs) p = factors r qs (step r q p) from rfl, ih, at_step hr]
    simp; ring
private theorem at_plus (p q : Quad K) (x : K) : (plus p q).atX x = p.atX x + q.atX x := by
  simp [plus, atX]; ring
private theorem at_minus (p q : Quad K) (x : K) : (minus p q).atX x = p.atX x - q.atX x := by
  simp [minus, atX]; ring
private theorem at_scale (s : K) (p : Quad K) (x : K) : (scale s p).atX x = s*p.atX x := by
  simp [scale, atX]; ring
private theorem at_one (x : K) : (one : Quad K).atX x = 1 := by simp [one, atX]
theorem columns_at {t l m x : K}
    (hx : (l*x+m)^2 = cubic (qa t) (qb t) (qc t) x) :
    let h := columns t l m
    h.1.atX x = (den t x)^3 ∧ h.2.1.atX x = xNum t x * den t x ∧
      h.2.2.atX x = (l*x+m)*yNum t x := by
  have hr : x^3 = (rel t l m).a + (rel t l m).b*x + (rel t l m).c*x^2 := by
    dsimp [rel, cubic] at *
    linear_combination -hx
  simp only [columns, poleX, poleY, at_plus, at_scale, at_minus, at_step hr, at_factors hr,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, at_one, den, xNum, yNum,
    den, numTerm, derTerm]
  constructor
  · ring
  constructor <;> ring
private theorem det_at (p q h : Quad K) (x z w : K) :
    det ⟨p.atX x,q.atX x,h.atX x⟩ ⟨p.atX z,q.atX z,h.atX z⟩ ⟨p.atX w,q.atX w,h.atX w⟩ =
      (z-x)*(w-x)*(w-z)*det p q h := by
  unfold det atX
  ring
end Quad
def imageX (t x : K) := xNum t x / (den t x)^2
def imageY (t x y : K) := y*yNum t x / (den t x)^3
variable [CharZero K]
theorem image_equation {t x y : K} (hx : den t x ≠ 0)
    (hy : y^2 = cubic (qa t) (qb t) (qc t) x) :
    (imageY t x y)^2 = cubic (qa t) (newB t) (newC t) (imageX t x) := by
  have h := curve_identity t x
  unfold curveCheck at h
  unfold imageY imageX cubic
  field_simp
  rw [hy]
  linear_combination h
/-- Collinear source points with finite images have collinear images. -/
theorem image_collinear (t l m x z w : K)
    (hx : (l*x+m)^2 = cubic (qa t) (qb t) (qc t) x)
    (hz : (l*z+m)^2 = cubic (qa t) (qb t) (qc t) z)
    (hw : (l*w+m)^2 = cubic (qa t) (qb t) (qc t) w)
    (hdx : den t x ≠ 0) (hdz : den t z ≠ 0) (hdw : den t w ≠ 0) :
    (imageY t w (l*w+m) - imageY t x (l*x+m))*(imageX t x - imageX t z) =
      (imageY t x (l*x+m) - imageY t z (l*z+m))*(imageX t w - imageX t x) := by
  let h := Quad.columns t l m
  have hc := Quad.det_at h.1 h.2.1 h.2.2 x z w
  have h0 : Quad.det h.1 h.2.1 h.2.2 = 0 := chord_identity t l m
  obtain ⟨hx₁,hx₂,hx₃⟩ := Quad.columns_at hx
  obtain ⟨hz₁,hz₂,hz₃⟩ := Quad.columns_at hz
  obtain ⟨hw₁,hw₂,hw₃⟩ := Quad.columns_at hw
  rw [h0, mul_zero] at hc
  dsimp only [h] at hc
  rw [hx₁,hx₂,hx₃,hz₁,hz₂,hz₃,hw₁,hw₂,hw₃] at hc
  simp only [Quad.det] at hc
  unfold imageX imageY
  field_simp
  linear_combination -(den t x)^2 * hc
/-- Three distinct intersections of a secant with a monic cubic give the
two affine addition formulas. -/
theorem third_on_chord {a b c x z w y v u : K}
    (hx : y^2 = cubic a b c x) (hz : v^2 = cubic a b c z) (hw : u^2 = cubic a b c w)
    (hxz : x ≠ z) (hxw : x ≠ w) (hzw : z ≠ w)
    (hcol : (u-y)*(x-z) = (y-v)*(w-x)) :
    let l := (y-v)/(x-z)
    w = l^2-a-x-z ∧ -u = -(l*(w-x)+y) := by
  let l := (y-v)/(x-z)
  let m := y-l*x
  have hl : l*(x-z) = y-v := div_mul_cancel₀ _ (sub_ne_zero.mpr hxz)
  have h₁ : y = l*x+m := by dsimp [m]; ring
  have h₂ : v = l*z+m := by dsimp [m]; linear_combination hl
  have h₃ : u = l*w+m := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxz)
    dsimp [m]
    linear_combination hcol - (w-x)*hl
  have pair {i j : K} (hij : i ≠ j) (hi : (l*i+m)^2 = cubic a b c i)
      (hj : (l*j+m)^2 = cubic a b c j) :
      i^2+i*j+j^2+(a-l^2)*(i+j)+b-2*l*m = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hij)
    unfold cubic at hi hj
    linear_combination hj-hi
  rw [h₁] at hx
  rw [h₂] at hz
  rw [h₃] at hw
  change w = l^2-a-x-z ∧ -u = -(l*(w-x)+y)
  constructor
  · apply mul_right_cancel₀ (sub_ne_zero.mpr hzw)
    linear_combination pair hxz hx hz - pair hxw hx hw
  · dsimp [m] at h₃
    linear_combination -h₃
end Submission.Lib.VeluSevenChart
