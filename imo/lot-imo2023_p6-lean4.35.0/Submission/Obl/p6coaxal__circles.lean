import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.p6coaxal.circles`

In the model, the circumcircle of each of the three triangles is described by the
explicit circle equation given in the statement.  The proof has two parts:

* a general lemma: if a quadratic of the form `Q(X,Y) + uX + vY + w` vanishes at the
  three vertices of an affinely independent triangle, then its zero set is exactly the
  circumcircle of the triangle (both are the unique circle through the three points);
* the verification that the coefficients of the statement have this property, which is
  a direct algebraic computation.

Writing `z = X + Yω` with `ω = exp (2πi/3)`, we have `X = z.re + z.im/√3`,
`Y = 2 z.im/√3` and `|z|^2 = X^2 - XY + Y^2`.
-/

namespace Submission.Obl.p6coaxal__circles

noncomputable section

lemma sqrt3_sq : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma sqrt3_ne_zero : (Real.sqrt 3 : ℝ) ≠ 0 := by positivity

/-- `ω = exp (2πi/3) = -1/2 + (√3/2) i`. -/
def ω : ℂ := Complex.exp ((2 * Real.pi / 3) * Complex.I)

lemma ω_re : ω.re = -(1 / 2 : ℝ) := by
  have hc : (2 * (Real.pi : ℂ) / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) := by push_cast; ring
  have h : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  simp only [ω, hc, Complex.exp_ofReal_mul_I_re, h, Real.cos_pi_sub, Real.cos_pi_div_three]

lemma ω_im : ω.im = Real.sqrt 3 / 2 := by
  have hc : (2 * (Real.pi : ℂ) / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) := by push_cast; ring
  have h : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  simp only [ω, hc, Complex.exp_ofReal_mul_I_im, h, Real.sin_pi_sub, Real.sin_pi_div_three]

lemma ω_sq : ω ^ 2 = -1 - ω := by
  have hω : ω = ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩ := Complex.ext ω_re ω_im
  rw [hω]
  apply Complex.ext <;>
    simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im] <;>
    nlinarith [sqrt3_sq]

/-- First coordinate `X` of `z = X + Yω`. -/
def cx (z : ℂ) : ℝ := z.re + z.im / Real.sqrt 3

/-- Second coordinate `Y` of `z = X + Yω`. -/
def cy (z : ℂ) : ℝ := 2 * z.im / Real.sqrt 3

/-- `Q(X,Y) = X^2 - XY + Y^2 = |X + Yω|^2`. -/
def Q (x y : ℝ) : ℝ := x ^ 2 - x * y + y ^ 2

/-- The quadratic form of a circle equation. -/
def quad (z : ℂ) (u v w : ℝ) : ℝ := Q (cx z) (cy z) + u * cx z + v * cy z + w

lemma cx_ofReal (x : ℝ) : cx (x : ℂ) = x := by simp [cx]
lemma cy_ofReal (x : ℝ) : cy (x : ℂ) = 0 := by simp [cy]

lemma cx_add_ω (a b : ℝ) : cx ((a : ℂ) + (b : ℂ) * ω) = a := by
  have hω : ω = ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩ := Complex.ext ω_re ω_im
  rw [hω]
  simp only [cx, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero, zero_mul, zero_add]
  field_simp
  ring

lemma cy_add_ω (a b : ℝ) : cy ((a : ℂ) + (b : ℂ) * ω) = b := by
  have hω : ω = ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩ := Complex.ext ω_re ω_im
  rw [hω]
  simp only [cy, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero, zero_mul, zero_add]
  field_simp

lemma cx_ω : cx ω = 0 := by simpa using cx_add_ω 0 1
lemma cy_ω : cy ω = 1 := by simpa using cy_add_ω 0 1

lemma cx_mul_ω (q : ℝ) : cx ((q : ℂ) * ω) = 0 := by simpa using cx_add_ω 0 q
lemma cy_mul_ω (q : ℝ) : cy ((q : ℂ) * ω) = q := by simpa using cy_add_ω 0 q

lemma mul_ω_sq_eq (r : ℝ) : (r : ℂ) * ω ^ 2 = ((-r : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * ω := by
  rw [ω_sq]; push_cast; ring

lemma cx_mul_ω_sq (r : ℝ) : cx ((r : ℂ) * ω ^ 2) = -r := by
  rw [mul_ω_sq_eq, cx_add_ω]

lemma cy_mul_ω_sq (r : ℝ) : cy ((r : ℂ) * ω ^ 2) = -r := by
  rw [mul_ω_sq_eq, cy_add_ω]

lemma cx_ω_sq : cx (ω ^ 2) = -1 := by
  simpa using cx_mul_ω_sq (1 : ℝ)

lemma cy_ω_sq : cy (ω ^ 2) = -1 := by
  simpa using cy_mul_ω_sq (1 : ℝ)

lemma normSq_eq_Q (z : ℂ) : Complex.normSq z = Q (cx z) (cy z) := by
  simp only [Q, cx, cy, Complex.normSq_apply]
  field_simp
  nlinarith [sqrt3_sq]

/-- The centre of the circle `quad z u v w = 0`. -/
def center (u v : ℝ) : ℂ := ⟨-u / 2, -(u + 2 * v) / (2 * Real.sqrt 3)⟩

lemma quad_eq_normSq_sub (z : ℂ) (u v w : ℝ) :
    quad z u v w = Complex.normSq (z - center u v) - (Complex.normSq (center u v) - w) := by
  simp only [quad, Q, cx, cy, center, Complex.normSq_sub, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  field_simp
  nlinarith [sqrt3_sq]

lemma mem_sphere_iff_quad {u v w : ℝ} (hR : 0 ≤ Complex.normSq (center u v) - w) (z : ℂ) :
    z ∈ (⟨center u v, Real.sqrt (Complex.normSq (center u v) - w)⟩ :
      EuclideanGeometry.Sphere ℂ) ↔
      quad z u v w = 0 := by
  have hmem : z ∈ (⟨center u v, Real.sqrt (Complex.normSq (center u v) - w)⟩ :
      EuclideanGeometry.Sphere ℂ) ↔
      dist z (center u v) = Real.sqrt (Complex.normSq (center u v) - w) :=
    EuclideanGeometry.mem_sphere
  rw [hmem, quad_eq_normSq_sub, dist_eq_norm z (center u v), sub_eq_zero]
  rw [Complex.normSq_eq_norm_sq (z - center u v)]
  have hsq : Real.sqrt (Complex.normSq (center u v) - w) ^ 2 =
      Complex.normSq (center u v) - w := Real.sq_sqrt hR
  constructor
  · intro h; rw [h]; exact hsq
  · intro h
    have h2 : ‖z - center u v‖ ^ 2 = Real.sqrt (Complex.normSq (center u v) - w) ^ 2 := by
      rw [hsq]; exact h
    exact (sq_eq_sq₀ (norm_nonneg (z - center u v)) (Real.sqrt_nonneg _)).mp h2

/-- **The circle through three points.**  If a quadratic of the form
`Q(X,Y) + uX + vY + w` vanishes at the three vertices of an affinely independent
triangle in `ℂ`, then its zero set is the circumcircle of the triangle. -/
theorem mem_circumsphere_iff_quad {z₁ z₂ z₃ : ℂ}
    (h : AffineIndependent ℝ ![z₁, z₂, z₃]) {u v w : ℝ}
    (h₁ : quad z₁ u v w = 0) (h₂ : quad z₂ u v w = 0) (h₃ : quad z₃ u v w = 0) :
    ∀ z : ℂ, (z ∈ (⟨![z₁, z₂, z₃], h⟩ : Affine.Triangle ℝ ℂ).circumsphere) ↔
      quad z u v w = 0 := by
  have hR : 0 ≤ Complex.normSq (center u v) - w := by
    have hq := quad_eq_normSq_sub z₁ u v w
    rw [h₁] at hq
    have heq : Complex.normSq (z₁ - center u v) = Complex.normSq (center u v) - w := by
      linarith
    rw [← heq]
    exact Complex.normSq_nonneg _
  let S : EuclideanGeometry.Sphere ℂ :=
    ⟨center u v, Real.sqrt (Complex.normSq (center u v) - w)⟩
  have hS : S = (⟨![z₁, z₂, z₃], h⟩ : Affine.Triangle ℝ ℂ).circumsphere := by
    refine (Affine.Simplex.circumsphere_unique_dist_eq
      (⟨![z₁, z₂, z₃], h⟩ : Affine.Triangle ℝ ℂ)).2 S ⟨?_, ?_⟩
    · rw [Affine.Simplex.affineSpan_eq_top _ (by rw [Complex.finrank_real_complex])]
      simp
    · rintro x ⟨i, rfl⟩
      fin_cases i
      · show ![z₁, z₂, z₃] 0 ∈ S
        exact (mem_sphere_iff_quad hR z₁).2 h₁
      · show ![z₁, z₂, z₃] 1 ∈ S
        exact (mem_sphere_iff_quad hR z₂).2 h₂
      · show ![z₁, z₂, z₃] 2 ∈ S
        exact (mem_sphere_iff_quad hR z₃).2 h₃
  intro z
  rw [← hS]
  exact mem_sphere_iff_quad hR z

/-! ### The coefficients appearing in the statement -/

/-- The `X`-coordinate of `A₂`. -/
def a2x (q r : ℝ) : ℝ := -(r * (1 - q)) / (1 - q * r)

/-- The `Y`-coordinate of `A₂`. -/
def a2y (q r : ℝ) : ℝ := (q - r) / (1 - q * r)

/-- The `Y`-coefficient of the first circle equation. -/
def a2v (p q r : ℝ) : ℝ :=
  ((1 + p) * a2x q r - p - (a2x q r ^ 2 - a2x q r * a2y q r + a2y q r ^ 2)) / a2y q r

/-- The `X`-coordinate of `B₂`. -/
def b2x (p r : ℝ) : ℝ := (p - r) / (1 - p * r)

/-- The `Y`-coordinate of `B₂`. -/
def b2y (p r : ℝ) : ℝ := -(r * (1 - p)) / (1 - p * r)

/-- The `X`-coefficient of the second circle equation. -/
def b2u (p q r : ℝ) : ℝ :=
  ((1 + q) * b2y p r - q - (b2x p r ^ 2 - b2x p r * b2y p r + b2y p r ^ 2)) / b2x p r

/-- The `X`-coordinate of `C₂`. -/
def c2x (p q : ℝ) : ℝ := p * (1 - q) / (1 - p * q)

/-- The `Y`-coordinate of `C₂`. -/
def c2y (p q : ℝ) : ℝ := q * (1 - p) / (1 - p * q)

/-- The `X`-coefficient of the third circle equation. -/
def c2u (p q r : ℝ) : ℝ :=
  (-r - (1 + r) * c2y p q - (c2x p q ^ 2 - c2x p q * c2y p q + c2y p q ^ 2)) /
    (c2x p q - c2y p q)

/-! ### The three vertices of each triangle satisfy the equation -/

lemma quad_one (p q r : ℝ) : quad (1 : ℂ) (-(1 + p)) (a2v p q r) p = 0 := by
  simp only [quad, Q, cx, cy, Complex.one_re, Complex.one_im, zero_div, add_zero,
    mul_zero, one_pow, sub_zero, zero_add]
  ring

lemma quad_p (p q r : ℝ) : quad ((p : ℝ) : ℂ) (-(1 + p)) (a2v p q r) p = 0 := by
  simp only [quad, Q, cx_ofReal, cy_ofReal, mul_zero, add_zero, zero_add]
  ring

lemma quad_A2 (p q r : ℝ) (hb : a2y q r ≠ 0) :
    quad (((a2x q r : ℝ) : ℂ) + ((a2y q r : ℝ) : ℂ) * ω) (-(1 + p)) (a2v p q r) p = 0 := by
  simp only [quad, Q, cx_add_ω, cy_add_ω, a2v]
  field_simp [hb]
  ring

lemma quad_ω (p q r : ℝ) : quad ω (b2u p q r) (-(1 + q)) q = 0 := by
  simp only [quad, Q, cx_ω, cy_ω]
  ring

lemma quad_qω (p q r : ℝ) : quad ((q : ℂ) * ω) (b2u p q r) (-(1 + q)) q = 0 := by
  simp only [quad, Q, cx_mul_ω, cy_mul_ω]
  ring

lemma quad_B2 (p q r : ℝ) (hc : b2x p r ≠ 0) :
    quad (((b2x p r : ℝ) : ℂ) + ((b2y p r : ℝ) : ℂ) * ω) (b2u p q r) (-(1 + q)) q = 0 := by
  simp only [quad, Q, cx_add_ω, cy_add_ω, b2u]
  field_simp [hc]
  ring

lemma quad_ω_sq (p q r : ℝ) : quad (ω ^ 2) (c2u p q r) (1 + r - c2u p q r) r = 0 := by
  simp only [quad, Q, cx_ω_sq, cy_ω_sq]
  ring

lemma quad_rω_sq (p q r : ℝ) :
    quad ((r : ℂ) * ω ^ 2) (c2u p q r) (1 + r - c2u p q r) r = 0 := by
  simp only [quad, Q, cx_mul_ω_sq, cy_mul_ω_sq]
  ring

lemma quad_C2 (p q r : ℝ) (hne : c2x p q - c2y p q ≠ 0) :
    quad (((c2x p q : ℝ) : ℂ) + ((c2y p q : ℝ) : ℂ) * ω)
      (c2u p q r) (1 + r - c2u p q r) r = 0 := by
  simp only [quad, Q, cx_add_ω, cy_add_ω, c2u]
  field_simp [hne]
  ring

/-! ### Non-degeneracy: the affine independence hypothesis gives the non-vanishing
of the denominators in the coefficients -/

lemma collinear_real_triple (x y z : ℝ) :
    Collinear ℝ ({(x : ℂ), (y : ℂ), (z : ℂ)} : Set ℂ) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨0, 1, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨x, by simp [RCLike.real_smul_eq_coe_mul]⟩
  · exact ⟨y, by simp [RCLike.real_smul_eq_coe_mul]⟩
  · exact ⟨z, by simp [RCLike.real_smul_eq_coe_mul]⟩

lemma collinear_smul_triple (v : ℂ) (x y : ℝ) :
    Collinear ℝ ({v, (x : ℂ) * v, (y : ℂ) * v} : Set ℂ) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨0, v, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨1, by simp⟩
  · exact ⟨x, by simp [RCLike.real_smul_eq_coe_mul]⟩
  · exact ⟨y, by simp [RCLike.real_smul_eq_coe_mul]⟩

lemma a2y_ne_zero {p q r : ℝ}
    (h : AffineIndependent ℝ ![(1 : ℂ), (p : ℂ),
      ((a2x q r : ℝ) : ℂ) + ((a2y q r : ℝ) : ℂ) * ω]) : a2y q r ≠ 0 := by
  intro hb
  have hnc := affineIndependent_iff_not_collinear_set.mp h
  have hz : ((a2x q r : ℝ) : ℂ) + ((a2y q r : ℝ) : ℂ) * ω = ((a2x q r : ℝ) : ℂ) := by
    rw [hb]; simp
  rw [hz] at hnc
  have hcol : Collinear ℝ ({(1 : ℂ), (p : ℂ), ((a2x q r : ℝ) : ℂ)} : Set ℂ) :=
    collinear_real_triple 1 p (a2x q r)
  exact hnc hcol

lemma b2x_ne_zero {p q r : ℝ}
    (h : AffineIndependent ℝ ![ω, ((q : ℂ) * ω),
      ((b2x p r : ℝ) : ℂ) + ((b2y p r : ℝ) : ℂ) * ω]) : b2x p r ≠ 0 := by
  intro ha
  have hnc := affineIndependent_iff_not_collinear_set.mp h
  have hz : ((b2x p r : ℝ) : ℂ) + ((b2y p r : ℝ) : ℂ) * ω = ((b2y p r : ℝ) : ℂ) * ω := by
    rw [ha]; simp
  rw [hz] at hnc
  have hcol : Collinear ℝ ({ω, (q : ℂ) * ω, ((b2y p r : ℝ) : ℂ) * ω} : Set ℂ) :=
    collinear_smul_triple ω q (b2y p r)
  exact hnc hcol

lemma c2xy_ne {p q r : ℝ}
    (h : AffineIndependent ℝ ![ω ^ 2, ((r : ℂ) * ω ^ 2),
      ((c2x p q : ℝ) : ℂ) + ((c2y p q : ℝ) : ℂ) * ω]) : c2x p q - c2y p q ≠ 0 := by
  intro he
  have hxy : c2x p q = c2y p q := sub_eq_zero.mp he
  have hnc := affineIndependent_iff_not_collinear_set.mp h
  have hz : ((c2x p q : ℝ) : ℂ) + ((c2y p q : ℝ) : ℂ) * ω =
      ((-(c2x p q) : ℝ) : ℂ) * ω ^ 2 := by
    rw [hxy, ω_sq]; push_cast; ring
  rw [hz] at hnc
  have hcol : Collinear ℝ
      ({ω ^ 2, (r : ℂ) * ω ^ 2, ((-(c2x p q) : ℝ) : ℂ) * ω ^ 2} : Set ℂ) :=
    collinear_smul_triple (ω ^ 2) r (-(c2x p q))
  exact hnc hcol

end

end Submission.Obl.p6coaxal__circles

open Submission.Obl.p6coaxal__circles

theorem Submission.p6coaxal.circles : ∀ p q r : ℝ, p ∈ Set.Ioo (-1/2 : ℝ) 1 → q ∈ Set.Ioo (-1/2 : ℝ) 1 → r ∈ Set.Ioo (-1/2 : ℝ) 1 → (∀ (h : AffineIndependent ℝ ![1, (p : ℂ), (((-(r * (1 - q)) / (1 - q * r) : ℝ) : ℂ) + (((q - r) / (1 - q * r) : ℝ) : ℂ) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)))]) (z : Complex), (z ∈ (⟨![1, (p : ℂ), (((-(r * (1 - q)) / (1 - q * r) : ℝ) : ℂ) + (((q - r) / (1 - q * r) : ℝ) : ℂ) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)))], h⟩ : Affine.Triangle ℝ Complex).circumsphere ↔ (((z.re + z.im / Real.sqrt 3)) ^ 2 - ((z.re + z.im / Real.sqrt 3)) * ((2 * z.im / Real.sqrt 3)) + ((2 * z.im / Real.sqrt 3)) ^ 2 + (-(1 + p)) * ((z.re + z.im / Real.sqrt 3)) + ((((1 + p) * (-(r * (1 - q)) / (1 - q * r)) - p - ((-(r * (1 - q)) / (1 - q * r)) ^ 2 - (-(r * (1 - q)) / (1 - q * r)) * ((q - r) / (1 - q * r)) + ((q - r) / (1 - q * r)) ^ 2)) / ((q - r) / (1 - q * r)))) * ((2 * z.im / Real.sqrt 3)) + (p) = 0))) ∧ (∀ (h : AffineIndependent ℝ ![(Complex.exp ((2 * Real.pi / 3) * Complex.I)), (q : ℂ) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)), ((((p - r) / (1 - p * r) : ℝ) : ℂ) + ((-(r * (1 - p)) / (1 - p * r) : ℝ) : ℂ) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)))]) (z : Complex), (z ∈ (⟨![(Complex.exp ((2 * Real.pi / 3) * Complex.I)), (q : ℂ) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)), ((((p - r) / (1 - p * r) : ℝ) : ℂ) + ((-(r * (1 - p)) / (1 - p * r) : ℝ) : ℂ) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)))], h⟩ : Affine.Triangle ℝ Complex).circumsphere ↔ (((z.re + z.im / Real.sqrt 3)) ^ 2 - ((z.re + z.im / Real.sqrt 3)) * ((2 * z.im / Real.sqrt 3)) + ((2 * z.im / Real.sqrt 3)) ^ 2 + ((((1 + q) * (-(r * (1 - p)) / (1 - p * r)) - q - (((p - r) / (1 - p * r)) ^ 2 - ((p - r) / (1 - p * r)) * (-(r * (1 - p)) / (1 - p * r)) + (-(r * (1 - p)) / (1 - p * r)) ^ 2)) / ((p - r) / (1 - p * r)))) * ((z.re + z.im / Real.sqrt 3)) + (-(1 + q)) * ((2 * z.im / Real.sqrt 3)) + (q) = 0))) ∧ (∀ (h : AffineIndependent ℝ ![(Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2, (r : ℂ) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2, (((p * (1 - q) / (1 - p * q) : ℝ) : ℂ) + ((q * (1 - p) / (1 - p * q) : ℝ) : ℂ) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)))]) (z : Complex), (z ∈ (⟨![(Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2, (r : ℂ) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2, (((p * (1 - q) / (1 - p * q) : ℝ) : ℂ) + ((q * (1 - p) / (1 - p * q) : ℝ) : ℂ) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)))], h⟩ : Affine.Triangle ℝ Complex).circumsphere ↔ (((z.re + z.im / Real.sqrt 3)) ^ 2 - ((z.re + z.im / Real.sqrt 3)) * ((2 * z.im / Real.sqrt 3)) + ((2 * z.im / Real.sqrt 3)) ^ 2 + (((-r - (1 + r) * (q * (1 - p) / (1 - p * q)) - ((p * (1 - q) / (1 - p * q)) ^ 2 - (p * (1 - q) / (1 - p * q)) * (q * (1 - p) / (1 - p * q)) + (q * (1 - p) / (1 - p * q)) ^ 2)) / (p * (1 - q) / (1 - p * q) - q * (1 - p) / (1 - p * q)))) * ((z.re + z.im / Real.sqrt 3)) + ((1 + r - ((-r - (1 + r) * (q * (1 - p) / (1 - p * q)) - ((p * (1 - q) / (1 - p * q)) ^ 2 - (p * (1 - q) / (1 - p * q)) * (q * (1 - p) / (1 - p * q)) + (q * (1 - p) / (1 - p * q)) ^ 2)) / (p * (1 - q) / (1 - p * q) - q * (1 - p) / (1 - p * q))))) * ((2 * z.im / Real.sqrt 3)) + (r) = 0))) := by
  intro p q r hp hq hr
  refine ⟨?_, ?_, ?_⟩
  · -- first triangle: `1, p, A₂`
    intro h z
    have h₁ : quad (1 : ℂ) (-(1 + p)) (a2v p q r) p = 0 := quad_one p q r
    have h₂ : quad ((p : ℝ) : ℂ) (-(1 + p)) (a2v p q r) p = 0 := quad_p p q r
    have h₃ : quad (((a2x q r : ℝ) : ℂ) + ((a2y q r : ℝ) : ℂ) * ω)
        (-(1 + p)) (a2v p q r) p = 0 :=
      quad_A2 p q r (a2y_ne_zero h)
    have hmain := mem_circumsphere_iff_quad (z₁ := (1 : ℂ)) (z₂ := ((p : ℝ) : ℂ))
      (z₃ := ((a2x q r : ℝ) : ℂ) + ((a2y q r : ℝ) : ℂ) * ω) h h₁ h₂ h₃ z
    simpa [quad, Q, cx, cy, a2x, a2y, a2v, ω] using hmain
  · -- second triangle: `ω, qω, B₂`
    intro h z
    have h₁ : quad ω (b2u p q r) (-(1 + q)) q = 0 := quad_ω p q r
    have h₂ : quad ((q : ℂ) * ω) (b2u p q r) (-(1 + q)) q = 0 := quad_qω p q r
    have h₃ : quad (((b2x p r : ℝ) : ℂ) + ((b2y p r : ℝ) : ℂ) * ω)
        (b2u p q r) (-(1 + q)) q = 0 :=
      quad_B2 p q r (b2x_ne_zero h)
    have hmain := mem_circumsphere_iff_quad (z₁ := ω) (z₂ := (q : ℂ) * ω)
      (z₃ := ((b2x p r : ℝ) : ℂ) + ((b2y p r : ℝ) : ℂ) * ω) h h₁ h₂ h₃ z
    simpa [quad, Q, cx, cy, b2x, b2y, b2u, ω] using hmain
  · -- third triangle: `ω², rω², C₂`
    intro h z
    have h₁ : quad (ω ^ 2) (c2u p q r) (1 + r - c2u p q r) r = 0 := quad_ω_sq p q r
    have h₂ : quad ((r : ℂ) * ω ^ 2) (c2u p q r) (1 + r - c2u p q r) r = 0 :=
      quad_rω_sq p q r
    have h₃ : quad (((c2x p q : ℝ) : ℂ) + ((c2y p q : ℝ) : ℂ) * ω)
        (c2u p q r) (1 + r - c2u p q r) r = 0 :=
      quad_C2 p q r (c2xy_ne h)
    have hmain := mem_circumsphere_iff_quad (z₁ := ω ^ 2) (z₂ := (r : ℂ) * ω ^ 2)
      (z₃ := ((c2x p q : ℝ) : ℂ) + ((c2y p q : ℝ) : ℂ) * ω) h h₁ h₂ h₃ z
    simpa [quad, Q, cx, cy, c2x, c2y, c2u, ω] using hmain
