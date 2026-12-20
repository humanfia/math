import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# Complex-number helpers for `p6coaxal.coordinates`

The model point `ω = exp(2πi/3)`, the two real coordinate functionals `X`, `Y` defined by
`z = X(z) + Y(z)·ω`, the line equation in these coordinates, and the basic fact that a point
equidistant from `ω` and `ω²` is real.
-/

namespace Submission.Obl.p6coaxal__coordinates

noncomputable section

/-- The primitive cube root of unity `ω = exp(2πi/3)`. -/
noncomputable def w : ℂ := Complex.exp ((2 * Real.pi / 3) * Complex.I)

lemma w_re : w.re = -1/2 := by
  rw [w, show (2 * (Real.pi : ℂ) / 3 * Complex.I) = (((2 * Real.pi / 3 : ℝ)) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_ofReal_mul_I_re]
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring]
  rw [Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

lemma w_im : w.im = Real.sqrt 3 / 2 := by
  rw [w, show (2 * (Real.pi : ℂ) / 3 * Complex.I) = (((2 * Real.pi / 3 : ℝ)) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_ofReal_mul_I_im]
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring]
  rw [Real.sin_pi_sub, Real.sin_pi_div_three]

lemma w_cube : w^3 = 1 := by
  have hw : w = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    rw [w]; congr 1; push_cast; ring
  rw [hw, ← Complex.exp_nat_mul]
  have harg : ((3 : ℕ) : ℂ) * (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_two_pi_mul_I]

lemma w_ne_one : w ≠ 1 := by
  intro h1
  have him : w.im = (1:ℂ).im := by rw [h1]
  rw [w_im] at him
  simp only [Complex.one_im] at him
  have hpos : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  linarith

lemma w_sq_add_one : w^2 + w + 1 = 0 := by
  have h : (w - 1) * (w^2 + w + 1) = w^3 - 1 := by ring
  have h2 : (w - 1) * (w^2 + w + 1) = 0 := by rw [h, w_cube]; ring
  rcases mul_eq_zero.mp h2 with h1 | h1
  · exact absurd (sub_eq_zero.mp h1) w_ne_one
  · exact h1

lemma w_sq_eq : w^2 = -1 - w := by linear_combination w_sq_add_one

lemma w_ne_zero : w ≠ 0 := by
  intro h
  have h3 := w_cube
  rw [h] at h3
  norm_num at h3

lemma w_mul_w_sq : w * w^2 = 1 := by linear_combination w_cube

lemma w_sq_mul_w : w^2 * w = 1 := by linear_combination w_cube

lemma w_four : w^4 = w := by
  calc w^4 = w^3 * w := by ring
    _ = 1 * w := by rw [w_cube]
    _ = w := by ring

lemma w_sq_re : (w^2).re = -1/2 := by
  rw [w_sq_eq]
  simp [w_re]
  norm_num

lemma w_sq_im : (w^2).im = -(Real.sqrt 3 / 2) := by
  rw [w_sq_eq]
  simp [w_im]

lemma norm_w : ‖w‖ = 1 := by
  rw [w, show (2 * (Real.pi : ℂ) / 3 * Complex.I) = (((2 * Real.pi / 3 : ℝ)) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma norm_w_sq : ‖w^2‖ = 1 := by
  rw [norm_pow, norm_w, one_pow]

/-- The real coordinate `X` of `z` in the basis `1, ω`. -/
noncomputable def lcX : ℂ →ₗ[ℝ] ℝ where
  toFun z := z.re + z.im / Real.sqrt 3
  map_add' a b := by simp [Complex.add_re, Complex.add_im]; ring
  map_smul' t a := by simp [Complex.smul_re, Complex.smul_im]; ring

/-- The real coordinate `Y` of `z` in the basis `1, ω`. -/
noncomputable def lcY : ℂ →ₗ[ℝ] ℝ where
  toFun z := 2 * z.im / Real.sqrt 3
  map_add' a b := by simp [Complex.add_im]; ring
  map_smul' t a := by simp [Complex.smul_im]; ring

lemma lcX_one : lcX 1 = 1 := by simp [lcX]
lemma lcY_one : lcY 1 = 0 := by simp [lcY]

lemma lcX_w : lcX w = 0 := by
  simp only [lcX, LinearMap.coe_mk, AddHom.coe_mk, w_re, w_im]
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp
  ring

lemma lcY_w : lcY w = 1 := by
  simp only [lcY, LinearMap.coe_mk, AddHom.coe_mk, w_im]
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp

lemma lcX_w_sq : lcX (w^2) = -1 := by
  rw [w_sq_eq]
  simp [lcX_one, lcX_w]

lemma lcY_w_sq : lcY (w^2) = -1 := by
  rw [w_sq_eq]
  simp [lcY_one, lcY_w]

lemma lcX_ofReal_mul (r : ℝ) (z : ℂ) : lcX ((r:ℂ) * z) = r * lcX z := by
  have h : (r:ℂ) * z = r • z := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.smul_re, Complex.smul_im]
  rw [h, map_smul, smul_eq_mul]

lemma lcY_ofReal_mul (r : ℝ) (z : ℂ) : lcY ((r:ℂ) * z) = r * lcY z := by
  have h : (r:ℂ) * z = r • z := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.smul_re, Complex.smul_im]
  rw [h, map_smul, smul_eq_mul]

/-- Every complex number is `X(z) + Y(z)·ω`. -/
lemma repr (z : ℂ) : (lcX z : ℂ) + (lcY z : ℂ) * w = z := by
  have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_im, lcX, lcY, LinearMap.coe_mk, AddHom.coe_mk, w_re, w_im]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, lcX, lcY, LinearMap.coe_mk, AddHom.coe_mk, w_re, w_im]
    field_simp
    ring

/-- The equation of the line through two points, in `X, Y` coordinates. -/
lemma line_equation {a b z : ℂ} (h : z ∈ line[ℝ, a, b]) :
    (lcY b - lcY a) * (lcX z - lcX a) = (lcX b - lcX a) * (lcY z - lcY a) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at h
  obtain ⟨t, ht⟩ := h
  have hx : lcX z = t * (lcX b - lcX a) + lcX a := by
    rw [← ht, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, map_add, map_smul, map_sub]
    ring
  have hy : lcY z = t * (lcY b - lcY a) + lcY a := by
    rw [← ht, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, map_add, map_smul, map_sub]
    ring
  rw [hx, hy]
  ring

lemma normSq_sub_mul_w (x y : ℝ) : Complex.normSq ((x:ℂ) - (y:ℂ)*w) = x^2 + x*y + y^2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, w_re, w_im, mul_zero, sub_zero, zero_mul, sub_neg_eq_add]
  have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma normSq_sub_mul_w_sq (x y : ℝ) : Complex.normSq ((x:ℂ) - (y:ℂ)*(w^2)) = x^2 + x*y + y^2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, w_sq_re, w_sq_im, mul_zero, sub_zero, zero_mul, sub_neg_eq_add]
  have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- A point equidistant from `ω` and `ω²` is a real number. -/
lemma real_of_dist_eq (z : ℂ) (h : dist w z = dist z (w^2)) : ∃ p : ℝ, z = (p:ℂ) := by
  have hsq : ‖w - z‖ = ‖z - w^2‖ := by
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h
  have h2 : Complex.normSq (w - z) = Complex.normSq (z - w^2) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hsq]
  rw [Complex.normSq_apply, Complex.normSq_apply] at h2
  simp only [Complex.sub_re, Complex.sub_im, w_re, w_im, w_sq_re, w_sq_im] at h2
  have hpos : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hz : z.im = 0 := by nlinarith
  exact ⟨z.re, Complex.ext rfl (by simp [hz])⟩

lemma norm_eq_of_normSq_eq {a b : ℂ} (h : Complex.normSq a = Complex.normSq b) : ‖a‖ = ‖b‖ := by
  have h2 : ‖a‖^2 = ‖b‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    exact h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h' | h'
  · exact h'
  · have ha : ‖a‖ = 0 := by nlinarith [norm_nonneg a, norm_nonneg b]
    have hb : ‖b‖ = 0 := by linarith
    rw [ha, hb]


lemma lcX_ofReal (x : ℝ) : lcX (x:ℂ) = x := by
  have h : (x:ℂ) = (x:ℂ)*1 := by ring
  rw [h, lcX_ofReal_mul, lcX_one, mul_one]

lemma lcY_ofReal (x : ℝ) : lcY (x:ℂ) = 0 := by
  have h : (x:ℂ) = (x:ℂ)*1 := by ring
  rw [h, lcY_ofReal_mul, lcY_one, mul_zero]

lemma normSq_w : Complex.normSq w = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_w]; norm_num

lemma normSq_w_sq : Complex.normSq (w^2) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_w_sq]; norm_num

lemma normSq_mul_w_sub (x y : ℝ) : Complex.normSq ((x:ℂ)*w - (y:ℂ)) = x^2 + x*y + y^2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, w_re, w_im, mul_zero, sub_zero, zero_mul]
  have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma normSq_mul_w_sq_sub (x y : ℝ) : Complex.normSq ((x:ℂ)*(w^2) - (y:ℂ)) = x^2 + x*y + y^2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, w_sq_re, w_sq_im, mul_zero, sub_zero, zero_mul]
  have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma normSq_mul_w_sub_mul_w_sq (x y : ℝ) :
    Complex.normSq ((x:ℂ)*w - (y:ℂ)*(w^2)) = x^2 + x*y + y^2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, w_re, w_im, w_sq_re, w_sq_im, mul_zero, sub_zero, zero_mul]
  have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma normSq_mul_w_sq_sub_mul_w (x y : ℝ) :
    Complex.normSq ((x:ℂ)*(w^2) - (y:ℂ)*w) = x^2 + x*y + y^2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, w_re, w_im, w_sq_re, w_sq_im, mul_zero, sub_zero, zero_mul]
  have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma dist_eq_of_normSq_sub_eq {a b c d : ℂ}
    (h : Complex.normSq (a - b) = Complex.normSq (c - d)) : dist a b = dist c d := by
  rw [dist_eq_norm, dist_eq_norm, norm_eq_of_normSq_eq h]

/-- `dist (x·ω) (y·ω²) = dist (y·ω²) x`. -/
lemma dist_w_mul_w_sq (x y : ℝ) :
    dist ((x:ℂ)*w) ((y:ℂ)*(w^2)) = dist ((y:ℂ)*(w^2)) (x:ℂ) := by
  apply dist_eq_of_normSq_sub_eq
  rw [normSq_mul_w_sub_mul_w_sq, normSq_mul_w_sq_sub]
  ring

/-- `dist x (y·ω) = dist (y·ω²) x`. -/
lemma dist_real_mul_w (x y : ℝ) :
    dist (x:ℂ) ((y:ℂ)*w) = dist ((y:ℂ)*(w^2)) (x:ℂ) := by
  apply dist_eq_of_normSq_sub_eq
  rw [normSq_sub_mul_w, normSq_mul_w_sq_sub]
  ring

/-- `dist (x·ω²) y = dist y (x·ω)`. -/
lemma dist_mul_w_sq_real (x y : ℝ) :
    dist ((x:ℂ)*(w^2)) (y:ℂ) = dist (y:ℂ) ((x:ℂ)*w) := by
  apply dist_eq_of_normSq_sub_eq
  rw [normSq_mul_w_sq_sub, normSq_sub_mul_w]
  ring

/-- If `z` is equidistant from `ω²` and `1` then `z = q·ω` for some real `q`. -/
lemma exists_smul_w_of_dist (z : ℂ) (h : dist (w^2) z = dist z 1) : ∃ q : ℝ, z = (q:ℂ)*w := by
  set y := (w^2) * z with hy
  have h1 : dist ((w^2)*(w^2)) y = dist (w^2) z := by
    rw [hy, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_w_sq, one_mul]
  have h2 : dist y ((w^2)*1) = dist z 1 := by
    rw [hy, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_w_sq, one_mul]
  have h2' : dist y (w^2) = dist z 1 := by simpa using h2
  have hww : (w^2)*(w^2) = w := by
    rw [show (w^2)*(w^2) = w^4 by ring, w_four]
  have h3 : dist w y = dist y (w^2) := by
    rw [hww] at h1
    rw [h1, h2']
    exact h
  obtain ⟨p, hp⟩ := real_of_dist_eq y h3
  refine ⟨p, ?_⟩
  rw [hy] at hp
  calc z = w^3 * z := by rw [w_cube, one_mul]
    _ = w * ((w^2) * z) := by ring
    _ = w * (p:ℂ) := by rw [hp]
    _ = (p:ℂ) * w := by ring

/-- If `z` is equidistant from `1` and `ω` then `z = r·ω²` for some real `r`. -/
lemma exists_smul_w_sq_of_dist (z : ℂ) (h : dist 1 z = dist z w) : ∃ r : ℝ, z = (r:ℂ)*(w^2) := by
  set y := w * z with hy
  have h1 : dist (w*1) y = dist 1 z := by
    rw [hy, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_w, one_mul]
  have h2 : dist y (w*w) = dist z w := by
    rw [hy, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_w, one_mul]
  have h2' : dist y (w^2) = dist z w := by rw [← h2, show w*w = w^2 by ring]
  have h1' : dist w y = dist 1 z := by simpa using h1
  have h3 : dist w y = dist y (w^2) := by
    rw [h1', h2']
    exact h
  obtain ⟨p, hp⟩ := real_of_dist_eq y h3
  refine ⟨p, ?_⟩
  rw [hy] at hp
  calc z = (w^2) * (w * z) := by rw [← mul_assoc, w_sq_mul_w, one_mul]
    _ = (w^2) * (p:ℂ) := by rw [hp]
    _ = (p:ℂ) * (w^2) := by ring

/-- Affine combinations in `ℂ` with three points. -/
lemma affineCombination_eq_three (p : Fin 3 → ℂ) (wt : Fin 3 → ℝ)
    (hsum : ∑ i, wt i = 1) :
    (Finset.univ.affineCombination ℝ p) wt =
      (wt 0 : ℂ)*p 0 + (wt 1 : ℂ)*p 1 + (wt 2 : ℂ)*p 2 := by
  rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one Finset.univ wt p hsum (p 0)]
  simp only [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three, Fin.isValue, vsub_self,
    smul_zero, zero_add, vadd_eq_add, vsub_eq_sub, Complex.real_smul]
  have hsumC : (wt 0 : ℂ) + (wt 1 : ℂ) + (wt 2 : ℂ) = 1 := by
    have h := hsum
    rw [Fin.sum_univ_three] at h
    exact_mod_cast h
  linear_combination -(p 0) * hsumC

/-- The affine combination of `1, ω, ω²` with weights summing to one. -/
lemma affineCombination_model (wt : Fin 3 → ℝ) (hsum : ∑ i, wt i = 1) :
    (Finset.univ.affineCombination ℝ ![(1:ℂ), w, w^2]) wt =
      (wt 0 : ℂ)*1 + (wt 1 : ℂ)*w + (wt 2 : ℂ)*(w^2) := by
  rw [affineCombination_eq_three ![(1:ℂ), w, w^2] wt hsum]
  simp

/-- Weights of a point of the interior of the image triangle. -/
lemma exists_weights_of_mem_interior
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] {A B C X : P} {hABC : AffineIndependent ℝ ![A, B, C]}
    (f : P →ᵃ[ℝ] ℂ) (hf_inj : Function.Injective f)
    (hX : X ∈ (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ P).interior)
    (hA : f A = 1) (hB : f B = w) (hC : f C = w^2) :
    ∃ wt : Fin 3 → ℝ, (∑ i, wt i = 1) ∧ (∀ i, wt i ∈ Set.Ioo (0:ℝ) 1) ∧
      f X = (wt 0 : ℂ)*1 + (wt 1 : ℂ)*w + (wt 2 : ℂ)*(w^2) := by
  let t : Affine.Triangle ℝ P := ⟨![A, B, C], hABC⟩
  have hmap : (t.map f hf_inj).setInterior (Set.Ioo (0:ℝ) 1) =
      f '' t.setInterior (Set.Ioo (0:ℝ) 1) :=
    Affine.Simplex.setInterior_map (Set.Ioo (0:ℝ) 1) t hf_inj
  have hmem : f X ∈ (t.map f hf_inj).interior := by
    show f X ∈ (t.map f hf_inj).setInterior (Set.Ioo (0:ℝ) 1)
    rw [hmap]
    exact Set.mem_image_of_mem f hX
  simp only [Affine.Simplex.interior, Affine.Simplex.setInterior, Set.mem_ofPred_eq] at hmem
  obtain ⟨wt, hsum, hI, heq⟩ := hmem
  refine ⟨wt, hsum, hI, ?_⟩
  have hpts : (⇑f ∘ t.points) = ![(1:ℂ), w, w^2] := by
    funext i
    fin_cases i <;> simp [t, hA, hB, hC]
  have heq' : (Finset.univ.affineCombination ℝ ![(1:ℂ), w, w^2]) wt = f X := by
    rw [← heq, Affine.Simplex.map_points, hpts]
  rw [← heq', affineCombination_model wt hsum]

/-- A point determined by three positive barycentric weights with two of them equal lies in
`(-1/2, 1)`. -/
lemma bounds_of_weights (x0 x1 x2 p : ℝ) (hsum : x0 + x1 + x2 = 1)
    (h0 : 0 < x0) (h1 : 0 < x1) (h2 : 0 < x2) (h12 : x1 = x2) (hp : p = x0 - x2) :
    p ∈ Set.Ioo (-1/2 : ℝ) 1 := by
  constructor <;> nlinarith

/-- `1 - x*y > 0` for `x, y ∈ (-1/2, 1)`. -/
lemma one_sub_mul_pos {x y : ℝ} (hx : x ∈ Set.Ioo (-1/2 : ℝ) 1)
    (hy : y ∈ Set.Ioo (-1/2 : ℝ) 1) : 0 < 1 - x*y := by
  by_cases hy' : 0 ≤ y
  · nlinarith [mul_le_mul_of_nonneg_right hx.2.le hy', hy.2]
  · push_neg at hy'
    nlinarith [mul_lt_mul_of_neg_right hx.1 hy', hy.1]

end

end Submission.Obl.p6coaxal__coordinates
