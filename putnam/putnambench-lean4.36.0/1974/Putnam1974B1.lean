import Mathlib

open Set Nat Polynomial

namespace Putnam1974B1

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The standard real-linear isometry from the coordinate plane to `ℂ`. -/
noncomputable def toComplex : Plane ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

@[simp] lemma norm_toComplex (x : Plane) : ‖toComplex x‖ = ‖x‖ :=
  toComplex.norm_map x

@[simp] lemma dist_toComplex (x y : Plane) : dist (toComplex x) (toComplex y) = dist x y :=
  toComplex.dist_map x y

noncomputable def side : ℝ := √((5 - √5) / 2)
noncomputable def diagonal : ℝ := √((5 + √5) / 2)

noncomputable def moment (p : Fin 5 → Plane) (k : ℕ) : ℂ :=
  ∑ i, (toComplex (p i)) ^ k

def pairPower (z : Fin 5 → ℂ) (k : ℕ) : ℝ :=
  ∑ ij : Fin 5 × Fin 5,
    if ij.1 < ij.2 then Complex.normSq (z ij.1 - z ij.2) ^ k else 0

noncomputable def momentNormSq (z : Fin 5 → ℂ) (k : ℕ) : ℝ :=
  Complex.normSq (∑ i, z i ^ k)

def pairRe (z : Fin 5 → ℂ) (k : ℕ) : ℝ :=
  ∑ ij : Fin 5 × Fin 5,
    if ij.1 < ij.2 then (z ij.1 ^ k * star (z ij.2 ^ k)).re else 0

lemma normSq_sum_pow (z : Fin 5 → ℂ) (k : ℕ) :
    Complex.normSq (∑ i, z i ^ k) =
      (∑ i, Complex.normSq (z i ^ k)) + 2 * pairRe z k := by
  simp [pairRe, Fintype.sum_prod_type, Fin.sum_univ_succ, Complex.normSq_add]
  ring

lemma normSq_pow_of_unit (z : ℂ) (hz : Complex.normSq z = 1) (k : ℕ) :
    Complex.normSq (z ^ k) = 1 := by
  induction k with
  | zero => simp [Complex.normSq_one]
  | succ k ih => rw [pow_succ, Complex.normSq_mul, ih, hz, one_mul]

lemma pairPower_one (z : Fin 5 → ℂ) (hz : ∀ i, Complex.normSq (z i) = 1) :
    pairPower z 1 = 25 - momentNormSq z 1 := by
  rw [momentNormSq, normSq_sum_pow]
  simp only [pairPower, pairRe, pow_one]
  simp_rw [Complex.normSq_sub, hz]
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ]
  ring

lemma re_sq_of_normSq_one (w : ℂ) (hw : Complex.normSq w = 1) :
    (w ^ 2).re = 2 * w.re ^ 2 - 1 := by
  simp only [Complex.normSq_apply] at hw
  simp only [pow_two, Complex.mul_re]
  nlinarith

lemma re_cube_of_normSq_one (w : ℂ) (hw : Complex.normSq w = 1) :
    (w ^ 3).re = 4 * w.re ^ 3 - 3 * w.re := by
  have him : w.im ^ 2 = 1 - w.re ^ 2 := by
    simp only [Complex.normSq_apply] at hw
    nlinarith
  calc
    (w ^ 3).re = w.re ^ 3 - 3 * w.re * w.im ^ 2 := by
      norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
      ring
    _ = 4 * w.re ^ 3 - 3 * w.re := by rw [him]; ring

lemma normSq_mul_star_of_unit (u v : ℂ)
    (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1) :
    Complex.normSq (u * star v) = 1 := by
  rw [Complex.normSq_mul]
  change Complex.normSq u * Complex.normSq (star v) = 1
  rw [Complex.star_def, Complex.normSq_conj, hu, hv]
  norm_num

lemma pair_re_sq (u v : ℂ) (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1) :
    (u ^ 2 * star (v ^ 2)).re = 2 * (u * star v).re ^ 2 - 1 := by
  rw [show u ^ 2 * star (v ^ 2) = (u * star v) ^ 2 by
    rw [star_pow]
    ring]
  exact re_sq_of_normSq_one _ (normSq_mul_star_of_unit u v hu hv)

lemma pair_re_cube (u v : ℂ) (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1) :
    (u ^ 3 * star (v ^ 3)).re = 4 * (u * star v).re ^ 3 - 3 * (u * star v).re := by
  rw [show u ^ 3 * star (v ^ 3) = (u * star v) ^ 3 by
    rw [star_pow]
    ring]
  exact re_cube_of_normSq_one _ (normSq_mul_star_of_unit u v hu hv)

lemma pairPower_two (z : Fin 5 → ℂ) (hz : ∀ i, Complex.normSq (z i) = 1) :
    pairPower z 2 = 75 - 4 * momentNormSq z 1 + momentNormSq z 2 := by
  rw [momentNormSq, momentNormSq, normSq_sum_pow, normSq_sum_pow]
  simp_rw [normSq_pow_of_unit _ (hz _)]
  simp only [pairPower, pairRe, pow_one]
  simp_rw [Complex.normSq_sub, hz]
  simp_rw [pair_re_sq _ _ (hz _) (hz _)]
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ]
  ring

lemma pairPower_three (z : Fin 5 → ℂ) (hz : ∀ i, Complex.normSq (z i) = 1) :
    pairPower z 3 =
      250 - 15 * momentNormSq z 1 + 6 * momentNormSq z 2 - momentNormSq z 3 := by
  rw [momentNormSq, momentNormSq, momentNormSq,
    normSq_sum_pow, normSq_sum_pow, normSq_sum_pow]
  simp_rw [normSq_pow_of_unit _ (hz _)]
  simp only [pairPower, pairRe, pow_one]
  simp_rw [Complex.normSq_sub, hz]
  simp_rw [pair_re_sq _ _ (hz _) (hz _)]
  simp_rw [pair_re_cube _ _ (hz _) (hz _)]
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ]
  ring

/--
The first three Fourier moments vanish for five equally spaced unit vectors.
Together with the two possible nonzero chord lengths, these equations give an
intrinsic (rotation- and reflection-invariant) characterization of a regular
pentagon centered at the origin; no cyclic ordering of the input is chosen.
-/
def IsCenteredRegularPentagon (p : Fin 5 → Plane) : Prop :=
  (∀ i, ‖p i‖ = 1) ∧
    moment p 1 = 0 ∧ moment p 2 = 0 ∧ moment p 3 = 0 ∧
    ∀ i j, i ≠ j → dist (p i) (p j) = side ∨ dist (p i) (p j) = diagonal

noncomputable def hsA : ℝ := side
noncomputable def hsB : ℝ := diagonal
noncomputable def hsS : ℝ := hsA + hsB
noncomputable def hsR : ℝ := hsA * hsB
noncomputable def hsD : ℝ := 1 / (2 * hsR * hsS ^ 3)
noncomputable def hsC : ℝ := -(2 * hsS ^ 2 - 3 * hsR) * hsD
noncomputable def hsBcoef : ℝ :=
  (hsS ^ 4 - hsS ^ 2 * hsR + 3 * hsR ^ 2) * hsD
noncomputable def hsAcoef : ℝ := hsR ^ 2 * (hsS ^ 2 + hsR) * hsD

noncomputable def majorant (t : ℝ) : ℝ :=
  hsAcoef + hsBcoef * t + hsC * t ^ 2 + hsD * t ^ 3

noncomputable def sharpValue : ℝ :=
  10 * hsAcoef + 25 * hsBcoef + 75 * hsC + 250 * hsD

noncomputable def zOf (p : Fin 5 → Plane) (i : Fin 5) : ℂ := toComplex (p i)

noncomputable def pairDistanceSum (p : Fin 5 → Plane) : ℝ :=
  ∑ ij : Fin 5 × Fin 5,
    if ij.1 < ij.2 then dist (p ij.1) (p ij.2) else 0

noncomputable def pairMajorant (p : Fin 5 → Plane) : ℝ :=
  ∑ ij : Fin 5 × Fin 5,
    if ij.1 < ij.2 then majorant (dist (p ij.1) (p ij.2) ^ 2) else 0

noncomputable def coeffOne : ℝ := hsBcoef + 4 * hsC + 15 * hsD
noncomputable def coeffTwo : ℝ := -(hsC + 6 * hsD)

lemma sqrt_five_pos : 0 < √(5 : ℝ) := by positivity

lemma sqrt_five_sq : (√(5 : ℝ)) ^ 2 = 5 := by norm_num

lemma side_sq : side ^ 2 = (5 - √5) / 2 := by
  rw [side, Real.sq_sqrt]
  nlinarith [sqrt_five_sq, sqrt_five_pos]

lemma diagonal_sq : diagonal ^ 2 = (5 + √5) / 2 := by
  rw [diagonal, Real.sq_sqrt]
  positivity

lemma side_pos : 0 < side := by
  rw [side, Real.sqrt_pos]
  nlinarith [sqrt_five_sq, sqrt_five_pos]

lemma diagonal_pos : 0 < diagonal := by
  rw [diagonal]
  positivity

lemma hsR_eq : hsR = √5 := by
  have hab_nonneg : 0 ≤ hsA * hsB := mul_nonneg side_pos.le diagonal_pos.le
  have hab_sq : (hsA * hsB) ^ 2 = (√(5 : ℝ)) ^ 2 := by
    rw [mul_pow, show hsA ^ 2 = (5 - √5) / 2 by exact side_sq,
      show hsB ^ 2 = (5 + √5) / 2 by exact diagonal_sq]
    nlinarith [sqrt_five_sq]
  exact (sq_eq_sq₀ hab_nonneg sqrt_five_pos.le).mp hab_sq

lemma hsS_pos : 0 < hsS := add_pos side_pos diagonal_pos

lemma hsS_sq : hsS ^ 2 = 5 + 2 * √5 := by
  have hr : hsA * hsB = √5 := by
    change hsR = √5
    exact hsR_eq
  rw [hsS, add_sq, show hsA ^ 2 = (5 - √5) / 2 by exact side_sq,
    show hsB ^ 2 = (5 + √5) / 2 by exact diagonal_sq]
  nlinarith [hr]

lemma hsR_pos : 0 < hsR := by
  rw [hsR]
  exact mul_pos side_pos diagonal_pos

lemma hsD_pos : 0 < hsD := by
  rw [hsD]
  exact one_div_pos.mpr (mul_pos (mul_pos (by norm_num) hsR_pos) (pow_pos hsS_pos 3))

lemma hsD_scale : 2 * hsR * hsS ^ 3 * hsD = 1 := by
  have hne : 2 * hsR * hsS ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hsR_pos))
      (pow_ne_zero 3 (ne_of_gt hsS_pos))
  rw [hsD, one_div]
  exact mul_inv_cancel₀ hne

lemma coeffOne_eq : coeffOne = hsD * (25 + 11 * √5) := by
  have hS4 : hsS ^ 4 = (5 + 2 * √5) ^ 2 := by
    calc
      hsS ^ 4 = (hsS ^ 2) ^ 2 := by ring
      _ = (5 + 2 * √5) ^ 2 := by rw [hsS_sq]
  dsimp [coeffOne, hsBcoef, hsC]
  rw [hS4, hsS_sq, hsR_eq, sqrt_five_sq]
  linear_combination 2 * hsD * sqrt_five_sq

lemma coeffTwo_eq : coeffTwo = hsD * (4 + √5) := by
  dsimp [coeffTwo, hsC]
  rw [hsS_sq, hsR_eq]
  ring

lemma coeffOne_pos : 0 < coeffOne := by
  rw [coeffOne_eq]
  exact mul_pos hsD_pos (by positivity)

lemma coeffTwo_pos : 0 < coeffTwo := by
  rw [coeffTwo_eq]
  exact mul_pos hsD_pos (by positivity)

lemma normSq_zOf (p : Fin 5 → Plane) (hp : ∀ i, ‖p i‖ = 1) (i : Fin 5) :
    Complex.normSq (zOf p i) = 1 := by
  rw [← Complex.sq_norm, zOf, norm_toComplex, hp i]
  norm_num

lemma chordSq_eq (p : Fin 5 → Plane) (i j : Fin 5) :
    Complex.normSq (zOf p i - zOf p j) = dist (p i) (p j) ^ 2 := by
  simp only [zOf]
  rw [← Complex.sq_norm, ← Complex.dist_eq, dist_toComplex]

lemma pairMajorant_eq_pairPowers (p : Fin 5 → Plane) :
    pairMajorant p =
      10 * hsAcoef + hsBcoef * pairPower (zOf p) 1 +
        hsC * pairPower (zOf p) 2 + hsD * pairPower (zOf p) 3 := by
  simp only [pairMajorant, majorant, pairPower]
  simp_rw [chordSq_eq]
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ]
  ring

lemma pairMajorant_formula (p : Fin 5 → Plane) (hp : ∀ i, ‖p i‖ = 1) :
    pairMajorant p =
      sharpValue - coeffOne * momentNormSq (zOf p) 1 -
        coeffTwo * momentNormSq (zOf p) 2 - hsD * momentNormSq (zOf p) 3 := by
  rw [pairMajorant_eq_pairPowers,
    pairPower_one _ (normSq_zOf p hp), pairPower_two _ (normSq_zOf p hp),
    pairPower_three _ (normSq_zOf p hp)]
  simp only [sharpValue, coeffOne, coeffTwo]
  ring

lemma majorant_gap (u : ℝ) :
    majorant (u ^ 2) - u =
      (u - hsA) ^ 2 * (u - hsB) ^ 2 *
        (u ^ 2 + 2 * hsS * u + hsA ^ 2 + 3 * hsR + hsB ^ 2) * hsD := by
  have hscale := hsD_scale
  dsimp [majorant, hsAcoef, hsBcoef, hsC]
  simp only [hsS, hsR] at hscale ⊢
  linear_combination u * hscale

lemma majorant_dist (u : ℝ) (hu : 0 ≤ u) : u ≤ majorant (u ^ 2) := by
  rw [← sub_nonneg, majorant_gap]
  have hq : 0 ≤
      u ^ 2 + 2 * hsS * u + hsA ^ 2 + 3 * hsR + hsB ^ 2 := by
    nlinarith [sq_nonneg u, mul_nonneg hsS_pos.le hu, sq_nonneg hsA,
      sq_nonneg hsB, hsR_pos.le]
  exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hq) hsD_pos.le

lemma majorant_dist_eq_iff (u : ℝ) (hu : 0 ≤ u) :
    majorant (u ^ 2) = u ↔ u = hsA ∨ u = hsB := by
  have hq : u ^ 2 + 2 * hsS * u + hsA ^ 2 + 3 * hsR + hsB ^ 2 ≠ 0 := by
    have hpos : 0 < u ^ 2 + 2 * hsS * u + hsA ^ 2 + 3 * hsR + hsB ^ 2 := by
      nlinarith [sq_nonneg u, mul_nonneg hsS_pos.le hu, sq_nonneg hsA,
        sq_nonneg hsB, hsR_pos]
    exact ne_of_gt hpos
  constructor
  · intro h
    have hgap :
        (u - hsA) ^ 2 * (u - hsB) ^ 2 *
          (u ^ 2 + 2 * hsS * u + hsA ^ 2 + 3 * hsR + hsB ^ 2) * hsD = 0 := by
      rw [← majorant_gap, h]
      ring
    have hnum : (u - hsA) ^ 2 * (u - hsB) ^ 2 *
        (u ^ 2 + 2 * hsS * u + hsA ^ 2 + 3 * hsR + hsB ^ 2) = 0 := by
      rcases mul_eq_zero.mp hgap with hnum | hD
      · exact hnum
      · exact (ne_of_gt hsD_pos hD).elim
    rcases mul_eq_zero.mp hnum with hab | hq0
    · rcases mul_eq_zero.mp hab with ha | hb
      · left
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp ha)
      · right
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hb)
    · exact (hq hq0).elim
  · rintro (rfl | rfl)
    · rw [← sub_eq_zero, majorant_gap]
      simp
    · rw [← sub_eq_zero, majorant_gap]
      simp

lemma pairDistanceSum_le_pairMajorant (p : Fin 5 → Plane) :
    pairDistanceSum p ≤ pairMajorant p := by
  apply Finset.sum_le_sum
  intro ij _
  split_ifs
  · exact majorant_dist _ dist_nonneg
  · exact le_rfl

lemma pairMajorant_le_sharpValue (p : Fin 5 → Plane) (hp : ∀ i, ‖p i‖ = 1) :
    pairMajorant p ≤ sharpValue := by
  rw [pairMajorant_formula p hp]
  have h1 : 0 ≤ coeffOne * momentNormSq (zOf p) 1 :=
    mul_nonneg coeffOne_pos.le (Complex.normSq_nonneg _)
  have h2 : 0 ≤ coeffTwo * momentNormSq (zOf p) 2 :=
    mul_nonneg coeffTwo_pos.le (Complex.normSq_nonneg _)
  have h3 : 0 ≤ hsD * momentNormSq (zOf p) 3 :=
    mul_nonneg hsD_pos.le (Complex.normSq_nonneg _)
  linarith

lemma pairDistanceSum_le_sharpValue (p : Fin 5 → Plane) (hp : ∀ i, ‖p i‖ = 1) :
    pairDistanceSum p ≤ sharpValue :=
  (pairDistanceSum_le_pairMajorant p).trans (pairMajorant_le_sharpValue p hp)

lemma pairDistanceSum_eq_sharpValue_iff (p : Fin 5 → Plane) (hp : ∀ i, ‖p i‖ = 1) :
    pairDistanceSum p = sharpValue ↔ IsCenteredRegularPentagon p := by
  constructor
  · intro hsharp
    have hpm : pairDistanceSum p = pairMajorant p := by
      apply le_antisymm (pairDistanceSum_le_pairMajorant p)
      rw [hsharp]
      exact pairMajorant_le_sharpValue p hp
    have hmsharp : pairMajorant p = sharpValue := by linarith
    have hformula := pairMajorant_formula p hp
    have hN1 : momentNormSq (zOf p) 1 = 0 := by
      have hprod : coeffOne * momentNormSq (zOf p) 1 = 0 := by
        have hN1nonneg := Complex.normSq_nonneg (moment p 1)
        have hN2nonneg := Complex.normSq_nonneg (moment p 2)
        have hN3nonneg := Complex.normSq_nonneg (moment p 3)
        have h1 : 0 ≤ coeffOne * momentNormSq (zOf p) 1 :=
          mul_nonneg coeffOne_pos.le (Complex.normSq_nonneg _)
        have h2 : 0 ≤ coeffTwo * momentNormSq (zOf p) 2 :=
          mul_nonneg coeffTwo_pos.le (Complex.normSq_nonneg _)
        have h3 : 0 ≤ hsD * momentNormSq (zOf p) 3 :=
          mul_nonneg hsD_pos.le (Complex.normSq_nonneg _)
        nlinarith
      exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt coeffOne_pos)
    have hN2 : momentNormSq (zOf p) 2 = 0 := by
      have h1 : 0 ≤ coeffOne * momentNormSq (zOf p) 1 :=
        mul_nonneg coeffOne_pos.le (Complex.normSq_nonneg _)
      have h2 : 0 ≤ coeffTwo * momentNormSq (zOf p) 2 :=
        mul_nonneg coeffTwo_pos.le (Complex.normSq_nonneg _)
      have h3 : 0 ≤ hsD * momentNormSq (zOf p) 3 :=
        mul_nonneg hsD_pos.le (Complex.normSq_nonneg _)
      have hprod : coeffTwo * momentNormSq (zOf p) 2 = 0 := by nlinarith
      exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt coeffTwo_pos)
    have hN3 : momentNormSq (zOf p) 3 = 0 := by
      have h1 : 0 ≤ coeffOne * momentNormSq (zOf p) 1 :=
        mul_nonneg coeffOne_pos.le (Complex.normSq_nonneg _)
      have h2 : 0 ≤ coeffTwo * momentNormSq (zOf p) 2 :=
        mul_nonneg coeffTwo_pos.le (Complex.normSq_nonneg _)
      have h3 : 0 ≤ hsD * momentNormSq (zOf p) 3 :=
        mul_nonneg hsD_pos.le (Complex.normSq_nonneg _)
      have hprod : hsD * momentNormSq (zOf p) 3 = 0 := by nlinarith
      exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hsD_pos)
    have hm1 : moment p 1 = 0 := by
      apply Complex.normSq_eq_zero.mp
      simpa [momentNormSq, moment, zOf] using hN1
    have hm2 : moment p 2 = 0 := by
      apply Complex.normSq_eq_zero.mp
      simpa [momentNormSq, moment, zOf] using hN2
    have hm3 : moment p 3 = 0 := by
      apply Complex.normSq_eq_zero.mp
      simpa [momentNormSq, moment, zOf] using hN3
    have heach := (Finset.sum_eq_sum_iff_of_le
      (s := Finset.univ)
      (fun ij _ ↦ by
        split_ifs
        · exact majorant_dist _ dist_nonneg
        · exact le_rfl)).mp hpm
    refine ⟨hp, hm1, hm2, hm3, ?_⟩
    intro i j hij
    rcases lt_or_gt_of_ne hij with hijlt | hjilt
    · have hijEq := heach (i, j) (Finset.mem_univ _)
      simp [hijlt] at hijEq
      exact (majorant_dist_eq_iff _ dist_nonneg).mp hijEq.symm
    · have hjiEq := heach (j, i) (Finset.mem_univ _)
      simp [hjilt] at hjiEq
      have hr := (majorant_dist_eq_iff _ dist_nonneg).mp hjiEq.symm
      rcases hr with hr | hr
      · left
        calc
          dist (p i) (p j) = dist (p j) (p i) := dist_comm _ _
          _ = side := hr
      · right
        calc
          dist (p i) (p j) = dist (p j) (p i) := dist_comm _ _
          _ = diagonal := hr
  · rintro ⟨_, hm1, hm2, hm3, hchord⟩
    have hN1 : momentNormSq (zOf p) 1 = 0 := by
      rw [momentNormSq]
      change Complex.normSq (moment p 1) = 0
      rw [hm1, Complex.normSq_zero]
    have hN2 : momentNormSq (zOf p) 2 = 0 := by
      rw [momentNormSq]
      change Complex.normSq (moment p 2) = 0
      rw [hm2, Complex.normSq_zero]
    have hN3 : momentNormSq (zOf p) 3 = 0 := by
      rw [momentNormSq]
      change Complex.normSq (moment p 3) = 0
      rw [hm3, Complex.normSq_zero]
    have hpm : pairDistanceSum p = pairMajorant p := by
      apply Finset.sum_congr rfl
      intro ij _
      split_ifs with hij
      · have hne : ij.1 ≠ ij.2 := ne_of_lt hij
        exact (majorant_dist_eq_iff _ dist_nonneg).mpr (hchord _ _ hne) |>.symm
      · rfl
    rw [hpm, pairMajorant_formula p hp, hN1, hN2, hN3]
    ring

noncomputable def regularZ : Fin 5 → ℂ :=
  ![⟨1, 0⟩,
    ⟨(√5 - 1) / 4, hsB / 2⟩,
    ⟨-(√5 + 1) / 4, hsA / 2⟩,
    ⟨-(√5 + 1) / 4, -hsA / 2⟩,
    ⟨(√5 - 1) / 4, -hsB / 2⟩]

noncomputable def regularP : Fin 5 → Plane :=
  fun i ↦ toComplex.symm (regularZ i)

lemma regularZ_normSq (i : Fin 5) : Complex.normSq (regularZ i) = 1 := by
  have ha : hsA ^ 2 = (5 - √5) / 2 := side_sq
  have hb : hsB ^ 2 = (5 + √5) / 2 := diagonal_sq
  have hg := sqrt_five_sq
  fin_cases i <;> simp [regularZ, Complex.normSq_apply] <;> nlinarith

lemma regularP_unit (i : Fin 5) : ‖regularP i‖ = 1 := by
  have hz : ‖regularZ i‖ = 1 := by
    rw [Complex.norm_def, regularZ_normSq]
    norm_num
  simpa [regularP, hz] using toComplex.symm.norm_map (regularZ i)

lemma regularP_moment_one : moment regularP 1 = 0 := by
  apply Complex.ext
  · simp [moment, regularP, regularZ, Fin.sum_univ_succ]
    ring
  · simp [moment, regularP, regularZ, Fin.sum_univ_succ]
    ring

lemma regularP_moment_two : moment regularP 2 = 0 := by
  have ha : hsA ^ 2 = (5 - √5) / 2 := side_sq
  have hb : hsB ^ 2 = (5 + √5) / 2 := diagonal_sq
  have hg := sqrt_five_sq
  apply Complex.ext <;>
    simp [moment, regularP, regularZ, Fin.sum_univ_succ, pow_two,
      Complex.mul_re, Complex.mul_im] <;> nlinarith

lemma regularP_moment_three : moment regularP 3 = 0 := by
  have ha : hsA ^ 2 = (5 - √5) / 2 := side_sq
  have hb : hsB ^ 2 = (5 + √5) / 2 := diagonal_sq
  have hg := sqrt_five_sq
  apply Complex.ext <;>
    simp [moment, regularP, regularZ, Fin.sum_univ_succ, pow_succ, pow_two,
      Complex.mul_re, Complex.mul_im] <;> ring_nf at * <;> nlinarith

set_option maxHeartbeats 800000 in
lemma regularZ_chordSq (i j : Fin 5) (hij : i ≠ j) :
    Complex.normSq (regularZ i - regularZ j) = hsA ^ 2 ∨
      Complex.normSq (regularZ i - regularZ j) = hsB ^ 2 := by
  have ha : hsA ^ 2 = (5 - √5) / 2 := side_sq
  have hb : hsB ^ 2 = (5 + √5) / 2 := diagonal_sq
  have hg := sqrt_five_sq
  have hr : hsA * hsB = √5 := by
    change hsR = √5
    exact hsR_eq
  fin_cases i <;> fin_cases j <;>
    simp [regularZ, Complex.normSq_apply] at hij ⊢
  all_goals
    ring_nf at *
  all_goals (try simp)
  all_goals
    solve
    | left; nlinarith
    | right; nlinarith

lemma regularP_chords (i j : Fin 5) (hij : i ≠ j) :
    dist (regularP i) (regularP j) = side ∨
      dist (regularP i) (regularP j) = diagonal := by
  have hmetric : dist (regularP i) (regularP j) ^ 2 =
      Complex.normSq (regularZ i - regularZ j) := by
    rw [← dist_toComplex, Complex.dist_eq, Complex.sq_norm]
    simp [regularP]
  rcases regularZ_chordSq i j hij with hside | hdiag
  · left
    apply (sq_eq_sq₀ dist_nonneg side_pos.le).mp
    rw [hmetric, hside]
    simp [hsA]
  · right
    apply (sq_eq_sq₀ dist_nonneg diagonal_pos.le).mp
    rw [hmetric, hdiag]
    simp [hsB]

lemma regularP_isCenteredRegularPentagon : IsCenteredRegularPentagon regularP :=
  ⟨regularP_unit, regularP_moment_one, regularP_moment_two,
    regularP_moment_three, regularP_chords⟩

lemma regularP_pairDistanceSum : pairDistanceSum regularP = sharpValue :=
  (pairDistanceSum_eq_sharpValue_iff regularP regularP_unit).mpr
    regularP_isCenteredRegularPentagon

end Putnam1974B1

open Putnam1974B1

abbrev putnam_1974_b1_solution : (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Prop :=
  IsCenteredRegularPentagon

/--
Prove that the optimal configuration of 5 (not necessarily distinct) points $p_1, \dots, p_5$ on the unit circle which maximizes the sum of the ten distances \[\Sigma_{i < j}, d(p_i, p_j) \] is the one which evenly spaces the points like a regular pentagon.
-/
theorem putnam_1974_b1
    (d : (Fin 5 → EuclideanSpace ℝ (Fin 2)) → ℝ)
    (d_def : ∀ p, d p = ∑ ⟨i, j⟩ : Fin 5 × Fin 5, if i < j then dist (p i) (p j) else 0)
    (p : Fin 5 → EuclideanSpace ℝ (Fin 2))
    (hp : ∀ i, ‖p i‖ = 1) :
    d p = sSup {d q | (q) (hq : ∀ i, ‖q i‖ = 1)} ↔ putnam_1974_b1_solution p := by
  let V : Set ℝ := {d q | (q) (hq : ∀ i, ‖q i‖ = 1)}
  change d p = sSup V ↔ IsCenteredRegularPentagon p
  have hVne : V.Nonempty := by
    refine ⟨d p, ?_⟩
    change ∃ q, ∃ _hq : ∀ i, ‖q i‖ = 1, d q = d p
    exact ⟨p, hp, rfl⟩
  have hub : ∀ x ∈ V, x ≤ sharpValue := by
    intro x hx
    change ∃ q, ∃ hq : ∀ i, ‖q i‖ = 1, d q = x at hx
    rcases hx with ⟨q, hq, rfl⟩
    rw [d_def]
    simpa [pairDistanceSum] using pairDistanceSum_le_sharpValue q hq
  have hbdd : BddAbove V := ⟨sharpValue, hub⟩
  have href : d regularP ∈ V := by
    change ∃ q, ∃ _hq : ∀ i, ‖q i‖ = 1, d q = d regularP
    exact ⟨regularP, regularP_unit, rfl⟩
  have hdref : d regularP = sharpValue := by
    rw [d_def]
    simpa [pairDistanceSum] using regularP_pairDistanceSum
  have hsup : sSup V = sharpValue := le_antisymm
    (csSup_le hVne hub)
    (by rw [← hdref]; exact le_csSup hbdd href)
  rw [hsup, d_def]
  simpa [pairDistanceSum] using pairDistanceSum_eq_sharpValue_iff p hp
