import Mathlib

open scoped EuclideanSpace RealInnerProductSpace

private lemma putnam_1966_a2_reciprocal_square_sum_ge_cross (x y z : ℝ) :
    1 / x ^ 2 + 1 / y ^ 2 + 1 / z ^ 2 ≥ 1 / (x * y) + 1 / (x * z) + 1 / (y * z) := by
  have h : 0 ≤ (1 / x - 1 / y) ^ 2 + (1 / x - 1 / z) ^ 2 + (1 / y - 1 / z) ^ 2 := by
    positivity
  ring_nf at h ⊢
  nlinarith

private lemma putnam_1966_a2_reciprocal_bound_of_mul_div_le_sq
    (x y z r : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hbound : x * y * z / (x + y + z) ≤ r ^ 2) :
    1 / x ^ 2 + 1 / y ^ 2 + 1 / z ^ 2 ≥ 1 / r ^ 2 := by
  have hcross := putnam_1966_a2_reciprocal_square_sum_ge_cross x y z
  have hsum_pos : 0 < x + y + z := by positivity
  have hprod_pos : 0 < x * y * z := by positivity
  have hfrac_pos : 0 < x * y * z / (x + y + z) := div_pos hprod_pos hsum_pos
  have hrec_le : 1 / r ^ 2 ≤ 1 / (x * y * z / (x + y + z)) := by
    exact one_div_le_one_div_of_le hfrac_pos hbound
  have hcross_eq : 1 / (x * y) + 1 / (x * z) + 1 / (y * z) =
      1 / (x * y * z / (x + y + z)) := by
    field_simp [ne_of_gt hx, ne_of_gt hy, ne_of_gt hz, ne_of_gt hsum_pos]
    ring
  rw [← hcross_eq] at hrec_le
  exact hrec_le.trans hcross

private lemma putnam_1966_a2_area_sq_formula (A B C : EuclideanSpace ℝ (Fin 2)) :
    (let o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) := (PiLp.basisFun 2 ℝ (Fin 2)).orientation
     o.areaForm (B -ᵥ A) (C -ᵥ A)) ^ 2 =
      (dist A B) ^ 2 * (dist A C) ^ 2 -
        (((dist A B) ^ 2 + (dist A C) ^ 2 - (dist B C) ^ 2) / 2) ^ 2 := by
  let o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) := (PiLp.basisFun 2 ℝ (Fin 2)).orientation
  have h := o.inner_sq_add_areaForm_sq (B -ᵥ A) (C -ᵥ A)
  have hBA : ‖B -ᵥ A‖ = dist A B := by rw [dist_eq_norm_vsub']
  have hCA : ‖C -ᵥ A‖ = dist A C := by rw [dist_eq_norm_vsub']
  have hBCnorm : ‖(B -ᵥ A) - (C -ᵥ A)‖ = dist B C := by
    rw [vsub_sub_vsub_cancel_right]
    rw [dist_eq_norm_vsub]
  have hinner : inner ℝ (B -ᵥ A) (C -ᵥ A) =
      ((dist A B) ^ 2 + (dist A C) ^ 2 - (dist B C) ^ 2) / 2 := by
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
    rw [hBA, hCA, hBCnorm]
    ring
  change (o.areaForm (B -ᵥ A) (C -ᵥ A)) ^ 2 = _
  rw [← hinner]
  rw [hBA, hCA] at h
  nlinarith

private lemma putnam_1966_a2_area_sq_heron_dist (A B C : EuclideanSpace ℝ (Fin 2)) :
    (let o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) := (PiLp.basisFun 2 ℝ (Fin 2)).orientation
     o.areaForm (B -ᵥ A) (C -ᵥ A)) ^ 2 =
      4 * ((dist B C + dist C A + dist A B) / 2) *
        (((dist B C + dist C A + dist A B) / 2) - dist B C) *
        (((dist B C + dist C A + dist A B) / 2) - dist C A) *
        (((dist B C + dist C A + dist A B) / 2) - dist A B) := by
  have h := putnam_1966_a2_area_sq_formula A B C
  dsimp at h ⊢
  rw [h]
  rw [dist_comm A C]
  ring

private lemma putnam_1966_a2_areaForm_le_of_mem_line
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2))
    {I P B C : EuclideanSpace ℝ (Fin 2)}
    (hP : P ∈ line[ℝ, B, C]) :
    |o.areaForm (B -ᵥ I) (C -ᵥ I)| ≤ dist I P * dist B C := by
  obtain ⟨t, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq (k := ℝ) (p := P) (p₁ := B) (p₂ := C)).1 hP
  have harea : o.areaForm (B -ᵥ I) (C -ᵥ I) = o.areaForm ((AffineMap.lineMap B C t) -ᵥ I) (C -ᵥ B) := by
    simp [AffineMap.lineMap_apply]
    rw [o.areaForm_swap C B, o.areaForm_swap I B]
    ring
  calc
    |o.areaForm (B -ᵥ I) (C -ᵥ I)| = |o.areaForm ((AffineMap.lineMap B C t) -ᵥ I) (C -ᵥ B)| := by rw [harea]
    _ ≤ ‖(AffineMap.lineMap B C t) -ᵥ I‖ * ‖C -ᵥ B‖ := o.abs_areaForm_le _ _
    _ = dist I (AffineMap.lineMap B C t) * dist B C := by
      rw [dist_eq_norm_vsub', dist_eq_norm_vsub']

private lemma putnam_1966_a2_areaForm_triangle_decomp
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2))
    (A B C I : EuclideanSpace ℝ (Fin 2)) :
    o.areaForm (B -ᵥ A) (C -ᵥ A) =
      o.areaForm (B -ᵥ I) (C -ᵥ I) +
      o.areaForm (C -ᵥ I) (A -ᵥ I) +
      o.areaForm (A -ᵥ I) (B -ᵥ I) := by
  simp
  rw [o.areaForm_swap A I, o.areaForm_swap B I, o.areaForm_swap C I,
    o.areaForm_swap C A, o.areaForm_swap B A]
  ring_nf

private lemma putnam_1966_a2_areaForm_triangle_le_sum
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2))
    (A B C I : EuclideanSpace ℝ (Fin 2)) :
    |o.areaForm (B -ᵥ A) (C -ᵥ A)| ≤
      |o.areaForm (B -ᵥ I) (C -ᵥ I)| +
      |o.areaForm (C -ᵥ I) (A -ᵥ I)| +
      |o.areaForm (A -ᵥ I) (B -ᵥ I)| := by
  rw [putnam_1966_a2_areaForm_triangle_decomp]
  calc
    |o.areaForm (B -ᵥ I) (C -ᵥ I) + o.areaForm (C -ᵥ I) (A -ᵥ I) +
        o.areaForm (A -ᵥ I) (B -ᵥ I)|
        ≤ |o.areaForm (B -ᵥ I) (C -ᵥ I) + o.areaForm (C -ᵥ I) (A -ᵥ I)| +
          |o.areaForm (A -ᵥ I) (B -ᵥ I)| := by exact abs_add_le _ _
    _ ≤ |o.areaForm (B -ᵥ I) (C -ᵥ I)| + |o.areaForm (C -ᵥ I) (A -ᵥ I)| +
          |o.areaForm (A -ᵥ I) (B -ᵥ I)| := by
      gcongr
      exact abs_add_le _ _

private lemma putnam_1966_a2_semiperimeter_sub_distBC_pos
    (A B C : EuclideanSpace ℝ (Fin 2)) (hABC : ¬Collinear ℝ ({A, B, C} : Set _)) :
    0 < (dist B C + dist C A + dist A B) / 2 - dist B C := by
  have htri : dist B C < dist B A + dist A C := by
    rw [dist_lt_dist_add_dist_iff]
    intro hw
    exact hABC (Collinear.subset (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      aesop) hw.collinear)
  rw [dist_comm B A, dist_comm A C] at htri
  nlinarith

private lemma putnam_1966_a2_semiperimeter_sub_distCA_pos
    (A B C : EuclideanSpace ℝ (Fin 2)) (hABC : ¬Collinear ℝ ({A, B, C} : Set _)) :
    0 < (dist B C + dist C A + dist A B) / 2 - dist C A := by
  have htri : dist C A < dist C B + dist B A := by
    rw [dist_lt_dist_add_dist_iff]
    intro hw
    exact hABC (Collinear.subset (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      aesop) hw.collinear)
  rw [dist_comm C B, dist_comm B A] at htri
  nlinarith

private lemma putnam_1966_a2_semiperimeter_sub_distAB_pos
    (A B C : EuclideanSpace ℝ (Fin 2)) (hABC : ¬Collinear ℝ ({A, B, C} : Set _)) :
    0 < (dist B C + dist C A + dist A B) / 2 - dist A B := by
  have htri : dist A B < dist A C + dist C B := by
    rw [dist_lt_dist_add_dist_iff]
    intro hw
    exact hABC (Collinear.subset (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      aesop) hw.collinear)
  rw [dist_comm A C, dist_comm C B] at htri
  nlinarith

private lemma putnam_1966_a2_mul_div_le_sq_of_area_bound
    (x y z r D S : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hheron : D ^ 2 = 4 * (x + y + z) * x * y * z)
    (hS : S = 2 * (x + y + z))
    (hDsqle : D ^ 2 ≤ r ^ 2 * S ^ 2) :
    x * y * z / (x + y + z) ≤ r ^ 2 := by
  have hsum_pos : 0 < x + y + z := by positivity
  have h4s_pos : 0 < 4 * (x + y + z) := by positivity
  have hmul_bound0 : 4 * (x + y + z) * x * y * z ≤ r ^ 2 * (2 * (x + y + z)) ^ 2 := by
    rw [hheron.symm, hS.symm]
    exact hDsqle
  have hmul_bound : (4 * (x + y + z)) * (x * y * z) ≤
      (4 * (x + y + z)) * (r ^ 2 * (x + y + z)) := by
    nlinarith
  have hprod_le : x * y * z ≤ r ^ 2 * (x + y + z) := by
    exact le_of_mul_le_mul_left hmul_bound h4s_pos
  rwa [div_le_iff₀ hsum_pos]

/--
Let $a$, $b$, and $c$ be the side lengths of a triangle with inradius $r$. If $p = \frac{a + b + c}{2}$, show that $$\frac{1}{(p - a)^2} + \frac{1}{(p - b)^2} + \frac{1}{(p - c)^2} \ge \frac{1}{r^2}.$$
-/
theorem putnam_1966_a2
(r : ℝ)
(A B C : EuclideanSpace ℝ (Fin 2))
(hABC : ¬Collinear ℝ {A, B, C})
(a b c p : ℝ)
(ha : a = dist B C)
(hb : b = dist C A)
(hc : c = dist A B)
(hp : p = (dist B C + dist C A + dist A B)/2)
(hr : ∃ I : EuclideanSpace ℝ (Fin 2),
(∃! P : EuclideanSpace ℝ (Fin 2), dist I P = r ∧ Collinear ℝ {P, B, C}) ∧
(∃! Q : EuclideanSpace ℝ (Fin 2), dist I Q = r ∧ Collinear ℝ {Q, C, A}) ∧
(∃! R : EuclideanSpace ℝ (Fin 2), dist I R = r ∧ Collinear ℝ {R, A, B}) ∧
(∀ Z : EuclideanSpace ℝ (Fin 2), dist I Z ≤ r → Z ∈ convexHull ℝ {A, B, C}))
: 1/(p - a)^2 + 1/(p - b)^2 + 1/(p - c)^2 ≥ 1/r^2 :=
by
  let o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) := (PiLp.basisFun 2 ℝ (Fin 2)).orientation
  let D : ℝ := |o.areaForm (B -ᵥ A) (C -ᵥ A)|
  let S : ℝ := dist B C + dist C A + dist A B
  obtain ⟨I, hPuniq, hQuniq, hRuniq, _hball⟩ := hr
  obtain ⟨P, hP, _hPuniq⟩ := hPuniq
  obtain ⟨Q, hQ, _hQuniq⟩ := hQuniq
  obtain ⟨R, hR, _hRuniq⟩ := hRuniq
  have hr_nonneg : 0 ≤ r := by
    rw [← hP.1]
    exact dist_nonneg
  have hBCarea : |o.areaForm (B -ᵥ I) (C -ᵥ I)| ≤ r * dist B C := by
    have hline : P ∈ line[ℝ, B, C] := by
      exact Collinear.mem_affineSpan_of_mem_of_ne hP.2 (by simp) (by simp) (by simp)
        (ne₂₃_of_not_collinear hABC)
    simpa [hP.1] using putnam_1966_a2_areaForm_le_of_mem_line (I := I) (P := P) (B := B) (C := C) o hline
  have hCAarea : |o.areaForm (C -ᵥ I) (A -ᵥ I)| ≤ r * dist C A := by
    have hline : Q ∈ line[ℝ, C, A] := by
      exact Collinear.mem_affineSpan_of_mem_of_ne hQ.2 (by simp) (by simp) (by simp)
        ((ne₁₃_of_not_collinear hABC).symm)
    simpa [hQ.1] using putnam_1966_a2_areaForm_le_of_mem_line (I := I) (P := Q) (B := C) (C := A) o hline
  have hABarea : |o.areaForm (A -ᵥ I) (B -ᵥ I)| ≤ r * dist A B := by
    have hline : R ∈ line[ℝ, A, B] := by
      exact Collinear.mem_affineSpan_of_mem_of_ne hR.2 (by simp) (by simp) (by simp)
        (ne₁₂_of_not_collinear hABC)
    simpa [hR.1] using putnam_1966_a2_areaForm_le_of_mem_line (I := I) (P := R) (B := A) (C := B) o hline
  have hDle : D ≤ r * S := by
    dsimp [D, S]
    calc
      |o.areaForm (B -ᵥ A) (C -ᵥ A)|
          ≤ |o.areaForm (B -ᵥ I) (C -ᵥ I)| +
            |o.areaForm (C -ᵥ I) (A -ᵥ I)| +
            |o.areaForm (A -ᵥ I) (B -ᵥ I)| := putnam_1966_a2_areaForm_triangle_le_sum o A B C I
      _ ≤ r * dist B C + r * dist C A + r * dist A B := by gcongr
      _ = r * (dist B C + dist C A + dist A B) := by ring
  have hDsqle : D ^ 2 ≤ r ^ 2 * S ^ 2 := by
    have hD_nonneg : 0 ≤ D := by dsimp [D]; exact abs_nonneg _
    have hS_nonneg : 0 ≤ S := by dsimp [S]; positivity
    have hRS_nonneg : 0 ≤ r * S := mul_nonneg hr_nonneg hS_nonneg
    have hsq : D ^ 2 ≤ (r * S) ^ 2 := by
      exact sq_le_sq' (by nlinarith [hD_nonneg, hRS_nonneg]) hDle
    nlinarith
  have hpabc : p = (a + b + c) / 2 := by
    rw [ha, hb, hc]
    exact hp
  have hx : 0 < p - a := by
    rw [hp, ha]
    exact putnam_1966_a2_semiperimeter_sub_distBC_pos A B C hABC
  have hy : 0 < p - b := by
    rw [hp, hb]
    exact putnam_1966_a2_semiperimeter_sub_distCA_pos A B C hABC
  have hz : 0 < p - c := by
    rw [hp, hc]
    exact putnam_1966_a2_semiperimeter_sub_distAB_pos A B C hABC
  have hsum_eq_p : (p - a) + (p - b) + (p - c) = p := by
    rw [hpabc]
    ring
  have hS_eq : S = 2 * ((p - a) + (p - b) + (p - c)) := by
    dsimp [S]
    rw [← ha, ← hb, ← hc, hsum_eq_p, hpabc]
    ring
  have hDsq_heron : D ^ 2 = 4 * p * (p - a) * (p - b) * (p - c) := by
    dsimp [D]
    rw [sq_abs]
    have hheron := putnam_1966_a2_area_sq_heron_dist A B C
    dsimp at hheron
    rw [hheron]
    rw [← ha, ← hb, ← hc, ← hpabc]
  have hDsq_xyz : D ^ 2 = 4 * ((p - a) + (p - b) + (p - c)) * (p - a) * (p - b) * (p - c) := by
    rw [hDsq_heron, hsum_eq_p]
  have hbound : (p - a) * (p - b) * (p - c) / ((p - a) + (p - b) + (p - c)) ≤ r ^ 2 := by
    exact putnam_1966_a2_mul_div_le_sq_of_area_bound (p - a) (p - b) (p - c) r D S hx hy hz
      hDsq_xyz hS_eq hDsqle
  exact putnam_1966_a2_reciprocal_bound_of_mul_div_le_sq (p - a) (p - b) (p - c) r hx hy hz hbound
