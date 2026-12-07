import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-!
# `Submission.ef_through_exterior_tangent`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.ef_through_exterior_tangent`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/ef_through_exterior_tangent/`
belong to this obligation.
-/

open scoped EuclideanGeometry Affine RealInnerProductSpace NNReal Real
open EuclideanGeometry
open AffineMap

namespace Submission.Obl.ef_through_exterior_tangent

/-- If `p` lies on the line `BC`, outside the closed segment `BC`, and
`dist p B * dist p C = dist p D ^ 2`, then
`dist p B / dist p C = (dist B D / dist C D) ^ 2`. -/
lemma dist_ratio_of_pow {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {B C D p : P}
    (hBC : B ≠ C) (hDB : D ≠ B) (hDC : D ≠ C)
    (hp : p ∈ line[ℝ, B, C]) (hout : ¬ Wbtw ℝ B p C)
    (hpow : dist p B * dist p C = (dist p D) ^ 2) :
    dist p B / dist p C = (dist B D / dist C D) ^ 2 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp
  obtain ⟨u, rfl⟩ := hp
  rw [wbtw_lineMap_iff] at hout
  simp only [hBC, false_or] at hout
  -- hout : u ∉ Set.Icc 0 1
  have hu0 : u ≠ 0 := by
    rintro rfl; exact hout (by norm_num)
  have hu1 : u ≠ 1 := by
    rintro rfl; exact hout (by norm_num)
  have hut : u < 0 ∨ 1 < u := by
    rcases lt_or_ge u 0 with h | h
    · exact Or.inl h
    · right
      by_contra h'
      exact hout ⟨h, le_of_not_gt h'⟩
  set b : V := C -ᵥ B with hb
  set v : V := D -ᵥ B with hv
  have hb0 : b ≠ 0 := by
    rw [hb, ne_eq, vsub_eq_zero_iff_eq]; exact Ne.symm hBC
  have hv0 : v ≠ 0 := by
    rw [hv]
    intro h
    exact hDB (vsub_eq_zero_iff_eq.mp h)
  have hB : (lineMap B C u) -ᵥ B = u • b := by
    rw [hb, lineMap_apply, vadd_vsub]
  have hC : (lineMap B C u) -ᵥ C = (u - 1) • b := by
    rw [hb, lineMap_apply, vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev C B,
      ← neg_one_smul ℝ (C -ᵥ B), ← add_smul]
    ring_nf
  have hD : (lineMap B C u) -ᵥ D = u • b - v := by
    rw [hb, hv, lineMap_apply, vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev D B, ← sub_eq_add_neg]
  have hpb : dist (lineMap B C u) B = |u| * ‖b‖ := by
    rw [dist_eq_norm_vsub V, hB, norm_smul, Real.norm_eq_abs]
  have hpc : dist (lineMap B C u) C = |u - 1| * ‖b‖ := by
    rw [dist_eq_norm_vsub V, hC, norm_smul, Real.norm_eq_abs]
  have hpd : dist (lineMap B C u) D = ‖u • b - v‖ := by
    rw [dist_eq_norm_vsub V, hD]
  have habs : |u| * |u - 1| = u * (u - 1) := by
    rcases hut with h | h
    · rw [abs_of_neg h, abs_of_neg (by linarith : u - 1 < 0)]; ring
    · rw [abs_of_pos (by linarith : 0 < u), abs_of_pos (by linarith : 0 < u - 1)]
  -- main numeric equation
  have hmain : u * (u - 1) * ‖b‖ ^ 2 = ‖u • b - v‖ ^ 2 := by
    calc u * (u - 1) * ‖b‖ ^ 2 = |u| * |u - 1| * ‖b‖ ^ 2 := by rw [habs]
      _ = dist (lineMap B C u) B * dist (lineMap B C u) C := by rw [hpb, hpc]; ring
      _ = (dist (lineMap B C u) D) ^ 2 := hpow
      _ = ‖u • b - v‖ ^ 2 := by rw [hpd]
  have hexp : ‖u • b - v‖ ^ 2 = u ^ 2 * ‖b‖ ^ 2 - 2 * u * ⟪b, v⟫ + ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left]
    ring
  have hkey : u * (2 * ⟪b, v⟫ - ‖b‖ ^ 2) = ‖v‖ ^ 2 := by
    rw [hexp] at hmain
    nlinarith [hmain]
  have hK : 2 * ⟪b, v⟫ - ‖b‖ ^ 2 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hkey
    have hvz : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    exact hv0 (norm_eq_zero.mp hvz)
  have hKpos : ‖v - b‖ ^ 2 = (u - 1) * (2 * ⟪b, v⟫ - ‖b‖ ^ 2) := by
    rw [norm_sub_sq_real]
    · rw [real_inner_comm]
      nlinarith [hkey]
  have hratio : u / (u - 1) = ‖v‖ ^ 2 / ‖v - b‖ ^ 2 := by
    rw [hKpos, ← hkey]
    field_simp [hK, sub_ne_zero.mpr hu1]
  have hL : dist (lineMap B C u) B / dist (lineMap B C u) C = |u| / |u - 1| := by
    rw [hpb, hpc, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hb0)]
  have hL2 : |u| / |u - 1| = u / (u - 1) := by
    rcases hut with h | h
    · rw [abs_of_neg h, abs_of_neg (by linarith)]
      field_simp
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
  have hDC : D -ᵥ C = v - b := by
    rw [hv, hb]
    exact (vsub_sub_vsub_cancel_right D C B).symm
  have hR : (dist B D / dist C D) ^ 2 = ‖v‖ ^ 2 / ‖v - b‖ ^ 2 := by
    rw [div_pow]
    congr 1
    · rw [dist_comm, dist_eq_norm_vsub V, hv]
    · rw [dist_comm, dist_eq_norm_vsub V, hDC]
  rw [hL, hL2, hR, hratio]


/-- Product-to-sum for `sin * sin`. -/
lemma sin_mul_sin_eq (x y : ℝ) :
    Real.sin x * Real.sin y = (Real.cos (x - y) - Real.cos (x + y)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]; ring

/-- The trigonometric identity behind the Menelaus product. -/
lemma sin_helper (a b c : ℝ) :
    Real.sin (a + b) * Real.sin (a + c) - Real.sin c * Real.sin b =
      Real.sin a * Real.sin (a + b + c) := by
  rw [sin_mul_sin_eq (a + b) (a + c), sin_mul_sin_eq c b, sin_mul_sin_eq a (a + b + c)]
  have h1 : (a + b) - (a + c) = b - c := by ring
  have h2 : (a + b) + (a + c) = 2 * a + b + c := by ring
  have h3 : c - b = -(b - c) := by ring
  have h4 : c + b = b + c := by ring
  have h5 : a - (a + b + c) = -(b + c) := by ring
  have h6 : a + (a + b + c) = 2 * a + b + c := by ring
  rw [h1, h2, h3, h4, h5, h6, Real.cos_neg, Real.cos_neg]
  ring

/-- From an interior point of a triangle, extract positive barycentric coordinates and the
resulting vector decompositions. -/
lemma interior_decomp {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {A B C D : P}
    (hAI : AffineIndependent ℝ ![A, B, C])
    (hD : D ∈ (⟨![A, B, C], hAI⟩ : Affine.Triangle ℝ P).interior) :
    ∃ w : Fin 3 → ℝ, (∑ i, w i = 1) ∧ (∀ i, 0 < w i) ∧
      (Finset.univ.affineCombination ℝ ![A, B, C] w = D) ∧
      (D -ᵥ A = w 1 • (B -ᵥ A) + w 2 • (C -ᵥ A)) ∧
      (D -ᵥ B = w 0 • (A -ᵥ B) + w 2 • (C -ᵥ B)) ∧
      (D -ᵥ C = w 0 • (A -ᵥ C) + w 1 • (B -ᵥ C)) := by
  rw [Affine.Simplex.interior, Affine.Simplex.setInterior, Set.mem_ofPred_eq] at hD
  obtain ⟨w, hwsum, hwI, hwD⟩ := hD
  refine ⟨w, hwsum, fun i => (hwI i).1, hwD, ?_, ?_, ?_⟩
  · have h := hwD
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one (s := Finset.univ) (w := w) (p := ![A, B, C]) (h := hwsum) (b := A)] at h
    rw [← h, vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    simp
  · have h := hwD
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one (s := Finset.univ) (w := w) (p := ![A, B, C]) (h := hwsum) (b := B)] at h
    rw [← h, vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    simp
  · have h := hwD
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one (s := Finset.univ) (w := w) (p := ![A, B, C]) (h := hwsum) (b := C)] at h
    rw [← h, vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    simp

/-- In an affinely independent triangle, if an affine combination with sum of weights `1` equals
an interior point, then the weight at `i` is nonzero whenever the point does not lie on the line
through the other two vertices. -/
lemma weight_ne_zero_of_not_mem_line {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {A B C D : P}
    (hAI : AffineIndependent ℝ ![A, B, C]) {w : Fin 3 → ℝ}
    (hwsum : ∑ i, w i = 1)
    (hwD : Finset.univ.affineCombination ℝ ![A, B, C] w = D)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hwi : w i ≠ 0) : D ∉ line[ℝ, ![A, B, C] j, ![A, B, C] k] := by
  intro hmem
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
  obtain ⟨r, hr⟩ := hmem
  have hsumr : (Finset.univ : Finset (Fin 3)).sum
      (fun t => Finset.affineCombinationLineMapWeights (k := ℝ) j k r t) = 1 :=
    Finset.sum_affineCombinationLineMapWeights (s := Finset.univ) (by simp) (by simp) r
  have heq : (Finset.univ : Finset (Fin 3)).affineCombination ℝ ![A, B, C]
      (Finset.affineCombinationLineMapWeights (k := ℝ) j k r) = D := by
    simpa using hr
  have hEqAff : (Finset.univ : Finset (Fin 3)).affineCombination ℝ ![A, B, C]
      (Finset.affineCombinationLineMapWeights (k := ℝ) j k r) =
      (Finset.univ : Finset (Fin 3)).affineCombination ℝ ![A, B, C] w := by rw [heq, hwD]
  have hw_eq : ∀ t, Finset.affineCombinationLineMapWeights (k := ℝ) j k r t = w t :=
    fun t => (AffineIndependent.affineCombination_eq_iff_eq hAI hsumr hwsum).mp hEqAff t
      (Finset.mem_univ t)
  have h0 : Finset.affineCombinationLineMapWeights (k := ℝ) j k r i = 0 :=
    Finset.affineCombinationLineMapWeights_apply_of_ne hij hik r
  rw [hw_eq i] at h0
  exact hwi h0


/-- **Menelaus' theorem**, distance form: if `E` lies on the segment `AC`, `F` on the segment
`AB`, and `p` on the line `BC` outside the segment, and
`AF/FB * Bp/pC * CE/EA = 1`, then `E`, `F`, `p` are collinear. -/
lemma menelaus_of_dist {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {A B C E F p : P}
    (hAI : AffineIndependent ℝ ![A, B, C])
    (hAEw : Wbtw ℝ A E C) (hAFw : Wbtw ℝ A F B)
    (hp : p ∈ line[ℝ, B, C]) (hout : ¬ Wbtw ℝ B p C)
    (hEA : E ≠ A) (hEC : E ≠ C) (hFA : F ≠ A) (hFB : F ≠ B)
    (hprod : dist A F / dist F B * (dist B p / dist p C) * (dist C E / dist E A) = 1) :
    p ∈ line[ℝ, E, F] := by
  have hnc : ¬ Collinear ℝ ({A, B, C} : Set P) :=
    affineIndependent_iff_not_collinear_set.mp hAI
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  have hBC : B ≠ C := ne₂₃_of_not_collinear hnc
  obtain ⟨s, hs, hEs⟩ := hAEw
  obtain ⟨t, ht, hFt⟩ := hAFw
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp
  obtain ⟨u, hpu⟩ := hp
  have hs0 : 0 < s := by
    have hne : s ≠ 0 := by
      intro h
      apply hEA
      rw [← hEs, h, lineMap_apply_zero]
    exact lt_of_le_of_ne hs.1 (Ne.symm hne)
  have hs1 : s < 1 := by
    have hne : s ≠ 1 := by
      intro h
      apply hEC
      rw [← hEs, h, lineMap_apply_one]
    exact lt_of_le_of_ne hs.2 hne
  have ht0 : 0 < t := by
    have hne : t ≠ 0 := by
      intro h
      apply hFA
      rw [← hFt, h, lineMap_apply_zero]
    exact lt_of_le_of_ne ht.1 (Ne.symm hne)
  have ht1 : t < 1 := by
    have hne : t ≠ 1 := by
      intro h
      apply hFB
      rw [← hFt, h, lineMap_apply_one]
    exact lt_of_le_of_ne ht.2 hne
  rw [← hpu] at hout
  rw [wbtw_lineMap_iff] at hout
  simp only [hBC, false_or] at hout
  have hu0 : u ≠ 0 := by
    rintro rfl; exact hout (by norm_num)
  have hu1 : u ≠ 1 := by
    rintro rfl; exact hout (by norm_num)
  have hut : u < 0 ∨ 1 < u := by
    rcases lt_or_ge u 0 with h | h
    · exact Or.inl h
    · right
      by_contra h'
      exact hout ⟨h, le_of_not_gt h'⟩
  have hABd : dist A B ≠ 0 := dist_ne_zero.mpr hAB
  have hBCd : dist B C ≠ 0 := dist_ne_zero.mpr hBC
  have hACd : dist A C ≠ 0 := dist_ne_zero.mpr hAC
  have hAFd : dist A F = t * dist A B := by
    rw [← hFt, dist_left_lineMap, Real.norm_eq_abs, abs_of_pos ht0]
  have hFBd : dist F B = (1 - t) * dist A B := by
    rw [← hFt, dist_lineMap_right, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
  have hBpd : dist B p = |u| * dist B C := by
    rw [← hpu, dist_left_lineMap, Real.norm_eq_abs]
  have hpCd : dist p C = |1 - u| * dist B C := by
    rw [← hpu, dist_lineMap_right, Real.norm_eq_abs]
  have hCEd : dist C E = (1 - s) * dist A C := by
    rw [dist_comm, ← hEs, dist_lineMap_right, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ 1 - s)]
  have hEAd : dist E A = s * dist A C := by
    rw [← hEs, dist_lineMap_left, Real.norm_eq_abs, abs_of_pos hs0]
  have hnum : (t / (1 - t)) * (|u| / |1 - u|) * ((1 - s) / s) = 1 := by
    have h := hprod
    rw [hAFd, hFBd, hBpd, hpCd, hCEd, hEAd] at h
    rwa [mul_div_mul_right t (1 - t) hABd,
      mul_div_mul_right |u| |1 - u| hBCd,
      mul_div_mul_right (1 - s) s hACd] at h
  have hL2 : |u| / |1 - u| = u / (u - 1) := by
    rcases hut with h | h
    · rw [abs_of_neg h, abs_of_pos (by linarith : 0 < 1 - u)]
      field_simp
      ring
    · rw [abs_of_pos (by linarith : 0 < u), abs_of_neg (by linarith : 1 - u < 0)]
      field_simp
      ring
  have hnum2 : (t / (1 - t)) * (u / (u - 1)) * ((1 - s) / s) = 1 := by
    rw [← hL2]; exact hnum
  have hpoly : s - s * u - t * s + t * u = 0 := by
    have h := hnum2
    field_simp [ht0.ne', sub_ne_zero.mpr (ne_of_lt ht1), hu0, hu1, hs0.ne',
      sub_ne_zero.mpr (ne_of_lt hs1)] at h
    nlinarith [h]
  have hsumE : (Finset.univ : Finset (Fin 3)).sum
      (fun i => Finset.affineCombinationLineMapWeights (k := ℝ) (0 : Fin 3) 2 s i) = 1 :=
    Finset.sum_affineCombinationLineMapWeights (s := Finset.univ) (by simp) (by simp) s
  have hsumF : (Finset.univ : Finset (Fin 3)).sum
      (fun i => Finset.affineCombinationLineMapWeights (k := ℝ) (0 : Fin 3) 1 t i) = 1 :=
    Finset.sum_affineCombinationLineMapWeights (s := Finset.univ) (by simp) (by simp) t
  have hsumP : (Finset.univ : Finset (Fin 3)).sum
      (fun i => Finset.affineCombinationLineMapWeights (k := ℝ) (1 : Fin 3) 2 u i) = 1 :=
    Finset.sum_affineCombinationLineMapWeights (s := Finset.univ) (by simp) (by simp) u
  have hmem : (Finset.univ : Finset (Fin 3)).affineCombination ℝ ![A, B, C]
      (Finset.affineCombinationLineMapWeights (k := ℝ) 1 2 u) ∈
      line[ℝ, (Finset.univ : Finset (Fin 3)).affineCombination ℝ ![A, B, C]
          (Finset.affineCombinationLineMapWeights (k := ℝ) 0 2 s),
        (Finset.univ : Finset (Fin 3)).affineCombination ℝ ![A, B, C]
          (Finset.affineCombinationLineMapWeights (k := ℝ) 0 1 t)] := by
    refine (affineCombination_mem_affineSpan_pair hAI hsumP hsumE hsumF).mpr ?_
    refine ⟨(1 - u) / t, ?_⟩
    intro i _
    fin_cases i <;>
      simp [Finset.affineCombinationLineMapWeights, Finset.weightedVSubVSubWeights] <;>
      field_simp <;> nlinarith [hpoly]
  simpa [← hpu, ← hEs, ← hFt] using hmem


/-- Simplification of the ratio `AF/FB`. -/
lemma af_ratio_helper {sx sad sphi sa se sA1 : ℝ}
    (hphi : sphi ≠ 0) (hse : se ≠ 0) (hsa : sa ≠ 0) (hA1 : sA1 ≠ 0) (hAD : sad ≠ 0) :
    (sx * sad / sphi) / (sad * (sa * sA1) / (se * sphi)) = sx * se / (sa * sA1) := by
  field_simp

/-- Simplification of the ratio `CE/EA`. -/
lemma ce_ratio_helper {sad sa sA2 sd spsi sy : ℝ}
    (hAD : sad ≠ 0) (hsd : sd ≠ 0) (hpsi : spsi ≠ 0) (hsy : sy ≠ 0) :
    (sad * (sa * sA2) / (sd * spsi)) / (sy * sad / spsi) = sa * sA2 / (sd * sy) := by
  field_simp

/-- The product of the three Menelaus ratios equals `1` given the sine relation and the
angle-sum identity. -/
lemma menelaus_product_helper {sx se sa sd sy sA1 sA2 : ℝ}
    (hR : sy * se = sx * sd) (hA : sA2 = sA1)
    (hx : sx ≠ 0) (hy : sy ≠ 0) (ha : sa ≠ 0) (hd : sd ≠ 0) (hA1 : sA1 ≠ 0) :
    (sx * se / (sa * sA1)) * (sy / sx) ^ 2 * (sa * sA2 / (sd * sy)) = 1 := by
  have h1 : (sx * se / (sa * sA1)) * (sy / sx) ^ 2 * (sa * sA2 / (sd * sy))
      = (se * sy * sA2) / (sA1 * sd * sx) := by
    field_simp
  rw [h1, hA]
  have h2 : se * sy * sA1 = sx * sd * sA1 := by
    rw [mul_comm se sy, hR]
  rw [h2]
  field_simp

end Submission.Obl.ef_through_exterior_tangent

open Submission.Obl.ef_through_exterior_tangent

theorem Submission.ef_through_exterior_tangent : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (A B C D E F X O₁ O₂ : P) (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C]) (acuteAngled_ABC : (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).AcuteAngled) (AC_lt_AB : dist A C < dist A B) (D_mem_interior_ABC : D ∈ (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).interior) (angle_DAB_eq_angle_CAD : EuclideanGeometry.angle D A B = EuclideanGeometry.angle C A D) (wbtw_A_E_C : Wbtw ℝ A E C) (angle_ADE_eq_angle_BCD : EuclideanGeometry.angle A D E = EuclideanGeometry.angle B C D) (wbtw_A_F_B : Wbtw ℝ A F B) (angle_FDA_eq_angle_DBC : EuclideanGeometry.angle F D A = EuclideanGeometry.angle D B C) (X_mem_AC : X ∈ line[ℝ, A, C]) (CX_eq_BX : dist C X = dist B X) (affineIndependent_ADC : AffineIndependent ℝ ![A, D, C]) (O₁_eq_circumcenter_ADC : O₁ = (⟨_, affineIndependent_ADC⟩ : Affine.Triangle ℝ P).circumcenter) (affineIndependent_EXD : AffineIndependent ℝ ![E, X, D]) (O₂_eq_circumcenter_EXD : O₂ = (⟨_, affineIndependent_EXD⟩ : Affine.Triangle ℝ P).circumcenter), E ≠ F ∧ ∀ p : P, p ∈ line[ℝ, B, C] → ¬ Wbtw ℝ B p C → dist p B * dist p C = (dist p D) ^ 2 → p ∈ line[ℝ, E, F] := by
  intro V P _ _ _ _ _ A B C D E F X O₁ O₂ hAI hAcute hAClt hDmem hAngA hAE hADE hAF hFDA hX hCX
    hADC hO1 hEXD hO2
  -- Non-degeneracy of the relevant triangles
  have hncABC : ¬ Collinear ℝ ({A, B, C} : Set P) := affineIndependent_iff_not_collinear_set.mp hAI
  have hAB : A ≠ B := ne₁₂_of_not_collinear hncABC
  have hAC : A ≠ C := ne₁₃_of_not_collinear hncABC
  have hBC : B ≠ C := ne₂₃_of_not_collinear hncABC
  have hncADC : ¬ Collinear ℝ ({A, D, C} : Set P) := affineIndependent_iff_not_collinear_set.mp hADC
  have hAD : A ≠ D := ne₁₂_of_not_collinear hncADC
  have hDC : D ≠ C := ne₂₃_of_not_collinear hncADC
  -- Barycentric coordinates of D in triangle ABC
  obtain ⟨w, hwsum, hwpos, hwD, hDvA, hDvB, hDvC⟩ := interior_decomp hAI hDmem
  have hDnotB : D ≠ B := by
    intro h
    have hBnot : B ∉ (⟨![A, B, C], hAI⟩ : Affine.Triangle ℝ P).interior := by
      simpa using Affine.Simplex.point_notMem_interior
        (⟨![A, B, C], hAI⟩ : Affine.Triangle ℝ P) (1 : Fin 3)
    rw [h] at hDmem
    exact hBnot hDmem
  have hDnotA : D ≠ A := by
    intro h
    have hAnot : A ∉ (⟨![A, B, C], hAI⟩ : Affine.Triangle ℝ P).interior := by
      simpa using Affine.Simplex.point_notMem_interior
        (⟨![A, B, C], hAI⟩ : Affine.Triangle ℝ P) (0 : Fin 3)
    rw [h] at hDmem
    exact hAnot hDmem
  -- D is on no sideline
  have hDnot_lineBC : D ∉ line[ℝ, B, C] := by
    have h := weight_ne_zero_of_not_mem_line hAI hwsum hwD (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) (ne_of_gt (hwpos 0))
    simpa using h
  have hDnot_lineAB : D ∉ line[ℝ, A, B] := by
    have h := weight_ne_zero_of_not_mem_line hAI hwsum hwD (i := 2) (j := 0) (k := 1)
      (by decide) (by decide) (by decide) (ne_of_gt (hwpos 2))
    simpa using h
  have hDnot_lineAC : D ∉ line[ℝ, A, C] := by
    have h := weight_ne_zero_of_not_mem_line hAI hwsum hwD (i := 1) (j := 0) (k := 2)
      (by decide) (by decide) (by decide) (ne_of_gt (hwpos 1))
    simpa using h
  -- Non-collinearity of the triples with D
  have hncABD : ¬ Collinear ℝ ({A, B, D} : Set P) := by
    intro hcol
    have hline : line[ℝ, A, B] = affineSpan ℝ ({A, B, D} : Set P) :=
      hcol.affineSpan_eq_of_ne (by simp) (by simp) hAB
    exact hDnot_lineAB (hline ▸ mem_affineSpan ℝ (by simp))
  have hncACD : ¬ Collinear ℝ ({A, C, D} : Set P) := by
    intro hcol
    have hline : line[ℝ, A, C] = affineSpan ℝ ({A, C, D} : Set P) :=
      hcol.affineSpan_eq_of_ne (by simp) (by simp) hAC
    exact hDnot_lineAC (hline ▸ mem_affineSpan ℝ (by simp))
  have hncBCD : ¬ Collinear ℝ ({B, C, D} : Set P) := by
    intro hcol
    have hline : line[ℝ, B, C] = affineSpan ℝ ({B, C, D} : Set P) :=
      hcol.affineSpan_eq_of_ne (by simp) (by simp) hBC
    exact hDnot_lineBC (hline ▸ mem_affineSpan ℝ (by simp))
  -- Angles
  set α : ℝ := ∠ D A B with hαdef
  set ε : ℝ := ∠ A B D with hεdef
  set δ : ℝ := ∠ A C D with hδdef
  set x : ℝ := ∠ D B C with hxdef
  set y : ℝ := ∠ B C D with hydef
  have hncDAB : ¬ Collinear ℝ ({D, A, B} : Set P) := by
    have hset : ({D, A, B} : Set P) = {A, B, D} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact hncABD
  have hncADB : ¬ Collinear ℝ ({A, D, B} : Set P) := by
    have hset : ({A, D, B} : Set P) = {A, B, D} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact hncABD
  have hncBDC : ¬ Collinear ℝ ({B, D, C} : Set P) := by
    have hset : ({B, D, C} : Set P) = {B, C, D} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact hncBCD
  have hncACD' : ¬ Collinear ℝ ({A, D, C} : Set P) := by
    have hset : ({A, D, C} : Set P) = {A, C, D} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact hncACD
  have hsinα : 0 < Real.sin α := by
    rw [hαdef]
    exact sin_pos_of_not_collinear hncDAB
  have hncDBC : ¬ Collinear ℝ ({D, B, C} : Set P) := by
    have hset : ({D, B, C} : Set P) = {B, C, D} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact hncBCD
  have hsinε : 0 < Real.sin ε := by
    rw [hεdef]
    exact sin_pos_of_not_collinear hncABD
  have hsinδ : 0 < Real.sin δ := by
    rw [hδdef]
    exact sin_pos_of_not_collinear hncACD
  have hsinx : 0 < Real.sin x := by
    rw [hxdef]
    exact sin_pos_of_not_collinear hncDBC
  have hsiny : 0 < Real.sin y := by
    rw [hydef]
    exact sin_pos_of_not_collinear hncBCD
  have hxpos : 0 < x := by
    rw [hxdef]; exact angle_pos_of_not_collinear hncDBC
  have hypos : 0 < y := by
    rw [hydef]; exact angle_pos_of_not_collinear hncBCD
  have hαpos : 0 < α := by
    rw [hαdef]; exact angle_pos_of_not_collinear hncDAB
  -- Angle partitions from the barycentric coordinates
  have hspanB : D -ᵥ B ∈ Submodule.span ℝ≥0 ({A -ᵥ B, C -ᵥ B} : Set V) := by
    rw [Submodule.mem_span_pair]
    refine ⟨NNReal.mk (w 0) (hwpos 0).le, NNReal.mk (w 2) (hwpos 2).le, ?_⟩
    rw [hDvB]
    simp [NNReal.smul_def]
  have hDvBne : D -ᵥ B ≠ 0 := by
    rw [ne_eq, vsub_eq_zero_iff_eq]; exact hDnotB
  have hpartB : ∠ A B C = ∠ A B D + ∠ D B C := by
    have h := (InnerProductGeometry.angle_eq_angle_add_angle_iff (x := A -ᵥ B) (y := D -ᵥ B)
      (z := C -ᵥ B) hDvBne).mpr (Or.inr hspanB)
    simpa [EuclideanGeometry.angle] using h
  have hspanC : D -ᵥ C ∈ Submodule.span ℝ≥0 ({B -ᵥ C, A -ᵥ C} : Set V) := by
    rw [Submodule.mem_span_pair]
    refine ⟨NNReal.mk (w 1) (hwpos 1).le, NNReal.mk (w 0) (hwpos 0).le, ?_⟩
    rw [hDvC]
    simp [NNReal.smul_def]
    rw [add_comm]
  have hDvCne : D -ᵥ C ≠ 0 := by
    rw [ne_eq, vsub_eq_zero_iff_eq]; exact hDC
  have hpartC : ∠ B C A = ∠ B C D + ∠ D C A := by
    have h := (InnerProductGeometry.angle_eq_angle_add_angle_iff (x := B -ᵥ C) (y := D -ᵥ C)
      (z := A -ᵥ C) hDvCne).mpr (Or.inr hspanC)
    simpa [EuclideanGeometry.angle] using h
  have hspanA : D -ᵥ A ∈ Submodule.span ℝ≥0 ({B -ᵥ A, C -ᵥ A} : Set V) := by
    rw [Submodule.mem_span_pair]
    refine ⟨NNReal.mk (w 1) (hwpos 1).le, NNReal.mk (w 2) (hwpos 2).le, ?_⟩
    rw [hDvA]
    simp [NNReal.smul_def]
  have hDvAne : D -ᵥ A ≠ 0 := by
    rw [ne_eq, vsub_eq_zero_iff_eq]; exact hDnotA
  have hpartA : ∠ B A C = ∠ B A D + ∠ D A C := by
    have h := (InnerProductGeometry.angle_eq_angle_add_angle_iff (x := B -ᵥ A) (y := D -ᵥ A)
      (z := C -ᵥ A) hDvAne).mpr (Or.inr hspanA)
    simpa [EuclideanGeometry.angle] using h
  have hDAC : ∠ D A C = α := by
    rw [angle_comm D A C, hαdef]
    exact hAngA.symm
  have hBAD : ∠ B A D = α := by
    rw [angle_comm B A D, hαdef]
  have hsumABC : ∠ A B C + ∠ B C A + ∠ C A B = π :=
    angle_add_angle_add_angle_eq_pi C hAB.symm
  have hkey : 2 * α + ε + δ + x + y = π := by
    have h1 : ∠ A B C = ε + x := by rw [hpartB, ← hεdef, ← hxdef]
    have h2 : ∠ B C A = y + δ := by
      rw [hpartC, ← hydef, angle_comm D C A, ← hδdef]
    have h3 : ∠ C A B = α + α := by
      rw [angle_comm C A B, hpartA, hBAD, hDAC]
    linarith [hsumABC, h1, h2, h3]
  -- E and F lie on their segments; parametrise them
  obtain ⟨s, hs, hEs⟩ : ∃ s : ℝ, s ∈ Set.Icc (0:ℝ) 1 ∧ lineMap A C s = E := by
    rw [Wbtw, affineSegment, Set.mem_image] at hAE
    exact hAE
  obtain ⟨t, ht, hFt⟩ : ∃ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 ∧ lineMap A B t = F := by
    rw [Wbtw, affineSegment, Set.mem_image] at hAF
    exact hAF
  have hEline_AC : E ∈ line[ℝ, A, C] := hAE.mem_affineSpan
  have hFline_AB : F ∈ line[ℝ, A, B] := hAF.mem_affineSpan
  have hED : E ≠ D := by
    rintro rfl
    exact hDnot_lineAC hEline_AC
  have hFD : F ≠ D := by
    rintro rfl
    exact hDnot_lineAB hFline_AB
  -- E ≠ A and F ≠ A from the angle conditions
  have hEA : E ≠ A := by
    intro h
    have h0 : ∠ A D A = 0 := angle_self_of_ne hAD
    rw [h] at hADE
    linarith [h0, hADE, hydef, hypos]
  have hFA : F ≠ A := by
    intro h
    have h0 : ∠ A D A = 0 := angle_self_of_ne hAD
    rw [h] at hFDA
    linarith [h0, hFDA, hxdef, hxpos]
  have hs0 : 0 < s := by
    have hne : s ≠ 0 := by
      intro h
      apply hEA
      rw [← hEs, h, lineMap_apply_zero]
    exact lt_of_le_of_ne hs.1 (Ne.symm hne)
  have hs1 : s ≤ 1 := hs.2
  have ht0 : 0 < t := by
    have hne : t ≠ 0 := by
      intro h
      apply hFA
      rw [← hFt, h, lineMap_apply_zero]
    exact lt_of_le_of_ne ht.1 (Ne.symm hne)
  have ht1 : t ≤ 1 := ht.2
  have hEvec : E -ᵥ A = s • (C -ᵥ A) := by
    rw [← hEs, lineMap_apply, vadd_vsub]
  have hFvec : F -ᵥ A = t • (B -ᵥ A) := by
    rw [← hFt, lineMap_apply, vadd_vsub]
  have hDAE : ∠ D A E = α := by
    have h := angle_smul_right_of_pos (p₁ := D) (p₂ := A) (p₃ := E) (p₄ := C) hs0 hEvec.symm
    exact h.trans hDAC
  have hDAF : ∠ D A F = α := by
    have h := angle_smul_right_of_pos (p₁ := D) (p₂ := A) (p₃ := F) (p₄ := B) ht0 hFvec.symm
    exact h.trans hαdef.symm
  have hεpos : 0 < ε := by
    rw [hεdef]; exact angle_pos_of_not_collinear hncABD
  have hδpos : 0 < δ := by
    rw [hδdef]; exact angle_pos_of_not_collinear hncACD
  -- angle sums in the four triangles and the sine rule
  set ψ : ℝ := ∠ D E A with hψdef
  set φ : ℝ := ∠ A F D with hφdef
  set ζ : ℝ := ∠ B D A with hζdef
  set η : ℝ := ∠ C D A with hηdef
  have hsumADE : ψ + α + y = π := by
    have h := angle_add_angle_add_angle_eq_pi (p₁ := D) (p₂ := E) (p₃ := A) hED
    linarith [h, hψdef, hDAE, angle_comm E A D, hADE, hydef]
  have hsumADF : φ + α + x = π := by
    have h := angle_add_angle_add_angle_eq_pi (p₁ := D) (p₂ := F) (p₃ := A) hFD
    have h1 : ∠ D F A = φ := (angle_comm D F A).trans hφdef.symm
    have h2 : ∠ F A D = α := (angle_comm F A D).trans hDAF
    have h3 : ∠ A D F = x := (angle_comm A D F).trans (hFDA.trans hxdef.symm)
    linarith [h, h1, h2, h3]
  have hsumABD : ε + α + ζ = π := by
    have h := angle_add_angle_add_angle_eq_pi (p₁ := D) (p₂ := B) (p₃ := A) hDnotB.symm
    have h1 : ∠ D B A = ε := (angle_comm D B A).trans hεdef.symm
    have h2 : ∠ B A D = α := hBAD
    have h3 : ∠ A D B = ζ := (angle_comm A D B).trans hζdef.symm
    linarith [h, h1, h2, h3]
  have hsumACD : δ + α + η = π := by
    have h := angle_add_angle_add_angle_eq_pi (p₁ := D) (p₂ := C) (p₃ := A) hDC.symm
    have h1 : ∠ D C A = δ := (angle_comm D C A).trans hδdef.symm
    have h2 : ∠ C A D = α := hAngA.symm.trans hαdef.symm
    have h3 : ∠ A D C = η := (angle_comm A D C).trans hηdef.symm
    linarith [h, h1, h2, h3]
  have hsinψ : Real.sin ψ = Real.sin (α + y) := by
    have h : ψ = π - (α + y) := by linarith [hsumADE]
    rw [h, Real.sin_pi_sub]
  have hsinφ : Real.sin φ = Real.sin (α + x) := by
    have h : φ = π - (α + x) := by linarith [hsumADF]
    rw [h, Real.sin_pi_sub]
  have hsinζ : Real.sin ζ = Real.sin (α + ε) := by
    have h : ζ = π - (α + ε) := by linarith [hsumABD]
    rw [h, Real.sin_pi_sub]
  have hsinη : Real.sin η = Real.sin (α + δ) := by
    have h : η = π - (α + δ) := by linarith [hsumACD]
    rw [h, Real.sin_pi_sub]
  -- positivity of the sines of these sums
  have hsinψpos : 0 < Real.sin ψ := by
    rw [hsinψ]
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [hkey, hαpos, hεpos, hδpos, hxpos, hypos]
  have hsinφpos : 0 < Real.sin φ := by
    rw [hsinφ]
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [hkey, hαpos, hεpos, hδpos, hxpos, hypos]
  have hsinζpos : 0 < Real.sin ζ := by
    rw [hsinζ]
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [hkey, hαpos, hεpos, hδpos, hxpos, hypos]
  have hsinηpos : 0 < Real.sin η := by
    rw [hsinη]
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [hkey, hαpos, hεpos, hδpos, hxpos, hypos]
  have hlawADE : Real.sin ψ * dist A E = Real.sin y * dist A D := by
    have h := law_sin (p₁ := D) (p₂ := E) (p₃ := A)
    have h1 : ∠ D E A = ψ := hψdef.symm
    have h2 : ∠ A D E = y := by linarith [hADE, hydef]
    rw [h1, h2, dist_comm E A] at h
    exact h
  have hlawADF : Real.sin φ * dist F A = Real.sin x * dist A D := by
    have h := law_sin (p₁ := D) (p₂ := F) (p₃ := A)
    have h1 : ∠ D F A = φ := (angle_comm D F A).trans hφdef.symm
    have h2 : ∠ A D F = x := (angle_comm A D F).trans (hFDA.trans hxdef.symm)
    rwa [h1, h2] at h
  have hlawACD : Real.sin δ * dist A C = Real.sin η * dist A D := by
    have h := law_sin (p₁ := D) (p₂ := C) (p₃ := A)
    have h1 : ∠ D C A = δ := (angle_comm D C A).trans hδdef.symm
    have h2 : ∠ A D C = η := (angle_comm A D C).trans hηdef.symm
    rw [h1, h2, dist_comm C A] at h
    exact h
  have hlawABD : Real.sin ε * dist A B = Real.sin ζ * dist A D := by
    have h := law_sin (p₁ := D) (p₂ := B) (p₃ := A)
    have h1 : ∠ D B A = ε := (angle_comm D B A).trans hεdef.symm
    have h2 : ∠ A D B = ζ := (angle_comm A D B).trans hζdef.symm
    rw [h1, h2, dist_comm B A] at h
    exact h
  have hlawBCD : Real.sin y * dist C D = Real.sin x * dist B D := by
    have h := law_sin (p₁ := B) (p₂ := C) (p₃ := D)
    have h1 : ∠ B C D = y := hydef.symm
    have h2 : ∠ D B C = x := hxdef.symm
    rw [h1, h2, dist_comm D B] at h
    exact h
  -- distance parametrisations along the sides
  have hAFt : dist A F = t * dist A B := by
    rw [← hFt, dist_left_lineMap, Real.norm_eq_abs, abs_of_pos ht0]
  have hFBt : dist F B = (1 - t) * dist A B := by
    rw [← hFt, dist_lineMap_right, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
  have hAEt : dist A E = s * dist A C := by
    rw [← hEs, dist_left_lineMap, Real.norm_eq_abs, abs_of_pos hs0]
  have hCEt : dist C E = (1 - s) * dist A C := by
    rw [dist_comm, ← hEs, dist_lineMap_right, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ 1 - s)]
  have hFB : dist F B = dist A B - dist A F := by rw [hAFt, hFBt]; ring
  have hCE : dist C E = dist A C - dist A E := by rw [hAEt, hCEt]; ring
  have hADpos : 0 < dist A D := dist_pos.mpr hAD
  -- explicit values from the sine rule
  have hAFval : dist A F = Real.sin x * dist A D / Real.sin φ := by
    have h := hlawADF
    rw [dist_comm F A] at h
    rw [eq_div_iff hsinφpos.ne']
    linarith [h]
  have hABval : dist A B = Real.sin ζ * dist A D / Real.sin ε := by
    rw [eq_div_iff hsinε.ne']
    linarith [hlawABD]
  have hACval : dist A C = Real.sin η * dist A D / Real.sin δ := by
    rw [eq_div_iff hsinδ.ne']
    linarith [hlawACD]
  have hAEval : dist A E = Real.sin y * dist A D / Real.sin ψ := by
    rw [eq_div_iff hsinψpos.ne']
    linarith [hlawADE]
  have hA1pos : 0 < Real.sin (α + ε + x) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [hkey, hαpos, hεpos, hδpos, hxpos, hypos]
  have hA2pos : 0 < Real.sin (α + δ + y) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [hkey, hαpos, hεpos, hδpos, hxpos, hypos]
  -- the value of `FB`
  have hFBval : dist F B =
      dist A D * (Real.sin α * Real.sin (α + ε + x)) / (Real.sin ε * Real.sin φ) := by
    rw [hFB, hAFval, hABval, hsinζ]
    rw [div_sub_div (Real.sin (α + ε) * dist A D) (Real.sin x * dist A D)
      hsinε.ne' hsinφpos.ne']
    rw [hsinφ]
    rw [show Real.sin (α + ε) * dist A D * Real.sin (α + x) -
        Real.sin ε * (Real.sin x * dist A D)
        = dist A D * (Real.sin α * Real.sin (α + ε + x)) by
      rw [← sin_helper α ε x]; ring]
  -- the value of `CE`
  have hCEval : dist C E =
      dist A D * (Real.sin α * Real.sin (α + δ + y)) / (Real.sin δ * Real.sin ψ) := by
    rw [hCE, hAEval, hACval, hsinη]
    rw [div_sub_div (Real.sin (α + δ) * dist A D) (Real.sin y * dist A D)
      hsinδ.ne' hsinψpos.ne']
    rw [hsinψ]
    rw [show Real.sin (α + δ) * dist A D * Real.sin (α + y) -
        Real.sin δ * (Real.sin y * dist A D)
        = dist A D * (Real.sin α * Real.sin (α + δ + y)) by
      rw [← sin_helper α δ y]; ring]
  -- the Menelaus ratios
  have hAFratio : dist A F / dist F B =
      Real.sin x * Real.sin ε / (Real.sin α * Real.sin (α + ε + x)) := by
    rw [hAFval, hFBval]
    exact af_ratio_helper hsinφpos.ne' hsinε.ne' hsinα.ne' hA1pos.ne' hADpos.ne'
  have hCEratio : dist C E / dist E A =
      Real.sin α * Real.sin (α + δ + y) / (Real.sin δ * Real.sin y) := by
    rw [dist_comm E A, hCEval, hAEval]
    exact ce_ratio_helper hADpos.ne' hsinδ.ne' hsinψpos.ne' hsiny.ne'
  -- strictness of the positions
  have hEC : E ≠ C := by
    intro h
    have h0 : (0:ℝ) < dist A D * (Real.sin α * Real.sin (α + δ + y)) /
        (Real.sin δ * Real.sin ψ) :=
      div_pos (mul_pos hADpos (mul_pos hsinα hA2pos)) (mul_pos hsinδ hsinψpos)
    rw [← hCEval] at h0
    rw [h, dist_self] at h0
    exact lt_irrefl 0 h0
  have hFBne : F ≠ B := by
    intro h
    have h0 : (0:ℝ) < dist A D * (Real.sin α * Real.sin (α + ε + x)) /
        (Real.sin ε * Real.sin φ) :=
      div_pos (mul_pos hADpos (mul_pos hsinα hA1pos)) (mul_pos hsinε hsinφpos)
    rw [← hFBval] at h0
    rw [h, dist_self] at h0
    exact lt_irrefl 0 h0
  -- E ≠ F: if E = F the two line parameters would have to agree, forcing t = 0
  have hEF : E ≠ F := by
    intro hEq
    have h1 : (Finset.univ : Finset (Fin 3)).affineCombination ℝ ![A, B, C]
        (Finset.affineCombinationLineMapWeights (k := ℝ) (0 : Fin 3) 1 t) = F := by
      simpa using hFt
    have h2 : (Finset.univ : Finset (Fin 3)).affineCombination ℝ ![A, B, C]
        (Finset.affineCombinationLineMapWeights (k := ℝ) (0 : Fin 3) 2 s) = E := by
      simpa using hEs
    have hEqAff : (Finset.univ : Finset (Fin 3)).affineCombination ℝ ![A, B, C]
        (Finset.affineCombinationLineMapWeights (k := ℝ) (0 : Fin 3) 1 t) =
        (Finset.univ : Finset (Fin 3)).affineCombination ℝ ![A, B, C]
        (Finset.affineCombinationLineMapWeights (k := ℝ) (0 : Fin 3) 2 s) := by
      rw [h1, h2, hEq]
    have hsumF : (Finset.univ : Finset (Fin 3)).sum
        (fun i => Finset.affineCombinationLineMapWeights (k := ℝ) (0 : Fin 3) 1 t i) = 1 :=
      Finset.sum_affineCombinationLineMapWeights (s := Finset.univ) (by simp) (by simp) t
    have hsumE : (Finset.univ : Finset (Fin 3)).sum
        (fun i => Finset.affineCombinationLineMapWeights (k := ℝ) (0 : Fin 3) 2 s i) = 1 :=
      Finset.sum_affineCombinationLineMapWeights (s := Finset.univ) (by simp) (by simp) s
    have hwEq := (AffineIndependent.affineCombination_eq_iff_eq hAI hsumF hsumE).mp hEqAff
    have h1val : Finset.affineCombinationLineMapWeights (k := ℝ) (0 : Fin 3) 1 t 1 = t :=
      Finset.affineCombinationLineMapWeights_apply_right (by decide) t
    have h0val : Finset.affineCombinationLineMapWeights (k := ℝ) (0 : Fin 3) 2 s 1 = 0 :=
      Finset.affineCombinationLineMapWeights_apply_of_ne (by decide) (by decide) s
    have hw1 := hwEq 1 (Finset.mem_univ 1)
    rw [h1val, h0val] at hw1
    linarith [ht0, hw1]
  refine ⟨hEF, ?_⟩
  intro p hpBC hout hpow
  -- value of `BD` and `CD` via the sine rule
  have hCDne : dist C D ≠ 0 := dist_ne_zero.mpr hDC.symm
  have hBDval : dist B D = Real.sin α * dist A D / Real.sin ε := by
    rw [eq_div_iff hsinε.ne']
    have h := law_sin (p₁ := A) (p₂ := D) (p₃ := B)
    have h1 : ∠ A D B = ζ := (angle_comm A D B).trans hζdef.symm
    have h2 : ∠ B A D = α := hBAD
    rw [h1, h2, dist_comm D B, dist_comm B A] at h
    have h3 : Real.sin ζ * (dist B D * Real.sin ε) =
        Real.sin ζ * (Real.sin α * dist A D) := by
      calc Real.sin ζ * (dist B D * Real.sin ε)
          = (Real.sin ζ * dist B D) * Real.sin ε := by ring
        _ = (Real.sin α * dist A B) * Real.sin ε := by rw [h]
        _ = Real.sin α * (Real.sin ε * dist A B) := by ring
        _ = Real.sin α * (Real.sin ζ * dist A D) := by rw [hlawABD]
        _ = Real.sin ζ * (Real.sin α * dist A D) := by ring
    exact mul_left_cancel₀ hsinζpos.ne' h3
  have hCDval : dist C D = Real.sin α * dist A D / Real.sin δ := by
    rw [eq_div_iff hsinδ.ne']
    have h := law_sin (p₁ := A) (p₂ := D) (p₃ := C)
    have h1 : ∠ A D C = η := (angle_comm A D C).trans hηdef.symm
    have h2 : ∠ C A D = α := hAngA.symm.trans hαdef.symm
    rw [h1, h2, dist_comm D C, dist_comm C A] at h
    have h3 : Real.sin η * (dist C D * Real.sin δ) =
        Real.sin η * (Real.sin α * dist A D) := by
      calc Real.sin η * (dist C D * Real.sin δ)
          = (Real.sin η * dist C D) * Real.sin δ := by ring
        _ = (Real.sin α * dist A C) * Real.sin δ := by rw [h]
        _ = Real.sin α * (Real.sin δ * dist A C) := by ring
        _ = Real.sin α * (Real.sin η * dist A D) := by rw [hlawACD]
        _ = Real.sin η * (Real.sin α * dist A D) := by ring
    exact mul_left_cancel₀ hsinηpos.ne' h3
  have hBDsin : dist B D * Real.sin ε = Real.sin α * dist A D := by
    rw [hBDval]; exact div_mul_cancel₀ _ hsinε.ne'
  have hCDsin : dist C D * Real.sin δ = Real.sin α * dist A D := by
    rw [hCDval]; exact div_mul_cancel₀ _ hsinδ.ne'
  -- the sine-rule relation `sin y * sin ε = sin x * sin δ`
  have hBDoverCD : dist B D / dist C D = Real.sin δ / Real.sin ε := by
    rw [div_eq_div_iff hCDne hsinε.ne', mul_comm (Real.sin δ) (dist C D)]
    linarith [hBDsin, hCDsin]
  have hBDoverCD2 : dist B D / dist C D = Real.sin y / Real.sin x := by
    rw [div_eq_div_iff hCDne hsinx.ne', mul_comm (dist B D) (Real.sin x)]
    exact hlawBCD.symm
  have hR : Real.sin y * Real.sin ε = Real.sin x * Real.sin δ := by
    have h := hBDoverCD.symm.trans hBDoverCD2
    rw [div_eq_div_iff hsinε.ne' hsinx.ne'] at h
    linarith [h, mul_comm (Real.sin δ) (Real.sin x), mul_comm (Real.sin x) (Real.sin δ)]
  -- the sine of the two complementary sums agree
  have hsin_eq : Real.sin (α + δ + y) = Real.sin (α + ε + x) := by
    have h : α + δ + y = π - (α + ε + x) := by linarith [hkey]
    rw [h, Real.sin_pi_sub]
  -- the power condition gives the ratio `pB/pC`
  have hpdiv : dist p B / dist p C = (dist B D / dist C D) ^ 2 :=
    dist_ratio_of_pow hBC hDnotB hDC hpBC hout hpow
  have hpdiv' : dist p B / dist p C = (Real.sin y / Real.sin x) ^ 2 := by
    rw [hpdiv, hBDoverCD2]
  -- Menelaus: the product of the three ratios is `1`
  have hprod : dist A F / dist F B * (dist B p / dist p C) * (dist C E / dist E A) = 1 := by
    have hpB : dist B p = dist p B := dist_comm B p
    rw [hAFratio, hpB, hpdiv', hCEratio]
    exact menelaus_product_helper hR hsin_eq hsinx.ne' hsiny.ne' hsinα.ne' hsinδ.ne'
      hA1pos.ne'
  exact menelaus_of_dist hAI hAE hAF hpBC hout hEA hEC hFA hFBne hprod

