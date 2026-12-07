import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.tangent_point_exists_exterior`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.tangent_point_exists_exterior`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/tangent_point_exists_exterior/`
belong to this obligation.
-/

open scoped EuclideanGeometry RealInnerProductSpace
open Affine Module

namespace Submission.Obl.tangent_point_exists_exterior

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]

/-- If `D` lies in the interior of the triangle `ABC` on the internal angle bisector of `A`
and `AC < AB`, then `D` is strictly closer to `C` than to `B`. -/
lemma dist_DC_lt_dist_DB_of_mem_interior
    (A B C D : P)
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hD : D ∈ (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ P).interior)
    (hang : EuclideanGeometry.angle D A B = EuclideanGeometry.angle C A D)
    (hAC : dist A C < dist A B) :
    dist D C < dist D B := by
  classical
  have hinj : Function.Injective ![A, B, C] := hABC.injective
  have hAB : A ≠ B := fun h => (by decide : (0:Fin 3) ≠ 1) (hinj (by simp [h]))
  have hACne : A ≠ C := fun h => (by decide : (0:Fin 3) ≠ 2) (hinj (by simp [h]))
  obtain ⟨w, hwsum, hwpos, hwaff⟩ := hD
  have hd_eq : D -ᵥ A = w 1 • (B -ᵥ A) + w 2 • (C -ᵥ A) := by
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one Finset.univ w _ hwsum A] at hwaff
    have h4 : D -ᵥ A = Finset.univ.weightedVSubOfPoint (fun i : Fin 3 => ![A, B, C] i) A w := by
      rw [← hwaff, vadd_vsub]
    rw [Finset.weightedVSubOfPoint_apply] at h4
    rw [Fin.sum_univ_three] at h4
    simpa using h4
  set b : V := B -ᵥ A with hb_def
  set c : V := C -ᵥ A with hc_def
  set d : V := D -ᵥ A with hd_def
  have hd : d = w 1 • b + w 2 • c := hd_eq
  have hb0 : b ≠ 0 := by rw [hb_def, vsub_ne_zero]; exact hAB.symm
  have hc0 : c ≠ 0 := by rw [hc_def, vsub_ne_zero]; exact hACne.symm
  set p : ℝ := ‖b‖ with hp_def
  set q : ℝ := ‖c‖ with hq_def
  set wc : ℝ := ⟪b, c⟫ with hw_def
  have hp : 0 < p := by rw [hp_def]; exact norm_pos_iff.mpr hb0
  have hq : 0 < q := by rw [hq_def]; exact norm_pos_iff.mpr hc0
  have hlin0 : LinearIndependent ℝ ![B -ᵥ A, C -ᵥ A] := by
    have h0 := (affineIndependent_iff_linearIndependent_vsub ℝ ![A, B, C] 0).mp hABC
    have hcomp := h0.comp (![⟨1, by decide⟩, ⟨2, by decide⟩] : Fin 2 → {x : Fin 3 // x ≠ 0})
      (by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all)
    convert hcomp using 2
    ext i
    fin_cases i <;> rfl
  have hlin : LinearIndependent ℝ ![b, c] := by simpa [hb_def, hc_def] using hlin0
  have hcs : wc < p * q := by
    rw [hw_def, hp_def, hq_def, inner_lt_norm_mul_iff_real]
    intro hrel
    exact hc0 (norm_eq_zero.mp (hlin.eq_zero_of_pair' hrel).1)
  have hangle : InnerProductGeometry.angle d b = InnerProductGeometry.angle c d := by
    have h := hang
    simp only [EuclideanGeometry.angle] at h
    simpa [← hd_def, ← hb_def, ← hc_def] using h
  have hcross : ⟪d, b⟫ * ‖c‖ = ⟪d, c⟫ * ‖b‖ := by
    have hcos : Real.cos (InnerProductGeometry.angle d b) = Real.cos (InnerProductGeometry.angle c d) := by
      rw [hangle]
    have h1 := InnerProductGeometry.cos_angle_mul_norm_mul_norm d b
    have h2 := InnerProductGeometry.cos_angle_mul_norm_mul_norm c d
    calc ⟪d, b⟫ * ‖c‖ = (Real.cos (InnerProductGeometry.angle d b) * (‖d‖ * ‖b‖)) * ‖c‖ := by rw [h1]
      _ = (Real.cos (InnerProductGeometry.angle c d) * (‖c‖ * ‖d‖)) * ‖b‖ := by rw [hcos]; ring
      _ = ⟪c, d⟫ * ‖b‖ := by rw [h2]
      _ = ⟪d, c⟫ * ‖b‖ := by rw [real_inner_comm c d]
  have hdb : ⟪d, b⟫ = w 1 * p ^ 2 + w 2 * wc := by
    rw [hd]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm c b,
      hp_def, hw_def]
  have hdc : ⟪d, c⟫ = w 1 * wc + w 2 * q ^ 2 := by
    rw [hd]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw_def, hq_def]
  have hprod : (w 1 * p - w 2 * q) * (p * q - wc) = 0 := by
    rw [hdb, hdc, ← hq_def, ← hp_def] at hcross
    have hident : (w 1 * p ^ 2 + w 2 * wc) * q - (w 1 * wc + w 2 * q ^ 2) * p
        = (w 1 * p - w 2 * q) * (p * q - wc) := by ring
    rw [← hident]
    linarith [hcross]
  have hpqw : p * q - wc ≠ 0 := by
    have : 0 < p * q - wc := by linarith [hcs, hp, hq]
    linarith
  have hm_eq : w 1 * p = w 2 * q := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hpqw
  set m : ℝ := w 1 * p with hm_def
  have hlam : w 1 = m / p := by
    rw [eq_div_iff hp.ne', hm_def]
  have hmu : w 2 = m / q := by
    rw [eq_div_iff hq.ne', hm_def]
    linarith [hm_eq]
  have hsum3 : w 0 + w 1 + w 2 = 1 := by
    have := hwsum
    rwa [Fin.sum_univ_three] at this
  have hlam_mu : w 1 + w 2 < 1 := by
    have h0 : 0 < w 0 := (hwpos 0).1
    linarith
  have hp_q : 0 < p + q := by linarith
  have hm_lt : m < p * q / (p + q) := by
    have h1 : m / p + m / q < 1 := by
      rw [← hlam, ← hmu]
      exact hlam_mu
    have h2 : m * (1 / p + 1 / q) < 1 := by
      have heq : m * (1 / p + 1 / q) = m / p + m / q := by ring
      rw [heq]; exact h1
    have h3 : m * (p + q) < p * q := by
      have h' := mul_lt_mul_of_pos_right h2 (mul_pos hp hq)
      have heq : (m * (1 / p + 1 / q)) * (p * q) = m * (p + q) := by
        field_simp
        ring
      rw [heq] at h'
      simpa using h'
    exact (lt_div_iff₀ hp_q).mpr h3
  have hq_lt_p : q < p := by
    rw [hq_def, hp_def, ← dist_eq_norm_vsub V C A, ← dist_eq_norm_vsub V B A]
    rwa [dist_comm A C, dist_comm A B] at hAC
  have hdiff : ‖d - b‖ ^ 2 - ‖d - c‖ ^ 2 = (p - q) * (p + q - 2 * m * (1 + wc / (p * q))) := by
    have e1 : ‖d - b‖ ^ 2 = ‖d‖ ^ 2 - 2 * ⟪d, b⟫ + ‖b‖ ^ 2 := norm_sub_sq_real d b
    have e2 : ‖d - c‖ ^ 2 = ‖d‖ ^ 2 - 2 * ⟪d, c⟫ + ‖c‖ ^ 2 := norm_sub_sq_real d c
    have hb2 : ‖b‖ ^ 2 = p ^ 2 := by rw [hp_def]
    have hc2 : ‖c‖ ^ 2 = q ^ 2 := by rw [hq_def]
    rw [e1, e2, hb2, hc2, hdb, hdc, hlam, hmu]
    field_simp
    ring
  have hbracket : 0 < p + q - 2 * m * (1 + wc / (p * q)) := by
    have h1 : 1 + wc / (p * q) < 2 := by
      have hpqpos : 0 < p * q := mul_pos hp hq
      have h : wc / (p * q) < 1 := by
        rw [div_lt_iff₀ hpqpos]
        linarith [hcs]
      linarith
    have hmpos : 0 < m := by
      rw [hm_def]
      exact mul_pos (hwpos 1).1 hp
    have h2 : 2 * m * (1 + wc / (p * q)) < 2 * m * 2 := by
      have := mul_lt_mul_of_pos_left h1 (by positivity : (0:ℝ) < 2 * m)
      linarith
    have h3 : 4 * m < 4 * (p * q / (p + q)) := by
      have := mul_lt_mul_of_pos_left hm_lt (by norm_num : (0:ℝ) < 4)
      linarith
    have h4 : 4 * (p * q / (p + q)) ≤ p + q := by
      rw [← sub_nonneg]
      have heq : p + q - 4 * (p * q / (p + q)) = (p - q) ^ 2 / (p + q) := by
        field_simp
        ring
      rw [heq]
      positivity
    linarith
  have hdiff_pos : 0 < ‖d - b‖ ^ 2 - ‖d - c‖ ^ 2 := by
    rw [hdiff]
    exact mul_pos (by linarith) hbracket
  have hlt : ‖d - c‖ < ‖d - b‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg (d - c)) (norm_nonneg (d - b))]
    linarith
  have hDC : dist D C = ‖d - c‖ := by
    rw [dist_eq_norm_vsub V D C, ← vsub_sub_vsub_cancel_right D C A]
  have hDB : dist D B = ‖d - b‖ := by
    rw [dist_eq_norm_vsub V D B, ← vsub_sub_vsub_cancel_right D B A]
  rw [hDC, hDB]
  exact hlt

/-- In a Euclidean affine space, for a point `D` off the line `BC` (`D ≠ C` suffices together
with `dist D C < dist D B`), there is a point `p` on the line `BC`, outside the closed segment
`BC`, whose distances to `B`, `C` and `D` satisfy `pB * pC = pD ^ 2`. -/
lemma exists_exterior_point
    (B C D : P) (hBC : B ≠ C) (hDCne : D ≠ C) (h : dist D C < dist D B) :
    ∃ p : P, p ∈ line[ℝ, B, C] ∧ ¬ Wbtw ℝ B p C ∧ dist p B * dist p C = (dist p D) ^ 2 := by
  classical
  set u : V := C -ᵥ B with hu_def
  set v : V := D -ᵥ B with hv_def
  set N : ℝ := dist D B ^ 2 with hN_def
  set M : ℝ := dist D C ^ 2 with hM_def
  set C2 : ℝ := ‖u‖ ^ 2 with hC_def
  set E : ℝ := ⟪u, v⟫ with hE_def
  set t : ℝ := N / (N - M) with ht_def
  have hDB : dist D B = ‖v‖ := by rw [dist_eq_norm_vsub V D B]
  have hDC : dist D C = ‖v - u‖ := by
    rw [dist_eq_norm_vsub V D C]
    rw [show D -ᵥ C = v - u from (vsub_sub_vsub_cancel_right D C B).symm]
  have hlt_norm : ‖v - u‖ < ‖v‖ := by
    rw [← hDC, ← hDB]
    exact h
  have hM_pos : 0 < M := by rw [hM_def]; exact pow_pos (dist_pos.mpr hDCne) 2
  have hM_lt_N : M < N := by
    rw [hN_def, hM_def]
    exact (sq_lt_sq₀ (dist_nonneg) (dist_nonneg)).mpr h
  have hden : 0 < N - M := by linarith
  have ht : 1 < t := by
    rw [ht_def]
    rw [one_lt_div₀ hden]
    linarith
  have ht_pos : 0 < t := by linarith
  refine ⟨AffineMap.lineMap B C t, ?_, ?_, ?_⟩
  · exact AffineMap.lineMap_mem_affineSpan_pair t B C
  · rw [wbtw_lineMap_iff]
    intro hh
    rcases hh with hh | hh
    · exact hBC hh
    · linarith [hh.2]
  · have hpB : AffineMap.lineMap B C t -ᵥ B = t • u := by
      rw [AffineMap.lineMap_apply, ← hu_def, vadd_vsub]
    have hpC : AffineMap.lineMap B C t -ᵥ C = (t - 1) • u := by
      rw [AffineMap.lineMap_apply, ← hu_def, vadd_vsub_assoc]
      rw [show B -ᵥ C = -u from (neg_vsub_eq_vsub_rev C B).symm]
      rw [sub_smul, one_smul, sub_eq_add_neg]
    have hpD : AffineMap.lineMap B C t -ᵥ D = t • u - v := by
      rw [AffineMap.lineMap_apply, ← hu_def, vadd_vsub_assoc]
      rw [show B -ᵥ D = -v from (neg_vsub_eq_vsub_rev D B).symm]
      rw [sub_eq_add_neg]
    have hdB : dist (AffineMap.lineMap B C t) B = t * ‖u‖ := by
      rw [dist_eq_norm_vsub V, hpB, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hdC : dist (AffineMap.lineMap B C t) C = (t - 1) * ‖u‖ := by
      rw [dist_eq_norm_vsub V, hpC, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < t - 1)]
    have hdD : dist (AffineMap.lineMap B C t) D = ‖t • u - v‖ := by
      rw [dist_eq_norm_vsub V, hpD]
    have hprod : dist (AffineMap.lineMap B C t) B * dist (AffineMap.lineMap B C t) C
        = t * (t - 1) * ‖u‖ ^ 2 := by
      rw [hdB, hdC]; ring
    have hM_eq : M = C2 - 2 * E + N := by
      rw [hM_def, hC_def, hN_def, hE_def, hDC, norm_sub_sq_real v u, real_inner_comm v u, ← hDB]
      ring
    have hsqD : dist (AffineMap.lineMap B C t) D ^ 2 = t ^ 2 * C2 - 2 * t * E + N := by
      rw [hdD, hN_def, hC_def, hE_def]
      rw [norm_sub_sq_real (t • u) v, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
        real_inner_smul_left, mul_pow, ← hDB]
      ring
    have htN : t * (N - M) = N := by
      rw [ht_def]
      field_simp
    have hkey : t * C2 - 2 * t * E + N = 0 := by
      have h2E : 2 * E - C2 = N - M := by linarith [hM_eq]
      have h2 : t * (2 * E - C2) = N := by rw [h2E]; exact htN
      nlinarith [h2]
    rw [hprod, hsqD, ← hC_def]
    linarith [hkey]

end Submission.Obl.tangent_point_exists_exterior

theorem Submission.tangent_point_exists_exterior : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (A B C D E F X O₁ O₂ : P) (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C]) (acuteAngled_ABC : (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).AcuteAngled) (AC_lt_AB : dist A C < dist A B) (D_mem_interior_ABC : D ∈ (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).interior) (angle_DAB_eq_angle_CAD : EuclideanGeometry.angle D A B = EuclideanGeometry.angle C A D) (wbtw_A_E_C : Wbtw ℝ A E C) (angle_ADE_eq_angle_BCD : EuclideanGeometry.angle A D E = EuclideanGeometry.angle B C D) (wbtw_A_F_B : Wbtw ℝ A F B) (angle_FDA_eq_angle_DBC : EuclideanGeometry.angle F D A = EuclideanGeometry.angle D B C) (X_mem_AC : X ∈ line[ℝ, A, C]) (CX_eq_BX : dist C X = dist B X) (affineIndependent_ADC : AffineIndependent ℝ ![A, D, C]) (O₁_eq_circumcenter_ADC : O₁ = (⟨_, affineIndependent_ADC⟩ : Affine.Triangle ℝ P).circumcenter) (affineIndependent_EXD : AffineIndependent ℝ ![E, X, D]) (O₂_eq_circumcenter_EXD : O₂ = (⟨_, affineIndependent_EXD⟩ : Affine.Triangle ℝ P).circumcenter), ∃ p : P, p ∈ line[ℝ, B, C] ∧ ¬ Wbtw ℝ B p C ∧ dist p B * dist p C = (dist p D) ^ 2 := by
  intro V P _ _ _ _ _ A B C D E F X O₁ O₂ affineIndependent_ABC acuteAngled_ABC AC_lt_AB
    D_mem_interior_ABC angle_DAB_eq_angle_CAD wbtw_A_E_C angle_ADE_eq_angle_BCD wbtw_A_F_B
    angle_FDA_eq_angle_DBC X_mem_AC CX_eq_BX affineIndependent_ADC O₁_eq_circumcenter_ADC
    affineIndependent_EXD O₂_eq_circumcenter_EXD
  have hinj : Function.Injective ![A, B, C] := affineIndependent_ABC.injective
  have hBC : B ≠ C := fun h => (by decide : (1:Fin 3) ≠ 2) (hinj (by simp [h]))
  have hinj2 : Function.Injective ![A, D, C] := affineIndependent_ADC.injective
  have hDCne : D ≠ C := fun h => (by decide : (1:Fin 3) ≠ 2) (hinj2 (by simp [h]))
  have hlt : dist D C < dist D B :=
    Submission.Obl.tangent_point_exists_exterior.dist_DC_lt_dist_DB_of_mem_interior
      A B C D affineIndependent_ABC D_mem_interior_ABC angle_DAB_eq_angle_CAD AC_lt_AB
  exact Submission.Obl.tangent_point_exists_exterior.exists_exterior_point B C D hBC hDCne hlt
