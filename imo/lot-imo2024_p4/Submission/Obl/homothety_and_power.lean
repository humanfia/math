import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.homothety_and_power`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.homothety_and_power`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/homothety_and_power/`
belong to this obligation.
-/

open scoped EuclideanGeometry RealInnerProductSpace Real
open EuclideanGeometry Affine

namespace Submission.Obl.homothety_and_power

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace Pt] [NormedAddTorsor V Pt]

/-- From `Sbtw ℝ B D C`, the position of `D` on the line `BC`. -/
lemma sbtw_vsub_eq_smul_vsub {B D C : Pt} (h : Sbtw ℝ B D C) :
    D -ᵥ B = (dist B D / dist B C) • (C -ᵥ B) := by
  obtain ⟨t, ht, hDt⟩ := h.wbtw
  have ht0 : 0 < t := by
    rcases ht.1.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      apply h.left_ne
      rw [← hDt, ← h']
      simp [AffineMap.lineMap_apply]
  have ht1 : t < 1 := by
    rcases ht.2.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      apply h.ne_right
      rw [← hDt, h']
      simp [AffineMap.lineMap_apply]
  have hBCpos : 0 < dist B C := dist_pos.mpr h.left_ne_right
  have hDB : D -ᵥ B = t • (C -ᵥ B) := by
    rw [← hDt, AffineMap.lineMap_vsub_left]
  have hdist : dist B D = t * dist B C := by
    rw [dist_eq_norm_vsub' V B D, hDB, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    congr 1
    exact (dist_eq_norm_vsub' V B C).symm
  rw [hDB, hdist]
  congr 1
  field_simp

/-- The facts about the incircle touchpoint on `BC` that the algebra needs. -/
lemma triangle_facts {A B C I : Pt} {ω : EuclideanGeometry.Sphere Pt}
    {T : Affine.Triangle ℝ Pt} [Fact (Module.finrank ℝ V = 2)]
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hT : T = (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt))
    (hincenter : T.incenter = I) (hinsphere : T.insphere = ω) :
    Sbtw ℝ B (T.touchpoint ∅ 0) C ∧
    dist B C = dist B (T.touchpoint ∅ 0) + dist (T.touchpoint ∅ 0) C ∧
    0 < dist B (T.touchpoint ∅ 0) ∧ 0 < dist (T.touchpoint ∅ 0) C ∧
    0 < dist I (T.touchpoint ∅ 0) ∧
    inner ℝ (I -ᵥ T.touchpoint ∅ 0) (C -ᵥ B) = 0 ∧
    T.touchpoint ∅ 0 -ᵥ B = (dist B (T.touchpoint ∅ 0) / dist B C) • (C -ᵥ B) := by
  subst hT
  have hD : Sbtw ℝ B ((⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).touchpoint ∅ 0) C := by
    have h := Affine.Triangle.sbtw_touchpoint_empty
      (t := (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt))
      (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide)
    simpa using h
  refine ⟨hD, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (dist_add_dist_eq_iff).2 hD.wbtw |>.symm
  · exact dist_pos.mpr hD.left_ne
  · exact dist_pos.mpr hD.ne_right
  · have h := Affine.Simplex.dist_incenter
      (s := (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt)) 0
    rw [hincenter] at h
    rw [h]
    exact Affine.Simplex.inradius_pos _
  · have hline : line[ℝ, B, C] =
        ω.orthRadius ((⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).touchpoint ∅ 0) := by
      have h := Affine.Triangle.affineSpan_pair_eq_orthRadius_insphere
        (t := (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt))
        (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
      rw [hinsphere] at h
      simpa using h
    have hCB : C -ᵥ B ∈
        (ω.orthRadius ((⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).touchpoint ∅ 0)).direction := by
      rw [← hline]
      exact AffineSubspace.vsub_mem_direction
        (right_mem_affineSpan_pair ℝ B C) (left_mem_affineSpan_pair ℝ B C)
    rw [EuclideanGeometry.Sphere.direction_orthRadius] at hCB
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hCB
    have hcenter : ω.center = I := by
      rw [← hinsphere, Affine.Simplex.insphere_center, hincenter]
    rw [hcenter] at hCB
    rw [← neg_vsub_eq_vsub_rev] at hCB
    rw [inner_neg_left] at hCB
    exact neg_eq_zero.1 hCB
  · exact sbtw_vsub_eq_smul_vsub hD

lemma algebra {B C D I X Y Q : Pt}
    (hDB : D -ᵥ B = (dist B D / dist B C) • (C -ᵥ B))
    (hsum : dist B C = dist B D + dist D C)
    (hperp : inner ℝ (I -ᵥ D) (C -ᵥ B) = 0)
    (hx : 0 < dist B D) (hy : 0 < dist D C) (hr : 0 < dist I D)
    (hQD : Q -ᵥ D = ((dist I D)^2 * (dist D C - dist B D) /
      ((dist B D * dist D C + (dist I D)^2) * dist B C)) • (C -ᵥ B))
    (hXD : X -ᵥ D = -((dist I D)^2 / (dist D C * dist B C)) • (C -ᵥ B))
    (hYD : Y -ᵥ D = ((dist I D)^2 / (dist B D * dist B C)) • (C -ᵥ B)) :
    ∃ lam : ℝ, lam < 0 ∧ Sbtw ℝ B Q C ∧
      Y -ᵥ Q = lam • (B -ᵥ Q) ∧ X -ᵥ Q = lam • (C -ᵥ Q) ∧
      lam * dist Q B * dist Q C = - (dist Q I) ^ 2 := by
  set x : ℝ := dist B D with hxdef
  set y : ℝ := dist D C with hydef
  set a : ℝ := dist B C with hadef
  set r : ℝ := dist I D with hrdef
  set u : V := C -ᵥ B with hudef
  set s : ℝ := r ^ 2 * (y - x) / ((x * y + r ^ 2) * a) with hsdef
  have hxpos : 0 < x := hx
  have hypos : 0 < y := hy
  have hrpos : 0 < r := hr
  have hapos : 0 < a := by rw [hsum]; linarith
  have hxypos : 0 < x * y := mul_pos hxpos hypos
  have hApos : 0 < x * y + r ^ 2 := by positivity
  have hdenpos : 0 < (x * y + r ^ 2) * a := mul_pos hApos hapos
  have hBCne : B ≠ C := by
    intro h
    rw [h] at hadef
    simp at hadef
    linarith [hadef, hapos]
  have hu_ne : u ≠ 0 := by
    rw [hudef, vsub_ne_zero]
    exact hBCne.symm
  -- basic vector relations
  have hB : B -ᵥ D = -(x / a) • u := by
    rw [← neg_vsub_eq_vsub_rev, hDB, neg_smul]
  have hQB : Q -ᵥ B = (s + x / a) • u := by
    rw [← vsub_sub_vsub_cancel_right Q B D, hQD, hB, ← sub_smul, sub_neg_eq_add]
  have hcoefCD : (1 : ℝ) - x / a = y / a := by
    rw [hsum]
    field_simp
    ring
  have hCD : C -ᵥ D = (y / a) • u := by
    rw [← vsub_sub_vsub_cancel_right C D B, ← hudef, hDB, ← hcoefCD, sub_smul, one_smul]
  have hQC : C -ᵥ Q = (y / a - s) • u := by
    rw [← vsub_sub_vsub_cancel_right C Q D, hQD, hCD, ← sub_smul]
  have hYQ : Y -ᵥ Q = (r ^ 2 / (x * a) - s) • u := by
    rw [← vsub_sub_vsub_cancel_right Y Q D, hQD, hYD, ← sub_smul]
  have hXQ : X -ᵥ Q = (-(r ^ 2 / (y * a)) - s) • u := by
    rw [← vsub_sub_vsub_cancel_right X Q D, hQD, hXD, ← sub_smul]
  set t : ℝ := s + x / a with htdef
  set L : ℝ := -(r ^ 2 / (x * y)) with hLdef
  have hBQ : B -ᵥ Q = -(t • u) := by
    rw [← neg_vsub_eq_vsub_rev, hQB]
  -- evaluations
  have hnum1 : 0 < x ^ 2 + r ^ 2 := by
    have h1 : 0 ≤ x ^ 2 := sq_nonneg x
    have h2 : 0 < r ^ 2 := pow_pos hrpos 2
    linarith
  have hnum2 : 0 < y ^ 2 + r ^ 2 := by
    have h1 : 0 ≤ y ^ 2 := sq_nonneg y
    have h2 : 0 < r ^ 2 := pow_pos hrpos 2
    linarith
  have ht_eval : t = y * (x ^ 2 + r ^ 2) / ((x * y + r ^ 2) * a) := by
    rw [htdef, hsdef]
    field_simp
    ring
  have hqc_eval : y / a - s = x * (y ^ 2 + r ^ 2) / ((x * y + r ^ 2) * a) := by
    rw [hsdef]
    field_simp
    ring
  have ht_pos : 0 < t := by
    rw [ht_eval]
    exact div_pos (mul_pos hypos hnum1) hdenpos
  have hqc_pos : 0 < y / a - s := by
    rw [hqc_eval]
    exact div_pos (mul_pos hxpos hnum2) hdenpos
  have ht_lt_one : t < 1 := by
    have hsum_t : t + (y / a - s) = 1 := by
      rw [htdef]
      field_simp
      linarith [hsum]
    linarith
  -- betweenness
  have hSbtw : Sbtw ℝ B Q C := by
    rw [sbtw_iff_mem_image_Ioo_and_ne]
    refine ⟨⟨t, ⟨ht_pos, ht_lt_one⟩, ?_⟩, hBCne⟩
    rw [AffineMap.lineMap_apply, ← hudef, ← hQB, vsub_vadd]
  -- homothety identities
  have hYcoef : r ^ 2 / (x * a) - s = -(L * t) := by
    rw [hLdef, htdef, hsdef]
    field_simp
    ring
  have hXcoef : -(r ^ 2 / (y * a)) - s = L * (y / a - s) := by
    rw [hLdef, hsdef]
    field_simp
    ring
  have hY_hom : Y -ᵥ Q = L • (B -ᵥ Q) := by
    rw [hYQ, hBQ, smul_neg, smul_smul, ← neg_smul, hYcoef]
  have hX_hom : X -ᵥ Q = L • (C -ᵥ Q) := by
    rw [hXQ, hQC, smul_smul, hXcoef]
  -- power identity
  have hnormu : ‖u‖ = a := by
    rw [hudef, hadef]
    exact (dist_eq_norm_vsub' V B C).symm
  have hdistQB : dist Q B = t * a := by
    rw [dist_eq_norm_vsub V Q B, hQB, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hnormu]
  have hdistQC : dist Q C = (y / a - s) * a := by
    rw [dist_eq_norm_vsub' V Q C, hQC, norm_smul, Real.norm_eq_abs, abs_of_pos hqc_pos, hnormu]
  have hnormDI : ‖D -ᵥ I‖ = r := by
    rw [hrdef, dist_eq_norm_vsub' V I D]
  have hnormsq : ‖s • u‖ * ‖s • u‖ = (s * a) * (s * a) := by
    rw [norm_smul, Real.norm_eq_abs, hnormu]
    rw [show |s| * a * (|s| * a) = (|s| * |s|) * (a * a) by ring]
    rw [abs_mul_abs_self]
    ring
  have hQIvec : Q -ᵥ I = s • u + (D -ᵥ I) := by
    rw [← vsub_add_vsub_cancel Q D I, hQD]
  have horth : inner ℝ (s • u) (D -ᵥ I) = 0 := by
    rw [real_inner_smul_left]
    have h0 : inner ℝ u (D -ᵥ I) = 0 := by
      rw [← neg_vsub_eq_vsub_rev I D, inner_neg_right, real_inner_comm]
      rw [hperp, neg_zero]
    rw [h0, mul_zero]
  have hQIsq : (dist Q I) ^ 2 = (s * a) ^ 2 + r ^ 2 := by
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (s • u) (D -ᵥ I) horth
    rw [dist_eq_norm_vsub V Q I, hQIvec]
    rw [show ‖s • u + (D -ᵥ I)‖ ^ 2
        = ‖s • u + (D -ᵥ I)‖ * ‖s • u + (D -ᵥ I)‖ by ring]
    rw [hpyth, hnormsq, hnormDI]
    ring
  have hpower : L * dist Q B * dist Q C = -(dist Q I) ^ 2 := by
    rw [hdistQB, hdistQC, hQIsq, hLdef, htdef, hsdef]
    field_simp
    ring
  refine ⟨L, ?_, hSbtw, hY_hom, hX_hom, hpower⟩
  rw [hLdef]
  have hpos : 0 < r ^ 2 / (x * y) := div_pos (pow_pos hrpos 2) hxypos
  linarith

end Submission.Obl.homothety_and_power

open Submission.Obl.homothety_and_power

theorem Submission.homothety_and_power : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] (A B C I X Y : Pt) (ω : EuclideanGeometry.Sphere Pt) (T : Affine.Triangle ℝ Pt) (hABC : AffineIndependent ℝ ![A, B, C]), T = (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt) → T.incenter = I → T.insphere = ω → X ∈ line[ℝ, B, C] → X ≠ C → ω.IsTangent (AffineSubspace.mk' X (line[ℝ, A, C]).direction) → Y ∈ line[ℝ, B, C] → Y ≠ B → ω.IsTangent (AffineSubspace.mk' Y (line[ℝ, A, B]).direction) → (Q : Pt) → Q ∈ line[ℝ, B, C] → Q ∈ line[ℝ, A, I] → Q -ᵥ (T.touchpoint ∅ 0) = ((dist I (T.touchpoint ∅ 0))^2 * ((dist (T.touchpoint ∅ 0) C) - (dist B (T.touchpoint ∅ 0))) / (((dist B (T.touchpoint ∅ 0)) * (dist (T.touchpoint ∅ 0) C) + (dist I (T.touchpoint ∅ 0))^2) * (dist B C))) • (C -ᵥ B) → X -ᵥ (T.touchpoint ∅ 0) = -((dist I (T.touchpoint ∅ 0))^2 / ((dist (T.touchpoint ∅ 0) C) * (dist B C))) • (C -ᵥ B) → Y -ᵥ (T.touchpoint ∅ 0) = ((dist I (T.touchpoint ∅ 0))^2 / ((dist B (T.touchpoint ∅ 0)) * (dist B C))) • (C -ᵥ B) → ∃ lam : ℝ, lam < 0 ∧ Sbtw ℝ B Q C ∧ Y -ᵥ Q = lam • (B -ᵥ Q) ∧ X -ᵥ Q = lam • (C -ᵥ Q) ∧ lam * dist Q B * dist Q C = - (dist Q I) ^ 2 := by
  intro V Pt _ _ _ _ _ A B C I X Y ω T hABC hT hincenter hinsphere hXBC hXneC hXtan hYBC hYneB hYtan Q hQBC hQAI hQD hXD hYD
  obtain ⟨hD, hsum, hx, hy, hr, hperp, hDB⟩ := triangle_facts hABC hT hincenter hinsphere
  set D : Pt := T.touchpoint ∅ 0 with hDdef
  exact algebra hDB hsum hperp hx hy hr hQD hXD hYD
