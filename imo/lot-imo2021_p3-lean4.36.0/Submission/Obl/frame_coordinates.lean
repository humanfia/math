import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.frame_coordinates`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.frame_coordinates`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/frame_coordinates/`
belong to this obligation.
-/

set_option maxHeartbeats 1000000

open scoped EuclideanGeometry RealInnerProductSpace
open Affine Module
open AffineMap

namespace Submission.Obl.frame_coordinates

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]

/-- In a two-dimensional orthonormal basis, a vector is the sum of its two coordinates. -/
lemma eq_inner_smul_add (b : OrthonormalBasis (Fin 2) ℝ V) (v : V) :
    v = ⟪b 0, v⟫ • b 0 + ⟪b 1, v⟫ • b 1 := by
  have h := b.sum_repr' v
  rw [Fin.sum_univ_two] at h
  exact h.symm

/-- The squared norm of a vector given by its two coordinates in an orthonormal basis. -/
lemma norm_sq_add_smul (b : OrthonormalBasis (Fin 2) ℝ V) (a c : ℝ) :
    ‖a • b 0 + c • b 1‖ ^ 2 = a ^ 2 + c ^ 2 := by
  have h0 : ‖b 0‖ = 1 := b.orthonormal.1 0
  have h1 : ‖b 1‖ = 1 := b.orthonormal.1 1
  have h01 : ⟪b 0, b 1⟫ = 0 := b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  have h10 : ⟪b 1, b 0⟫ = 0 := b.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, h01, h10, h0, h1, conj_trivial, mul_zero, mul_one]
  ring

/-- The squared distance of two points from their coordinates with respect to a common origin. -/
lemma dist_sq_coord (b : OrthonormalBasis (Fin 2) ℝ V) (X Y A : P) (a c a' c' : ℝ)
    (hX : X -ᵥ A = a • b 0 + c • b 1) (hY : Y -ᵥ A = a' • b 0 + c' • b 1) :
    dist X Y ^ 2 = (a - a') ^ 2 + (c - c') ^ 2 := by
  rw [dist_eq_norm_vsub V X Y]
  have h : X -ᵥ Y = (a - a') • b 0 + (c - c') • b 1 := by
    rw [← vsub_sub_vsub_cancel_right (p₁ := X) (p₂ := Y) (p₃ := A), hX, hY]
    module
  rw [h, norm_sq_add_smul]

/-- An orthonormal frame adapted to the line `AC`: the first vector points from `A` to `C`,
and the second is a unit normal pointing toward `D`, which is assumed off the line. -/
lemma exists_frame (A C D : P) (hAC : A ≠ C) (hDnot : D ∉ line[ℝ, A, C]) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ V,
      b 0 = (dist A C)⁻¹ • (C -ᵥ A) ∧ ⟪b 1, C -ᵥ A⟫ = 0 ∧ 0 < ⟪b 1, D -ᵥ A⟫ := by
  haveI : FiniteDimensional ℝ V :=
    FiniteDimensional.of_finrank_pos (by rw [Fact.out (p := (Module.finrank ℝ V = 2))]; norm_num)
  set L : ℝ := dist A C with hLdef
  have hLpos : 0 < L := by rw [hLdef]; exact dist_pos.mpr hAC
  have hL : L ≠ 0 := hLpos.ne'
  set b0 : V := L⁻¹ • (C -ᵥ A) with hb0def
  set u : V := D -ᵥ A with hudeff
  set w : V := u - ⟪b0, u⟫ • b0 with hwdef
  have hCnorm : ‖C -ᵥ A‖ = L := by rw [hLdef, dist_eq_norm_vsub' V A C]
  have hb0norm : ‖b0‖ = 1 := by
    rw [hb0def, norm_smul, norm_inv, Real.norm_of_nonneg hLpos.le, hCnorm]
    exact inv_mul_cancel₀ hL
  have hb0inner : ⟪b0, b0⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hb0norm]; norm_num
  -- the normal component of `D - A` is nonzero, since `D` is off the line `AC`
  have hwne : w ≠ 0 := by
    intro hw0
    apply hDnot
    have hub : u = ⟪b0, u⟫ • b0 := by
      have h : u - ⟪b0, u⟫ • b0 = 0 := hw0
      exact sub_eq_zero.mp h
    have h1 : D -ᵥ A = ⟪b0, u⟫ • b0 := by rw [← hudeff]; exact hub
    have hu' : D -ᵥ A = (⟪b0, u⟫ * L⁻¹) • (C -ᵥ A) := by
      rw [h1, hb0def, smul_smul]
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    exact ⟨⟪b0, u⟫ * L⁻¹, by rw [lineMap_apply, ← hu', vsub_vadd]⟩
  set b1 : V := ‖w‖⁻¹ • w with hb1def
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hwne
  have hb1norm : ‖b1‖ = 1 := by
    rw [hb1def, norm_smul, norm_inv, Real.norm_of_nonneg hwnorm.le]
    exact inv_mul_cancel₀ hwnorm.ne'
  have hb0w : ⟪b0, w⟫ = 0 := by
    rw [hwdef, inner_sub_right, inner_smul_right, hb0inner]; simp
  have hinner01 : ⟪b0, b1⟫ = 0 := by
    rw [hb1def, inner_smul_right, hb0w, mul_zero]
  have horth : Orthonormal ℝ ![b0, b1] := by
    rw [orthonormal_vecCons_iff]
    refine ⟨hb0norm, ?_, ?_⟩
    · intro i; fin_cases i; simpa using hinner01
    · rw [orthonormal_subsingleton_iff]; intro i; fin_cases i; simpa using hb1norm
  have hcard : Module.finrank ℝ V = Fintype.card (Fin 2) := by
    rw [Fact.out (p := (Module.finrank ℝ V = 2))]; simp
  have hv : Orthonormal ℝ ((Set.univ : Set (Fin 2)).domRestrict ![b0, b1]) :=
    horth.comp Subtype.val Subtype.val_injective
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := V)
    (ι := Fin 2) hcard (v := ![b0, b1]) (s := Set.univ) hv
  have hb0 : b 0 = b0 := hb 0 (Set.mem_univ 0)
  have hb1b : b 1 = b1 := hb 1 (Set.mem_univ 1)
  -- the second coordinate of `D - A` is the norm of the normal component
  have hinner : ⟪b1, u⟫ = ‖w‖ := by
    have hu_eq : u = w + ⟪b0, u⟫ • b0 := by rw [hwdef]; abel
    have hw_b0 : ⟪w, b0⟫ = 0 := by rw [real_inner_comm]; exact hb0w
    have hwu : ⟪w, u⟫ = ‖w‖ ^ 2 := by
      rw [hu_eq, inner_add_right, inner_smul_right, hw_b0, mul_zero, add_zero,
        real_inner_self_eq_norm_sq]
    rw [hb1def, inner_smul_left]
    simp only [conj_trivial]
    rw [hwu]
    field_simp
  refine ⟨b, ?_, ?_, ?_⟩
  · rw [hb0, hb0def]
  · have hCvec : C -ᵥ A = L • b0 := by
      rw [hb0def, smul_smul, mul_inv_cancel₀ hL, one_smul]
    rw [hb1b, hCvec, inner_smul_right, real_inner_comm b0 b1, hinner01, mul_zero]
  · rw [hb1b, hinner]
    exact hwnorm

end Submission.Obl.frame_coordinates

open Submission.Obl.frame_coordinates
open scoped EuclideanGeometry RealInnerProductSpace
open Affine Module
open AffineMap

theorem Submission.frame_coordinates : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (A B C D E F X O₁ O₂ : P) (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C]) (acuteAngled_ABC : (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).AcuteAngled) (AC_lt_AB : dist A C < dist A B) (D_mem_interior_ABC : D ∈ (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).interior) (angle_DAB_eq_angle_CAD : EuclideanGeometry.angle D A B = EuclideanGeometry.angle C A D) (wbtw_A_E_C : Wbtw ℝ A E C) (angle_ADE_eq_angle_BCD : EuclideanGeometry.angle A D E = EuclideanGeometry.angle B C D) (wbtw_A_F_B : Wbtw ℝ A F B) (angle_FDA_eq_angle_DBC : EuclideanGeometry.angle F D A = EuclideanGeometry.angle D B C) (X_mem_AC : X ∈ line[ℝ, A, C]) (CX_eq_BX : dist C X = dist B X) (affineIndependent_ADC : AffineIndependent ℝ ![A, D, C]) (O₁_eq_circumcenter_ADC : O₁ = (⟨_, affineIndependent_ADC⟩ : Affine.Triangle ℝ P).circumcenter) (affineIndependent_EXD : AffineIndependent ℝ ![E, X, D]) (O₂_eq_circumcenter_EXD : O₂ = (⟨_, affineIndependent_EXD⟩ : Affine.Triangle ℝ P).circumcenter), dist C D < dist B D → ∃ (b : OrthonormalBasis (Fin 2) ℝ V) (bb kk dd hh ee xx : ℝ), inner ℝ (b 0) (C -ᵥ A) = dist A C ∧ inner ℝ (b 1) (C -ᵥ A) = 0 ∧ inner ℝ (b 0) (B -ᵥ A) = dist A C * bb ∧ inner ℝ (b 1) (B -ᵥ A) = dist A C * kk ∧ inner ℝ (b 0) (D -ᵥ A) = dist A C * dd ∧ inner ℝ (b 1) (D -ᵥ A) = dist A C * hh ∧ inner ℝ (b 0) (E -ᵥ A) = dist A C * ee ∧ inner ℝ (b 1) (E -ᵥ A) = 0 ∧ inner ℝ (b 0) (X -ᵥ A) = dist A C * xx ∧ inner ℝ (b 1) (X -ᵥ A) = 0 ∧ 0 < hh ∧ (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2)) ≠ 0 := by
  intro V P _ _ _ _ _ A B C D E F X O₁ O₂ hAI hAcute hAClt hDint hang hAEC hADE hAFB hFDA hXAC hCX
    hADC hO1 hEXD hO2 hlt
  -- non-degeneracy: `A ≠ C` and `D` is off the line `AC`
  have hncABC : ¬ Collinear ℝ ({A, B, C} : Set P) := affineIndependent_iff_not_collinear_set.mp hAI
  have hAC : A ≠ C := ne₁₃_of_not_collinear hncABC
  have hncADC : ¬ Collinear ℝ ({A, D, C} : Set P) := affineIndependent_iff_not_collinear_set.mp hADC
  have hDnot : D ∉ line[ℝ, A, C] := by
    intro hmem
    have hcol : Collinear ℝ ({D, A, C} : Set P) := collinear_insert_of_mem_affineSpan_pair hmem
    have hcol' : Collinear ℝ ({A, D, C} : Set P) := by
      convert hcol using 1
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact hncADC hcol'
  obtain ⟨b, hb0, hb1C, hb1D⟩ := exists_frame (A := A) (C := C) (D := D) hAC hDnot
  set L : ℝ := dist A C with hLdef
  have hLpos : 0 < L := by rw [hLdef]; exact dist_pos.mpr hAC
  have hL : L ≠ 0 := hLpos.ne'
  have hCvec : C -ᵥ A = L • b 0 := by
    rw [hb0, smul_smul, mul_inv_cancel₀ hL, one_smul]
  -- the coordinates of `B`, `D`, `E`, `X` in the frame
  set bb : ℝ := ⟪b 0, B -ᵥ A⟫ / L with hbbdef
  set kk : ℝ := ⟪b 1, B -ᵥ A⟫ / L with hkkdef
  set dd : ℝ := ⟪b 0, D -ᵥ A⟫ / L with hdddef
  set hh : ℝ := ⟪b 1, D -ᵥ A⟫ / L with hhhdef
  set ee : ℝ := ⟪b 0, E -ᵥ A⟫ / L with hhedef
  set xx : ℝ := ⟪b 0, X -ᵥ A⟫ / L with hxxdef
  -- `E` lies on the segment `AC` and `X` on the line `AC`
  obtain ⟨s, -, hEs⟩ : ∃ s : ℝ, s ∈ Set.Icc (0:ℝ) 1 ∧ lineMap A C s = E := by
    rw [Wbtw, affineSegment, Set.mem_image] at hAEC
    exact hAEC
  have hEvec : E -ᵥ A = s • (C -ᵥ A) := by rw [← hEs, lineMap_vsub_left]
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hXAC
  have hXvec : X -ᵥ A = t • (C -ᵥ A) := by rw [← ht, lineMap_vsub_left]
  -- coordinate vectors
  have hBv : B -ᵥ A = (L * bb) • b 0 + (L * kk) • b 1 := by
    rw [eq_inner_smul_add b (B -ᵥ A)]
    have h0 : ⟪b 0, B -ᵥ A⟫ = L * bb := by rw [hbbdef]; field_simp
    have h1 : ⟪b 1, B -ᵥ A⟫ = L * kk := by rw [hkkdef]; field_simp
    rw [h0, h1]
  have hDv : D -ᵥ A = (L * dd) • b 0 + (L * hh) • b 1 := by
    rw [eq_inner_smul_add b (D -ᵥ A)]
    have h0 : ⟪b 0, D -ᵥ A⟫ = L * dd := by rw [hdddef]; field_simp
    have h1 : ⟪b 1, D -ᵥ A⟫ = L * hh := by rw [hhhdef]; field_simp
    rw [h0, h1]
  -- the difference of the squared distances `BD` and `CD`
  have hBD : B -ᵥ D = (L * bb - L * dd) • b 0 + (L * kk - L * hh) • b 1 := by
    rw [← vsub_sub_vsub_cancel_right (p₁ := B) (p₂ := D) (p₃ := A), hBv, hDv]
    module
  have hCD : C -ᵥ D = (L - L * dd) • b 0 + (0 - L * hh) • b 1 := by
    rw [← vsub_sub_vsub_cancel_right (p₁ := C) (p₂ := D) (p₃ := A), hCvec, hDv]
    module
  have hdistBD : dist B D ^ 2 = (L * bb - L * dd) ^ 2 + (L * kk - L * hh) ^ 2 := by
    rw [dist_eq_norm_vsub V B D, hBD, norm_sq_add_smul]
  have hdistCD : dist C D ^ 2 = (L - L * dd) ^ 2 + (0 - L * hh) ^ 2 := by
    rw [dist_eq_norm_vsub V C D, hCD, norm_sq_add_smul]
  have hsq : dist C D ^ 2 < dist B D ^ 2 := by
    have h1 := dist_nonneg (x := C) (y := D)
    have h2 := dist_nonneg (x := B) (y := D)
    nlinarith
  have hkey : L ^ 2 * (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2))
      = dist B D ^ 2 - dist C D ^ 2 := by
    rw [hdistBD, hdistCD]; ring
  have hTpos : 0 < ((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2) := by
    have h2 : 0 < L ^ 2 := by positivity
    nlinarith [hkey, hsq]
  refine ⟨b, bb, kk, dd, hh, ee, xx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hCvec, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 0]
    ring
  · exact hb1C
  · rw [hbbdef]; field_simp
  · rw [hkkdef]; field_simp
  · rw [hdddef]; field_simp
  · rw [hhhdef]; field_simp
  · rw [hhedef]; field_simp
  · rw [hEvec, inner_smul_right, hb1C, mul_zero]
  · rw [hxxdef]; field_simp
  · rw [hXvec, inner_smul_right, hb1C, mul_zero]
  · rw [hhhdef]; exact div_pos hb1D hLpos
  · exact ne_of_gt hTpos
