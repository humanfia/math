import Submission.H4Cell600

noncomputable section

namespace Submission.H4Cell600Regular

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

open LeanEval.Geometry.SchlafliClassification
open Submission.CosphericalModels
open Submission.H3Models
open Submission.H4Arithmetic
open Submission.H4Cell600
open Submission.H4Models
open Submission.ReflectionRegularity
open Submission.SymmetryInvariants

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def rawNormalCode (i : Fin 4) : Fin 4 → GoldenCode :=
  ![fun k => gsub (cell600Code v1Label k)
      (cell600Code v0Label k),
    fun k => gsub (cell600Code v2Label k)
      (cell600Code v1Label k),
    fun k => gsub (cell600Code v3Label k)
      (cell600Code v2Label k),
    fun k => gsub (cell600Code v4Label k)
      (cell600Code v3Label k)] i

noncomputable def rawNormal (i : Fin 4) : E 4 :=
  evalGoldenVector4 (rawNormalCode i)

private theorem rawNormalCode_values :
    ∀ i : Fin 4,
      rawNormalCode i =
        ![![(0, 0), (-1, 1), (1, 0), (-2, 1)],
          ![(1, 0), (1, -1), (-2, 1), (0, 0)],
          ![(-2, 1), (1, 0), (1, -1), (0, 0)],
          ![(1, -1), (0, -1), (1, 0), (0, 0)]] i := by
  decide

@[simp]
theorem rawNormal_apply (i k : Fin 4) :
    rawNormal i k =
      ![![0, Real.goldenRatio - 1, 1,
          Real.goldenRatio - 2],
        ![1, 1 - Real.goldenRatio,
          Real.goldenRatio - 2, 0],
        ![Real.goldenRatio - 2, 1,
          1 - Real.goldenRatio, 0],
        ![1 - Real.goldenRatio,
          -Real.goldenRatio, 1, 0]] i k := by
  rw [rawNormal, evalGoldenVector4_apply,
    rawNormalCode_values]
  fin_cases i <;> fin_cases k <;>
    norm_num [evalGolden] <;> ring

@[simp]
private theorem evalGolden_rawNormalCode
    (i k : Fin 4) :
    evalGolden (rawNormalCode i k) = rawNormal i k := by
  change
    evalGolden (rawNormalCode i k) =
      evalGoldenVector4 (rawNormalCode i) k
  exact (evalGoldenVector4_apply (rawNormalCode i) k).symm

private theorem rawNormalCode_norm :
    ∀ i : Fin 4,
      gdot4 (rawNormalCode i) (rawNormalCode i) =
        ![(8, -4), (8, -4), (8, -4), (4, 0)] i := by
  decide

@[simp]
theorem rawNormal_norm_sq (i : Fin 4) :
    ‖rawNormal i‖ ^ 2 =
      ![4 * (2 - Real.goldenRatio),
        4 * (2 - Real.goldenRatio),
        4 * (2 - Real.goldenRatio), 4] i := by
  rw [← real_inner_self_eq_norm_sq, rawNormal,
    inner_evalGoldenVector4, rawNormalCode_norm]
  fin_cases i <;> norm_num [evalGolden] <;> ring

theorem rawNormal_ne_zero (i : Fin 4) :
    rawNormal i ≠ 0 := by
  intro hzero
  have hsquare := rawNormal_norm_sq i
  rw [hzero, norm_zero, zero_pow (by norm_num)] at hsquare
  have hpos : 0 < 2 - Real.goldenRatio :=
    sub_pos.mpr Real.goldenRatio_lt_two
  fin_cases i <;> norm_num at hsquare <;> nlinarith

def reflectionFactorCode (i : Fin 4) : GoldenCode :=
  ![(1, 1), (1, 1), (1, 1), (1, 0)] i

def reflectionCoefficientCode
    (i : Fin 4) (x : Fin 4 → GoldenCode) : GoldenCode :=
  ghalf
    (gmul (reflectionFactorCode i)
      (gdot4 (rawNormalCode i) x))

def reflectedCode
    (i : Fin 4) (x : Fin 4 → GoldenCode) :
    Fin 4 → GoldenCode :=
  fun k =>
    gsub (x k)
      (gmul (reflectionCoefficientCode i x)
        (rawNormalCode i k))

private theorem reflectionCoefficientCode_double :
    ∀ i : Fin 4, ∀ p : Cell600Label,
      gscale 2
          (reflectionCoefficientCode i (cell600Code p)) =
        gmul (reflectionFactorCode i)
          (gdot4 (rawNormalCode i) (cell600Code p)) := by
  decide

private theorem reflectedCode_cell600 :
    ∀ i : Fin 4, ∀ p : Cell600Label,
      ∃ q : Cell600Label,
        cell600Code q =
          reflectedCode i (cell600Code p) := by
  decide

noncomputable def reflectedLabel
    (i : Fin 4) (p : Cell600Label) : Cell600Label :=
  Classical.choose (reflectedCode_cell600 i p)

@[simp]
private theorem reflectedLabel_code
    (i : Fin 4) (p : Cell600Label) :
    cell600Code (reflectedLabel i p) =
      reflectedCode i (cell600Code p) :=
  Classical.choose_spec (reflectedCode_cell600 i p)

theorem reflectionFactor_mul_norm_sq (i : Fin 4) :
    evalGolden (reflectionFactorCode i) *
        ‖rawNormal i‖ ^ 2 = 4 := by
  fin_cases i <;>
    norm_num [reflectionFactorCode, rawNormal_norm_sq,
      evalGolden] <;>
    nlinarith [Real.goldenRatio_sq]

private theorem eval_reflectionCoefficientCode
    (i : Fin 4) (p : Cell600Label) :
    evalGolden
        (reflectionCoefficientCode i (cell600Code p)) =
      2 * inner ℝ (rawNormal i) (cell600Vertex p) /
        ‖rawNormal i‖ ^ 2 := by
  have hdouble :=
    congrArg evalGolden
      (reflectionCoefficientCode_double i p)
  simp only [evalGolden_gscale, Int.cast_ofNat,
    evalGolden_gmul] at hdouble
  have hinner :
      inner ℝ (rawNormal i) (cell600Vertex p) =
        evalGolden
          (gdot4 (rawNormalCode i) (cell600Code p)) :=
    inner_evalGoldenVector4 _ _
  rw [← hinner] at hdouble
  have hn : ‖rawNormal i‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2
      (norm_ne_zero_iff.mpr (rawNormal_ne_zero i))
  have hfactor :
      evalGolden (reflectionFactorCode i) / 2 =
        2 / ‖rawNormal i‖ ^ 2 := by
    apply (mul_right_cancel₀ hn)
    calc
      (evalGolden (reflectionFactorCode i) / 2) *
            ‖rawNormal i‖ ^ 2 =
          (evalGolden (reflectionFactorCode i) *
              ‖rawNormal i‖ ^ 2) / 2 := by ring
      _ = 4 / 2 := by
        rw [reflectionFactor_mul_norm_sq]
      _ = 2 := by norm_num
      _ = (2 / ‖rawNormal i‖ ^ 2) *
          ‖rawNormal i‖ ^ 2 :=
        (div_mul_cancel₀ 2 hn).symm
  calc
    evalGolden
        (reflectionCoefficientCode i (cell600Code p)) =
        (evalGolden (reflectionFactorCode i) / 2) *
          inner ℝ (rawNormal i) (cell600Vertex p) := by
            nlinarith
    _ = 2 * inner ℝ (rawNormal i) (cell600Vertex p) /
        ‖rawNormal i‖ ^ 2 := by
      rw [hfactor]
      ring

noncomputable def wallReflection (i : Fin 4) :
    E 4 ≃ₗᵢ[ℝ] E 4 :=
  ((ℝ ∙ rawNormal i)ᗮ).reflection

private theorem wallReflection_cell600Vertex_apply
    (i : Fin 4) (p : Cell600Label) (k : Fin 4) :
    wallReflection i (cell600Vertex p) k =
      evalGolden
        (reflectedCode i (cell600Code p) k) := by
  rw [wallReflection, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  simp only [PiLp.sub_apply, PiLp.smul_apply, neg_sub,
    smul_eq_mul, cell600Vertex_apply, reflectedCode,
    evalGolden_gsub, evalGolden_gmul,
    evalGolden_rawNormalCode]
  rw [eval_reflectionCoefficientCode]
  rw [RCLike.ofReal_real_eq_id]
  simp only [id_eq]
  ring

@[simp]
private theorem wallReflection_cell600Vertex
    (i : Fin 4) (p : Cell600Label) :
    wallReflection i (cell600Vertex p) =
      cell600Vertex (reflectedLabel i p) := by
  ext k
  rw [wallReflection_cell600Vertex_apply,
    cell600Vertex_apply, reflectedLabel_code]

private theorem wallReflection_image_cell600Vertices
    (i : Fin 4) :
    wallReflection i '' (cell600Vertices : Set (E 4)) =
      (cell600Vertices : Set (E 4)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, hx, rfl⟩
    rw [coe_cell600Vertices] at hx
    rcases hx with ⟨p, rfl⟩
    rw [wallReflection_cell600Vertex]
    simp
  · intro x hx
    have himage :
        wallReflection i x ∈
          (cell600Vertices : Set (E 4)) := by
      rw [coe_cell600Vertices] at hx
      rcases hx with ⟨p, rfl⟩
      rw [wallReflection_cell600Vertex]
      simp
    refine ⟨wallReflection i x, himage, ?_⟩
    exact Submodule.reflection_reflection _ x

private theorem wallReflection_isSymmetry (i : Fin 4) :
    cell600.isSymmetry
      (wallReflection i).toAffineIsometryEquiv := by
  apply isSymmetry_of_image_vertices
  simpa only [cell600_vertices] using
    wallReflection_image_cell600Vertices i

noncomputable def normal (i : Fin 4) : E 4 :=
  ![rawNormal 0,
    (2 : ℝ)⁻¹ • rawNormal 1,
    (3 : ℝ)⁻¹ • rawNormal 2,
    (4 : ℝ)⁻¹ • rawNormal 3] i

@[simp]
theorem normal_norm_sq (i : Fin 4) :
    ‖normal i‖ ^ 2 =
      ![4 * (2 - Real.goldenRatio),
        2 - Real.goldenRatio,
        4 * (2 - Real.goldenRatio) / 9,
        (4 : ℝ)⁻¹] i := by
  fin_cases i
  · change ‖rawNormal 0‖ ^ 2 =
      4 * (2 - Real.goldenRatio)
    exact rawNormal_norm_sq 0
  · change ‖(2 : ℝ)⁻¹ • rawNormal 1‖ ^ 2 =
      2 - Real.goldenRatio
    rw [norm_smul, mul_pow, rawNormal_norm_sq]
    norm_num
    ring
  · change ‖(3 : ℝ)⁻¹ • rawNormal 2‖ ^ 2 =
      4 * (2 - Real.goldenRatio) / 9
    rw [norm_smul, mul_pow, rawNormal_norm_sq]
    norm_num
    ring
  · change ‖(4 : ℝ)⁻¹ • rawNormal 3‖ ^ 2 =
      (4 : ℝ)⁻¹
    rw [norm_smul, mul_pow, rawNormal_norm_sq]
    norm_num

theorem normal_ne_zero (i : Fin 4) :
    normal i ≠ 0 := by
  intro hzero
  have hsquare := normal_norm_sq i
  rw [hzero, norm_zero, zero_pow (by norm_num)] at hsquare
  have hpos : 0 < 2 - Real.goldenRatio :=
    sub_pos.mpr Real.goldenRatio_lt_two
  fin_cases i <;> norm_num at hsquare <;> nlinarith

private theorem inner_normal_explicitCentroid
    (i j : Fin 4) :
    inner ℝ (normal i) (explicitCentroid j) =
      if i = j then -(‖normal i‖ ^ 2) / 2 else 0 := by
  rw [normal_norm_sq]
  fin_cases i <;> fin_cases j <;>
    norm_num [normal, PiLp.inner_apply, rawNormal_apply,
      explicitCentroid_apply, Fin.sum_univ_four] <;>
    field_simp <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
      Real.sqrt_nonneg 5]

theorem radialCoroot_eq_inner
    (i : Fin 4) (x : E 4) :
    radialCoroot cell600 cell600_isFullDim baseFlag i x =
      (2 / ‖normal i‖ ^ 2) *
        inner ℝ (normal i) x := by
  let B :=
    fullRadialCentroidBasis cell600
      cell600_isFullDim baseFlag
  let f : Module.Dual ℝ (E 4) :=
    radialCoroot cell600 cell600_isFullDim baseFlag i
  let g : Module.Dual ℝ (E 4) :=
    (2 / ‖normal i‖ ^ 2) •
      (innerₗ (E 4)) (normal i)
  have hfg : f = g := by
    apply B.ext
    intro j
    dsimp only [f, g]
    simp only [LinearMap.smul_apply, smul_eq_mul,
      innerₗ_apply_apply]
    rw [radialCoroot_apply]
    dsimp only [B]
    rw [(fullRadialCentroidBasis cell600
      cell600_isFullDim baseFlag).repr_self_apply j i]
    rw [fullRadialCentroidBasis_apply,
      cell600_vertexCentroid, sub_zero, baseFlag_centroid]
    rw [inner_normal_explicitCentroid]
    by_cases hij : i = j
    · subst j
      simp only [if_pos]
      have hn : ‖normal i‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (normal_ne_zero i)
      field_simp [hn]
    · have hji : j ≠ i := Ne.symm hij
      simp only [if_neg hij, if_neg hji, mul_zero]
      norm_num
  exact DFunLike.congr_fun hfg x

private noncomputable def generator (i : Fin 4) :
    Symmetry cell600 :=
  ⟨(wallReflection i).toAffineIsometryEquiv,
    wallReflection_isSymmetry i⟩

private theorem generator_centered_apply
    (i : Fin 4) (x : E 4) :
    (generator i).1 x - vertexCentroid cell600 =
      (x - vertexCentroid cell600) -
        radialCoroot cell600 cell600_isFullDim
          baseFlag i (x - vertexCentroid cell600) • normal i := by
  have hspan :
      ℝ ∙ rawNormal i = ℝ ∙ normal i := by
    fin_cases i
    · rfl
    · change
        ℝ ∙ rawNormal 1 =
          ℝ ∙ ((2 : ℝ)⁻¹ • rawNormal 1)
      exact
        (Submodule.span_singleton_smul_eq
          (by norm_num : IsUnit ((2 : ℝ)⁻¹))
          (rawNormal 1)).symm
    · change
        ℝ ∙ rawNormal 2 =
          ℝ ∙ ((3 : ℝ)⁻¹ • rawNormal 2)
      exact
        (Submodule.span_singleton_smul_eq
          (by norm_num : IsUnit ((3 : ℝ)⁻¹))
          (rawNormal 2)).symm
    · change
        ℝ ∙ rawNormal 3 =
          ℝ ∙ ((4 : ℝ)⁻¹ • rawNormal 3)
      exact
        (Submodule.span_singleton_smul_eq
          (by norm_num : IsUnit ((4 : ℝ)⁻¹))
          (rawNormal 3)).symm
  rw [cell600_vertexCentroid, sub_zero, sub_zero,
    generator, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    radialCoroot_eq_inner, wallReflection]
  simp only [hspan]
  rw [
    Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  rw [RCLike.ofReal_real_eq_id]
  simp only [id_eq]
  module

noncomputable def reflectionCertificate :
    FlagReflectionCertificate cell600
      cell600_isFullDim baseFlag where
  generator := generator
  normal := normal
  normal_ne := normal_ne_zero
  centered_apply := generator_centered_apply
  coroot_apply := radialCoroot_eq_inner

theorem cell600_isRegular :
    cell600.IsRegular :=
  isRegular_of_flagReflectionCertificate
    cell600 cell600_isFullDim (by norm_num)
    baseFlag reflectionCertificate

noncomputable def regularCell600 :
    regularPolytopes 4 :=
  ⟨cell600, cell600_isRegular⟩

end Submission.H4Cell600Regular
