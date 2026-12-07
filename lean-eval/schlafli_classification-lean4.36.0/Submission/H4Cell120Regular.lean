import Submission.H4Cell120
import Submission.H4Cell120ReflectionTable

noncomputable section

namespace Submission.H4Cell120Regular

open LeanEval.Geometry.SchlafliClassification
open Submission.CosphericalModels
open Submission.H3Models
open Submission.H4Arithmetic
open Submission.H4Cell120
open Submission.H4Cell600Regular
open Submission.H4Models
open Submission.ReflectionRegularity
open Submission.SymmetryInvariants

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem reflectionCoefficientCode_double :
    ∀ i : Fin 4, ∀ p : Cell120Label,
      gscale 2
          (reflectionCoefficientCode i (cell120Code p)) =
        gmul (reflectionFactorCode i)
          (gdot4 (rawNormalCode i) (cell120Code p)) := by
  decide

private def fin600 (n : Nat) : Fin 600 :=
  ⟨n % 600, Nat.mod_lt _ (by decide)⟩

private def boolBits (n : Nat) (k : Fin 4) : Bool :=
  n.testBit k.val

private def boolBits3 (n : Nat) (k : Fin 3) : Bool :=
  n.testBit k.val

private def pairAt (n : Nat) : Pair4 :=
  match n % 6 with
  | 0 => ⟨(0, 1), by decide⟩
  | 1 => ⟨(0, 2), by decide⟩
  | 2 => ⟨(0, 3), by decide⟩
  | 3 => ⟨(1, 2), by decide⟩
  | 4 => ⟨(1, 3), by decide⟩
  | _ => ⟨(2, 3), by decide⟩

private def labelAt (n : Fin 600) : Cell120Label :=
  let m := n.val
  if m < 24 then
    Sum.inl
      (pairAt (m / 4),
        ((m % 4).testBit 1, (m % 4).testBit 0))
  else if m < 88 then
    Sum.inr
      (Sum.inl
        (⟨((m - 24) / 16) % 4, Nat.mod_lt _ (by decide)⟩,
          boolBits (m - 24)))
  else if m < 152 then
    Sum.inr
      (Sum.inr
        (Sum.inl
          (⟨((m - 88) / 16) % 4, Nat.mod_lt _ (by decide)⟩,
            boolBits (m - 88))))
  else if m < 216 then
    Sum.inr
      (Sum.inr
        (Sum.inr
          (Sum.inl
            (⟨((m - 152) / 16) % 4, Nat.mod_lt _ (by decide)⟩,
              boolBits (m - 152)))))
  else if m < 312 then
    Sum.inr
      (Sum.inr
        (Sum.inr
          (Sum.inr
            (Sum.inl
              (⟨((m - 216) / 8) % 12,
                  Nat.mod_lt _ (by decide)⟩,
                boolBits3 (m - 216))))))
  else if m < 408 then
    Sum.inr
      (Sum.inr
        (Sum.inr
          (Sum.inr
            (Sum.inr
              (Sum.inl
                (⟨((m - 312) / 8) % 12,
                    Nat.mod_lt _ (by decide)⟩,
                  boolBits3 (m - 312)))))))
  else
    Sum.inr
      (Sum.inr
        (Sum.inr
          (Sum.inr
            (Sum.inr
              (Sum.inr
                (⟨((m - 408) / 16) % 12,
                    Nat.mod_lt _ (by decide)⟩,
                  boolBits (m - 408)))))))

private def boolNat (b : Bool) : Nat :=
  if b then 1 else 0

private def boolIndex4 (s : Fin 4 → Bool) : Nat :=
  boolNat (s 0) + 2 * boolNat (s 1) +
    4 * boolNat (s 2) + 8 * boolNat (s 3)

private def boolIndex3 (s : Fin 3 → Bool) : Nat :=
  boolNat (s 0) + 2 * boolNat (s 1) +
    4 * boolNat (s 2)

private def pairIndex (ij : Pair4) : Nat :=
  if ij.1 = (0, 1) then 0
  else if ij.1 = (0, 2) then 1
  else if ij.1 = (0, 3) then 2
  else if ij.1 = (1, 2) then 3
  else if ij.1 = (1, 3) then 4
  else 5

private def labelIndex : Cell120Label → Nat
  | Sum.inl (ij, (a, b)) =>
      4 * pairIndex ij + 2 * boolNat a + boolNat b
  | Sum.inr (Sum.inl (i, s)) =>
      24 + 16 * i.val + boolIndex4 s
  | Sum.inr (Sum.inr (Sum.inl (i, s))) =>
      88 + 16 * i.val + boolIndex4 s
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, s)))) =>
      152 + 16 * i.val + boolIndex4 s
  | Sum.inr
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl (σ, s))))) =>
      216 + 8 * σ.val + boolIndex3 s
  | Sum.inr
      (Sum.inr
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl (σ, s)))))) =>
      312 + 8 * σ.val + boolIndex3 s
  | Sum.inr
      (Sum.inr
        (Sum.inr
          (Sum.inr (Sum.inr (Sum.inr (σ, s)))))) =>
      408 + 16 * σ.val + boolIndex4 s

private def reflectedIndexFromTable
    (i : Fin 4) (p : Cell120Label) : Nat :=
  ((Submission.H4Cell120ReflectionTable.reflectedIndexTable[i.val]?).bind
      (fun row => row[labelIndex p]?)).getD 0

private def reflectedLabelFromTable
    (i : Fin 4) (p : Cell120Label) : Cell120Label :=
  labelAt (fin600 (reflectedIndexFromTable i p))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem reflectedCode_cell120_table_zero :
    ∀ p : Cell120Label, ∀ k : Fin 4,
      cell120Code (reflectedLabelFromTable 0 p) k =
        reflectedCode 0 (cell120Code p) k := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem reflectedCode_cell120_table_one :
    ∀ p : Cell120Label, ∀ k : Fin 4,
      cell120Code (reflectedLabelFromTable 1 p) k =
        reflectedCode 1 (cell120Code p) k := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem reflectedCode_cell120_table_two :
    ∀ p : Cell120Label, ∀ k : Fin 4,
      cell120Code (reflectedLabelFromTable 2 p) k =
        reflectedCode 2 (cell120Code p) k := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem reflectedCode_cell120_table_three :
    ∀ p : Cell120Label, ∀ k : Fin 4,
      cell120Code (reflectedLabelFromTable 3 p) k =
        reflectedCode 3 (cell120Code p) k := by
  decide

private theorem reflectedCode_cell120_table :
    ∀ i : Fin 4, ∀ p : Cell120Label, ∀ k : Fin 4,
      cell120Code (reflectedLabelFromTable i p) k =
        reflectedCode i (cell120Code p) k := by
  intro i
  fin_cases i
  · exact reflectedCode_cell120_table_zero
  · exact reflectedCode_cell120_table_one
  · exact reflectedCode_cell120_table_two
  · exact reflectedCode_cell120_table_three

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 5000000 in
private instance reflectedCode_cell120_decidableK
    (i : Fin 4) (p q : Cell120Label) :
    Decidable
      (∀ k : Fin 4, cell120Code q k =
        reflectedCode i (cell120Code p) k) :=
  Fintype.decidableForallFintype

private instance reflectedCode_cell120_decidableQ
    (i : Fin 4) (p : Cell120Label) :
    Decidable
      (∃ q : Cell120Label,
        ∀ k : Fin 4, cell120Code q k =
          reflectedCode i (cell120Code p) k) :=
  Fintype.decidableExistsFintype

private instance reflectedCode_cell120_decidableP
    (i : Fin 4) :
    Decidable
      (∀ p : Cell120Label,
        ∃ q : Cell120Label,
          ∀ k : Fin 4, cell120Code q k =
            reflectedCode i (cell120Code p) k) :=
  Fintype.decidableForallFintype

private instance reflectedCode_cell120_decidableI :
    Decidable
      (∀ i : Fin 4, ∀ p : Cell120Label,
        ∃ q : Cell120Label,
          ∀ k : Fin 4, cell120Code q k =
            reflectedCode i (cell120Code p) k) :=
  Fintype.decidableForallFintype

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem reflectedCode_cell120_coordinatewise :
    ∀ i : Fin 4, ∀ p : Cell120Label,
      ∃ q : Cell120Label,
        ∀ k : Fin 4, cell120Code q k =
          reflectedCode i (cell120Code p) k := by
  intro i p
  exact
    ⟨reflectedLabelFromTable i p,
      reflectedCode_cell120_table i p⟩

private theorem reflectedCode_cell120 :
    ∀ i : Fin 4, ∀ p : Cell120Label,
      ∃ q : Cell120Label,
        cell120Code q =
          reflectedCode i (cell120Code p) := by
  intro i p
  obtain ⟨q, hq⟩ :=
    reflectedCode_cell120_coordinatewise i p
  refine ⟨q, funext ?_⟩
  exact hq

noncomputable def reflectedLabel
    (i : Fin 4) (p : Cell120Label) : Cell120Label :=
  Classical.choose (reflectedCode_cell120 i p)

@[simp]
private theorem reflectedLabel_code
    (i : Fin 4) (p : Cell120Label) :
    cell120Code (reflectedLabel i p) =
      reflectedCode i (cell120Code p) :=
  Classical.choose_spec (reflectedCode_cell120 i p)

@[simp]
private theorem evalGolden_rawNormalCode_cell120
    (i k : Fin 4) :
    evalGolden (rawNormalCode i k) = rawNormal i k := by
  change
    evalGolden (rawNormalCode i k) =
      evalGoldenVector4 (rawNormalCode i) k
  exact (evalGoldenVector4_apply (rawNormalCode i) k).symm

private theorem eval_reflectionCoefficientCode
    (i : Fin 4) (p : Cell120Label) :
    evalGolden
        (reflectionCoefficientCode i (cell120Code p)) =
      2 * inner ℝ (rawNormal i) (cell120Vertex p) /
        ‖rawNormal i‖ ^ 2 := by
  have hdouble :=
    congrArg evalGolden
      (reflectionCoefficientCode_double i p)
  simp only [evalGolden_gscale, Int.cast_ofNat,
    evalGolden_gmul] at hdouble
  have hinner :
      inner ℝ (rawNormal i) (cell120Vertex p) =
        evalGolden
          (gdot4 (rawNormalCode i) (cell120Code p)) :=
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
        (reflectionCoefficientCode i (cell120Code p)) =
        (evalGolden (reflectionFactorCode i) / 2) *
          inner ℝ (rawNormal i) (cell120Vertex p) := by
            nlinarith
    _ = 2 * inner ℝ (rawNormal i) (cell120Vertex p) /
        ‖rawNormal i‖ ^ 2 := by
      rw [hfactor]
      ring

private theorem wallReflection_cell120Vertex_apply
    (i : Fin 4) (p : Cell120Label) (k : Fin 4) :
    wallReflection i (cell120Vertex p) k =
      evalGolden
        (reflectedCode i (cell120Code p) k) := by
  rw [wallReflection, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  simp only [PiLp.sub_apply, PiLp.smul_apply,
    neg_sub, smul_eq_mul, cell120Vertex_apply,
    reflectedCode, evalGolden_gsub,
    evalGolden_gmul, evalGolden_rawNormalCode_cell120]
  rw [eval_reflectionCoefficientCode]
  rw [RCLike.ofReal_real_eq_id]
  simp only [id_eq]
  ring

@[simp]
private theorem wallReflection_cell120Vertex
    (i : Fin 4) (p : Cell120Label) :
    wallReflection i (cell120Vertex p) =
      cell120Vertex (reflectedLabel i p) := by
  ext k
  rw [wallReflection_cell120Vertex_apply,
    cell120Vertex_apply, reflectedLabel_code]

private theorem wallReflection_image_cell120Vertices
    (i : Fin 4) :
    wallReflection i '' (cell120Vertices : Set (E 4)) =
      (cell120Vertices : Set (E 4)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, hx, rfl⟩
    rw [coe_cell120Vertices] at hx
    rcases hx with ⟨p, rfl⟩
    rw [wallReflection_cell120Vertex]
    simp
  · intro x hx
    have himage :
        wallReflection i x ∈
          (cell120Vertices : Set (E 4)) := by
      rw [coe_cell120Vertices] at hx
      rcases hx with ⟨p, rfl⟩
      rw [wallReflection_cell120Vertex]
      simp
    refine ⟨wallReflection i x, himage, ?_⟩
    exact Submodule.reflection_reflection _ x

private theorem wallReflection_isSymmetry (i : Fin 4) :
    cell120.isSymmetry
      (wallReflection i).toAffineIsometryEquiv := by
  apply isSymmetry_of_image_vertices
  simpa only [cell120_vertices] using
    wallReflection_image_cell120Vertices i

def reverseRank (i : Fin 4) : Fin 4 :=
  ![3, 2, 1, 0] i

private theorem faceLabels_nonempty (k : Fin 4) :
    (faceLabels k).Nonempty := by
  refine ⟨q0Label, ?_⟩
  simp

theorem explicitCentroid_eq_smul_sum (k : Fin 4) :
    explicitCentroid k =
      ((faceLabels k).card : ℝ)⁻¹ •
        ∑ p ∈ faceLabels k, cell120Vertex p := by
  rw [explicitCentroid, Finset.centroid_def,
    Finset.affineCombination_eq_linear_combination
      (faceLabels k) cell120Vertex
      ((faceLabels k).centroidWeights ℝ)
      ((faceLabels k).sum_centroidWeights_eq_one_of_nonempty
        ℝ (faceLabels_nonempty k))]
  simp only [Finset.centroidWeights_apply]
  rw [Finset.smul_sum]

def faceDotCode (i j : Fin 4) : GoldenCode :=
  ∑ p ∈ faceLabels j,
    gdot4 (rawNormalCode (reverseRank i)) (cell120Code p)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem faceDotCode_off_diagonal :
    ∀ i j : Fin 4, i ≠ j →
      faceDotCode i j = (0, 0) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem faceDotCode_diagonal_ne_zero :
    ∀ i : Fin 4, faceDotCode i i ≠ (0, 0) := by
  decide

private theorem inner_rawNormal_explicitCentroid
    (i j : Fin 4) :
    inner ℝ (rawNormal (reverseRank i))
        (explicitCentroid j) =
      ((faceLabels j).card : ℝ)⁻¹ *
        evalGolden (faceDotCode i j) := by
  rw [explicitCentroid_eq_smul_sum]
  simp only [real_inner_smul_right, inner_sum,
    rawNormal, cell120Vertex, inner_evalGoldenVector4,
    faceDotCode]
  rw [evalGolden_finset_sum]

private theorem inner_rawNormal_explicitCentroid_eq_zero
    {i j : Fin 4} (hij : i ≠ j) :
    inner ℝ (rawNormal (reverseRank i))
      (explicitCentroid j) = 0 := by
  rw [inner_rawNormal_explicitCentroid,
    faceDotCode_off_diagonal i j hij]
  norm_num [evalGolden]

private theorem inner_rawNormal_explicitCentroid_ne_zero
    (i : Fin 4) :
    inner ℝ (rawNormal (reverseRank i))
      (explicitCentroid i) ≠ 0 := by
  rw [inner_rawNormal_explicitCentroid]
  apply mul_ne_zero
  · have hcard : (faceLabels i).card ≠ 0 :=
      Finset.card_ne_zero.mpr (faceLabels_nonempty i)
    exact inv_ne_zero (by exact_mod_cast hcard)
  · intro hzero
    apply faceDotCode_diagonal_ne_zero i
    apply evalGolden_injective
    simpa [evalGolden] using hzero

noncomputable def normalScale (i : Fin 4) : ℝ :=
  -(2 * inner ℝ (rawNormal (reverseRank i))
      (explicitCentroid i) /
        ‖rawNormal (reverseRank i)‖ ^ 2)

noncomputable def normal (i : Fin 4) : E 4 :=
  normalScale i • rawNormal (reverseRank i)

private theorem rawNormal_norm_sq_ne_zero (i : Fin 4) :
    ‖rawNormal i‖ ^ 2 ≠ 0 :=
  pow_ne_zero 2 (norm_ne_zero_iff.mpr (rawNormal_ne_zero i))

theorem normalScale_ne_zero (i : Fin 4) :
    normalScale i ≠ 0 := by
  rw [normalScale, neg_ne_zero, div_ne_zero_iff]
  exact ⟨mul_ne_zero (by norm_num)
      (inner_rawNormal_explicitCentroid_ne_zero i),
    rawNormal_norm_sq_ne_zero _⟩

theorem normal_ne_zero (i : Fin 4) :
    normal i ≠ 0 :=
  smul_ne_zero (normalScale_ne_zero i)
    (rawNormal_ne_zero _)

private theorem normalizedNormal_inner_centroid
    (i j : Fin 4) :
    (2 / ‖normal i‖ ^ 2) *
        inner ℝ (normal i) (explicitCentroid j) =
      if i = j then -1 else 0 := by
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, normal, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left]
    have hc :=
      inner_rawNormal_explicitCentroid_ne_zero i
    have hr :
        ‖rawNormal (reverseRank i)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (rawNormal_ne_zero _)
    rw [normalScale]
    field_simp [hc, hr]
  · rw [if_neg hij, normal, real_inner_smul_left,
      inner_rawNormal_explicitCentroid_eq_zero hij]
    simp

theorem radialCoroot_eq_inner
    (i : Fin 4) (x : E 4) :
    radialCoroot cell120 cell120_isFullDim baseFlag i x =
      (2 / ‖normal i‖ ^ 2) *
        inner ℝ (normal i) x := by
  let B :=
    fullRadialCentroidBasis cell120
      cell120_isFullDim baseFlag
  let f : Module.Dual ℝ (E 4) :=
    radialCoroot cell120 cell120_isFullDim baseFlag i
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
    rw [(fullRadialCentroidBasis cell120
      cell120_isFullDim baseFlag).repr_self_apply j i]
    rw [fullRadialCentroidBasis_apply,
      cell120_vertexCentroid, sub_zero, baseFlag_centroid,
      normalizedNormal_inner_centroid]
    by_cases hij : i = j
    · subst j
      simp only [if_pos]
    · have hji : j ≠ i := Ne.symm hij
      simp only [if_neg hij, if_neg hji]
      norm_num
  exact DFunLike.congr_fun hfg x

private noncomputable def generator (i : Fin 4) :
    Symmetry cell120 :=
  ⟨(wallReflection (reverseRank i)).toAffineIsometryEquiv,
    wallReflection_isSymmetry (reverseRank i)⟩

private theorem generator_centered_apply
    (i : Fin 4) (x : E 4) :
    (generator i).1 x - vertexCentroid cell120 =
      (x - vertexCentroid cell120) -
        radialCoroot cell120 cell120_isFullDim
          baseFlag i (x - vertexCentroid cell120) • normal i := by
  have hspan :
      ℝ ∙ rawNormal (reverseRank i) =
        ℝ ∙ normal i := by
    rw [normal]
    exact
      (Submodule.span_singleton_smul_eq
        (isUnit_iff_ne_zero.mpr (normalScale_ne_zero i))
        (rawNormal (reverseRank i))).symm
  rw [cell120_vertexCentroid, sub_zero, sub_zero,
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
    FlagReflectionCertificate cell120
      cell120_isFullDim baseFlag where
  generator := generator
  normal := normal
  normal_ne := normal_ne_zero
  centered_apply := generator_centered_apply
  coroot_apply := radialCoroot_eq_inner

theorem cell120_isRegular :
    cell120.IsRegular :=
  isRegular_of_flagReflectionCertificate
    cell120 cell120_isFullDim (by norm_num)
    baseFlag reflectionCertificate

noncomputable def regularCell120 :
    regularPolytopes 4 :=
  ⟨cell120, cell120_isRegular⟩

end Submission.H4Cell120Regular
