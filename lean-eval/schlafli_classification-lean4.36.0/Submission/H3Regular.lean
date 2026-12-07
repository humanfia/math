import Submission.H3Flags

noncomputable section

namespace Submission.H3Regular

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

attribute [local simp] Fin.ext_iff
attribute [local simp] Matrix.cons_val_two

private theorem fin3_mk_zero (h : 0 < 3) :
    (⟨0, h⟩ : Fin 3) = 0 := by
  apply Fin.ext
  rfl

private theorem fin3_mk_one (h : 1 < 3) :
    (⟨1, h⟩ : Fin 3) = 1 := by
  apply Fin.ext
  rfl

private theorem fin3_mk_two (h : 2 < 3) :
    (⟨2, h⟩ : Fin 3) = 2 := by
  apply Fin.ext
  rfl

open LeanEval.Geometry.SchlafliClassification
open Submission.CosphericalModels
open Submission.H3Flags
open Submission.H3Models
open Submission.ReflectionRegularity
open Submission.SymmetryInvariants

private theorem sqrt_five_cube :
    (Real.sqrt 5) ^ 3 = 5 * Real.sqrt 5 := by
  calc
    (Real.sqrt 5) ^ 3 =
        (Real.sqrt 5) ^ 2 * Real.sqrt 5 := by
      ring
    _ = 5 * Real.sqrt 5 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private theorem sqrt_five_lt_three :
    Real.sqrt 5 < 3 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
    Real.sqrt_nonneg 5]

macro "golden_ring" : tactic =>
  `(tactic|
    solve
    | rfl
    | norm_num
    | ring
    | nlinarith [Real.goldenRatio_sq,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    | (left; ring)
    | (right; ring)
    | (right
       ring_nf
       simp only [sqrt_five_cube, Real.goldenRatio_sq,
         Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
       ring)
    | (field_simp [show (3 : ℝ) - Real.sqrt 5 ≠ 0 by
         linarith [sqrt_five_lt_three]]
       ring_nf
       simp only [sqrt_five_cube,
         Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
       ring)
    | (ring_nf
       simp only [sqrt_five_cube, Real.goldenRatio_sq,
         Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
       ring))

private def gadd (x y : GoldenCode) : GoldenCode :=
  (x.1 + y.1, x.2 + y.2)

private def gneg (x : GoldenCode) : GoldenCode :=
  (-x.1, -x.2)

private def gsub (x y : GoldenCode) : GoldenCode :=
  gadd x (gneg y)

/-- Multiplication in `ℤ[φ]`, reduced with `φ² = φ + 1`. -/
private def gmul (x y : GoldenCode) : GoldenCode :=
  (x.1 * y.1 + x.2 * y.2,
    x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

private def ghalf (x : GoldenCode) : GoldenCode :=
  (x.1 / 2, x.2 / 2)

private def gdot
    (x y : Fin 3 → GoldenCode) : GoldenCode :=
  gadd (gmul (x 0) (y 0))
    (gadd (gmul (x 1) (y 1)) (gmul (x 2) (y 2)))

private theorem int_ediv_two_cast_of_emod_eq_zero
    (z : ℤ) (hz : z % 2 = 0) :
    ((z / 2 : ℤ) : ℝ) = (z : ℝ) / 2 := by
  have hdvd : (2 : ℤ) ∣ z :=
    Int.dvd_iff_emod_eq_zero.mpr hz
  have hmul := Int.ediv_mul_cancel hdvd
  have hcast := congrArg (fun w : ℤ => (w : ℝ)) hmul
  norm_num [Int.cast_mul] at hcast ⊢
  linarith

@[simp]
private theorem evalGolden_gadd (x y : GoldenCode) :
    evalGolden (gadd x y) =
      evalGolden x + evalGolden y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, e⟩
  norm_num [gadd, evalGolden]
  ring

@[simp]
private theorem evalGolden_gneg (x : GoldenCode) :
    evalGolden (gneg x) = -evalGolden x := by
  rcases x with ⟨a, b⟩
  norm_num [gneg, evalGolden]
  ring

@[simp]
private theorem evalGolden_gsub (x y : GoldenCode) :
    evalGolden (gsub x y) =
      evalGolden x - evalGolden y := by
  simp [gsub, sub_eq_add_neg]

@[simp]
private theorem evalGolden_gmul (x y : GoldenCode) :
    evalGolden (gmul x y) =
      evalGolden x * evalGolden y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, e⟩
  norm_num [gmul, evalGolden]
  linear_combination
    -(b : ℝ) * (e : ℝ) * Real.goldenRatio_sq

private theorem evalGolden_ghalf_of_emod_eq_zero
    (x : GoldenCode)
    (hx0 : x.1 % 2 = 0) (hx1 : x.2 % 2 = 0) :
    evalGolden (ghalf x) = evalGolden x / 2 := by
  rcases x with ⟨a, b⟩
  have ha :=
    int_ediv_two_cast_of_emod_eq_zero a hx0
  have hb :=
    int_ediv_two_cast_of_emod_eq_zero b hx1
  norm_num [ghalf, evalGolden] at ha hb ⊢
  rw [ha, hb]
  ring

private theorem evalGolden_gdot
    (x y : Fin 3 → GoldenCode) :
    evalGolden (gdot x y) =
      inner ℝ (evalGoldenVector x) (evalGoldenVector y) := by
  rw [PiLp.inner_apply]
  simp only [gdot, evalGolden_gadd, evalGolden_gmul,
    evalGoldenVector_apply, Fin.sum_univ_three,
    Real.inner_apply]
  ring

private def h3NormalCode (i : Fin 3) : Fin 3 → GoldenCode :=
  if i = 0 then
    ![(1, 0), (-1, 1), (0, -1)]
  else if i = 1 then
    ![(-1, 0), (0, 0), (0, 0)]
  else
    ![(1, 1), (0, -1), (1, 0)]

private def h3ReflectedCode
    (i : Fin 3) (x : Fin 3 → GoldenCode) :
    Fin 3 → GoldenCode :=
  if i = 0 then
    let a := ghalf (gdot (h3NormalCode 0) x)
    fun k => gsub (x k) (gmul a (h3NormalCode 0 k))
  else if i = 1 then
    ![gneg (x 0), x 1, x 2]
  else
    let a :=
      ghalf (gmul (2, -1) (gdot (h3NormalCode 2) x))
    fun k => gsub (x k) (gmul a (h3NormalCode 2 k))

private theorem h3ReflectedCode_icosa :
    ∀ i : Fin 3, ∀ p : IcosaLabel,
      ∃ q : IcosaLabel,
        icosaCode q = h3ReflectedCode i (icosaCode p) := by
  decide

private theorem h3ReflectedCode_dodeca :
    ∀ i : Fin 3, ∀ p : DodecaLabel,
      ∃ q : DodecaLabel,
        dodecaCode q = h3ReflectedCode i (dodecaCode p) := by
  decide

private theorem h3HalfZero_icosa_even :
    ∀ p : IcosaLabel,
      (gdot (h3NormalCode 0) (icosaCode p)).1 % 2 = 0 ∧
      (gdot (h3NormalCode 0) (icosaCode p)).2 % 2 = 0 := by
  decide

private theorem h3HalfTwo_icosa_even :
    ∀ p : IcosaLabel,
      (gmul (2, -1)
          (gdot (h3NormalCode 2) (icosaCode p))).1 % 2 = 0 ∧
      (gmul (2, -1)
          (gdot (h3NormalCode 2) (icosaCode p))).2 % 2 = 0 := by
  decide

private theorem h3HalfZero_dodeca_even :
    ∀ p : DodecaLabel,
      (gdot (h3NormalCode 0) (dodecaCode p)).1 % 2 = 0 ∧
      (gdot (h3NormalCode 0) (dodecaCode p)).2 % 2 = 0 := by
  decide

private theorem h3HalfTwo_dodeca_even :
    ∀ p : DodecaLabel,
      (gmul (2, -1)
          (gdot (h3NormalCode 2) (dodecaCode p))).1 % 2 = 0 ∧
      (gmul (2, -1)
          (gdot (h3NormalCode 2) (dodecaCode p))).2 % 2 = 0 := by
  decide

private noncomputable def reflectedIcosaLabel
    (i : Fin 3) (p : IcosaLabel) : IcosaLabel :=
  Classical.choose (h3ReflectedCode_icosa i p)

private noncomputable def reflectedDodecaLabel
    (i : Fin 3) (p : DodecaLabel) : DodecaLabel :=
  Classical.choose (h3ReflectedCode_dodeca i p)

@[simp]
private theorem reflectedIcosaLabel_code
    (i : Fin 3) (p : IcosaLabel) :
    icosaCode (reflectedIcosaLabel i p) =
      h3ReflectedCode i (icosaCode p) :=
  Classical.choose_spec (h3ReflectedCode_icosa i p)

@[simp]
private theorem reflectedDodecaLabel_code
    (i : Fin 3) (p : DodecaLabel) :
    dodecaCode (reflectedDodecaLabel i p) =
      h3ReflectedCode i (dodecaCode p) :=
  Classical.choose_spec (h3ReflectedCode_dodeca i p)

noncomputable def h3WallNormal (i : Fin 3) : E 3 :=
  evalGoldenVector (h3NormalCode i)

@[simp]
theorem h3WallNormal_apply (i k : Fin 3) :
    h3WallNormal i k =
      ![![1, Real.goldenRatio - 1, -Real.goldenRatio],
        ![-1, 0, 0],
        ![Real.goldenRatio + 1, -Real.goldenRatio, 1]] i k := by
  fin_cases i <;> fin_cases k <;>
    norm_num [h3WallNormal, h3NormalCode, evalGoldenVector,
      evalGolden] <;>
    ring

@[simp]
theorem h3WallNormal_norm_sq (i : Fin 3) :
    ‖h3WallNormal i‖ ^ 2 =
      ![4, 1, 4 * (Real.goldenRatio + 1)] i := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  fin_cases i <;>
    norm_num [h3WallNormal_apply, Fin.sum_univ_three] <;>
    nlinarith [Real.goldenRatio_sq]

noncomputable def h3WallReflection (i : Fin 3) :
    E 3 ≃ₗᵢ[ℝ] E 3 :=
  ((ℝ ∙ h3WallNormal i)ᗮ).reflection

private noncomputable def h3ReflectedPoint
    (i : Fin 3) (x : E 3) (k : Fin 3) : ℝ :=
  if i = 0 then
    let a := inner ℝ (h3WallNormal 0) x / 2
    x k - a * h3WallNormal 0 k
  else if i = 1 then
    ![-x 0, x 1, x 2] k
  else
    let a :=
      ((2 - Real.goldenRatio) / 2) *
        inner ℝ (h3WallNormal 2) x
    x k - a * h3WallNormal 2 k

private theorem h3WallReflection_apply
    (i : Fin 3) (x : E 3) (k : Fin 3) :
    h3WallReflection i x k =
      h3ReflectedPoint i x k := by
  rw [h3WallReflection, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [h3WallNormal_norm_sq]
  fin_cases i <;> fin_cases k
  all_goals
    simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two]
  all_goals
    norm_num [h3ReflectedPoint, PiLp.inner_apply,
      h3WallNormal_apply, Fin.sum_univ_three] <;>
    field_simp [show Real.goldenRatio + 1 ≠ 0 by
      linarith [Real.goldenRatio_pos]]
  all_goals golden_ring

private theorem h3ReflectedPoint_evalGoldenVector
    (i k : Fin 3) (x : Fin 3 → GoldenCode)
    (hzero0 : (gdot (h3NormalCode 0) x).1 % 2 = 0)
    (hzero1 : (gdot (h3NormalCode 0) x).2 % 2 = 0)
    (htwo0 :
      (gmul (2, -1) (gdot (h3NormalCode 2) x)).1 % 2 = 0)
    (htwo1 :
      (gmul (2, -1) (gdot (h3NormalCode 2) x)).2 % 2 = 0) :
    h3ReflectedPoint i (evalGoldenVector x) k =
      evalGolden (h3ReflectedCode i x k) := by
  have hhalfZero :
      evalGolden (ghalf (gdot (h3NormalCode 0) x)) =
        evalGolden (gdot (h3NormalCode 0) x) / 2 :=
    evalGolden_ghalf_of_emod_eq_zero _ hzero0 hzero1
  have hhalfTwo :
      evalGolden
          (ghalf
            (gmul (2, -1)
              (gdot (h3NormalCode 2) x))) =
        evalGolden
            (gmul (2, -1)
              (gdot (h3NormalCode 2) x)) / 2 :=
    evalGolden_ghalf_of_emod_eq_zero _ htwo0 htwo1
  fin_cases i
  · simp only [fin3_mk_zero]
    simp [h3ReflectedPoint, h3ReflectedCode,
      h3WallNormal, hhalfZero, evalGolden_gdot]
  · simp only [fin3_mk_one]
    fin_cases k
    all_goals
      simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two]
    all_goals
      simp [h3ReflectedPoint, h3ReflectedCode]
  · simp only [fin3_mk_two]
    simp [h3ReflectedPoint, h3ReflectedCode,
      h3WallNormal, hhalfTwo, evalGolden_gdot]
    norm_num [evalGolden]
    left
    ring

private theorem h3WallReflection_icosaVertex_apply
    (i : Fin 3) (p : IcosaLabel) (k : Fin 3) :
    h3WallReflection i (icosaVertex p) k =
      evalGolden (h3ReflectedCode i (icosaCode p) k) := by
  rw [h3WallReflection_apply]
  change
    h3ReflectedPoint i
        (evalGoldenVector (icosaCode p)) k =
      _
  exact
    h3ReflectedPoint_evalGoldenVector i k (icosaCode p)
      (h3HalfZero_icosa_even p).1
      (h3HalfZero_icosa_even p).2
      (h3HalfTwo_icosa_even p).1
      (h3HalfTwo_icosa_even p).2

private theorem h3WallReflection_dodecaVertex_apply
    (i : Fin 3) (p : DodecaLabel) (k : Fin 3) :
    h3WallReflection i (dodecaVertex p) k =
      evalGolden (h3ReflectedCode i (dodecaCode p) k) := by
  rw [h3WallReflection_apply]
  change
    h3ReflectedPoint i
        (evalGoldenVector (dodecaCode p)) k =
      _
  exact
    h3ReflectedPoint_evalGoldenVector i k (dodecaCode p)
      (h3HalfZero_dodeca_even p).1
      (h3HalfZero_dodeca_even p).2
      (h3HalfTwo_dodeca_even p).1
      (h3HalfTwo_dodeca_even p).2

@[simp]
private theorem h3WallReflection_icosaVertex
    (i : Fin 3) (p : IcosaLabel) :
    h3WallReflection i (icosaVertex p) =
      icosaVertex (reflectedIcosaLabel i p) := by
  ext k
  rw [h3WallReflection_icosaVertex_apply,
    icosaVertex_apply, reflectedIcosaLabel_code]

@[simp]
private theorem h3WallReflection_dodecaVertex
    (i : Fin 3) (p : DodecaLabel) :
    h3WallReflection i (dodecaVertex p) =
      dodecaVertex (reflectedDodecaLabel i p) := by
  ext k
  rw [h3WallReflection_dodecaVertex_apply,
    dodecaVertex_apply, reflectedDodecaLabel_code]

private theorem h3WallReflection_image_icosaVertices
    (i : Fin 3) :
    h3WallReflection i '' (icosaVertices : Set (E 3)) =
      (icosaVertices : Set (E 3)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, hx, rfl⟩
    rw [coe_icosaVertices] at hx
    rcases hx with ⟨p, rfl⟩
    rw [h3WallReflection_icosaVertex]
    simp
  · intro x hx
    have himage :
        h3WallReflection i x ∈ (icosaVertices : Set (E 3)) := by
      rw [coe_icosaVertices] at hx
      rcases hx with ⟨p, rfl⟩
      rw [h3WallReflection_icosaVertex]
      simp
    refine ⟨h3WallReflection i x, himage, ?_⟩
    exact Submodule.reflection_reflection _ x

private theorem h3WallReflection_image_dodecaVertices
    (i : Fin 3) :
    h3WallReflection i '' (dodecaVertices : Set (E 3)) =
      (dodecaVertices : Set (E 3)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, hx, rfl⟩
    rw [coe_dodecaVertices] at hx
    rcases hx with ⟨p, rfl⟩
    rw [h3WallReflection_dodecaVertex]
    simp
  · intro x hx
    have himage :
        h3WallReflection i x ∈ (dodecaVertices : Set (E 3)) := by
      rw [coe_dodecaVertices] at hx
      rcases hx with ⟨p, rfl⟩
      rw [h3WallReflection_dodecaVertex]
      simp
    refine ⟨h3WallReflection i x, himage, ?_⟩
    exact Submodule.reflection_reflection _ x

private theorem h3WallReflection_icosa_isSymmetry (i : Fin 3) :
    icosahedron.isSymmetry
      (h3WallReflection i).toAffineIsometryEquiv := by
  apply isSymmetry_of_image_vertices
  simpa only [icosahedron_vertices] using
    h3WallReflection_image_icosaVertices i

private theorem h3WallReflection_dodeca_isSymmetry (i : Fin 3) :
    dodecahedron.isSymmetry
      (h3WallReflection i).toAffineIsometryEquiv := by
  apply isSymmetry_of_image_vertices
  simpa only [dodecahedron_vertices] using
    h3WallReflection_image_dodecaVertices i

noncomputable def icosaNormal (i : Fin 3) : E 3 :=
  if i = 2 then (3 : ℝ)⁻¹ • h3WallNormal 2
  else h3WallNormal i

@[simp]
theorem icosaNormal_norm_sq (i : Fin 3) :
    ‖icosaNormal i‖ ^ 2 =
      ![4, 1, 4 * (Real.goldenRatio + 1) / 9] i := by
  fin_cases i
  · simp only [fin3_mk_zero]
    simp [icosaNormal, h3WallNormal_norm_sq]
  · simp only [fin3_mk_one]
    simp [icosaNormal, h3WallNormal_norm_sq]
  · simp only [fin3_mk_two]
    calc
      ‖icosaNormal 2‖ ^ 2 =
          ((3 : ℝ)⁻¹) ^ 2 *
            ‖h3WallNormal 2‖ ^ 2 := by
        rw [show
          icosaNormal 2 =
              (3 : ℝ)⁻¹ • h3WallNormal 2 by
            simp [icosaNormal],
          norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3⁻¹),
          mul_pow]
      _ = 4 * (Real.goldenRatio + 1) / 9 := by
        rw [h3WallNormal_norm_sq]
        norm_num
        ring

theorem icosaNormal_ne_zero (i : Fin 3) :
    icosaNormal i ≠ 0 := by
  intro hzero
  have hsquare := icosaNormal_norm_sq i
  rw [hzero, norm_zero, zero_pow (by norm_num)] at hsquare
  fin_cases i
  · simp only [fin3_mk_zero] at hsquare
    norm_num at hsquare
  · simp only [fin3_mk_one] at hsquare
    norm_num at hsquare
  · simp only [fin3_mk_two] at hsquare
    norm_num at hsquare
    nlinarith [Real.goldenRatio_pos]

theorem icosa_radialCoroot_eq_inner
    (i : Fin 3) (x : E 3) :
    radialCoroot icosahedron icosahedron_isFullDim
        icosaBaseFlag i x =
      (2 / ‖icosaNormal i‖ ^ 2) *
        inner ℝ (icosaNormal i) x := by
  let B :=
    fullRadialCentroidBasis icosahedron
      icosahedron_isFullDim icosaBaseFlag
  let f : Module.Dual ℝ (E 3) :=
    radialCoroot icosahedron icosahedron_isFullDim
      icosaBaseFlag i
  let g : Module.Dual ℝ (E 3) :=
    (2 / ‖icosaNormal i‖ ^ 2) •
      (innerₗ (E 3)) (icosaNormal i)
  have hfg : f = g := by
    apply B.ext
    intro j
    have hf :
        f (B j) = if j = i then -1 else 0 := by
      by_cases hji : j = i
      · subst j
        simpa [f, B] using
          radialCoroot_basis_self icosahedron
            icosahedron_isFullDim icosaBaseFlag i
      · simp only [f, B, radialCoroot, LinearMap.neg_apply,
          Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply]
        simp [hji]
    have hB :
        B j = icosaExplicitCentroid j := by
      dsimp [B]
      rw [fullRadialCentroidBasis_apply,
        icosahedron_vertexCentroid, sub_zero,
        icosaBaseFlag_centroid]
    rw [hf, hB]
    simp only [g, LinearMap.smul_apply, smul_eq_mul,
      innerₗ_apply_apply]
    rw [icosaNormal_norm_sq]
    fin_cases i <;> fin_cases j
    all_goals
      simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two]
    all_goals
      norm_num [PiLp.inner_apply, icosaNormal,
        h3WallNormal_apply, icosaExplicitCentroid_apply,
        Fin.sum_univ_three] <;>
      field_simp [Real.goldenRatio_ne_zero]
    all_goals golden_ring
  exact DFunLike.congr_fun hfg x

private noncomputable def icosaGenerator (i : Fin 3) :
    Symmetry icosahedron :=
  ⟨(h3WallReflection i).toAffineIsometryEquiv,
    h3WallReflection_icosa_isSymmetry i⟩

private theorem icosaGenerator_centered_apply
    (i : Fin 3) (x : E 3) :
    (icosaGenerator i).1 x - vertexCentroid icosahedron =
      (x - vertexCentroid icosahedron) -
        radialCoroot icosahedron icosahedron_isFullDim
          icosaBaseFlag i (x - vertexCentroid icosahedron) •
            icosaNormal i := by
  rw [icosahedron_vertexCentroid, sub_zero, sub_zero,
    icosaGenerator, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    icosa_radialCoroot_eq_inner]
  rw [icosaNormal_norm_sq]
  ext k
  rw [h3WallReflection_apply]
  fin_cases i <;> fin_cases k
  all_goals
    simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two]
  all_goals
    norm_num [h3ReflectedPoint, icosaNormal_norm_sq,
      icosaNormal, h3WallNormal_apply, PiLp.inner_apply,
      Fin.sum_univ_three] <;>
    field_simp [Real.goldenRatio_ne_zero,
      show Real.goldenRatio + 1 ≠ 0 by
        linarith [Real.goldenRatio_pos]]
  all_goals golden_ring

noncomputable def icosaReflectionCertificate :
    FlagReflectionCertificate icosahedron
      icosahedron_isFullDim icosaBaseFlag where
  generator := icosaGenerator
  normal := icosaNormal
  normal_ne := icosaNormal_ne_zero
  centered_apply := icosaGenerator_centered_apply
  coroot_apply := icosa_radialCoroot_eq_inner

theorem icosahedron_isRegular :
    icosahedron.IsRegular :=
  isRegular_of_flagReflectionCertificate
    icosahedron icosahedron_isFullDim (by norm_num)
    icosaBaseFlag icosaReflectionCertificate

noncomputable def regularIcosahedron :
    regularPolytopes 3 :=
  ⟨icosahedron, icosahedron_isRegular⟩

private def reverseRank (i : Fin 3) : Fin 3 :=
  ![2, 1, 0] i

noncomputable def dodecaNormal (i : Fin 3) : E 3 :=
  if i = 0 then
    (2 - Real.goldenRatio) • h3WallNormal 2
  else if i = 1 then h3WallNormal 1
  else
    ((Real.goldenRatio + 2) / 5) • h3WallNormal 0

@[simp]
theorem dodecaNormal_norm_sq (i : Fin 3) :
    ‖dodecaNormal i‖ ^ 2 =
      ![4 * (2 - Real.goldenRatio),
        1,
        4 * (Real.goldenRatio + 2) ^ 2 / 25] i := by
  fin_cases i
  · simp only [fin3_mk_zero]
    calc
      ‖dodecaNormal 0‖ ^ 2 =
          (2 - Real.goldenRatio) ^ 2 *
            ‖h3WallNormal 2‖ ^ 2 := by
        rw [show
          dodecaNormal 0 =
              (2 - Real.goldenRatio) • h3WallNormal 2 by
            simp [dodecaNormal],
          norm_smul, Real.norm_eq_abs,
          abs_of_pos
            (sub_pos.mpr Real.goldenRatio_lt_two),
          mul_pow]
      _ = 4 * (2 - Real.goldenRatio) := by
        rw [h3WallNormal_norm_sq]
        norm_num
        golden_ring
  · simp only [fin3_mk_one]
    simp [dodecaNormal, h3WallNormal_norm_sq]
  · simp only [fin3_mk_two]
    calc
      ‖dodecaNormal 2‖ ^ 2 =
          ((Real.goldenRatio + 2) / 5) ^ 2 *
            ‖h3WallNormal 0‖ ^ 2 := by
        rw [show
          dodecaNormal 2 =
              ((Real.goldenRatio + 2) / 5) •
                h3WallNormal 0 by
            simp [dodecaNormal],
          norm_smul, Real.norm_eq_abs,
          abs_of_pos (by
            linarith [Real.goldenRatio_pos] :
              0 < (Real.goldenRatio + 2) / 5),
          mul_pow]
      _ = 4 * (Real.goldenRatio + 2) ^ 2 / 25 := by
        rw [h3WallNormal_norm_sq]
        norm_num
        ring

theorem dodecaNormal_ne_zero (i : Fin 3) :
    dodecaNormal i ≠ 0 := by
  intro hzero
  have hsquare := dodecaNormal_norm_sq i
  rw [hzero, norm_zero, zero_pow (by norm_num)] at hsquare
  fin_cases i
  · simp only [fin3_mk_zero] at hsquare
    norm_num at hsquare
    nlinarith [Real.goldenRatio_lt_two]
  · simp only [fin3_mk_one] at hsquare
    norm_num at hsquare
  · simp only [fin3_mk_two] at hsquare
    norm_num at hsquare
    nlinarith [Real.goldenRatio_pos]

theorem dodeca_radialCoroot_eq_inner
    (i : Fin 3) (x : E 3) :
    radialCoroot dodecahedron dodecahedron_isFullDim
        dodecaBaseFlag i x =
      (2 / ‖dodecaNormal i‖ ^ 2) *
        inner ℝ (dodecaNormal i) x := by
  let B :=
    fullRadialCentroidBasis dodecahedron
      dodecahedron_isFullDim dodecaBaseFlag
  let f : Module.Dual ℝ (E 3) :=
    radialCoroot dodecahedron dodecahedron_isFullDim
      dodecaBaseFlag i
  let g : Module.Dual ℝ (E 3) :=
    (2 / ‖dodecaNormal i‖ ^ 2) •
      (innerₗ (E 3)) (dodecaNormal i)
  have hfg : f = g := by
    apply B.ext
    intro j
    have hf :
        f (B j) = if j = i then -1 else 0 := by
      by_cases hji : j = i
      · subst j
        simpa [f, B] using
          radialCoroot_basis_self dodecahedron
            dodecahedron_isFullDim dodecaBaseFlag i
      · simp only [f, B, radialCoroot, LinearMap.neg_apply,
          Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply]
        simp [hji]
    have hB :
        B j = dodecaExplicitCentroid j := by
      dsimp [B]
      rw [fullRadialCentroidBasis_apply,
        dodecahedron_vertexCentroid, sub_zero,
        dodecaBaseFlag_centroid]
    rw [hf, hB]
    simp only [g, LinearMap.smul_apply, smul_eq_mul,
      innerₗ_apply_apply]
    rw [dodecaNormal_norm_sq]
    fin_cases i <;> fin_cases j
    all_goals
      simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two]
    all_goals
      norm_num [PiLp.inner_apply, dodecaNormal,
        h3WallNormal_apply, dodecaExplicitCentroid_apply,
        Fin.sum_univ_three] <;>
      field_simp [Real.goldenRatio_ne_zero,
        show 2 - Real.goldenRatio ≠ 0 by
          linarith [Real.goldenRatio_lt_two],
        show Real.goldenRatio + 2 ≠ 0 by
          linarith [Real.goldenRatio_pos],
        show (3 : ℝ) - Real.sqrt 5 ≠ 0 by
          linarith [sqrt_five_lt_three]]
    all_goals try golden_ring
    all_goals
      have hne :
          (2 : ℝ) ^ 2 - (1 + Real.sqrt 5) ≠ 0 := by
        norm_num
        linarith [sqrt_five_lt_three]
      field_simp [hne]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  exact DFunLike.congr_fun hfg x

private noncomputable def dodecaGenerator (i : Fin 3) :
    Symmetry dodecahedron :=
  ⟨(h3WallReflection (reverseRank i)).toAffineIsometryEquiv,
    h3WallReflection_dodeca_isSymmetry (reverseRank i)⟩

private theorem dodecaGenerator_centered_apply
    (i : Fin 3) (x : E 3) :
    (dodecaGenerator i).1 x - vertexCentroid dodecahedron =
      (x - vertexCentroid dodecahedron) -
        radialCoroot dodecahedron dodecahedron_isFullDim
          dodecaBaseFlag i (x - vertexCentroid dodecahedron) •
            dodecaNormal i := by
  rw [dodecahedron_vertexCentroid, sub_zero, sub_zero,
    dodecaGenerator, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    dodeca_radialCoroot_eq_inner]
  rw [dodecaNormal_norm_sq]
  ext k
  rw [h3WallReflection_apply]
  fin_cases i <;> fin_cases k
  all_goals
    simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two]
  all_goals
    norm_num [reverseRank, h3ReflectedPoint,
      dodecaNormal_norm_sq, dodecaNormal,
      h3WallNormal_apply, PiLp.inner_apply,
      Fin.sum_univ_three] <;>
    field_simp [Real.goldenRatio_ne_zero,
      show Real.goldenRatio + 1 ≠ 0 by
        linarith [Real.goldenRatio_pos],
      show 2 - Real.goldenRatio ≠ 0 by
        linarith [Real.goldenRatio_lt_two],
      show Real.goldenRatio + 2 ≠ 0 by
        linarith [Real.goldenRatio_pos]]
  all_goals golden_ring

noncomputable def dodecaReflectionCertificate :
    FlagReflectionCertificate dodecahedron
      dodecahedron_isFullDim dodecaBaseFlag where
  generator := dodecaGenerator
  normal := dodecaNormal
  normal_ne := dodecaNormal_ne_zero
  centered_apply := dodecaGenerator_centered_apply
  coroot_apply := dodeca_radialCoroot_eq_inner

theorem dodecahedron_isRegular :
    dodecahedron.IsRegular :=
  isRegular_of_flagReflectionCertificate
    dodecahedron dodecahedron_isFullDim (by norm_num)
    dodecaBaseFlag dodecaReflectionCertificate

noncomputable def regularDodecahedron :
    regularPolytopes 3 :=
  ⟨dodecahedron, dodecahedron_isRegular⟩

end Submission.H3Regular
