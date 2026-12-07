import Submission.H3Models
import Submission.FaceLattice
import Submission.PanelExistence

namespace Submission.H3Flags

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

open LeanEval.Geometry.PlatonicClassification
open Submission.FaceLattice
open Submission.FlagInvariants
open Submission.H3Models
open Submission.MaximizerFaces
open Submission.PanelExistence
open Submission.PolytopeFaces

attribute [local simp] Fin.ext_iff
attribute [local simp] Fin.sum_univ_succ
attribute [local simp] Matrix.cons_val_two
attribute [local simp] icosaVertex_norm_sq dodecaVertex_norm_sq

private theorem sqrt_five_eq_two_goldenRatio_sub_one :
    Real.sqrt 5 = 2 * Real.goldenRatio - 1 := by
  change Real.sqrt 5 =
    2 * ((1 + Real.sqrt 5) / 2) - 1
  ring

macro "golden_sq" : tactic =>
  `(tactic| first
    | (rw [sqrt_five_eq_two_goldenRatio_sub_one] at * <;>
        nlinarith [Real.goldenRatio_sq])
    | nlinarith [Real.goldenRatio_sq])

macro "golden_pos" : tactic =>
  `(tactic| first
    | (rw [sqrt_five_eq_two_goldenRatio_sub_one] at * <;>
        nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos])
    | nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos])

macro "golden_one" : tactic =>
  `(tactic| first
    | (rw [sqrt_five_eq_two_goldenRatio_sub_one] at * <;>
        nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio])
    | nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio])

macro "golden_bounds" : tactic =>
  `(tactic| first
    | (rw [sqrt_five_eq_two_goldenRatio_sub_one] at * <;>
        nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio,
          Real.goldenRatio_lt_two])
    | nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio,
        Real.goldenRatio_lt_two])

noncomputable def vectorObjective (v : E 3) :
    StrongDual ℝ (E 3) :=
  innerSL ℝ v

@[simp]
theorem vectorObjective_apply (v x : E 3) :
    vectorObjective v x =
      v 0 * x 0 +
        v (Fin.succ 0) * x (Fin.succ 0) +
          v (Fin.succ (Fin.succ 0)) *
            x (Fin.succ (Fin.succ 0)) := by
  rw [vectorObjective, innerSL_apply_apply, PiLp.inner_apply]
  simp [RCLike.inner_apply, mul_comm, add_assoc]

private noncomputable def iv : E 3 :=
  icosaVertex (0, (true, true))

private noncomputable def iw : E 3 :=
  icosaVertex (2, (true, true))

private noncomputable def iu : E 3 :=
  icosaVertex (2, (false, true))

private noncomputable def iz : E 3 :=
  icosaVertex (1, (true, true))

noncomputable def icosaFlagObjective (k : Fin 3) :
    StrongDual ℝ (E 3) :=
  if k = 0 then vectorObjective iv
  else if k = 1 then vectorObjective (iv + iw)
  else vectorObjective (iv + iw + iu)

private theorem iv_mem_vertices :
    iv ∈ icosahedron.vertices := by simp [iv]

private theorem iw_mem_vertices :
    iw ∈ icosahedron.vertices := by simp [iw]

private theorem iu_mem_vertices :
    iu ∈ icosahedron.vertices := by simp [iu]

private theorem icosaFlagObjective_iw_eq_base :
    icosaFlagObjective 1 iw = icosaFlagObjective 1 iv := by
  norm_num [icosaFlagObjective, iv, iw,
    icosaVertex, evalGoldenVector, icosaCode, evalGolden, signCode,
    PiLp.inner_apply]
  golden_sq

private theorem icosaFlagObjective_iu_eq_base :
    icosaFlagObjective 2 iu = icosaFlagObjective 2 iv := by
  norm_num [icosaFlagObjective, iv, iw, iu,
    icosaVertex, evalGoldenVector, icosaCode, evalGolden, signCode,
    PiLp.inner_apply]
  golden_sq

private theorem icosa_vertex_le_base
    (k : Fin 3) (x : E 3) (hx : x ∈ icosahedron.vertices) :
    icosaFlagObjective k x ≤ icosaFlagObjective k iv := by
  rw [icosahedron_vertices, mem_icosaVertices_iff] at hx
  rcases hx with ⟨⟨i, ⟨a, b⟩⟩, rfl⟩
  fin_cases k <;> fin_cases i <;> cases a <;> cases b <;>
    norm_num [icosaFlagObjective, iv, iw, iu,
      icosaVertex, evalGoldenVector, icosaCode, evalGolden, signCode,
      PiLp.inner_apply] <;>
    golden_one

noncomputable def icosaBaseFace (k : Fin 3) : Set (E 3) :=
  maximizerFace icosahedron (icosaFlagObjective k)

theorem icosaBaseFace_isFace (k : Fin 3) :
    icosahedron.IsFace (icosaBaseFace k) :=
  maximizerFace_isFace icosahedron (icosaFlagObjective k)
    iv_mem_vertices (icosa_vertex_le_base k)

private theorem icosa_objective_eq_next_of_eq
    {k : Fin 2} {x : E 3} (hx : x ∈ icosahedron.vertices)
    (heq :
      icosaFlagObjective k.castSucc x =
        icosaFlagObjective k.castSucc iv) :
    icosaFlagObjective k.succ x =
      icosaFlagObjective k.succ iv := by
  rw [icosahedron_vertices, mem_icosaVertices_iff] at hx
  rcases hx with ⟨⟨i, ⟨a, b⟩⟩, rfl⟩
  fin_cases k <;> fin_cases i <;> cases a <;> cases b
  all_goals
    norm_num [icosaFlagObjective, iv, iw, iu,
      icosaVertex, evalGoldenVector, icosaCode, evalGolden, signCode,
      PiLp.inner_apply] at heq
  all_goals
    norm_num [icosaFlagObjective, iv, iw, iu,
      icosaVertex, evalGoldenVector, icosaCode, evalGolden, signCode,
      PiLp.inner_apply]
  all_goals golden_one

private theorem icosaBaseFace_subset_succ (k : Fin 2) :
    icosaBaseFace k.castSucc ⊆ icosaBaseFace k.succ := by
  rw [icosaBaseFace, icosaBaseFace,
    maximizerFace_eq_convexHull_filter icosahedron
      (icosaFlagObjective k.castSucc) iv_mem_vertices
      (icosa_vertex_le_base k.castSucc),
    maximizerFace_eq_convexHull_filter icosahedron
      (icosaFlagObjective k.succ) iv_mem_vertices
      (icosa_vertex_le_base k.succ)]
  apply convexHull_mono
  intro x hx
  simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, icosa_objective_eq_next_of_eq hx.1 hx.2⟩

private theorem icosaBaseFace_ssubset_succ (k : Fin 2) :
    icosaBaseFace k.castSucc ⊂ icosaBaseFace k.succ := by
  refine ⟨icosaBaseFace_subset_succ k, ?_⟩
  intro hreverse
  fin_cases k
  · have hw :
        iw ∈ icosaBaseFace 1 :=
      vertex_mem_maximizerFace icosahedron
        (icosaFlagObjective 1) iw_mem_vertices
        (by
          intro x hx
          rw [icosaFlagObjective_iw_eq_base]
          exact icosa_vertex_le_base 1 x hx)
    have hbad := hreverse hw
    have hle := hbad.2 iv
      (subset_convexHull ℝ
        (icosahedron.vertices : Set (E 3)) iv_mem_vertices)
    have hivnorm :
        ‖iv‖ ^ 2 = Real.goldenRatio + 2 := by
      simp [iv]
    norm_num [icosaFlagObjective, iv, iw, iu,
      icosaVertex, evalGoldenVector, icosaCode, evalGolden, signCode,
      PiLp.inner_apply] at hle hivnorm
    golden_one
  · have hu :
        iu ∈ icosaBaseFace 2 :=
      vertex_mem_maximizerFace icosahedron
        (icosaFlagObjective 2) iu_mem_vertices
        (by
          intro x hx
          rw [icosaFlagObjective_iu_eq_base]
          exact icosa_vertex_le_base 2 x hx)
    have hbad := hreverse hu
    have hle := hbad.2 iv
      (subset_convexHull ℝ
        (icosahedron.vertices : Set (E 3)) iv_mem_vertices)
    have hivnorm :
        ‖iv‖ ^ 2 = Real.goldenRatio + 2 := by
      simp [iv]
    norm_num [icosaFlagObjective, iv, iw, iu,
      icosaVertex, evalGoldenVector, icosaCode, evalGolden, signCode,
      PiLp.inner_apply] at hle hivnorm
    golden_one

private theorem neg_iv_mem_vertices :
    -iv ∈ icosahedron.vertices := by
  rw [icosahedron_vertices, mem_icosaVertices_iff]
  refine ⟨(0, (false, false)), ?_⟩
  ext j
  fin_cases j <;>
    norm_num [iv, icosaVertex, evalGoldenVector, icosaCode,
      evalGolden, signCode]

private theorem icosaBaseFace_two_ssubset_toSet :
    icosaBaseFace 2 ⊂ icosahedron.toSet := by
  refine ⟨(icosaBaseFace_isFace 2).1.subset, ?_⟩
  intro hreverse
  have hneg : -iv ∈ icosaBaseFace 2 :=
    hreverse
      (subset_convexHull ℝ
        (icosahedron.vertices : Set (E 3)) neg_iv_mem_vertices)
  have hle := hneg.2 iv
    (subset_convexHull ℝ
      (icosahedron.vertices : Set (E 3)) iv_mem_vertices)
  have hivnorm :
      ‖iv‖ ^ 2 = Real.goldenRatio + 2 := by
    simp [iv]
  norm_num [icosaFlagObjective, iv, iw, iu,
    icosaVertex, evalGoldenVector, icosaCode, evalGolden, signCode,
    PiLp.inner_apply] at hle hivnorm
  golden_pos

private theorem icosaBaseFace_zero_eq_singleton :
    icosaBaseFace 0 = {iv} := by
  rw [icosaBaseFace,
    maximizerFace_eq_convexHull_filter icosahedron
      (icosaFlagObjective 0) iv_mem_vertices
      (icosa_vertex_le_base 0)]
  have hfilter :
      icosahedron.vertices.filter
          (fun x => icosaFlagObjective 0 x =
            icosaFlagObjective 0 iv) = {iv} := by
    apply Finset.Subset.antisymm
    · intro x hx
      rw [Finset.mem_filter] at hx
      have hxmem := hx.1
      have heq := hx.2
      rw [icosahedron_vertices, mem_icosaVertices_iff] at hxmem
      rcases hxmem with ⟨⟨i, ⟨a, b⟩⟩, rfl⟩
      fin_cases i <;> cases a <;> cases b
      all_goals
        norm_num [icosaFlagObjective, iv,
          icosaVertex, evalGoldenVector, icosaCode, evalGolden,
          signCode, PiLp.inner_apply] at heq
      all_goals
        norm_num [icosaFlagObjective, iv,
          icosaVertex, evalGoldenVector, icosaCode, evalGolden,
          signCode, PiLp.inner_apply]
      all_goals golden_pos
    · intro x hx
      simp only [Finset.mem_singleton] at hx
      subst x
      rw [Finset.mem_filter]
      exact ⟨iv_mem_vertices, rfl⟩
  rw [hfilter]
  simp

theorem icosaBaseFace_dim_eq (k : Fin 3) :
    ConvexPolytope.faceDim (icosaBaseFace k) = k.val := by
  have h01 :=
    faceDim_lt_of_ssubset icosahedron
      (icosaBaseFace_isFace 0) (icosaBaseFace_isFace 1)
      (icosaBaseFace_ssubset_succ 0)
  have h12 :=
    faceDim_lt_of_ssubset icosahedron
      (icosaBaseFace_isFace 1) (icosaBaseFace_isFace 2)
      (icosaBaseFace_ssubset_succ 1)
  have h2top :=
    faceDim_lt_of_ssubset icosahedron
      (icosaBaseFace_isFace 2) (toSet_isFace icosahedron)
      icosaBaseFace_two_ssubset_toSet
  have hzero :
      ConvexPolytope.faceDim (icosaBaseFace 0) = 0 := by
    rw [icosaBaseFace_zero_eq_singleton]
    simp [ConvexPolytope.faceDim]
  have htop :
      ConvexPolytope.faceDim icosahedron.toSet = 3 :=
    icosahedron_isFullDim
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl
  · exact hzero
  · omega
  · omega

noncomputable def icosaBaseFlag : icosahedron.Flag where
  face := icosaBaseFace
  isFace := icosaBaseFace_isFace
  dim_eq := icosaBaseFace_dim_eq
  strict_mono i j hij := by
    fin_cases i <;> fin_cases j <;> norm_num at hij
    · exact icosaBaseFace_ssubset_succ 0
    · exact (icosaBaseFace_ssubset_succ 0).trans
        (icosaBaseFace_ssubset_succ 1)
    · exact icosaBaseFace_ssubset_succ 1

private theorem faceVertices_icosa_zero :
    faceVertices icosahedron (icosaBaseFace 0) = {iv} := by
  apply Finset.ext
  intro x
  rw [icosaBaseFace,
    mem_faceVertices_maximizerFace_iff icosahedron
    (icosaFlagObjective 0) iv_mem_vertices
    (icosa_vertex_le_base 0)]
  constructor
  · rintro ⟨hx, heq⟩
    rw [icosahedron_vertices, mem_icosaVertices_iff] at hx
    rcases hx with ⟨⟨i, ⟨a, b⟩⟩, rfl⟩
    fin_cases i <;> cases a <;> cases b
    all_goals
      norm_num [icosaFlagObjective, iv,
        icosaVertex, evalGoldenVector, icosaCode, evalGolden,
        signCode, PiLp.inner_apply] at heq
    all_goals
      norm_num [icosaFlagObjective, iv,
        icosaVertex, evalGoldenVector, icosaCode, evalGolden,
        signCode, PiLp.inner_apply]
    all_goals golden_pos
  · intro hx
    simp only [Finset.mem_singleton] at hx
    subst x
    exact ⟨iv_mem_vertices, rfl⟩

private theorem faceVertices_icosa_one :
    faceVertices icosahedron (icosaBaseFace 1) = {iv, iw} := by
  apply Finset.ext
  intro x
  rw [icosaBaseFace,
    mem_faceVertices_maximizerFace_iff icosahedron
    (icosaFlagObjective 1) iv_mem_vertices
    (icosa_vertex_le_base 1)]
  constructor
  · rintro ⟨hx, heq⟩
    rw [icosahedron_vertices, mem_icosaVertices_iff] at hx
    rcases hx with ⟨⟨i, ⟨a, b⟩⟩, rfl⟩
    fin_cases i <;> cases a <;> cases b
    all_goals
      norm_num [icosaFlagObjective, iv, iw,
        icosaVertex, evalGoldenVector, icosaCode, evalGolden,
        signCode, PiLp.inner_apply] at heq
    all_goals
      norm_num [icosaFlagObjective, iv, iw,
        icosaVertex, evalGoldenVector, icosaCode, evalGolden,
        signCode, PiLp.inner_apply]
    all_goals golden_one
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨iv_mem_vertices, rfl⟩
    · exact ⟨iw_mem_vertices, by
        norm_num [icosaFlagObjective, iv, iw,
          icosaVertex, evalGoldenVector, icosaCode, evalGolden,
          signCode, PiLp.inner_apply]
        golden_sq⟩

private theorem faceVertices_icosa_two :
    faceVertices icosahedron (icosaBaseFace 2) = {iv, iw, iu} := by
  apply Finset.ext
  intro x
  rw [icosaBaseFace,
    mem_faceVertices_maximizerFace_iff icosahedron
    (icosaFlagObjective 2) iv_mem_vertices
    (icosa_vertex_le_base 2)]
  constructor
  · rintro ⟨hx, heq⟩
    rw [icosahedron_vertices, mem_icosaVertices_iff] at hx
    rcases hx with ⟨⟨i, ⟨a, b⟩⟩, rfl⟩
    fin_cases i <;> cases a <;> cases b
    all_goals
      norm_num [icosaFlagObjective, iv, iw, iu,
        icosaVertex, evalGoldenVector, icosaCode, evalGolden,
        signCode, PiLp.inner_apply] at heq
    all_goals
      norm_num [icosaFlagObjective, iv, iw, iu,
        icosaVertex, evalGoldenVector, icosaCode, evalGolden,
        signCode, PiLp.inner_apply]
    all_goals golden_one
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    all_goals
      constructor
      · simp [iv, iw, iu]
      · norm_num [icosaFlagObjective, iv, iw, iu,
          icosaVertex, evalGoldenVector, icosaCode, evalGolden,
          signCode, PiLp.inner_apply] <;>
        golden_sq

noncomputable def icosaExplicitCentroid (k : Fin 3) : E 3 :=
  if k = 0 then iv
  else if k = 1 then (2 : ℝ)⁻¹ • (iv + iw)
  else (3 : ℝ)⁻¹ • (iv + iw + iu)

@[simp]
theorem icosaBaseFlag_centroid (k : Fin 3) :
    flagCentroid icosahedron icosaBaseFlag k =
      icosaExplicitCentroid k := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl
  · change faceCentroid icosahedron (icosaBaseFace 0) =
      icosaExplicitCentroid 0
    rw [faceCentroid, faceVertices_icosa_zero,
      Finset.centroid_singleton]
    simp [icosaExplicitCentroid]
  · change faceCentroid icosahedron (icosaBaseFace 1) =
      icosaExplicitCentroid 1
    rw [faceCentroid, faceVertices_icosa_one,
      Finset.centroid_pair]
    simp [icosaExplicitCentroid, iv, iw]
    module
  · change faceCentroid icosahedron (icosaBaseFace 2) =
      icosaExplicitCentroid 2
    rw [faceCentroid, faceVertices_icosa_two, Finset.centroid_def,
      Finset.affineCombination_eq_linear_combination
        ({iv, iw, iu} : Finset (E 3)) id
        (Finset.centroidWeights ℝ
          ({iv, iw, iu} : Finset (E 3)))
        (Finset.sum_centroidWeights_eq_one_of_nonempty
          ℝ ({iv, iw, iu} : Finset (E 3)) (by simp))]
    simp [icosaExplicitCentroid, iv, iw, iu]
    module

@[simp]
theorem icosaExplicitCentroid_apply (k j : Fin 3) :
    icosaExplicitCentroid k j =
      ![![0, 1, Real.goldenRatio],
        ![(2 : ℝ)⁻¹,
          (2 : ℝ)⁻¹ * (1 + Real.goldenRatio),
          (2 : ℝ)⁻¹ * Real.goldenRatio],
        ![0, (3 : ℝ)⁻¹ * (1 + 2 * Real.goldenRatio),
          (3 : ℝ)⁻¹ * Real.goldenRatio]] k j := by
  fin_cases k <;> fin_cases j <;>
    norm_num [icosaExplicitCentroid, iv, iw, iu,
      icosaVertex, evalGoldenVector, icosaCode, evalGolden,
      signCode] <;>
    ring

private def cubeLabel
    (a b c : Bool) : Fin 3 → Bool :=
  ![a, b, c]

private theorem eq_cubeLabel_of_apply (b : Fin 3 → Bool) :
    b = cubeLabel (b 0) (b 1) (b 2) := by
  funext i
  fin_cases i <;> simp [cubeLabel]

private noncomputable def dv : E 3 :=
  dodecaVertex (Sum.inr (0, (true, true)))

private noncomputable def dw : E 3 :=
  dodecaVertex (Sum.inl (cubeLabel true true true))

private noncomputable def du : E 3 :=
  dodecaVertex (Sum.inl (cubeLabel false true true))

noncomputable def dodecaFlagObjective (k : Fin 3) :
    StrongDual ℝ (E 3) :=
  if k = 0 then vectorObjective dv
  else if k = 1 then vectorObjective (dv + dw)
  else vectorObjective iv

private theorem dv_mem_vertices :
    dv ∈ dodecahedron.vertices := by simp [dv]

private theorem dw_mem_vertices :
    dw ∈ dodecahedron.vertices := by simp [dw]

private theorem du_mem_vertices :
    du ∈ dodecahedron.vertices := by simp [du]

private theorem dodecaFlagObjective_dw_eq_base :
    dodecaFlagObjective 1 dw = dodecaFlagObjective 1 dv := by
  norm_num [dodecaFlagObjective, dv, dw,
    cubeLabel, dodecaVertex, evalGoldenVector, dodecaCode,
    evalGolden, signCode, PiLp.inner_apply]
  golden_sq

private theorem dodecaFlagObjective_du_eq_base :
    dodecaFlagObjective 2 du = dodecaFlagObjective 2 dv := by
  norm_num [dodecaFlagObjective, dv, du, iv,
    cubeLabel, dodecaVertex, icosaVertex, evalGoldenVector,
    dodecaCode, icosaCode, evalGolden, signCode,
    PiLp.inner_apply]
  golden_sq

private theorem dodeca_vertex_le_base
    (k : Fin 3) (x : E 3) (hx : x ∈ dodecahedron.vertices) :
    dodecaFlagObjective k x ≤ dodecaFlagObjective k dv := by
  rw [dodecahedron_vertices, mem_dodecaVertices_iff] at hx
  rcases hx with ⟨p, rfl⟩
  rcases p with b | ⟨i, ⟨a, c⟩⟩
  · have hb := eq_cubeLabel_of_apply b
    fin_cases k <;>
      cases h0 : b 0 <;> cases h1 : b 1 <;>
      cases h2 : b 2
    all_goals simp only [h0, h1, h2] at hb
    all_goals subst b
    all_goals
      norm_num [dodecaFlagObjective, dv, dw, iv,
        cubeLabel, dodecaVertex, icosaVertex, evalGoldenVector,
        dodecaCode, icosaCode, evalGolden, signCode,
        PiLp.inner_apply]
    all_goals golden_bounds
  · fin_cases k <;> fin_cases i <;> cases a <;> cases c
    all_goals
      norm_num [dodecaFlagObjective, dv, dw, iv,
        cubeLabel, dodecaVertex, icosaVertex, evalGoldenVector,
        dodecaCode, icosaCode, evalGolden, signCode,
        PiLp.inner_apply]
    all_goals golden_bounds

noncomputable def dodecaBaseFace (k : Fin 3) : Set (E 3) :=
  maximizerFace dodecahedron (dodecaFlagObjective k)

theorem dodecaBaseFace_isFace (k : Fin 3) :
    dodecahedron.IsFace (dodecaBaseFace k) :=
  maximizerFace_isFace dodecahedron (dodecaFlagObjective k)
    dv_mem_vertices (dodeca_vertex_le_base k)

private theorem dodeca_objective_eq_next_of_eq
    {k : Fin 2} {x : E 3} (hx : x ∈ dodecahedron.vertices)
    (heq :
      dodecaFlagObjective k.castSucc x =
        dodecaFlagObjective k.castSucc dv) :
    dodecaFlagObjective k.succ x =
      dodecaFlagObjective k.succ dv := by
  rw [dodecahedron_vertices, mem_dodecaVertices_iff] at hx
  rcases hx with ⟨p, rfl⟩
  rcases p with b | ⟨i, ⟨a, c⟩⟩
  · have hb := eq_cubeLabel_of_apply b
    fin_cases k <;>
      cases h0 : b 0 <;> cases h1 : b 1 <;>
      cases h2 : b 2
    all_goals simp only [h0, h1, h2] at hb
    all_goals subst b
    all_goals
      norm_num [dodecaFlagObjective, dv, dw, iv,
        cubeLabel, dodecaVertex, icosaVertex, evalGoldenVector,
        dodecaCode, icosaCode, evalGolden, signCode,
        PiLp.inner_apply] at heq
    all_goals
      norm_num [dodecaFlagObjective, dv, dw, iv,
        cubeLabel, dodecaVertex, icosaVertex, evalGoldenVector,
        dodecaCode, icosaCode, evalGolden, signCode,
        PiLp.inner_apply]
    all_goals golden_bounds
  · fin_cases k <;> fin_cases i <;> cases a <;> cases c
    all_goals
      norm_num [dodecaFlagObjective, dv, dw, iv,
        cubeLabel, dodecaVertex, icosaVertex, evalGoldenVector,
        dodecaCode, icosaCode, evalGolden, signCode,
        PiLp.inner_apply] at heq
    all_goals
      norm_num [dodecaFlagObjective, dv, dw, iv,
        cubeLabel, dodecaVertex, icosaVertex, evalGoldenVector,
        dodecaCode, icosaCode, evalGolden, signCode,
        PiLp.inner_apply]
    all_goals
      first
      | golden_bounds
      | (rcases heq with heq | heq <;> golden_bounds)

private theorem dodecaBaseFace_subset_succ (k : Fin 2) :
    dodecaBaseFace k.castSucc ⊆ dodecaBaseFace k.succ := by
  rw [dodecaBaseFace, dodecaBaseFace,
    maximizerFace_eq_convexHull_filter dodecahedron
      (dodecaFlagObjective k.castSucc) dv_mem_vertices
      (dodeca_vertex_le_base k.castSucc),
    maximizerFace_eq_convexHull_filter dodecahedron
      (dodecaFlagObjective k.succ) dv_mem_vertices
      (dodeca_vertex_le_base k.succ)]
  apply convexHull_mono
  intro x hx
  simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, dodeca_objective_eq_next_of_eq hx.1 hx.2⟩

private theorem dodecaBaseFace_ssubset_succ (k : Fin 2) :
    dodecaBaseFace k.castSucc ⊂ dodecaBaseFace k.succ := by
  refine ⟨dodecaBaseFace_subset_succ k, ?_⟩
  intro hreverse
  fin_cases k
  · have hw :
        dw ∈ dodecaBaseFace 1 :=
      vertex_mem_maximizerFace dodecahedron
        (dodecaFlagObjective 1) dw_mem_vertices
        (by
          intro x hx
          rw [dodecaFlagObjective_dw_eq_base]
          exact dodeca_vertex_le_base 1 x hx)
    have hbad := hreverse hw
    have hle := hbad.2 dv
      (subset_convexHull ℝ
        (dodecahedron.vertices : Set (E 3)) dv_mem_vertices)
    have hdvnorm : ‖dv‖ ^ 2 = 3 := by
      simp [dv]
    norm_num [dodecaFlagObjective, dv, dw, iv,
      cubeLabel, dodecaVertex, icosaVertex, evalGoldenVector,
      dodecaCode, icosaCode, evalGolden, signCode,
      PiLp.inner_apply] at hle hdvnorm
    golden_one
  · have hu :
        du ∈ dodecaBaseFace 2 :=
      vertex_mem_maximizerFace dodecahedron
        (dodecaFlagObjective 2) du_mem_vertices
        (by
          intro x hx
          rw [dodecaFlagObjective_du_eq_base]
          exact dodeca_vertex_le_base 2 x hx)
    have hbad := hreverse hu
    have hle := hbad.2 dv
      (subset_convexHull ℝ
        (dodecahedron.vertices : Set (E 3)) dv_mem_vertices)
    have hdvnorm : ‖dv‖ ^ 2 = 3 := by
      simp [dv]
    norm_num [dodecaFlagObjective, dv, dw, du, iv,
      cubeLabel, dodecaVertex, icosaVertex, evalGoldenVector,
      dodecaCode, icosaCode, evalGolden, signCode,
      PiLp.inner_apply] at hle hdvnorm
    golden_one

private noncomputable def dOutside : E 3 :=
  dodecaVertex (Sum.inr (0, (false, false)))

private theorem dOutside_mem_vertices :
    dOutside ∈ dodecahedron.vertices := by simp [dOutside]

private theorem dodecaBaseFace_two_ssubset_toSet :
    dodecaBaseFace 2 ⊂ dodecahedron.toSet := by
  refine ⟨(dodecaBaseFace_isFace 2).1.subset, ?_⟩
  intro hreverse
  have hout : dOutside ∈ dodecaBaseFace 2 :=
    hreverse
      (subset_convexHull ℝ
        (dodecahedron.vertices : Set (E 3)) dOutside_mem_vertices)
  have hle := hout.2 dv
    (subset_convexHull ℝ
      (dodecahedron.vertices : Set (E 3)) dv_mem_vertices)
  norm_num [dodecaFlagObjective, dOutside, dv, iv,
    dodecaVertex, icosaVertex, evalGoldenVector, dodecaCode,
    icosaCode, evalGolden, signCode, PiLp.inner_apply] at hle
  golden_pos

private theorem dodecaBaseFace_zero_eq_singleton :
    dodecaBaseFace 0 = {dv} := by
  rw [dodecaBaseFace,
    maximizerFace_eq_convexHull_filter dodecahedron
      (dodecaFlagObjective 0) dv_mem_vertices
      (dodeca_vertex_le_base 0)]
  have hfilter :
      dodecahedron.vertices.filter
          (fun x => dodecaFlagObjective 0 x =
            dodecaFlagObjective 0 dv) = {dv} := by
    apply Finset.Subset.antisymm
    · intro x hx
      rw [Finset.mem_filter] at hx
      have hxmem := hx.1
      have heq := hx.2
      rw [dodecahedron_vertices, mem_dodecaVertices_iff] at hxmem
      rcases hxmem with ⟨p, rfl⟩
      rcases p with b | ⟨i, ⟨a, c⟩⟩
      · have hb := eq_cubeLabel_of_apply b
        cases h0 : b 0 <;> cases h1 : b 1 <;>
          cases h2 : b 2
        all_goals simp only [h0, h1, h2] at hb
        all_goals subst b
        all_goals
          norm_num [dodecaFlagObjective, dv,
            cubeLabel, dodecaVertex, evalGoldenVector, dodecaCode,
            evalGolden, signCode,
            PiLp.inner_apply] at heq
        all_goals
          norm_num [dodecaFlagObjective, dv,
            cubeLabel, dodecaVertex, evalGoldenVector, dodecaCode,
            evalGolden, signCode,
            PiLp.inner_apply]
        all_goals golden_one
      · fin_cases i <;> cases a <;> cases c
        all_goals
          norm_num [dodecaFlagObjective, dv,
            dodecaVertex, evalGoldenVector, dodecaCode,
            evalGolden, signCode, PiLp.inner_apply] at heq
        all_goals
          norm_num [dodecaFlagObjective, dv,
            dodecaVertex, evalGoldenVector, dodecaCode,
            evalGolden, signCode, PiLp.inner_apply]
        all_goals
          first
          | golden_one
          | (rcases heq with heq | heq <;> golden_one)
    · intro x hx
      simp only [Finset.mem_singleton] at hx
      subst x
      rw [Finset.mem_filter]
      exact ⟨dv_mem_vertices, rfl⟩
  rw [hfilter]
  simp

theorem dodecaBaseFace_dim_eq (k : Fin 3) :
    ConvexPolytope.faceDim (dodecaBaseFace k) = k.val := by
  have h01 :=
    faceDim_lt_of_ssubset dodecahedron
      (dodecaBaseFace_isFace 0) (dodecaBaseFace_isFace 1)
      (dodecaBaseFace_ssubset_succ 0)
  have h12 :=
    faceDim_lt_of_ssubset dodecahedron
      (dodecaBaseFace_isFace 1) (dodecaBaseFace_isFace 2)
      (dodecaBaseFace_ssubset_succ 1)
  have h2top :=
    faceDim_lt_of_ssubset dodecahedron
      (dodecaBaseFace_isFace 2) (toSet_isFace dodecahedron)
      dodecaBaseFace_two_ssubset_toSet
  have hzero :
      ConvexPolytope.faceDim (dodecaBaseFace 0) = 0 := by
    rw [dodecaBaseFace_zero_eq_singleton]
    simp [ConvexPolytope.faceDim]
  have htop :
      ConvexPolytope.faceDim dodecahedron.toSet = 3 :=
    dodecahedron_isFullDim
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl
  · exact hzero
  · omega
  · omega

noncomputable def dodecaBaseFlag : dodecahedron.Flag where
  face := dodecaBaseFace
  isFace := dodecaBaseFace_isFace
  dim_eq := dodecaBaseFace_dim_eq
  strict_mono i j hij := by
    fin_cases i <;> fin_cases j <;> norm_num at hij
    · exact dodecaBaseFace_ssubset_succ 0
    · exact (dodecaBaseFace_ssubset_succ 0).trans
        (dodecaBaseFace_ssubset_succ 1)
    · exact dodecaBaseFace_ssubset_succ 1

private noncomputable def d3 : E 3 :=
  dodecaVertex (Sum.inr (1, (true, true)))

private noncomputable def d4 : E 3 :=
  dodecaVertex (Sum.inr (1, (false, true)))

private theorem d3_mem_vertices :
    d3 ∈ dodecahedron.vertices := by simp [d3]

private theorem d4_mem_vertices :
    d4 ∈ dodecahedron.vertices := by simp [d4]

private theorem faceVertices_dodeca_zero :
    faceVertices dodecahedron (dodecaBaseFace 0) = {dv} := by
  apply Finset.ext
  intro x
  rw [dodecaBaseFace,
    mem_faceVertices_maximizerFace_iff dodecahedron
    (dodecaFlagObjective 0) dv_mem_vertices
    (dodeca_vertex_le_base 0)]
  constructor
  · rintro ⟨hx, heq⟩
    rw [dodecahedron_vertices, mem_dodecaVertices_iff] at hx
    rcases hx with ⟨p, rfl⟩
    rcases p with b | ⟨i, ⟨a, c⟩⟩
    · have hb := eq_cubeLabel_of_apply b
      cases h0 : b 0 <;> cases h1 : b 1 <;>
        cases h2 : b 2
      all_goals simp only [h0, h1, h2] at hb
      all_goals subst b
      all_goals
        norm_num [dodecaFlagObjective, dv,
          cubeLabel, dodecaVertex, evalGoldenVector, dodecaCode,
          evalGolden, signCode,
          PiLp.inner_apply] at heq
      all_goals
        norm_num [dodecaFlagObjective, dv,
          cubeLabel, dodecaVertex, evalGoldenVector, dodecaCode,
          evalGolden, signCode,
          PiLp.inner_apply]
      all_goals golden_one
    · fin_cases i <;> cases a <;> cases c
      all_goals
        norm_num [dodecaFlagObjective, dv,
          dodecaVertex, evalGoldenVector, dodecaCode,
          evalGolden, signCode, PiLp.inner_apply] at heq
      all_goals
        norm_num [dodecaFlagObjective, dv,
          dodecaVertex, evalGoldenVector, dodecaCode,
          evalGolden, signCode, PiLp.inner_apply]
      all_goals
        first
        | golden_one
        | (rcases heq with heq | heq <;> golden_one)
  · intro hx
    simp only [Finset.mem_singleton] at hx
    subst x
    exact ⟨dv_mem_vertices, rfl⟩

private theorem faceVertices_dodeca_one :
    faceVertices dodecahedron (dodecaBaseFace 1) = {dv, dw} := by
  apply Finset.ext
  intro x
  rw [dodecaBaseFace,
    mem_faceVertices_maximizerFace_iff dodecahedron
    (dodecaFlagObjective 1) dv_mem_vertices
    (dodeca_vertex_le_base 1)]
  constructor
  · rintro ⟨hx, heq⟩
    rw [dodecahedron_vertices, mem_dodecaVertices_iff] at hx
    rcases hx with ⟨p, rfl⟩
    rcases p with b | ⟨i, ⟨a, c⟩⟩
    · have hb := eq_cubeLabel_of_apply b
      cases h0 : b 0 <;> cases h1 : b 1 <;>
        cases h2 : b 2
      all_goals simp only [h0, h1, h2] at hb
      all_goals subst b
      all_goals
        norm_num [dodecaFlagObjective, dv, dw,
          cubeLabel, dodecaVertex, evalGoldenVector, dodecaCode,
          evalGolden, signCode,
          PiLp.inner_apply] at heq
      all_goals
        norm_num [dodecaFlagObjective, dv, dw,
          cubeLabel, dodecaVertex, evalGoldenVector, dodecaCode,
          evalGolden, signCode,
          PiLp.inner_apply]
      all_goals golden_one
    · fin_cases i <;> cases a <;> cases c
      all_goals
        norm_num [dodecaFlagObjective, dv, dw,
          cubeLabel, dodecaVertex, evalGoldenVector, dodecaCode,
          evalGolden, signCode, PiLp.inner_apply] at heq
      all_goals
        norm_num [dodecaFlagObjective, dv, dw,
          cubeLabel, dodecaVertex, evalGoldenVector, dodecaCode,
          evalGolden, signCode, PiLp.inner_apply]
      all_goals
        first
        | golden_one
        | (rcases heq with heq | heq <;> golden_one)
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    all_goals
      constructor
      · simp [dv, dw]
      · norm_num [dodecaFlagObjective, dv, dw,
          cubeLabel, dodecaVertex, evalGoldenVector, dodecaCode,
          evalGolden, signCode, PiLp.inner_apply] <;>
        golden_sq

private theorem faceVertices_dodeca_two :
    faceVertices dodecahedron (dodecaBaseFace 2) =
      {dv, dw, du, d3, d4} := by
  apply Finset.ext
  intro x
  rw [dodecaBaseFace,
    mem_faceVertices_maximizerFace_iff dodecahedron
    (dodecaFlagObjective 2) dv_mem_vertices
    (dodeca_vertex_le_base 2)]
  constructor
  · rintro ⟨hx, heq⟩
    rw [dodecahedron_vertices, mem_dodecaVertices_iff] at hx
    rcases hx with ⟨p, rfl⟩
    rcases p with b | ⟨i, ⟨a, c⟩⟩
    · have hb := eq_cubeLabel_of_apply b
      cases h0 : b 0 <;> cases h1 : b 1 <;>
        cases h2 : b 2
      all_goals simp only [h0, h1, h2] at hb
      all_goals subst b
      all_goals
        norm_num [dodecaFlagObjective, dv, dw, du,
          d3, d4, iv, cubeLabel, dodecaVertex, icosaVertex,
          evalGoldenVector, dodecaCode, icosaCode, evalGolden,
          signCode, PiLp.inner_apply] at heq
      all_goals
        norm_num [dodecaFlagObjective, dv, dw, du,
          d3, d4, iv, cubeLabel, dodecaVertex, icosaVertex,
          evalGoldenVector, dodecaCode, icosaCode, evalGolden,
          signCode, PiLp.inner_apply]
      all_goals golden_one
    · fin_cases i <;> cases a <;> cases c
      all_goals
        norm_num [dodecaFlagObjective, dv, dw, du,
          d3, d4, iv, cubeLabel, dodecaVertex, icosaVertex,
          evalGoldenVector, dodecaCode, icosaCode, evalGolden,
          signCode, PiLp.inner_apply] at heq
      all_goals
        norm_num [dodecaFlagObjective, dv, dw, du,
          d3, d4, iv, cubeLabel, dodecaVertex, icosaVertex,
          evalGoldenVector, dodecaCode, icosaCode, evalGolden,
          signCode, PiLp.inner_apply]
      all_goals
        first
        | golden_one
        | (rcases heq with heq | heq <;> golden_one)
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals
      constructor
      · simp [dv, dw, du, d3, d4]
      · norm_num [dodecaFlagObjective, dv, dw, du,
          d3, d4, iv, cubeLabel, dodecaVertex, icosaVertex,
          evalGoldenVector, dodecaCode, icosaCode, evalGolden,
          signCode, PiLp.inner_apply] <;>
        golden_sq

noncomputable def dodecaExplicitCentroid (k : Fin 3) : E 3 :=
  if k = 0 then dv
  else if k = 1 then (2 : ℝ)⁻¹ • (dv + dw)
  else (5 : ℝ)⁻¹ • (dv + dw + du + d3 + d4)

@[simp]
theorem dodecaBaseFlag_centroid (k : Fin 3) :
    flagCentroid dodecahedron dodecaBaseFlag k =
      dodecaExplicitCentroid k := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl
  · change faceCentroid dodecahedron (dodecaBaseFace 0) =
      dodecaExplicitCentroid 0
    rw [faceCentroid, faceVertices_dodeca_zero,
      Finset.centroid_singleton]
    simp [dodecaExplicitCentroid]
  · change faceCentroid dodecahedron (dodecaBaseFace 1) =
      dodecaExplicitCentroid 1
    rw [faceCentroid, faceVertices_dodeca_one,
      Finset.centroid_pair]
    simp [dodecaExplicitCentroid, dv, dw]
    module
  · change faceCentroid dodecahedron (dodecaBaseFace 2) =
      dodecaExplicitCentroid 2
    have hcard :
        ({dv, dw, du, d3, d4} : Finset (E 3)).card = 5 := by
      rw [show ({dv, dw, du, d3, d4} : Finset (E 3)) =
          ({Sum.inr (0, (true, true)),
              Sum.inl (cubeLabel true true true),
              Sum.inl (cubeLabel false true true),
              Sum.inr (1, (true, true)),
              Sum.inr (1, (false, true))} :
            Finset DodecaLabel).image dodecaVertex by
        simp [dv, dw, du, d3, d4]]
      rw [Finset.card_image_of_injective _ dodecaVertex_injective]
      decide
    rw [faceCentroid, faceVertices_dodeca_two, Finset.centroid_def,
      Finset.affineCombination_eq_linear_combination
        ({dv, dw, du, d3, d4} : Finset (E 3)) id
        (Finset.centroidWeights ℝ
          ({dv, dw, du, d3, d4} : Finset (E 3)))
        (Finset.sum_centroidWeights_eq_one_of_nonempty
          ℝ ({dv, dw, du, d3, d4} : Finset (E 3)) (by simp))]
    simp_rw [Finset.centroidWeights_apply, hcard]
    have hcube :
        cubeLabel true true true ≠ cubeLabel false true true := by
      decide
    simp [dodecaExplicitCentroid, dv, dw, du, d3, d4, hcube]
    module

@[simp]
theorem dodecaExplicitCentroid_apply (k j : Fin 3) :
    dodecaExplicitCentroid k j =
      ![![0, Real.goldenRatio, Real.goldenRatio - 1],
        ![(2 : ℝ)⁻¹,
          (2 : ℝ)⁻¹ * (Real.goldenRatio + 1),
          (2 : ℝ)⁻¹ * Real.goldenRatio],
        ![0, (5 : ℝ)⁻¹ * (Real.goldenRatio + 2),
          (5 : ℝ)⁻¹ * (1 + 3 * Real.goldenRatio)]] k j := by
  fin_cases k <;> fin_cases j <;>
    norm_num [dodecaExplicitCentroid, dv, dw, du, d3, d4,
      cubeLabel, dodecaVertex, evalGoldenVector, dodecaCode,
      evalGolden, signCode] <;>
    ring

end Submission.H3Flags
