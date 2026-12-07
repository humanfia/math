import Mathlib.NumberTheory.Real.GoldenRatio
import Submission.CosphericalModels
import Submission.MaximizerFaces
import Submission.ReflectionRegularity

noncomputable section

namespace Submission.H3Models

open LeanEval.Geometry.SchlafliClassification
open Submission.CosphericalModels
open Submission.SymmetryInvariants

attribute [local simp] Fin.ext_iff

/-- An integral coordinate in the basis `1, φ`. -/
abbrev GoldenCode := ℤ × ℤ

noncomputable def evalGolden (z : GoldenCode) : ℝ :=
  (z.1 : ℝ) + (z.2 : ℝ) * Real.goldenRatio

theorem evalGolden_injective :
    Function.Injective evalGolden := by
  rintro ⟨a, b⟩ ⟨c, e⟩ h
  have hbe : b = e := by
    by_contra hne
    have hden : b - e ≠ 0 := sub_ne_zero.mpr hne
    have hφ :
        Real.goldenRatio =
          ((c - a : ℤ) : ℝ) / ((b - e : ℤ) : ℝ) := by
      dsimp only [evalGolden] at h
      apply (eq_div_iff (Int.cast_ne_zero.mpr hden)).2
      norm_num only [Int.cast_sub]
      linear_combination h
    exact
      (Real.goldenRatio_irrational.ne_rational
        (c - a) (b - e)) hφ
  subst e
  have hac : (a : ℝ) = (c : ℝ) := by
    dsimp only [evalGolden] at h
    linarith
  have : a = c := by exact_mod_cast hac
  subst c
  rfl

/-- Evaluation of three golden-integer coordinates in Euclidean space. -/
noncomputable def evalGoldenVector
    (v : Fin 3 → GoldenCode) : E 3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (fun i => evalGolden (v i))

@[simp]
theorem evalGoldenVector_apply
    (v : Fin 3 → GoldenCode) (i : Fin 3) :
    evalGoldenVector v i = evalGolden (v i) := by
  simp [evalGoldenVector]

theorem evalGoldenVector_injective :
    Function.Injective evalGoldenVector := by
  intro v w h
  funext i
  apply evalGolden_injective
  have hi := congrArg (fun x : E 3 => x i) h
  simpa using hi

def signCode (b : Bool) : ℤ :=
  if b then 1 else -1

@[simp]
theorem signCode_false : signCode false = -1 := rfl

@[simp]
theorem signCode_true : signCode true = 1 := rfl

/-- The twelve signed cyclic coordinate labels. -/
abbrev IcosaLabel := Fin 3 × (Bool × Bool)

def icosaCode (p : IcosaLabel) : Fin 3 → GoldenCode :=
  if p.1 = 0 then
    ![(0, 0), (signCode p.2.1, 0), (0, signCode p.2.2)]
  else if p.1 = 1 then
    ![(0, signCode p.2.2), (0, 0), (signCode p.2.1, 0)]
  else
    ![(signCode p.2.1, 0), (0, signCode p.2.2), (0, 0)]

private theorem icosaCode_injective :
    Function.Injective icosaCode := by
  decide

/-- A vertex of the coordinate icosahedron. -/
noncomputable def icosaVertex (p : IcosaLabel) : E 3 :=
  evalGoldenVector (icosaCode p)

@[simp]
theorem icosaVertex_apply (p : IcosaLabel) (i : Fin 3) :
    icosaVertex p i = evalGolden (icosaCode p i) := by
  simp [icosaVertex]

theorem icosaVertex_injective :
    Function.Injective icosaVertex :=
  evalGoldenVector_injective.comp icosaCode_injective

@[simp]
theorem icosaVertex_eq_iff (p q : IcosaLabel) :
    icosaVertex p = icosaVertex q ↔ p = q :=
  icosaVertex_injective.eq_iff

noncomputable def icosaVertices : Finset (E 3) :=
  Finset.univ.image icosaVertex

@[simp]
theorem coe_icosaVertices :
    (icosaVertices : Set (E 3)) = Set.range icosaVertex := by
  simp [icosaVertices]

@[simp]
theorem mem_icosaVertices_iff (x : E 3) :
    x ∈ icosaVertices ↔ ∃ p, icosaVertex p = x := by
  simp [icosaVertices]

@[simp]
theorem icosaVertex_mem_vertices (p : IcosaLabel) :
    icosaVertex p ∈ icosaVertices := by
  simp [icosaVertices]

theorem icosaVertex_norm_sq (p : IcosaLabel) :
    ‖icosaVertex p‖ ^ 2 = Real.goldenRatio + 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply]
  rcases p with ⟨i, ⟨a, b⟩⟩
  fin_cases i <;> cases a <;> cases b <;>
    norm_num [icosaVertex, evalGoldenVector, icosaCode,
      evalGolden, signCode, Fin.sum_univ_succ] <;>
    nlinarith [Real.goldenRatio_sq]

theorem icosaVertex_norm (p : IcosaLabel) :
    ‖icosaVertex p‖ = Real.sqrt (Real.goldenRatio + 2) := by
  have hrad : 0 ≤ Real.goldenRatio + 2 :=
    (Real.goldenRatio_pos.le.trans (by linarith))
  have hsqrt := Real.sq_sqrt hrad
  nlinarith [icosaVertex_norm_sq p, norm_nonneg (icosaVertex p),
    Real.sqrt_nonneg (Real.goldenRatio + 2)]

/-- The coordinate icosahedron. -/
noncomputable def icosahedron : ConvexPolytope 3 :=
  ofCospherical icosaVertices
    ⟨icosaVertex (0, (true, true)), by simp⟩
    (Real.sqrt (Real.goldenRatio + 2))
    (by positivity)
    (by
      intro x hx
      rw [mem_icosaVertices_iff] at hx
      rcases hx with ⟨p, rfl⟩
      exact icosaVertex_norm p)

@[simp]
theorem icosahedron_vertices :
    icosahedron.vertices = icosaVertices :=
  rfl

@[simp]
theorem icosahedron_vertices_card :
    icosahedron.vertices.card = 12 := by
  rw [icosahedron_vertices, icosaVertices,
    Finset.card_image_of_injective _ icosaVertex_injective,
    Finset.card_univ]
  decide

private def icosaBasisLabel (i : Fin 3) (b : Bool) :
    IcosaLabel :=
  if i = 0 then (2, (b, true))
  else if i = 1 then (0, (b, true))
  else (1, (b, true))

private theorem basis_mem_icosa_vectorSpan (i : Fin 3) :
    EuclideanSpace.single i (1 : ℝ) ∈
      vectorSpan ℝ (icosaVertices : Set (E 3)) := by
  let p := icosaBasisLabel i true
  let q := icosaBasisLabel i false
  have hp : icosaVertex p ∈ (icosaVertices : Set (E 3)) := by simp
  have hq : icosaVertex q ∈ (icosaVertices : Set (E 3)) := by simp
  have hdiff := vsub_mem_vectorSpan ℝ hp hq
  have hscaled :
      (2 : ℝ)⁻¹ • (icosaVertex p -ᵥ icosaVertex q) ∈
        vectorSpan ℝ (icosaVertices : Set (E 3)) :=
    Submodule.smul_mem _ _ hdiff
  have heq :
      (2 : ℝ)⁻¹ • (icosaVertex p -ᵥ icosaVertex q) =
        EuclideanSpace.single i (1 : ℝ) := by
    ext j
    fin_cases i <;> fin_cases j <;>
      norm_num [p, q, icosaBasisLabel, icosaVertex,
        evalGoldenVector, icosaCode, evalGolden, signCode,
        vsub_eq_sub]
  exact heq ▸ hscaled

private theorem icosaVertices_vectorSpan_eq_top :
    vectorSpan ℝ (icosaVertices : Set (E 3)) = ⊤ := by
  apply top_unique
  rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.span_eq]
  apply Submodule.span_le.2
  rintro _ ⟨i, rfl⟩
  rw [OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply]
  exact basis_mem_icosa_vectorSpan i

theorem icosahedron_isFullDim :
    icosahedron.IsFullDim := by
  have hnonempty : (icosaVertices : Set (E 3)).Nonempty :=
    ⟨icosaVertex (0, (true, true)), by simp⟩
  have haff :
      affineSpan ℝ (icosaVertices : Set (E 3)) = ⊤ :=
    (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
      ℝ (E 3) (E 3) hnonempty).2 icosaVertices_vectorSpan_eq_top
  have hconvexAff : affineSpan ℝ icosahedron.toSet = ⊤ := by
    rw [ConvexPolytope.toSet, icosahedron_vertices,
      affineSpan_convexHull, haff]
  have hvec : vectorSpan ℝ icosahedron.toSet = ⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top
      ℝ (E 3) (E 3) hconvexAff
  rw [ConvexPolytope.IsFullDim, ConvexPolytope.dim, hvec,
    finrank_top, finrank_euclideanSpace_fin]

private def negIcosaLabel (p : IcosaLabel) : IcosaLabel :=
  (p.1, (!p.2.1, !p.2.2))

private theorem icosaVertex_negLabel (p : IcosaLabel) :
    icosaVertex (negIcosaLabel p) = -icosaVertex p := by
  ext i
  rcases p with ⟨j, ⟨a, b⟩⟩
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;>
    norm_num [negIcosaLabel, icosaVertex, evalGoldenVector,
      icosaCode, evalGolden, signCode]

private theorem neg_image_icosaVertices :
    (LinearIsometryEquiv.neg ℝ : E 3 ≃ₗᵢ[ℝ] E 3) ''
        (icosaVertices : Set (E 3)) =
      (icosaVertices : Set (E 3)) := by
  rw [coe_icosaVertices]
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    refine ⟨negIcosaLabel p, ?_⟩
    exact icosaVertex_negLabel p
  · rintro _ ⟨p, rfl⟩
    refine
      ⟨icosaVertex (negIcosaLabel p),
        ⟨negIcosaLabel p, rfl⟩, ?_⟩
    rw [icosaVertex_negLabel]
    change -(-icosaVertex p) = icosaVertex p
    exact neg_neg _

private theorem neg_isSymmetry_icosahedron :
    icosahedron.isSymmetry
      (LinearIsometryEquiv.neg ℝ :
        E 3 ≃ₗᵢ[ℝ] E 3).toAffineIsometryEquiv := by
  apply isSymmetry_of_image_vertices
  simpa only [icosahedron_vertices] using neg_image_icosaVertices

@[simp]
theorem icosahedron_vertexCentroid :
    vertexCentroid icosahedron = 0 := by
  have hfix :=
    symmetry_vertexCentroid icosahedron
      (LinearIsometryEquiv.neg ℝ :
        E 3 ≃ₗᵢ[ℝ] E 3).toAffineIsometryEquiv
      neg_isSymmetry_icosahedron
  change -vertexCentroid icosahedron =
    vertexCentroid icosahedron at hfix
  ext i
  have hi := congrArg (fun x : E 3 => x i) hfix
  change -(vertexCentroid icosahedron i) =
    vertexCentroid icosahedron i at hi
  change vertexCentroid icosahedron i = 0
  linarith

/-- Labels for the twenty dodecahedral vertices: eight cube vertices and
twelve cyclic golden vertices. -/
abbrev DodecaLabel := (Fin 3 → Bool) ⊕ IcosaLabel

def dodecaCode (p : DodecaLabel) : Fin 3 → GoldenCode :=
  match p with
  | Sum.inl b => fun i => (signCode (b i), 0)
  | Sum.inr q =>
      if q.1 = 0 then
        ![(0, 0), (0, signCode q.2.2),
          (-signCode q.2.1, signCode q.2.1)]
      else if q.1 = 1 then
        ![(-signCode q.2.1, signCode q.2.1),
          (0, 0), (0, signCode q.2.2)]
      else
        ![(0, signCode q.2.2),
          (-signCode q.2.1, signCode q.2.1), (0, 0)]

private theorem dodecaCode_injective :
    Function.Injective dodecaCode := by
  decide

noncomputable def dodecaVertex (p : DodecaLabel) : E 3 :=
  evalGoldenVector (dodecaCode p)

@[simp]
theorem dodecaVertex_apply (p : DodecaLabel) (i : Fin 3) :
    dodecaVertex p i = evalGolden (dodecaCode p i) := by
  simp [dodecaVertex]

theorem dodecaVertex_injective :
    Function.Injective dodecaVertex :=
  evalGoldenVector_injective.comp dodecaCode_injective

@[simp]
theorem dodecaVertex_eq_iff (p q : DodecaLabel) :
    dodecaVertex p = dodecaVertex q ↔ p = q :=
  dodecaVertex_injective.eq_iff

noncomputable def dodecaVertices : Finset (E 3) :=
  Finset.univ.image dodecaVertex

@[simp]
theorem coe_dodecaVertices :
    (dodecaVertices : Set (E 3)) = Set.range dodecaVertex := by
  simp [dodecaVertices]

@[simp]
theorem mem_dodecaVertices_iff (x : E 3) :
    x ∈ dodecaVertices ↔ ∃ p, dodecaVertex p = x := by
  simp [dodecaVertices]

@[simp]
theorem dodecaVertex_mem_vertices (p : DodecaLabel) :
    dodecaVertex p ∈ dodecaVertices := by
  simp [dodecaVertices]

theorem dodecaVertex_norm_sq (p : DodecaLabel) :
    ‖dodecaVertex p‖ ^ 2 = 3 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, dodecaVertex_apply]
  rcases p with b | ⟨i, ⟨a, c⟩⟩
  · have hsign (q : Bool) :
        evalGolden (signCode q, 0) ^ 2 = 1 := by
      cases q <;> norm_num [evalGolden, signCode]
    simp [dodecaCode, hsign]
  · fin_cases i <;> cases a <;> cases c <;>
      norm_num [dodecaCode, evalGolden, signCode,
        Fin.sum_univ_succ] <;>
      nlinarith [Real.goldenRatio_sq]

theorem dodecaVertex_norm (p : DodecaLabel) :
    ‖dodecaVertex p‖ = Real.sqrt 3 := by
  have hsqrt : (Real.sqrt 3) ^ 2 = 3 :=
    Real.sq_sqrt (by norm_num)
  nlinarith [dodecaVertex_norm_sq p, norm_nonneg (dodecaVertex p),
    Real.sqrt_nonneg 3]

/-- The coordinate dodecahedron. -/
noncomputable def dodecahedron : ConvexPolytope 3 :=
  ofCospherical dodecaVertices
    ⟨dodecaVertex (Sum.inl fun _ => true), by simp⟩
    (Real.sqrt 3) (by positivity)
    (by
      intro x hx
      rw [mem_dodecaVertices_iff] at hx
      rcases hx with ⟨p, rfl⟩
      exact dodecaVertex_norm p)

@[simp]
theorem dodecahedron_vertices :
    dodecahedron.vertices = dodecaVertices :=
  rfl

@[simp]
theorem dodecahedron_vertices_card :
    dodecahedron.vertices.card = 20 := by
  rw [dodecahedron_vertices, dodecaVertices,
    Finset.card_image_of_injective _ dodecaVertex_injective,
    Finset.card_univ]
  decide

private def cubeSignLabel (i : Fin 3) (b : Bool) :
    Fin 3 → Bool :=
  fun j => if j = i then b else true

private theorem basis_mem_dodeca_vectorSpan (i : Fin 3) :
    EuclideanSpace.single i (1 : ℝ) ∈
      vectorSpan ℝ (dodecaVertices : Set (E 3)) := by
  let p : DodecaLabel := Sum.inl (cubeSignLabel i true)
  let q : DodecaLabel := Sum.inl (cubeSignLabel i false)
  have hp : dodecaVertex p ∈ (dodecaVertices : Set (E 3)) := by simp
  have hq : dodecaVertex q ∈ (dodecaVertices : Set (E 3)) := by simp
  have hdiff := vsub_mem_vectorSpan ℝ hp hq
  have hscaled :
      (2 : ℝ)⁻¹ • (dodecaVertex p -ᵥ dodecaVertex q) ∈
        vectorSpan ℝ (dodecaVertices : Set (E 3)) :=
    Submodule.smul_mem _ _ hdiff
  have heq :
      (2 : ℝ)⁻¹ • (dodecaVertex p -ᵥ dodecaVertex q) =
        EuclideanSpace.single i (1 : ℝ) := by
    ext j
    by_cases hji : j = i
    · subst j
      norm_num [p, q, dodecaVertex, evalGoldenVector,
        dodecaCode, evalGolden, cubeSignLabel, signCode,
        vsub_eq_sub]
    · have hji_val : j.val ≠ i.val := by
        simpa only [Fin.ext_iff] using hji
      simp [p, q, dodecaVertex, evalGoldenVector,
        dodecaCode, evalGolden, cubeSignLabel, signCode,
        vsub_eq_sub, hji, hji_val]
  exact heq ▸ hscaled

private theorem dodecaVertices_vectorSpan_eq_top :
    vectorSpan ℝ (dodecaVertices : Set (E 3)) = ⊤ := by
  apply top_unique
  rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.span_eq]
  apply Submodule.span_le.2
  rintro _ ⟨i, rfl⟩
  rw [OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply]
  exact basis_mem_dodeca_vectorSpan i

theorem dodecahedron_isFullDim :
    dodecahedron.IsFullDim := by
  have hnonempty : (dodecaVertices : Set (E 3)).Nonempty :=
    ⟨dodecaVertex (Sum.inl fun _ => true), by simp⟩
  have haff :
      affineSpan ℝ (dodecaVertices : Set (E 3)) = ⊤ :=
    (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
      ℝ (E 3) (E 3) hnonempty).2 dodecaVertices_vectorSpan_eq_top
  have hconvexAff : affineSpan ℝ dodecahedron.toSet = ⊤ := by
    rw [ConvexPolytope.toSet, dodecahedron_vertices,
      affineSpan_convexHull, haff]
  have hvec : vectorSpan ℝ dodecahedron.toSet = ⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top
      ℝ (E 3) (E 3) hconvexAff
  rw [ConvexPolytope.IsFullDim, ConvexPolytope.dim, hvec,
    finrank_top, finrank_euclideanSpace_fin]

private def negDodecaLabel (p : DodecaLabel) : DodecaLabel :=
  match p with
  | Sum.inl b => Sum.inl fun i => !(b i)
  | Sum.inr q => Sum.inr (q.1, (!q.2.1, !q.2.2))

private theorem dodecaVertex_negLabel (p : DodecaLabel) :
    dodecaVertex (negDodecaLabel p) = -dodecaVertex p := by
  ext i
  rcases p with b | ⟨j, ⟨a, c⟩⟩
  · cases hbi : b i <;>
      simp [negDodecaLabel, dodecaVertex_apply, dodecaCode,
        evalGolden, signCode, hbi]
  · fin_cases i <;> fin_cases j <;> cases a <;> cases c <;>
      norm_num [negDodecaLabel, dodecaVertex, evalGoldenVector,
        dodecaCode, evalGolden, signCode] <;> ring

private theorem neg_image_dodecaVertices :
    (LinearIsometryEquiv.neg ℝ : E 3 ≃ₗᵢ[ℝ] E 3) ''
        (dodecaVertices : Set (E 3)) =
      (dodecaVertices : Set (E 3)) := by
  rw [coe_dodecaVertices]
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    refine ⟨negDodecaLabel p, ?_⟩
    exact dodecaVertex_negLabel p
  · rintro _ ⟨p, rfl⟩
    refine
      ⟨dodecaVertex (negDodecaLabel p),
        ⟨negDodecaLabel p, rfl⟩, ?_⟩
    rw [dodecaVertex_negLabel]
    change -(-dodecaVertex p) = dodecaVertex p
    exact neg_neg _

private theorem neg_isSymmetry_dodecahedron :
    dodecahedron.isSymmetry
      (LinearIsometryEquiv.neg ℝ :
        E 3 ≃ₗᵢ[ℝ] E 3).toAffineIsometryEquiv := by
  apply isSymmetry_of_image_vertices
  simpa only [dodecahedron_vertices] using neg_image_dodecaVertices

@[simp]
theorem dodecahedron_vertexCentroid :
    vertexCentroid dodecahedron = 0 := by
  have hfix :=
    symmetry_vertexCentroid dodecahedron
      (LinearIsometryEquiv.neg ℝ :
        E 3 ≃ₗᵢ[ℝ] E 3).toAffineIsometryEquiv
      neg_isSymmetry_dodecahedron
  change -vertexCentroid dodecahedron =
    vertexCentroid dodecahedron at hfix
  ext i
  have hi := congrArg (fun x : E 3 => x i) hfix
  change -(vertexCentroid dodecahedron i) =
    vertexCentroid dodecahedron i at hi
  change vertexCentroid dodecahedron i = 0
  linarith

end Submission.H3Models
