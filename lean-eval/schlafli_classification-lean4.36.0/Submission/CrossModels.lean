import Submission.PolytopeFaces

noncomputable section

namespace Submission.CrossModels

open LeanEval.Geometry.SchlafliClassification

open scoped Topology

/-- The real sign represented by a Boolean coordinate label. -/
def signValue (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp]
theorem signValue_false : signValue false = -1 := rfl

@[simp]
theorem signValue_true : signValue true = 1 := rfl

@[simp]
theorem signValue_ne_zero (b : Bool) : signValue b ≠ 0 := by
  cases b <;> norm_num

/-- A signed coordinate vertex of the cross-polytope. -/
noncomputable def signedBasisVertex {d : ℕ}
    (p : Fin d × Bool) : E d :=
  EuclideanSpace.single p.1 (signValue p.2)

@[simp]
theorem signedBasisVertex_apply {d : ℕ}
    (p : Fin d × Bool) (j : Fin d) :
    signedBasisVertex p j =
      if j = p.1 then signValue p.2 else 0 := by
  simp [signedBasisVertex]

theorem signedBasisVertex_injective {d : ℕ} :
    Function.Injective
      (signedBasisVertex : Fin d × Bool → E d) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  by_cases hij : i = j
  · subst j
    have hbc : b = c := by
      cases b <;> cases c
      · rfl
      · have hcoord :=
          congrArg (fun x : E d => x i) h
        norm_num [signedBasisVertex] at hcoord
      · have hcoord :=
          congrArg (fun x : E d => x i) h
        norm_num [signedBasisVertex] at hcoord
      · rfl
    exact Prod.ext rfl hbc
  · have hcoord :=
      congrArg (fun x : E d => x i) h
    cases b <;> cases c <;>
      simp [signedBasisVertex, hij] at hcoord

/-- The finite signed-coordinate vertex set. -/
noncomputable def crossVertices (d : ℕ) : Finset (E d) :=
  Finset.univ.image signedBasisVertex

@[simp]
theorem coe_crossVertices (d : ℕ) :
    (crossVertices d : Set (E d)) =
      Set.range signedBasisVertex := by
  simp [crossVertices]

@[simp]
theorem signedBasisVertex_mem_crossVertices {d : ℕ}
    (p : Fin d × Bool) :
    signedBasisVertex p ∈ crossVertices d := by
  simp [crossVertices]

/-- The coordinate functional oriented toward a signed basis vertex. -/
noncomputable def signedObjective {d : ℕ}
    (p : Fin d × Bool) : StrongDual ℝ (E d) :=
  (signValue p.2) • EuclideanSpace.proj p.1

@[simp]
theorem signedObjective_apply_vertex {d : ℕ}
    (p q : Fin d × Bool) :
    signedObjective p (signedBasisVertex q) =
      if p.1 = q.1 then signValue p.2 * signValue q.2 else 0 := by
  simp [signedObjective, signedBasisVertex, smul_eq_mul]

@[simp]
theorem signedObjective_self {d : ℕ}
    (p : Fin d × Bool) :
    signedObjective p (signedBasisVertex p) = 1 := by
  cases p with
  | mk i b =>
      cases b <;> simp

theorem signedObjective_nonpos_of_ne {d : ℕ}
    {p q : Fin d × Bool} (hpq : q ≠ p) :
    signedObjective p (signedBasisVertex q) ≤ 0 := by
  by_cases hcoord : p.1 = q.1
  · have hsign : p.2 ≠ q.2 := by
      intro h
      apply hpq
      exact Prod.ext hcoord.symm h.symm
    cases p with
    | mk i b =>
      cases q with
      | mk j c =>
        cases b <;> cases c <;>
          simp_all
  · simp [signedObjective_apply_vertex, hcoord]

private theorem signedBasisVertex_extreme {d : ℕ}
    (p : Fin d × Bool) :
    signedBasisVertex p ∈
      Set.extremePoints ℝ
        (convexHull ℝ (crossVertices d : Set (E d))) := by
  let V : Set (E d) := (crossVertices d : Set (E d))
  let U : Set (E d) :=
    {x | signedObjective p x ≤ 1 ∧
      (1 ≤ signedObjective p x → x = signedBasisVertex p)}
  have hvertices : V ⊆ U := by
    intro x hx
    have hxrange :
        x ∈ Set.range
          (signedBasisVertex : Fin d × Bool → E d) := by
      rw [← coe_crossVertices d]
      exact hx
    rcases hxrange with ⟨q, rfl⟩
    by_cases hqp : q = p
    · subst q
      constructor
      · rw [signedObjective_self]
      · intro _
        rfl
    · have hnonpos :=
        signedObjective_nonpos_of_ne hqp
      constructor
      · exact hnonpos.trans (by norm_num)
      · intro hge
        exfalso
        linarith
  have hconvex : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    have heval :
        signedObjective p (a • x + b • y) =
          a * signedObjective p x +
            b * signedObjective p y := by
      simp
    constructor
    · rw [heval]
      nlinarith [hx.1, hy.1]
    · intro hge
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        simp [ha0, hb1] at hge ⊢
        exact hy.2 hge
      · by_cases hb0 : b = 0
        · have ha1 : a = 1 := by linarith
          simp [hb0, ha1] at hge ⊢
          exact hx.2 hge
        · have ha_pos : 0 < a :=
            lt_of_le_of_ne ha (Ne.symm ha0)
          have hb_pos : 0 < b :=
            lt_of_le_of_ne hb (Ne.symm hb0)
          have hxge : 1 ≤ signedObjective p x := by
            nlinarith [hx.1, hy.1]
          have hyge : 1 ≤ signedObjective p y := by
            nlinarith [hx.1, hy.1]
          rw [hx.2 hxge, hy.2 hyge, ← add_smul, hab,
            one_smul]
  have hHull : convexHull ℝ V ⊆ U :=
    convexHull_min hvertices hconvex
  apply exposedPoints_subset_extremePoints
  refine
    ⟨subset_convexHull ℝ V
      (by simp [V]), signedObjective p, ?_⟩
  intro y hy
  simpa only [U, Set.mem_setOf_eq, signedObjective_self] using hHull hy

/-- The listed signed coordinate vertices are exactly the extreme points
of their convex hull. -/
theorem crossVertices_eq_extremePoints (d : ℕ) :
    (crossVertices d : Set (E d)) =
      Set.extremePoints ℝ
        (convexHull ℝ (crossVertices d : Set (E d))) := by
  apply Set.Subset.antisymm
  · intro x hx
    change x ∈ crossVertices d at hx
    rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    exact signedBasisVertex_extreme p
  · exact extremePoints_convexHull_subset

/-- The centered cross-polytope in positive dimension. -/
noncomputable def crossPolytope (d : ℕ) (hd : 0 < d) :
    ConvexPolytope d where
  vertices := crossVertices d
  vertices_nonempty := by
    exact
      ⟨signedBasisVertex
        (⟨0, hd⟩, true), by simp⟩
  vertices_eq_extremePoints :=
    crossVertices_eq_extremePoints d

@[simp]
theorem crossPolytope_toSet (d : ℕ) (hd : 0 < d) :
    (crossPolytope d hd).toSet =
      convexHull ℝ (crossVertices d : Set (E d)) :=
  rfl

private theorem basis_mem_cross_vectorSpan (d : ℕ)
    (i : Fin d) :
    EuclideanSpace.single i (1 : ℝ) ∈
      vectorSpan ℝ (crossVertices d : Set (E d)) := by
  have hdiff :=
    vsub_mem_vectorSpan ℝ
      (signedBasisVertex_mem_crossVertices (i, true))
      (signedBasisVertex_mem_crossVertices (i, false))
  have hscaled :
      (2 : ℝ)⁻¹ •
          (signedBasisVertex (i, true) -ᵥ
            signedBasisVertex (i, false)) ∈
        vectorSpan ℝ (crossVertices d : Set (E d)) :=
    Submodule.smul_mem _ _ hdiff
  have heq :
      (2 : ℝ)⁻¹ •
          (signedBasisVertex (i, true) -ᵥ
            signedBasisVertex (i, false)) =
        EuclideanSpace.single i (1 : ℝ) := by
    ext j
    by_cases hji : j = i
    · subst j
      norm_num [signedBasisVertex, signValue, vsub_eq_sub]
    · simp [signedBasisVertex, signValue, vsub_eq_sub, hji]
  exact heq ▸ hscaled

theorem crossVertices_vectorSpan_eq_top (d : ℕ) :
    vectorSpan ℝ (crossVertices d : Set (E d)) = ⊤ := by
  apply top_unique
  rw [← (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.span_eq]
  apply Submodule.span_le.2
  rintro _ ⟨i, rfl⟩
  change EuclideanSpace.basisFun (Fin d) ℝ i ∈
    vectorSpan ℝ (crossVertices d : Set (E d))
  rw [EuclideanSpace.basisFun_apply]
  exact basis_mem_cross_vectorSpan d i

/-- A positive-dimensional cross-polytope is full-dimensional. -/
theorem crossPolytope_isFullDim (d : ℕ) (hd : 0 < d) :
    (crossPolytope d hd).IsFullDim := by
  have hnonempty :
      ((crossVertices d : Finset (E d)) : Set (E d)).Nonempty := by
    exact
      ⟨signedBasisVertex (⟨0, hd⟩, true), by simp⟩
  have haff :
      affineSpan ℝ (crossVertices d : Set (E d)) = ⊤ :=
    (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
      ℝ (E d) (E d) hnonempty).2
        (crossVertices_vectorSpan_eq_top d)
  have hconvexAff :
      affineSpan ℝ (crossPolytope d hd).toSet = ⊤ := by
    rw [crossPolytope_toSet, affineSpan_convexHull, haff]
  have hvec :
      vectorSpan ℝ (crossPolytope d hd).toSet = ⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top
      ℝ (E d) (E d)
      hconvexAff
  rw [ConvexPolytope.IsFullDim, ConvexPolytope.dim, hvec,
    finrank_top, finrank_euclideanSpace_fin]

@[simp]
theorem crossVertices_card (d : ℕ) :
    (crossVertices d).card = 2 * d := by
  rw [crossVertices,
    Finset.card_image_of_injective _
      signedBasisVertex_injective,
    Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin]
  simp [Nat.mul_comm]

@[simp]
theorem crossPolytope_vertices_card (d : ℕ) (hd : 0 < d) :
    (crossPolytope d hd).vertices.card = 2 * d :=
  crossVertices_card d

end Submission.CrossModels
