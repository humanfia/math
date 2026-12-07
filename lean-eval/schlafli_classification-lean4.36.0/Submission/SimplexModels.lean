import ChallengeDeps

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.SimplexModels

open LeanEval.Geometry.SchlafliClassification

open scoped Topology

/-- The vertices of an affine basis are exactly the extreme points of their
convex hull. -/
theorem range_affineBasis_eq_extremePoints
    {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (b : AffineBasis ι ℝ V) :
    Set.range b = Set.extremePoints ℝ (convexHull ℝ (Set.range b)) := by
  classical
  have hcoord_nonneg (j : ι) (x : V)
      (hx : x ∈ convexHull ℝ (Set.range b)) :
      0 ≤ b.coord j x := by
    rw [convexHull_range_eq_exists_affineCombination] at hx
    rcases hx with ⟨s, w, hw0, hw1, rfl⟩
    by_cases hj : j ∈ s
    · rw [b.coord_apply_combination_of_mem hj hw1]
      exact hw0 j hj
    · rw [b.coord_apply_combination_of_notMem hj hw1]
  have hcoord_le_one (j : ι) (x : V)
      (hx : x ∈ convexHull ℝ (Set.range b)) :
      b.coord j x ≤ 1 := by
    rw [convexHull_range_eq_exists_affineCombination] at hx
    rcases hx with ⟨s, w, hw0, hw1, rfl⟩
    by_cases hj : j ∈ s
    · rw [b.coord_apply_combination_of_mem hj hw1, ← hw1]
      exact Finset.single_le_sum (fun k hk => hw0 k hk) hj
    · rw [b.coord_apply_combination_of_notMem hj hw1]
      exact zero_le_one
  have hcoord_eq_vertex (i : ι) (x : V)
      (hx : x ∈ convexHull ℝ (Set.range b))
      (hxi : b.coord i x = 1) :
      x = b i := by
    apply b.ext_elem
    intro j
    by_cases hji : j = i
    · subst j
      rw [hxi, b.coord_apply_eq]
    · have hsum_erase :
          ∑ k ∈ Finset.univ.erase i, b.coord k x = 0 := by
        have herase := Finset.sum_erase_add Finset.univ
          (fun k => b.coord k x) (Finset.mem_univ i)
        rw [b.sum_coord_apply_eq_one x, hxi] at herase
        linarith
      have hjle :
          b.coord j x ≤ ∑ k ∈ Finset.univ.erase i, b.coord k x :=
        Finset.single_le_sum
          (fun k _ => hcoord_nonneg k x hx)
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      have hjzero : b.coord j x = 0 := by
        have := hcoord_nonneg j x hx
        linarith
      rw [hjzero, b.coord_apply_ne hji]
  have hcoord_linear (i : ι) (x : V) :
      b.coord i x =
        (b.coord i).linear x + b.coord i (0 : V) := by
    simpa only [vadd_eq_add, add_zero] using
      (b.coord i).map_vadd (0 : V) x
  apply Set.Subset.antisymm
  · rintro x ⟨i, rfl⟩
    apply exposedPoints_subset_extremePoints
    rw [exposed_point_def]
    refine
      ⟨subset_convexHull ℝ (Set.range b) (Set.mem_range_self i),
        (b.coord i).linear.toContinuousLinearMap, ?_⟩
    intro y hy
    constructor
    · change (b.coord i).linear y ≤ (b.coord i).linear (b i)
      have hycoord := hcoord_le_one i y hy
      have hydecomp := hcoord_linear i y
      have hbdecomp := hcoord_linear i (b i)
      rw [b.coord_apply_eq] at hbdecomp
      linarith
    · intro hymax
      change (b.coord i).linear (b i) ≤ (b.coord i).linear y at hymax
      apply hcoord_eq_vertex i y hy
      have hycoord := hcoord_le_one i y hy
      have hydecomp := hcoord_linear i y
      have hbdecomp := hcoord_linear i (b i)
      rw [b.coord_apply_eq] at hbdecomp
      linarith
  · exact extremePoints_convexHull_subset

/-- The convex polytope whose vertices are an affine basis. -/
noncomputable def ofAffineBasis {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ
      (LeanEval.Geometry.SchlafliClassification.E d)) :
    ConvexPolytope d where
  vertices := Finset.univ.image b
  vertices_nonempty := by
    have : Nonempty (Fin (d + 1)) := Fin.pos_iff_nonempty.mp (Nat.succ_pos d)
    exact Finset.image_nonempty.mpr Finset.univ_nonempty
  vertices_eq_extremePoints := by
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      range_affineBasis_eq_extremePoints b

@[simp]
theorem ofAffineBasis_vertices_card {d : ℕ}
  (b : AffineBasis (Fin (d + 1)) ℝ
      (LeanEval.Geometry.SchlafliClassification.E d)) :
    (ofAffineBasis b).vertices.card = d + 1 := by
  rw [ofAffineBasis, Finset.card_image_of_injective _ b.ind.injective,
    Finset.card_univ, Fintype.card_fin]

@[simp]
theorem ofAffineBasis_toSet {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ
      (LeanEval.Geometry.SchlafliClassification.E d)) :
    (ofAffineBasis b).toSet = convexHull ℝ (Set.range b) := by
  simp [ofAffineBasis, ConvexPolytope.toSet]

theorem ofAffineBasis_isFullDim {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ
      (LeanEval.Geometry.SchlafliClassification.E d)) :
    (ofAffineBasis b).IsFullDim := by
  have haff :
      affineSpan ℝ (ofAffineBasis b).toSet = ⊤ := by
    rw [ofAffineBasis_toSet, affineSpan_convexHull]
    exact b.tot
  have hvec :
      vectorSpan ℝ (ofAffineBasis b).toSet = ⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ
      (LeanEval.Geometry.SchlafliClassification.E d)
      (LeanEval.Geometry.SchlafliClassification.E d) haff
  rw [ConvexPolytope.IsFullDim, ConvexPolytope.dim, hvec,
    finrank_top, finrank_euclideanSpace_fin]

private noncomputable def ambientOne (d : ℕ) :
    LeanEval.Geometry.SchlafliClassification.E (d + 1) :=
  ∑ i, EuclideanSpace.single i (1 : ℝ)

private theorem ambientOne_ne_zero (d : ℕ) : ambientOne d ≠ 0 := by
  intro h
  have h0 := congrArg (fun x :
    LeanEval.Geometry.SchlafliClassification.E (d + 1) => x (0 : Fin (d + 1))) h
  simp [ambientOne] at h0

private noncomputable def simplexHyperplane (d : ℕ) :
    Submodule ℝ (LeanEval.Geometry.SchlafliClassification.E (d + 1)) :=
  (ℝ ∙ ambientOne d)ᗮ

private noncomputable def ambientVertex (d : ℕ) (i : Fin (d + 1)) :
    LeanEval.Geometry.SchlafliClassification.E (d + 1) :=
  EuclideanSpace.single i (1 : ℝ) -
    EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)

private theorem ambientVertex_mem (d : ℕ) (i : Fin (d + 1)) :
    ambientVertex d i ∈ simplexHyperplane d := by
  rw [simplexHyperplane, Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [ambientOne, ambientVertex, inner_sub_right, sum_inner,
    EuclideanSpace.inner_single_left]

private noncomputable def hyperplaneVertex (d : ℕ) (i : Fin (d + 1)) :
    simplexHyperplane d :=
  ⟨ambientVertex d i, ambientVertex_mem d i⟩

private theorem ambientVertex_affineIndependent (d : ℕ) :
    AffineIndependent ℝ (ambientVertex d) := by
  have horth :
      Orthonormal ℝ
        (fun i : Fin (d + 1) =>
          EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  have hind :
      AffineIndependent ℝ
        (fun i : Fin (d + 1) =>
          EuclideanSpace.single i (1 : ℝ)) :=
    horth.linearIndependent.affineIndependent
  have hvadd :
      AffineIndependent ℝ
        ((-EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) +ᵥ
          fun i : Fin (d + 1) =>
            EuclideanSpace.single i (1 : ℝ)) := by
    rw [affineIndependent_vadd]
    exact hind
  rw [show ambientVertex d =
      ((-EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) +ᵥ
        fun i : Fin (d + 1) =>
          EuclideanSpace.single i (1 : ℝ)) by
    funext i
    simp only [Pi.vadd_def, vadd_eq_add, ambientVertex, sub_eq_add_neg,
      add_comm]]
  exact hvadd

private theorem hyperplaneVertex_affineIndependent (d : ℕ) :
    AffineIndependent ℝ (hyperplaneVertex d) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hweighted i
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hweighted
  have hambient :
      ∑ j, w j • ambientVertex d j = 0 := by
    have hcoe := congrArg (simplexHyperplane d).subtype hweighted
    simpa only [map_sum, map_smul, map_zero, hyperplaneVertex,
      Submodule.coe_subtype] using hcoe
  have hambientWeighted :
      Finset.univ.weightedVSub (ambientVertex d) w = 0 := by
    rw [Finset.weightedVSub_eq_linear_combination _ hw]
    exact hambient
  exact
    (affineIndependent_iff_of_fintype ℝ
      (ambientVertex d)).mp (ambientVertex_affineIndependent d) w hw
        hambientWeighted i

private theorem simplexHyperplane_finrank (d : ℕ) :
    Module.finrank ℝ (simplexHyperplane d) = d := by
  letI : Fact
      (Module.finrank ℝ
        (LeanEval.Geometry.SchlafliClassification.E (d + 1)) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact Submodule.finrank_orthogonal_span_singleton (ambientOne_ne_zero d)

private noncomputable def hyperplaneCoordinates (d : ℕ) :
    simplexHyperplane d ≃ₗᵢ[ℝ]
      LeanEval.Geometry.SchlafliClassification.E d :=
  by
    letI : Fact
        (Module.finrank ℝ
          (LeanEval.Geometry.SchlafliClassification.E (d + 1)) = d + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact
      (OrthonormalBasis.fromOrthogonalSpanSingleton d
        (ambientOne_ne_zero d)).repr

/-- A labeled regular affine basis in `E d`, obtained from the standard
coordinate simplex in the sum-zero hyperplane. -/
noncomputable def regularAffineBasis (d : ℕ) :
    AffineBasis (Fin (d + 1)) ℝ
      (LeanEval.Geometry.SchlafliClassification.E d) where
  toFun := fun i => hyperplaneCoordinates d (hyperplaneVertex d i)
  ind' := by
    exact
      (hyperplaneCoordinates d).toLinearEquiv.toAffineEquiv.affineIndependent_iff.mpr
        (hyperplaneVertex_affineIndependent d)
  tot' := by
    apply AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one
      ((hyperplaneCoordinates d).toLinearEquiv.toAffineEquiv.affineIndependent_iff.mpr
        (hyperplaneVertex_affineIndependent d)) |>.mpr
    simp

private noncomputable def ambientCoordinatePermutation {d : ℕ}
    (σ : Equiv.Perm (Fin (d + 1))) :
    LeanEval.Geometry.SchlafliClassification.E (d + 1) ≃ₗᵢ[ℝ]
      LeanEval.Geometry.SchlafliClassification.E (d + 1) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ

@[simp]
private theorem ambientCoordinatePermutation_single {d : ℕ}
    (σ : Equiv.Perm (Fin (d + 1))) (i : Fin (d + 1)) (x : ℝ) :
    ambientCoordinatePermutation σ (EuclideanSpace.single i x) =
      EuclideanSpace.single (σ i) x := by
  exact LinearIsometryEquiv.piLpCongrLeft_single σ i x

private theorem ambientCoordinatePermutation_one {d : ℕ}
    (σ : Equiv.Perm (Fin (d + 1))) :
    ambientCoordinatePermutation σ (ambientOne d) = ambientOne d := by
  rw [ambientOne, map_sum]
  simp only [ambientCoordinatePermutation_single]
  exact Fintype.sum_equiv σ
    (fun i => EuclideanSpace.single (σ i) (1 : ℝ))
    (fun i => EuclideanSpace.single i (1 : ℝ))
    (fun _ => rfl)

private theorem ambientCoordinatePermutation_map_hyperplane {d : ℕ}
    (σ : Equiv.Perm (Fin (d + 1))) :
    (simplexHyperplane d).map
        (ambientCoordinatePermutation σ).toLinearEquiv.toLinearMap =
      simplexHyperplane d := by
  rw [simplexHyperplane, Submodule.map_orthogonal_equiv,
    Submodule.map_span]
  simp [ambientCoordinatePermutation_one]

private noncomputable def hyperplaneCoordinatePermutation {d : ℕ}
    (σ : Equiv.Perm (Fin (d + 1))) :
    simplexHyperplane d ≃ₗᵢ[ℝ] simplexHyperplane d :=
  (LinearIsometryEquiv.submoduleMap
      (simplexHyperplane d) (ambientCoordinatePermutation σ)).trans
    (LinearIsometryEquiv.ofEq _ _
      (ambientCoordinatePermutation_map_hyperplane σ))

private noncomputable def hyperplaneVertexPermutation {d : ℕ}
    (σ : Equiv.Perm (Fin (d + 1))) :
    simplexHyperplane d ≃ᵃⁱ[ℝ] simplexHyperplane d :=
  (hyperplaneCoordinatePermutation σ).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ (simplexHyperplane d)
      (hyperplaneVertex d (σ 0)))

@[simp]
private theorem hyperplaneVertexPermutation_apply {d : ℕ}
    (σ : Equiv.Perm (Fin (d + 1))) (i : Fin (d + 1)) :
    hyperplaneVertexPermutation σ (hyperplaneVertex d i) =
      hyperplaneVertex d (σ i) := by
  apply Subtype.ext
  simp [hyperplaneVertexPermutation, hyperplaneCoordinatePermutation,
    ambientCoordinatePermutation, hyperplaneVertex, ambientVertex,
    vadd_eq_add, sub_eq_add_neg]
  abel

/-- The affine isometry of `E d` induced by a permutation of the vertices
of the centered regular simplex. -/
noncomputable def regularAffineBasisPermutation (d : ℕ)
    (σ : Equiv.Perm (Fin (d + 1))) :
    ConvexPolytope.Isom d :=
  ((hyperplaneCoordinates d).symm.toAffineIsometryEquiv.trans
      (hyperplaneVertexPermutation σ)).trans
    (hyperplaneCoordinates d).toAffineIsometryEquiv

@[simp]
theorem regularAffineBasisPermutation_apply (d : ℕ)
    (σ : Equiv.Perm (Fin (d + 1))) (i : Fin (d + 1)) :
    regularAffineBasisPermutation d σ (regularAffineBasis d i) =
      regularAffineBasis d (σ i) := by
  change
    hyperplaneCoordinates d
        (hyperplaneVertexPermutation σ
          ((hyperplaneCoordinates d).symm
            (hyperplaneCoordinates d (hyperplaneVertex d i)))) =
      hyperplaneCoordinates d (hyperplaneVertex d (σ i))
  rw [LinearIsometryEquiv.symm_apply_apply,
    hyperplaneVertexPermutation_apply]

/-- The regular simplex model in ambient dimension `d`. -/
noncomputable def regularSimplex (d : ℕ) : ConvexPolytope d :=
  ofAffineBasis (regularAffineBasis d)

theorem regularSimplex_isFullDim (d : ℕ) :
    (regularSimplex d).IsFullDim :=
  ofAffineBasis_isFullDim (regularAffineBasis d)

@[simp]
theorem regularSimplex_vertices_card (d : ℕ) :
    (regularSimplex d).vertices.card = d + 1 :=
  ofAffineBasis_vertices_card (regularAffineBasis d)

/-- Vertex permutations preserve the centered regular simplex. -/
theorem regularSimplex_permutation_isSymmetry (d : ℕ)
    (σ : Equiv.Perm (Fin (d + 1))) :
    (regularSimplex d).isSymmetry
      (regularAffineBasisPermutation d σ) := by
  rw [ConvexPolytope.isSymmetry, regularSimplex, ofAffineBasis_toSet,
    show
      (regularAffineBasisPermutation d σ : _ → _) ''
          convexHull ℝ (Set.range (regularAffineBasis d)) =
        (regularAffineBasisPermutation d σ).toAffineEquiv.toAffineMap ''
          convexHull ℝ (Set.range (regularAffineBasis d)) by rfl,
    AffineMap.image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨σ i, (regularAffineBasisPermutation_apply d σ i).symm⟩
  · rintro ⟨i, rfl⟩
    refine
      ⟨regularAffineBasis d (σ.symm i), Set.mem_range_self (σ.symm i), ?_⟩
    simp

end Submission.SimplexModels
