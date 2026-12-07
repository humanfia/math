import Submission.SingularExcision.Cone

/-!
# Affine singular simplices

Convex combinations, affine singular chains, barycenters, and convex cone estimates.
-/

namespace Submission.SingularExcision

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial

universe u v w

/-! ## Convex combinations and affine singular simplices -/

section ConvexCombination

variable {ι : Type u} {D : Set (ι → ℝ)} (hConvex : Convex ℝ D)

/-- The convex combination of vertices with coefficients in a standard simplex. -/
def convexCombination {ι' : Type v} [Fintype ι'] [Nonempty ι'] (vertices : ι' → D)
    (coeffs : stdSimplex ℝ ι') : D :=
  ⟨∑ i, coeffs i • (vertices i : ι → ℝ),
    hConvex.sum_mem (fun i _ ↦ stdSimplex.zero_le coeffs i) (stdSimplex.sum_eq_one coeffs)
      (fun i _ ↦ (vertices i).property)⟩

lemma convexCombination_continuous_underlying {ι' : Type v} [Fintype ι'] [Nonempty ι'] :
    Continuous fun p : (ι' → D) × stdSimplex ℝ ι' ↦
      (∑ i, p.2 i • (p.1 i : ι → ℝ) : ι → ℝ) := by
  refine continuous_pi ?_
  intro j
  simp_rw [Finset.sum_apply, Pi.smul_apply]
  apply continuous_finsetSum
  intro i _
  have hc0 : Continuous fun p : (ι' → D) × stdSimplex ℝ ι' ↦ (p.2 : ι' → ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hc : Continuous fun p : (ι' → D) × stdSimplex ℝ ι' ↦ p.2 i :=
    (continuous_apply i).comp hc0
  have hv : Continuous fun p : (ι' → D) × stdSimplex ℝ ι' ↦ p.1 i :=
    (continuous_apply i).comp continuous_fst
  have hv' : Continuous fun p : (ι' → D) × stdSimplex ℝ ι' ↦
      ((p.1 i : D) : ι → ℝ) :=
    hv.subtype_val
  have hvj : Continuous fun p : (ι' → D) × stdSimplex ℝ ι' ↦
      ((p.1 i : D) : ι → ℝ) j :=
    (continuous_apply j).comp hv'
  exact hc.smul hvj

lemma convexCombination_continuous {ι' : Type v} [Fintype ι'] [Nonempty ι'] :
    Continuous fun p : (ι' → D) × stdSimplex ℝ ι' ↦
      convexCombination hConvex p.1 p.2 := by
  exact (convexCombination_continuous_underlying).subtype_mk
    (fun p ↦ (convexCombination hConvex p.1 p.2).property)

/-- The affine singular simplex determined by its vertices. -/
def singularSimplexOfVertices {n : ℕ} (vertices : Fin (n + 1) → D) :
    C(stdSimplex ℝ (Fin (n + 1)), D) :=
  ⟨fun coeffs ↦ convexCombination hConvex vertices coeffs,
    (convexCombination_continuous hConvex).comp (continuous_const.prodMk continuous_id)⟩

lemma singularSimplexOfVertices_apply_vertex {n : ℕ} (vertices : Fin (n + 1) → D)
    (i : Fin (n + 1)) :
    singularSimplexOfVertices hConvex vertices (stdSimplex.vertex i) = vertices i := by
  apply Subtype.ext
  simp [singularSimplexOfVertices, convexCombination, stdSimplex.vertex]

lemma vertices_apply_mem_range_singularSimplexOfVertices {n : ℕ}
    (vertices : Fin (n + 1) → D) (i : Fin (n + 1)) :
    vertices i ∈ Set.range (singularSimplexOfVertices hConvex vertices) :=
  ⟨stdSimplex.vertex i, singularSimplexOfVertices_apply_vertex hConvex vertices i⟩

lemma SimplexCategory.singularSimplexOfVertices_comp_map {x y : SimplexCategory} (f : x ⟶ y)
    (vertices : Fin (y.len + 1) → D) :
    (singularSimplexOfVertices hConvex vertices).comp
        ⟨stdSimplex.map f.toOrderHom,
          stdSimplex.continuous_map f.toOrderHom⟩ =
      singularSimplexOfVertices hConvex (vertices ∘ f.toOrderHom) := by
  ext p k
  change (∑ i, (stdSimplex.map f.toOrderHom p) i • (vertices i : ι → ℝ)) k =
    (∑ i, p i • (vertices (f.toOrderHom i) : ι → ℝ)) k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ f.toOrderHom
    (fun i ↦ p i * (vertices (f.toOrderHom i) : ι → ℝ) k)]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

/-- Taking a face of an affine singular simplex restricts its list of vertices. -/
lemma singularSimplexOfVertices_face {n : ℕ}
    (vertices : Fin (n + 2) → D) (k : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of D)).δ k
        ((Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n + 1⦌)).symm
          (singularSimplexOfVertices hConvex vertices)) =
      (Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n⦌)).symm
        (singularSimplexOfVertices hConvex (vertices ∘ k.succAbove)) := by
  apply (Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n⦌)).injective
  rw [Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro z
  rw [Submission.legacyObjEquiv_δ_apply]
  have h := congrArg (fun f ↦ f z)
    (SimplexCategory.singularSimplexOfVertices_comp_map hConvex
      (SimplexCategory.δ k) vertices)
  exact h

/-- A singular simplex in a convex subset is affine when it is induced by its vertices. -/
def affineSingularSimplex (n : ℕ)
    (σ : (TopCat.toSSet.obj (TopCat.of D)).obj (Opposite.op ⦋n⦌)) : Prop :=
  ∃ vertices : Fin (n + 1) → D,
    (Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n⦌)) σ =
      singularSimplexOfVertices hConvex vertices

/-- The submodule of singular chains spanned by affine singular simplices. -/
def affineSubmodule (R : Type u) [Ring R] (n : ℕ) :
    Submodule R (((singularChainComplex R).obj (TopCat.of D)).X n) :=
  spannedBySat R (((singularChainComplex R).obj (TopCat.of D)).X n)
    (singularChainComplexBasis R (TopCat.of D) n)
    { σ | affineSingularSimplex hConvex n σ }

lemma exists_boundedDiamSubmodule_le_boundedBySubmodule
    (hCompact : IsCompact D) (R : Type u) [Ring R] [Fintype ι]
    (cov : Set (Set D)) (cov_open : ∀ s, s ∈ cov → IsOpen s)
    (hcov : ⋃₀ cov = Set.univ) (cov_nonempty : cov.Nonempty) (n : ℕ) :
    ∃ δ : NNReal, 0 < δ ∧
      boundedDiamSubmodule R D δ n ≤ boundedBySubmodule R cov n := by
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hCompact
  obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric_sUnion
    isCompact_univ cov_open (by simp [hcov])
  refine ⟨Real.toNNReal (δ / 2), by simpa [Real.toNNReal_pos] using half_pos hδ, ?_⟩
  apply boundedBySubmodule_mono_of_refinement
  intro s hs
  rcases hs with ⟨hsBounded, hsDiam⟩
  by_cases hne : s.Nonempty
  · rcases hne with ⟨x, hx⟩
    rcases hLeb x (Set.mem_univ x) with ⟨t, ht, hball⟩
    refine ⟨t, ht, fun y hy ↦ hball ?_⟩
    rw [Metric.mem_ball]
    calc
      dist y x ≤ Metric.diam s := Metric.dist_le_diam_of_mem hsBounded hy hx
      _ ≤ (Real.toNNReal (δ / 2) : ℝ) := hsDiam
      _ = δ / 2 := Real.coe_toNNReal (δ / 2) (le_of_lt (half_pos hδ))
      _ < δ := half_lt_self hδ
  · rcases cov_nonempty with ⟨t, ht⟩
    exact ⟨t, ht, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩

lemma affineSimplex_dist_maximized {n : ℕ} [Fintype ι] (vertices : Fin (n + 1) → D)
    (x₀ : D) (p : stdSimplex ℝ (Fin (n + 1))) :
    dist x₀ (singularSimplexOfVertices hConvex vertices p) ≤
      ⨆ i : Fin (n + 1), dist x₀ (vertices i) := by
  have hp : (∑ i, p i • (vertices i : ι → ℝ)) ∈
      _root_.convexHull ℝ (Set.range fun i ↦ (vertices i : ι → ℝ)) := by
    rw [← Finset.affineCombination_eq_linear_combination Finset.univ _ _
      (stdSimplex.sum_eq_one p)]
    exact affineCombination_mem_convexHull
      (fun i _ ↦ stdSimplex.zero_le p i) (stdSimplex.sum_eq_one p)
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := convexHull_exists_dist_ge hp (x₀ : ι → ℝ)
  rw [Subtype.dist_eq]
  calc
    dist (x₀ : ι → ℝ) (∑ j, p j • (vertices j : ι → ℝ)) =
        dist (∑ j, p j • (vertices j : ι → ℝ)) x₀ := dist_comm _ _
    _ ≤ dist (vertices i : ι → ℝ) x₀ := hi
    _ = dist x₀ (vertices i) := by rw [dist_comm, Subtype.dist_eq]
    _ ≤ ⨆ j : Fin (n + 1), dist x₀ (vertices j) :=
      le_ciSup (Finite.bddAbove_range fun j : Fin (n + 1) ↦ dist x₀ (vertices j)) i

lemma singularSimplexOfVertices_isBounded {n : ℕ} [Finite ι] (vertices : Fin (n + 1) → D) :
    Bornology.IsBounded (Set.range (singularSimplexOfVertices hConvex vertices)) := by
  letI := Fintype.ofFinite ι
  letI : CompactSpace (stdSimplex ℝ (Fin (n + 1))) :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (n + 1)))
  exact (isCompact_range (singularSimplexOfVertices hConvex vertices).continuous).isBounded

lemma affineSimplex_diam {n : ℕ} [Fintype ι] (vertices : Fin (n + 1) → D) :
    Metric.diam (Set.range (singularSimplexOfVertices hConvex vertices)) =
      ⨆ (i : Fin (n + 1)) (j : Fin (n + 1)), dist (vertices i) (vertices j) := by
  let pairDist : Fin (n + 1) × Fin (n + 1) → ℝ :=
    fun p ↦ dist (vertices p.1) (vertices p.2)
  have hPairBound : BddAbove (Set.range pairDist) := Finite.bddAbove_range pairDist
  have hProd : (⨆ p, pairDist p) =
      ⨆ (i : Fin (n + 1)) (j : Fin (n + 1)), dist (vertices i) (vertices j) :=
    ciSup_prod hPairBound
  apply le_antisymm
  · rw [← hProd]
    refine Metric.diam_le_of_forall_dist_le ?_ ?_
    · exact (dist_nonneg : 0 ≤ pairDist (0, 0)).trans
        (le_ciSup hPairBound (0, 0))
    · rintro a ⟨p, rfl⟩ b ⟨q, rfl⟩
      refine (affineSimplex_dist_maximized hConvex vertices
        (singularSimplexOfVertices hConvex vertices p) q).trans ?_
      apply ciSup_le
      intro i
      rw [dist_comm]
      refine (affineSimplex_dist_maximized hConvex vertices (vertices i) p).trans ?_
      apply ciSup_le
      intro j
      exact le_ciSup hPairBound (i, j)
  · apply ciSup_le
    intro i
    apply ciSup_le
    intro j
    exact Metric.dist_le_diam_of_mem
      (singularSimplexOfVertices_isBounded hConvex vertices)
      (vertices_apply_mem_range_singularSimplexOfVertices hConvex vertices i)
      (vertices_apply_mem_range_singularSimplexOfVertices hConvex vertices j)

namespace Convex

/-- The barycenter of a nonempty finite family of points in a convex set. -/
def barycenter' {n : ℕ} (vertices : Fin (n + 1) → D) : D :=
  convexCombination hConvex vertices stdSimplex.barycenter

end Convex

lemma barycenter_dist_vertex_bound {n : ℕ} [Fintype ι] (vertices : Fin (n + 1) → D)
    (i : Fin (n + 1)) : dist (Convex.barycenter' hConvex vertices) (vertices i) ≤
      (n : ℝ) / (n + 1) * Metric.diam (Set.range vertices) := by
  have hRangeBounded : Bornology.IsBounded (Set.range vertices) :=
    Set.Finite.isBounded (Set.finite_range vertices)
  rw [Subtype.dist_eq, dist_eq_norm]
  calc
    ‖(∑ j, (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))) j •
        (vertices j : ι → ℝ)) - (vertices i : ι → ℝ)‖ =
        ‖∑ j, (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))) j •
          ((vertices j : ι → ℝ) - (vertices i : ι → ℝ))‖ := by
      congr 1
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, stdSimplex.sum_eq_one, one_smul]
    _ ≤ ∑ j, ‖(stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))) j •
        ((vertices j : ι → ℝ) - (vertices i : ι → ℝ))‖ := norm_sum_le _ _
    _ = ∑ j, ((n + 1 : ℝ)⁻¹ * dist (vertices j) (vertices i)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_smul]
      have hb : (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))) j =
          ((n + 1 : ℝ)⁻¹) := by
        change (Fintype.card (Fin (n + 1)) : ℝ)⁻¹ = _
        simp
      rw [hb, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, ← Subtype.dist_eq]
    _ = ∑ j ∈ Finset.univ.erase i,
        ((n + 1 : ℝ)⁻¹ * dist (vertices j) (vertices i)) := by
      symm
      apply Finset.sum_erase
      simp
    _ ≤ ∑ _j ∈ Finset.univ.erase i,
        ((n + 1 : ℝ)⁻¹ * Metric.diam (Set.range vertices)) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem hRangeBounded (Set.mem_range_self j) (Set.mem_range_self i))
        (by positivity)
    _ = (n : ℝ) / (n + 1) * Metric.diam (Set.range vertices) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i)]
      simp [div_eq_mul_inv, mul_assoc]

/-- The straight-line contraction of a convex set to a chosen point. -/
def convexContraction (b : D) : TopCat.Homotopy (𝟙 (TopCat.of D))
    (TopCat.ofHom (ContinuousMap.const D b)) where
  toFun p :=
    ⟨AffineMap.lineMap (p.2 : ι → ℝ) (b : ι → ℝ) (p.1 : ℝ),
      hConvex.lineMap_mem p.2.property b.property p.1.property⟩
  continuous_toFun := by
    exact ((ContinuousMap.Homotopy.affine
      (⟨fun x : D ↦ (x : ι → ℝ), continuous_subtype_val⟩ : C(D, ι → ℝ))
      (ContinuousMap.const D (b : ι → ℝ))).continuous).subtype_mk _
  map_zero_left x := by
    apply Subtype.ext
    simp
  map_one_left x := by
    apply Subtype.ext
    simp

lemma coneConstructionLiftSimplex_singularSimplexOfVertices
    {n : ℕ} (vertices : Fin (n + 1) → D) (b : D) :
    coneConstructionLiftSimplex b (convexContraction hConvex b)
        (singularSimplexOfVertices hConvex vertices) =
      singularSimplexOfVertices hConvex (Fin.cons b vertices) := by
  apply ContinuousMap.ext
  intro z
  rcases qContinuousMap_surjective n z with ⟨p, rfl⟩
  have hspec := congrArg (fun f ↦ f p)
    (coneConstructionLiftSimplex_spec b (convexContraction hConvex b)
      (singularSimplexOfVertices hConvex vertices))
  change coneConstructionLiftSimplex b (convexContraction hConvex b)
      (singularSimplexOfVertices hConvex vertices) (qMap n p.1 p.2) =
    coneCylinder b (convexContraction hConvex b)
      (singularSimplexOfVertices hConvex vertices) p at hspec
  change coneConstructionLiftSimplex b (convexContraction hConvex b)
      (singularSimplexOfVertices hConvex vertices) (qMap n p.1 p.2) =
    singularSimplexOfVertices hConvex (Fin.cons b vertices) (qMap n p.1 p.2)
  rw [hspec]
  apply Subtype.ext
  change AffineMap.lineMap
      (∑ i, p.2 i • (vertices i : ι → ℝ)) (b : ι → ℝ) (p.1 : ℝ) =
    ∑ i, qMap n p.1 p.2 i •
      ((@Fin.cons (n + 1) (fun _ ↦ D) b vertices i : D) : ι → ℝ)
  conv_rhs => rw [Fin.sum_univ_succ]
  change AffineMap.lineMap
      (∑ i, p.2 i • (vertices i : ι → ℝ)) (b : ι → ℝ) (p.1 : ℝ) =
    (p.1 : ℝ) • (b : ι → ℝ) +
      ∑ i, ((1 - (p.1 : ℝ)) * p.2 i) • (vertices i : ι → ℝ)
  ext k
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
    Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

end ConvexCombination

lemma singularSimplexOfVertices_eq_id {n : ℕ} :
    singularSimplexOfVertices (convex_stdSimplex ℝ (Fin (n + 1)))
        (fun i ↦ (stdSimplex.vertex i : stdSimplex ℝ (Fin (n + 1)))) =
      ContinuousMap.id (stdSimplex ℝ (Fin (n + 1))) := by
  ext p i
  change (∑ x, p x • Pi.single x 1) i = p i
  simpa using congrFun (pi_eq_sum_univ' p).symm i

end

end Submission.SingularExcision
