import Submission.KlainSimplexCancellation

open LeanEval.ConvexGeometry
open Filter
open scoped Classical Topology

namespace Submission

structure SimplexCutDecomposition {n : ℕ} (root : ConvexBody (E (n + 2))) where
  tree : ConvexCutTree root
  simplex_leaf :
    ∀ leaf ∈ tree.leaves,
      ∃ simplex : Affine.Simplex ℝ (E (n + 2)) (n + 2),
        leaf = simplexBody simplex

theorem SimplexCutDecomposition.normalized_eq_zero
    {n : ℕ} {root : ConvexBody (E (n + 2))}
    (decomposition : SimplexCutDecomposition root)
    (hlower : NormalizedSimpleClassification (n + 1))
    (f : valuations (n + 2))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 2)) → ℝ)) :
    (normalizeSimpleValuation f : ConvexBody (E (n + 2)) → ℝ) root = 0 := by
  let normalized := normalizeSimpleValuation f
  have hnormalizedSimple :
      IsSimpleValuation (normalized : ConvexBody (E (n + 2)) → ℝ) :=
    normalizeSimpleValuation_isSimple f hsimple
  rw [decomposition.tree.simpleValuation_eq_sum normalized hnormalizedSimple]
  apply List.sum_eq_zero
  intro value hvalue
  rw [List.mem_map] at hvalue
  obtain ⟨leaf, hleaf, rfl⟩ := hvalue
  obtain ⟨simplex, rfl⟩ := decomposition.simplex_leaf leaf hleaf
  exact normalizeSimpleValuation_simplexBody_eq_zero_add_two
    hlower f hsimple simplex

theorem normalizeSimpleValuation_polytope_eq_zero_of_decomposition
    {n : ℕ} (hlower : NormalizedSimpleClassification (n + 1))
    (f : valuations (n + 2))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 2)) → ℝ))
    {body : ConvexBody (E (n + 2))}
    (_hpolytope : IsPolytopeBody body)
    (decomposition : SimplexCutDecomposition body) :
    (normalizeSimpleValuation f : ConvexBody (E (n + 2)) → ℝ) body = 0 :=
  decomposition.normalized_eq_zero hlower f hsimple

theorem normalizeSimpleValuation_eq_zero_of_polytope_decompositions
    {n : ℕ} (hlower : NormalizedSimpleClassification (n + 1))
    (f : valuations (n + 2))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 2)) → ℝ))
    (decompositions :
      ∀ body : ConvexBody (E (n + 2)), IsPolytopeBody body →
        SimplexCutDecomposition body)
    (body : ConvexBody (E (n + 2))) :
    (normalizeSimpleValuation f : ConvexBody (E (n + 2)) → ℝ) body = 0 := by
  let normalized := normalizeSimpleValuation f
  obtain ⟨polytopes, hpolytopes, hpolytopes_tendsto⟩ :=
    exists_polytopeBody_tendsto body
  have hvalues_tendsto :
      Tendsto
        (fun index =>
          (normalized : ConvexBody (E (n + 2)) → ℝ) (polytopes index))
        atTop
        (𝓝 ((normalized : ConvexBody (E (n + 2)) → ℝ) body)) :=
    normalized.2.1.continuousAt.tendsto.comp hpolytopes_tendsto
  have hvalues :
      (fun index =>
        (normalized : ConvexBody (E (n + 2)) → ℝ) (polytopes index)) =
        fun _ => 0 := by
    funext index
    exact (decompositions (polytopes index) (hpolytopes index)).normalized_eq_zero
      hlower f hsimple
  rw [hvalues] at hvalues_tendsto
  exact tendsto_nhds_unique hvalues_tendsto
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

end Submission
