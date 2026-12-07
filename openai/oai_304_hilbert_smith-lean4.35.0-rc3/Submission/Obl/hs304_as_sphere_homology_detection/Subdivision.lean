module

public import Submission.Obl.hs304_as_sphere_homology_detection.ASEval
import all Submission.Obl.hs304_as_sphere_homology_detection.ASEval
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

/-!
# Small representatives of integral singular cycles

For an arbitrary family of open neighbourhoods `U x ∋ x` of the points of a space `X`, every
integral singular cycle is homologous to a cycle made of simplices each of which lies in some
`U x`.  This is the barycentric subdivision argument; the subdivision operator, its chain
homotopy to the identity and the mesh estimates are those of
`LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris` (used through `import all`), where
they are applied to covers by two open sets.  Here only the Lebesgue number step is redone for
an arbitrary cover.
-/

public section

set_option autoImplicit false

open Mathoverflow1973 SingularMayerVietoris

noncomputable section

namespace Submission.Obl.hs304_as_sphere_homology_detection

variable {X : Type} [TopologicalSpace X]

/-- Lebesgue number of the cover `σ⁻¹ (U x)` of a simplex. -/
private theorem exists_lebesgue_simplex {n : ℕ} (σ : C(FirstHurewicz.Simplex n, X))
    (U : X → Set X) (hU : ∀ x, IsOpen (U x)) (hxU : ∀ x, x ∈ U x) :
    ∃ δ > 0, ∀ s : Set (FirstHurewicz.Simplex n), Metric.diam s ≤ δ → ∃ x, σ '' s ⊆ U x := by
  have hcover : (Set.univ : Set (FirstHurewicz.Simplex n)) ⊆ ⋃ x, σ ⁻¹' U x := by
    intro t _
    exact Set.mem_iUnion.mpr ⟨σ t, hxU (σ t)⟩
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun x => (hU x).preimage σ.continuous) hcover
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro s hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · exact ⟨σ (SimplexSet.vertex 0), by simp⟩
  · obtain ⟨x, hx⟩ := hball t (Set.mem_univ t)
    refine ⟨x, ?_⟩
    rintro _ ⟨t', ht', rfl⟩
    apply hx
    rw [Metric.mem_ball]
    calc Dist.dist t' t ≤ Metric.diam s :=
          Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace ht' ht
      _ ≤ ε / 2 := hs
      _ < ε := half_lt_self hε

/-- Each subdivided simplex of one singular simplex is eventually small. -/
private theorem simplex_eventually_small {n : ℕ} (σ : C(FirstHurewicz.Simplex n, X))
    (U : X → Set X) (hU : ∀ x, IsOpen (U x)) (hxU : ∀ x, x ∈ U x) :
    ∃ N : ℕ, ∀ k ≥ N,
      ∀ w ∈ ((formalSubdivision (simplexCenter n) (n + 1))^[k]
          (formalSimplex (stdVertices n))).support,
        ∃ x, Set.range (σ.comp (affineSimplex w)) ⊆ U x := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_lebesgue_simplex σ U hU hxU
  obtain ⟨N, hN⟩ := eventually_meshFactor_pow_mul_lt n 1 hδ
  refine ⟨N, fun k hk w hw => ?_⟩
  have hmesh := simplex_formalSubdivision_iterate_mesh (p := n) (n := n) k
    (formalSimplex (stdVertices n)) w hw
  have hdiam : Metric.diam (Set.range (affineSimplex w)) ≤ δ := by
    refine (affineSimplex_diam_le w (D := meshFactor n ^ k) hmesh).trans ?_
    have := (hN k hk).le
    simpa only [mul_one] using this
  obtain ⟨x, hx⟩ := hsmall _ hdiam
  refine ⟨x, ?_⟩
  rw [ContinuousMap.coe_comp, Set.range_comp]
  exact hx

/-- Iterated subdivision eventually makes any chain subordinate to `U`. -/
private theorem eventually_subdivision_mem_smallChains (U : X → Set X) (hU : ∀ x, IsOpen (U x))
    (hxU : ∀ x, x ∈ U x) (n : ℕ) (c : FirstHurewicz.Chains X n) :
    ∃ N : ℕ, ∀ k ≥ N, subdivision X k n c ∈ smallChains U n := by
  classical
  -- one threshold for each simplex of the support of `c`
  have hfin : ∀ s : Finset (FirstHurewicz.SingularSimplex X n), ∃ N : ℕ, ∀ k ≥ N, ∀ σ ∈ s,
      ∀ w ∈ ((formalSubdivision (simplexCenter n) (n + 1))^[k]
          (formalSimplex (stdVertices n))).support,
        ∃ x, Set.range (σ.comp (affineSimplex w)) ⊆ U x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ _ σ hσ => absurd hσ (Finset.notMem_empty σ)⟩
    | @insert σ s _ ih =>
      obtain ⟨N₁, hN₁⟩ := simplex_eventually_small σ U hU hxU
      obtain ⟨N₂, hN₂⟩ := ih
      refine ⟨max N₁ N₂, fun k hk τ hτ => ?_⟩
      rcases Finset.mem_insert.mp hτ with rfl | hτ
      · exact hN₁ k ((le_max_left _ _).trans hk)
      · exact hN₂ k ((le_max_right _ _).trans hk) τ hτ
  obtain ⟨N, hN⟩ := hfin (FirstHurewicz.chainsEquivFinsupp X n c).support
  refine ⟨N, fun k hk => ?_⟩
  apply singularLinearMap_mem_of_support n (subdivision X k n) (smallChains U n) c
  intro σ hσ
  rw [subdivision_simplex]
  apply formalLinearMap_mem_of_support
    ((FirstHurewicz.inducedChain σ n).comp (affineChainMap n n)) (smallChains U n)
  intro w hw
  obtain ⟨x, hx⟩ := hN k hk σ hσ w hw
  simp only [LinearMap.comp_apply, affineChainMap_simplex, FirstHurewicz.inducedChain_simplex]
  exact simplexChain_mem_smallChains U n _ x hx

/-- **Small representatives.** Every integral singular cycle is homologous to a cycle made of
simplices each of which lies in one of the open neighbourhoods `U x`. -/
theorem exists_small_homologous (U : X → Set X) (hU : ∀ x, IsOpen (U x)) (hxU : ∀ x, x ∈ U x)
    (n : ℕ) (z : FirstHurewicz.Chains X n)
    (hz : ((FirstHurewicz.singularComplex X).d n (n - 1)).hom z = 0) :
    ∃ z' ∈ smallChains U n, ∃ b : FirstHurewicz.Chains X (n + 1),
      ((FirstHurewicz.singularComplex X).d (n + 1) n).hom b = z - z' := by
  obtain ⟨N, hN⟩ := eventually_subdivision_mem_smallChains U hU hxU n z
  exact ⟨subdivision X N n z, hN N le_rfl, subdivisionHomotopy X N n z,
    subdivisionHomotopy_boundary_of_cycle N n z hz⟩

end Submission.Obl.hs304_as_sphere_homology_detection
