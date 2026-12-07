import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.BoettcherBoundary

open Set Filter Topology Function Metric

namespace Submission.Obl.root_characteristic_loop_common_access

private lemma frontier_subset_frontier_union {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    frontier A ⊆ frontier (A ∪ B) := by
  intro x hx
  have hxA : x ∈ A := hA.frontier_subset hx
  refine ⟨subset_closure (Or.inl hxA), fun hi => ?_⟩
  have hxB : x ∉ B := fun hxB => disjoint_left.mp hAB hxA hxB
  apply hx.2
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset
    (inter_mem (mem_interior_iff_mem_nhds.mp hi) (hB.isOpen_compl.mem_nhds hxB))
  rintro y ⟨hy, hyB⟩
  exact hy.resolve_right hyB

/-- In a preconnected ambient space, a closed set with preconnected frontier is
preconnected. This applies in the punctured plane as well as in the plane. -/
lemma preconnected_of_preconnected_frontier {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {K : Set X} (hK : IsClosed K)
    (hJ : IsPreconnected (frontier K)) : IsPreconnected K := by
  apply isPreconnected_closed_iff.mpr
  intro U V hU hV hcover hKU hKV
  by_contra hn
  let A := K ∩ U
  let B := K ∩ V
  have hA : IsClosed A := hK.inter hU
  have hB : IsClosed B := hK.inter hV
  have hAB : Disjoint A B := by
    apply disjoint_left.mpr
    rintro x ⟨hxK, hxU⟩ ⟨-, hxV⟩
    exact hn ⟨x, hxK, hxU, hxV⟩
  have hKeq : K = A ∪ B := by
    apply Subset.antisymm
    · intro x hx
      exact (hcover hx).elim (fun hu => Or.inl ⟨hx, hu⟩) (fun hv => Or.inr ⟨hx, hv⟩)
    · rintro x (hx | hx) <;> exact hx.1
  have hAne : A ≠ univ := by
    intro he
    obtain ⟨x, hx⟩ := hKV
    exact disjoint_left.mp hAB (he ▸ mem_univ x) hx
  have hBne : B ≠ univ := by
    intro he
    obtain ⟨x, hx⟩ := hKU
    exact disjoint_left.mp hAB hx (he ▸ mem_univ x)
  obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr ⟨hKU, hAne⟩
  obtain ⟨y, hy⟩ := nonempty_frontier_iff.mpr ⟨hKV, hBne⟩
  have hxJ : x ∈ frontier K := hKeq ▸ frontier_subset_frontier_union hA hB hAB hx
  have hyJ : y ∈ frontier K := by
    rw [hKeq, union_comm]
    exact frontier_subset_frontier_union hB hA hAB.symm hy
  obtain ⟨q, -, hqA, hqB⟩ := isPreconnected_closed_iff.mp hJ A B hA hB
    (hK.frontier_subset.trans (hKeq ▸ subset_rfl))
    ⟨x, hxJ, hA.frontier_subset hx⟩ ⟨y, hyJ, hB.frontier_subset hy⟩
  exact disjoint_left.mp hAB hqA hqB

/-- A cut point of a closed planar set is also a cut point of its frontier. -/
lemma not_preconnected_frontier_sdiff_singleton {K : Set ℂ} (hK : IsClosed K) {z : ℂ}
    (hcut : ¬ IsPreconnected (K \ {z})) : ¬ IsPreconnected (frontier K \ {z}) := by
  intro hJ
  let X : Set ℂ := {z}ᶜ
  have hXo : IsOpen X := isClosed_singleton.isOpen_compl
  letI : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) z).isPreconnected
  have he (S : Set ℂ) : (Subtype.val : X → ℂ) '' ((Subtype.val : X → ℂ) ⁻¹' S) = S \ {z} := by
    rw [Subtype.image_preimage_coe]
    ext x
    simp only [X, mem_inter_iff, mem_compl_iff, mem_singleton_iff, Set.mem_sdiff]
    tauto
  have hfront : frontier ((Subtype.val : X → ℂ) ⁻¹' K) =
      (Subtype.val : X → ℂ) ⁻¹' frontier K :=
    (hXo.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage continuous_subtype_val K).symm
  have hJs : IsPreconnected (frontier ((Subtype.val : X → ℂ) ⁻¹' K)) := by
    rw [hfront, ← Topology.IsEmbedding.subtypeVal.isInducing.isPreconnected_image, he]
    exact hJ
  have hKs := preconnected_of_preconnected_frontier
    (hK.preimage continuous_subtype_val) hJs
  apply hcut
  rw [← he K]
  exact hKs.image _ continuous_subtype_val.continuousOn

/-- A continuous circle parametrization has at least two preimages of any point
whose deletion disconnects its range. -/
lemma two_preimages_of_circle_cut {β : Circle → ℂ} (hβ : Continuous β) {z : ℂ}
    (hcut : ¬ IsPreconnected (range β \ {z})) :
    ∃ ξ η : Circle, ξ ≠ η ∧ β ξ = z ∧ β η = z := by
  classical
  by_contra hn
  apply hcut
  by_cases hz : ∃ ξ, β ξ = z
  · obtain ⟨ξ, hξ⟩ := hz
    have hone : ∀ η, β η = z → η = ξ := by
      intro η hη
      by_contra hne
      exact hn ⟨η, ξ, hne, hη, hξ⟩
    have he : β '' ({ξ}ᶜ : Set Circle) = range β \ {z} := by
      ext w
      constructor
      · rintro ⟨η, hη, rfl⟩
        exact ⟨mem_range_self η, fun he => hη (hone η he)⟩
      · rintro ⟨⟨η, rfl⟩, hη⟩
        exact ⟨η, fun he => hη (he ▸ hξ), rfl⟩
    rw [← he]
    exact (Circle.isPathConnected_compl_singleton ξ).isConnected.isPreconnected.image _ hβ.continuousOn
  · have he : range β \ {z} = range β := by
      apply sdiff_eq_left.mpr
      apply disjoint_left.mpr
      rintro w ⟨ξ, rfl⟩ hw
      exact hz ⟨ξ, hw⟩
    rw [he]
    exact isPreconnected_range hβ

/-- The root-cut hypothesis forces at least two distinct external ray angles
to land at the marked point. Their periodicity is a further dynamical question. -/
lemma BoettcherData.two_root_landings {c z : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) (hl : UniformRadialLanding b.symm)
    (hroot : ¬ IsPreconnected (filledSet c \ {z})) :
    ∃ ξ η : Circle, ξ ≠ η ∧ externalLanding b.symm ξ = z ∧ externalLanding b.symm η = z := by
  apply two_preimages_of_circle_cut (hl.continuous_externalLanding h.inverse_continuousOn)
  rw [h.range_externalLanding hl]
  exact not_preconnected_frontier_sdiff_singleton (isClosed_filledSet c) hroot

end Submission.Obl.root_characteristic_loop_common_access
