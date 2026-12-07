-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/BuildZ.lean.
import Mathlib

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.BuildZ
section

open Set

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_build_Z.exists_circle_map_of_compatible_lift, obligation o004, Submission/Obl/hs_build_Z/CircleObstruction.lean:71-94, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_build_Z | open Set
/-- Glue a circle-valued map equal to one on one closed piece and to a specified
exponential on another closed piece. -/
theorem exists_circle_map_of_compatible_lift
    {X : Type*} [TopologicalSpace X] {K L : Set X}
    (hK : IsClosed K) (hL : IsClosed L)
    {g : X → ℝ} (hg : ContinuousOn g L)
    (hcompat : ∀ x ∈ K ∩ L, Circle.exp (g x) = 1) :
    ∃ f : X → Circle, ContinuousOn f (K ∪ L) ∧
      (∀ x ∈ K, f x = 1) ∧ (∀ x ∈ L, f x = Circle.exp (g x)) := by
  classical
  let f : X → Circle := fun x => if x ∈ K then 1 else Circle.exp (g x)
  have hfK : ∀ x ∈ K, f x = 1 := by
    intro x hx
    simp [f, hx]
  have hfL : ∀ x ∈ L, f x = Circle.exp (g x) := by
    intro x hx
    by_cases hxK : x ∈ K
    · simpa [f, hxK] using (hcompat x ⟨hxK, hx⟩).symm
    · simp [f, hxK]
  have hfcK : ContinuousOn f K :=
    (continuousOn_const : ContinuousOn (fun _ : X => (1 : Circle)) K).congr hfK
  have hfcL : ContinuousOn f L :=
    (Circle.exp.continuous.comp_continuousOn hg).congr hfL
  exact ⟨f, hfcK.union_of_isClosed hfcL hK hL, hfK, hfL⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.BuildZ

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.BuildZ
section

open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_build_Z.connectedComponentIn_eq_of_common_point, obligation o004, Submission/Obl/hs_build_Z/Filling.lean:16-21, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_build_Z | open Set Topology
/-- Two connected components of the same set that meet are equal. -/
theorem connectedComponentIn_eq_of_common_point
    {X : Type*} [TopologicalSpace X] {S : Set X} {x y z : X}
    (hx : z ∈ connectedComponentIn S x) (hy : z ∈ connectedComponentIn S y) :
    connectedComponentIn S x = connectedComponentIn S y :=
  (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_build_Z.isClosed_component_union, obligation o004, Submission/Obl/hs_build_Z/Filling.lean:23-40, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_build_Z | open Set Topology
/-- A component of the complement of a closed set is closed relative to that
complement. Here it is expressed as a closed union with the original set. -/
theorem isClosed_component_union
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {K : Set X} (hK : IsClosed K) (x : X) :
    IsClosed (connectedComponentIn Kᶜ x ∪ K) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hyC : y ∉ connectedComponentIn Kᶜ x := fun h => hy (Or.inl h)
  have hyK : y ∈ Kᶜ := fun h => hy (Or.inr h)
  apply Filter.mem_of_superset
    ((hK.isOpen_compl.connectedComponentIn (x := y)).mem_nhds (mem_connectedComponentIn hyK))
  intro z hz
  rintro (hzC | hzK)
  · have heq := connectedComponentIn_eq_of_common_point hzC hz
    exact hyC (heq.symm ▸ mem_connectedComponentIn hyK)
  · exact connectedComponentIn_subset Kᶜ y hz hzK

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_build_Z.closure_component_subset_union, obligation o004, Submission/Obl/hs_build_Z/Filling.lean:42-48, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_build_Z | open Set Topology
/-- A complementary component acquires limit points only within itself or the
original closed set. -/
theorem closure_component_subset_union
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {K : Set X} (hK : IsClosed K) (x : X) :
    closure (connectedComponentIn Kᶜ x) ⊆ connectedComponentIn Kᶜ x ∪ K :=
  closure_minimal subset_union_left (isClosed_component_union hK x)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_build_Z.frontier_component_subset, obligation o004, Submission/Obl/hs_build_Z/Filling.lean:50-61, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_build_Z | open Set Topology
/-- The boundary of each complementary component lies in the original set. -/
theorem frontier_component_subset
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {K : Set X} (hK : IsClosed K) (x : X) :
    frontier (connectedComponentIn Kᶜ x) ⊆ K := by
  intro z hz
  have hzcl : z ∈ closure (connectedComponentIn Kᶜ x) := frontier_subset_closure hz
  rcases closure_component_subset_union hK x hzcl with hzC | hzK
  · have hznot := disjoint_frontier_iff_isOpen.mpr
      (hK.isOpen_compl.connectedComponentIn (x := x))
    exact False.elim ((Set.disjoint_left.mp hznot) hz hzC)
  · exact hzK

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_build_Z.closure_component_inter_nonempty, obligation o004, Submission/Obl/hs_build_Z/Filling.lean:63-77, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_build_Z | open Set Topology
/-- In a connected ambient space, every complementary component of a nonempty
closed set has a boundary point on that set. -/
theorem closure_component_inter_nonempty
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
    {K : Set X} (hK : IsClosed K) (hKne : K.Nonempty) {x : X} (hx : x ∈ Kᶜ) :
    (closure (connectedComponentIn Kᶜ x) ∩ K).Nonempty := by
  have hCne : (connectedComponentIn Kᶜ x).Nonempty :=
    ⟨x, mem_connectedComponentIn hx⟩
  have hCuniv : connectedComponentIn Kᶜ x ≠ univ := by
    intro h
    obtain ⟨z, hz⟩ := hKne
    have hzC : z ∈ connectedComponentIn Kᶜ x := by rw [h]; trivial
    exact connectedComponentIn_subset Kᶜ x hzC hz
  obtain ⟨z, hz⟩ := nonempty_frontier_iff.mpr ⟨hCne, hCuniv⟩
  exact ⟨z, frontier_subset_closure hz, frontier_component_subset hK x hz⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_build_Z.isConnected_union_compl_component, obligation o004, Submission/Obl/hs_build_Z/Filling.lean:102-138, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_build_Z | open Set Topology
/-- Filling complementary components preserves connectedness after adjoining
another set: only the union with the original set needs to be connected. -/
theorem isConnected_union_compl_component
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
    {A K : Set X} (hKclosed : IsClosed K) (hKne : K.Nonempty)
    (hAK : IsConnected (A ∪ K)) (x : X) :
    IsConnected (A ∪ (connectedComponentIn Kᶜ x)ᶜ) := by
  have hKC : K ⊆ (connectedComponentIn Kᶜ x)ᶜ :=
    fun z hz hzC => connectedComponentIn_subset Kᶜ x hzC hz
  have hbase : A ∪ K ⊆ A ∪ (connectedComponentIn Kᶜ x)ᶜ :=
    union_subset_union Subset.rfl hKC
  obtain ⟨b, hb⟩ := hAK.nonempty
  refine ⟨⟨b, hbase hb⟩, isPreconnected_of_forall b ?_⟩
  intro y hy
  by_cases hybase : y ∈ A ∪ K
  · exact ⟨A ∪ K, hbase, hb, hybase, hAK.isPreconnected⟩
  · have hyK : y ∈ Kᶜ := fun h => hybase (Or.inr h)
    have hyC : y ∉ connectedComponentIn Kᶜ x := by
      rcases hy with hyA | hyC
      · exact False.elim (hybase (Or.inl hyA))
      · exact hyC
    have hCy : IsConnected (connectedComponentIn Kᶜ y) :=
      isConnected_connectedComponentIn_iff.mpr hyK
    have hmeet : ((A ∪ K) ∩ closure (connectedComponentIn Kᶜ y)).Nonempty := by
      obtain ⟨z, hzcl, hzK⟩ := closure_component_inter_nonempty hKclosed hKne hyK
      exact ⟨z, Or.inr hzK, hzcl⟩
    have hconn := hAK.union hmeet hCy.closure
    refine ⟨(A ∪ K) ∪ closure (connectedComponentIn Kᶜ y), ?_, Or.inl hb,
      Or.inr (subset_closure (mem_connectedComponentIn hyK)), hconn.isPreconnected⟩
    refine union_subset hbase ?_
    intro z hzcl
    apply Or.inr
    rcases closure_component_subset_union hKclosed y hzcl with hzCy | hzK
    · intro hzCx
      have heq := connectedComponentIn_eq_of_common_point hzCx hzCy
      exact hyC (heq.symm ▸ mem_connectedComponentIn hyK)
    · exact hKC hzK

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_build_Z.isConnected_compl_component, obligation o004, Submission/Obl/hs_build_Z/Filling.lean:140-147, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_build_Z | open Set Topology
/-- The complement of any complementary component of a closed connected set is
connected. This is the connectedness part of filling bounded components. -/
theorem isConnected_compl_component
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
    {K : Set X} (hKclosed : IsClosed K) (hK : IsConnected K) (x : X) :
    IsConnected (connectedComponentIn Kᶜ x)ᶜ := by
  simpa only [empty_union] using isConnected_union_compl_component (A := ∅)
    hKclosed hK.nonempty (by simpa only [empty_union] using hK) x

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.BuildZ

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.BuildZ
section

open Set
open scoped unitInterval

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_build_Z.first_return_mem_frontier, obligation o004, Submission/Obl/hs_build_Z/FirstReturn.lean:37-51, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_build_Z | open Set | open scoped unitInterval
/-- A positive first-return point is on the boundary of the closed set. -/
theorem first_return_mem_frontier
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsClosed K)
    {x y : X} (r : Path x y) {t : I} (ht : 0 < (t : ℝ)) (hrt : r t ∈ K)
    (hfirst : ∀ s : I, 0 < (s : ℝ) → (s : ℝ) < t → r s ∉ K) :
    r t ∈ frontier K := by
  rw [frontier_eq_closure_inter_closure, hK.closure_eq]
  refine ⟨hrt, ?_⟩
  have htcl : t ∈ closure (Ioo (0 : I) t) := by
    rw [closure_Ioo (ne_of_lt (show (0 : I) < t from ht))]
    exact ⟨le_of_lt ht, le_rfl⟩
  apply closure_mono (s := r '' Ioo (0 : I) t) ?_
    (mem_closure_image r.continuous.continuousAt htcl)
  rintro _ ⟨s, hs, rfl⟩
  exact hfirst s hs.1 hs.2

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.BuildZ
