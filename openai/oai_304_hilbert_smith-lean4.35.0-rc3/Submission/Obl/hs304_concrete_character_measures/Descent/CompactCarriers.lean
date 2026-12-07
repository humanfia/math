-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CompactCarriers.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.ConvexNeighborhoods
import Submission.Lib.HS304SheafWitt.Basic

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory Set TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt

noncomputable section

variable {n : ℕ} (W : Opens (EuclideanSpace ℝ (Fin n))) (x₀ : W)

/-- Compact connected carriers containing a fixed chart point form the
directed family used to enclose finite source constructions. -/
structure CompactChartCarrier where
  carrier : Set (EuclideanSpace ℝ (Fin n))
  compact : IsCompact carrier
  connected : IsConnected carrier
  finiteCover : FiniteConvexCover carrier
  subset : carrier ⊆ W
  point_mem : (x₀ : EuclideanSpace ℝ (Fin n)) ∈ carrier

namespace CompactChartCarrier

variable {W x₀} (R : CompactChartCarrier W x₀)

def space : TestSpace where
  top := TopCat.of R.carrier
  euclidean := ⟨n, R.carrier, R.compact.isClosed.isLocallyClosed, ⟨Homeomorph.refl _⟩⟩

def inclusion : C(R.space.top, (TestSpace.euclideanOpen n W).top) :=
  ⟨fun x => ⟨x.val, R.subset x.property⟩,
    continuous_subtype_val.subtype_mk (fun x => R.subset x.property)⟩

theorem inclusion_closed : IsClosedEmbedding R.inclusion := by
  letI : CompactSpace R.space.top := isCompact_iff_compactSpace.mp R.compact
  letI : T2Space (TestSpace.euclideanOpen n W).top := by
    change T2Space W
    infer_instance
  apply R.inclusion.continuous.isClosedEmbedding
  intro x y h
  exact Subtype.ext (congrArg (fun z : W => (z : EuclideanSpace ℝ (Fin n))) h)

def union (S : CompactChartCarrier W x₀) : CompactChartCarrier W x₀ where
  carrier := R.carrier ∪ S.carrier
  compact := R.compact.union S.compact
  connected := R.connected.union ⟨(x₀ : EuclideanSpace ℝ (Fin n)), R.point_mem, S.point_mem⟩
    S.connected
  finiteCover := by
    obtain ⟨F, hF, hFR⟩ := R.finiteCover
    obtain ⟨G, hG, hGS⟩ := S.finiteCover
    refine ⟨F ∪ G, ?_, ?_⟩
    · intro C hC
      exact (Finset.mem_union.mp hC).elim (hF C) (hG C)
    · rw [← hFR, ← hGS]
      ext x
      simp only [mem_union, mem_iUnion, exists_prop, Finset.mem_union, or_and_right, exists_or]
  subset := union_subset R.subset S.subset
  point_mem := Or.inl R.point_mem

theorem subset_union_left (S : CompactChartCarrier W x₀) :
    R.carrier ⊆ (R.union S).carrier := Set.subset_union_left

theorem subset_union_right (S : CompactChartCarrier W x₀) :
    S.carrier ⊆ (R.union S).carrier := Set.subset_union_right

end CompactChartCarrier

/-- Every compact source image in the connected chart lies in a carrier,
and in fact in its interior. -/
theorem exists_compactChartCarrier (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin n))))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ R : CompactChartCarrier W x₀, K ⊆ interior R.carrier := by
  obtain ⟨R, hR, hRc, hRf, hKR, hxR, hRW⟩ :=
    finiteConvex_neighborhood_in_connected_open W.isOpen hW hK hKW
      (x₀ : EuclideanSpace ℝ (Fin n)) x₀.property
  exact ⟨⟨R, hR, hRc, hRf, hRW, hxR⟩, hKR⟩

end
end Submission.hs304_concrete_character_measures.Descent
