-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/QuotientLocalCharts.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Mathlib

/-!
# Local Euclidean charts on covering targets

A covering target of a space openly embedded in Euclidean space inherits
Euclidean charts by using a local inverse to the projection.
-/

public section

open Set Function Topology

namespace Submission.Seed.HSPort.hs_newman

/-- A surjective local homeomorphism from an open Euclidean subspace gives
local Euclidean charts on its target. The result is the expanded
`LocallyEuclidean3` predicate when the model dimension is three. -/
theorem local_euclidean_charts_of_openEmbedding
    {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
    (i : X → E) (hi : IsOpenEmbedding i) (f : X → Y)
    (hf : IsLocalHomeomorph f) (hs : Surjective f) :
    ∀ y : Y, ∃ (U : Set Y) (V : Set E),
      IsOpen U ∧ y ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V) := by
  intro y
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨e, hx, he⟩ := hf x
  refine ⟨e.target, i '' e.source, e.open_target, ?_, hi.isOpenMap _ e.open_source, ?_⟩
  · rw [he]
    exact e.map_source hx
  · exact ⟨e.toHomeomorphSourceTarget.symm.trans (hi.isEmbedding.homeomorphImage e.source)⟩

/-- In particular a covering of an open subset of three-space has a locally
Euclidean target. -/
theorem local_euclidean_charts_of_covering
    {Y : Type*} [TopologicalSpace Y] (A : Set (EuclideanSpace ℝ (Fin 3)))
    (hA : IsOpen A) (f : A → Y) (hf : IsCoveringMap f) (hs : Surjective f) :
    ∀ y : Y, ∃ (U : Set Y) (V : Set (EuclideanSpace ℝ (Fin 3))),
      IsOpen U ∧ y ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V) :=
  local_euclidean_charts_of_openEmbedding Subtype.val hA.isOpenEmbedding_subtypeVal
    f hf.isLocalHomeomorph hs

end Submission.Seed.HSPort.hs_newman
