-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/QuotientManifold.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s root branch, commit b89cee2, QuotientManifold.lean.
   Namespace/import paths are changed; legacy files use public module exports. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.CompactBridge
public import Submission.Seed.HSPort.hs_newman.Cyclic.Germs

/-!
# Locally Euclidean spaces: open subspaces, covering targets, coherent families

Supplies the remaining hypotheses of Hatcher's Lemma 3.27 (`CompactLocal`) for the cyclic quotient
in o008: open subsets of three-space are locally Euclidean, so are their open subspaces, and so is the
target of a surjective covering map from a locally Euclidean space; locally Euclidean Hausdorff
spaces are locally compact, so x0017's `LocallyRepresented` families are `IsLocalOrientation`s.

(Root session x0003, for o008.)
-/

public section

set_option autoImplicit false

open Set Function Topology

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic.Relative

/-- Charts as open partial homeomorphisms: a space is locally Euclidean exactly when each point
lies in the source of an open partial homeomorphism to three-space. -/
theorem locallyEuclidean3_iff_exists_openPartialHomeomorph {X : Type} [TopologicalSpace X] :
    LocallyEuclidean3 X ↔
      ∀ x : X, ∃ c : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), x ∈ c.source := by
  constructor
  · intro hX x
    obtain ⟨U, V, hU, hxU, hV, ⟨e⟩⟩ := hX x
    have : Nonempty V := ⟨e ⟨x, hxU⟩⟩
    -- the inverse chart `V → U ⊆ X` is an open embedding; invert it and land in three-space
    have hg : IsOpenEmbedding (Subtype.val ∘ e.symm) :=
      hU.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
    refine ⟨(hg.toOpenPartialHomeomorph _).symm.trans
      (hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _), ?_⟩
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, IsOpenEmbedding.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ]
    exact ⟨e ⟨x, hxU⟩, by simp⟩
  · intro hX x
    obtain ⟨c, hx⟩ := hX x
    exact ⟨c.source, c.target, c.open_source, hx, c.open_target, ⟨c.toHomeomorphSourceTarget⟩⟩

/-- Open subsets of three-space are locally Euclidean. -/
theorem locallyEuclidean3_of_isOpen {N : Set (EuclideanSpace ℝ (Fin 3))} (hN : IsOpen N) :
    LocallyEuclidean3 N := by
  rw [locallyEuclidean3_iff_exists_openPartialHomeomorph]
  intro x
  have : Nonempty N := ⟨x⟩
  exact ⟨hN.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, by simp⟩

/-- Open subspaces of locally Euclidean spaces are locally Euclidean. -/
theorem LocallyEuclidean3.subtype {X : Type} [TopologicalSpace X] (hX : LocallyEuclidean3 X)
    {O : Set X} (hO : IsOpen O) : LocallyEuclidean3 O := by
  rw [locallyEuclidean3_iff_exists_openPartialHomeomorph] at hX ⊢
  intro x
  have : Nonempty O := ⟨x⟩
  obtain ⟨c, hc⟩ := hX x
  refine ⟨(hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans c, ?_⟩
  simpa using hc

/-- Targets of surjective covering maps from locally Euclidean spaces are locally Euclidean. -/
theorem LocallyEuclidean3.of_isCoveringMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : LocallyEuclidean3 X) {π : X → Y} (hπ : IsCoveringMap π) (hs : Surjective π) :
    LocallyEuclidean3 Y := by
  rw [locallyEuclidean3_iff_exists_openPartialHomeomorph] at hX ⊢
  intro y
  obtain ⟨x, rfl⟩ := hs y
  -- a local inverse of `π` near `x`, followed by a chart of `X` at `x`
  obtain ⟨e, hxe, hπe⟩ := hπ.isLocalHomeomorph x
  obtain ⟨c, hc⟩ := hX x
  refine ⟨e.symm.trans c, ?_⟩
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hπe]
  exact ⟨e.map_source hxe, by rw [mem_preimage, e.left_inv hxe]; exact hc⟩

/-- Locally Euclidean spaces are locally compact. -/
theorem LocallyEuclidean3.locallyCompactSpace {X : Type} [TopologicalSpace X] [T2Space X]
    (hX : LocallyEuclidean3 X) : LocallyCompactSpace X := by
  -- the charts form an atlas modelled on (locally compact) three-space
  rw [locallyEuclidean3_iff_exists_openPartialHomeomorph] at hX
  choose c hc using hX
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hc
      chart_mem_atlas := mem_range_self }
  exact ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) X

/-- In a locally compact space, coherent local families in degree three are local orientations. -/
theorem isLocalOrientation_of_locallyRepresented {X : Type} [TopologicalSpace X]
    [LocallyCompactSpace X] {s : LocalFamily X 3} (hs : LocallyRepresented s) :
    IsLocalOrientation s := by
  intro x
  obtain ⟨K, hK, a, ha⟩ := hs x
  -- shrink the representing neighbourhood to a compact one and restrict the class
  obtain ⟨B, hB, hBK, hBc⟩ := local_compact_nhds hK
  refine ⟨B, hBc, hB, localize hBK 3 a, fun y hy => ?_⟩
  rw [← localizePoint_eq_toPoint, ← LinearMap.comp_apply, localizePoint_trans]
  exact ha y (hBK hy)

end Submission.Seed.HSPort.hs_newman.Cyclic.Relative
