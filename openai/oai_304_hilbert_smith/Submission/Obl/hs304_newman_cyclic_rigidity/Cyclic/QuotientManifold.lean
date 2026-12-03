module

/- Adapted from the seed's `Submission/Seed/HSPort/hs_newman/Cyclic/QuotientManifold.lean`
   (three-space): the Euclidean dimension is generalized from `3` to `k + 2`. -/

public import Submission.Obl.hs304_newman_cyclic_rigidity.Cyclic.CompactBridge
public import Submission.Seed.HSPort.hs_newman.Cyclic.Germs

/-!
# Locally Euclidean spaces: open subspaces, covering targets, coherent families

Open subsets of `ℝ^(k+2)` are locally Euclidean, so are their open subspaces, and so is the
target of a surjective covering map from a locally Euclidean space; locally Euclidean Hausdorff
spaces are locally compact, so `LocallyRepresented` families are `IsLocalOrientation`s.
-/

public section

set_option autoImplicit false

open Set Function Topology
open Submission.Seed.HSPort.hs_newman.Cyclic.Relative

noncomputable section

namespace Submission.Obl.hs304_newman_cyclic_rigidity.Cyclic.Relative

/-- Charts as open partial homeomorphisms: a space is locally Euclidean exactly when each point
lies in the source of an open partial homeomorphism to `ℝ^(k+2)`. -/
theorem locallyEuclidean_iff_exists_openPartialHomeomorph {k : ℕ} {X : Type}
    [TopologicalSpace X] :
    LocallyEuclidean k X ↔
      ∀ x : X, ∃ c : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (k + 2))), x ∈ c.source := by
  constructor
  · intro hX x
    obtain ⟨U, V, hU, hxU, hV, ⟨e⟩⟩ := hX x
    have : Nonempty V := ⟨e ⟨x, hxU⟩⟩
    -- the inverse chart `V → U ⊆ X` is an open embedding; invert it and land in `ℝ^(k+2)`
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

/-- Open subsets of `ℝ^(k+2)` are locally Euclidean. -/
theorem locallyEuclidean_of_isOpen {k : ℕ} {N : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    (hN : IsOpen N) : LocallyEuclidean k N := by
  rw [locallyEuclidean_iff_exists_openPartialHomeomorph]
  intro x
  have : Nonempty N := ⟨x⟩
  exact ⟨hN.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, by simp⟩

/-- Open subspaces of locally Euclidean spaces are locally Euclidean. -/
theorem LocallyEuclidean.subtype {k : ℕ} {X : Type} [TopologicalSpace X]
    (hX : LocallyEuclidean k X) {O : Set X} (hO : IsOpen O) : LocallyEuclidean k O := by
  rw [locallyEuclidean_iff_exists_openPartialHomeomorph] at hX ⊢
  intro x
  have : Nonempty O := ⟨x⟩
  obtain ⟨c, hc⟩ := hX x
  refine ⟨(hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans c, ?_⟩
  simpa using hc

/-- Targets of surjective covering maps from locally Euclidean spaces are locally Euclidean. -/
theorem LocallyEuclidean.of_isCoveringMap {k : ℕ} {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : LocallyEuclidean k X) {π : X → Y} (hπ : IsCoveringMap π)
    (hs : Surjective π) : LocallyEuclidean k Y := by
  rw [locallyEuclidean_iff_exists_openPartialHomeomorph] at hX ⊢
  intro y
  obtain ⟨x, rfl⟩ := hs y
  -- a local inverse of `π` near `x`, followed by a chart of `X` at `x`
  obtain ⟨e, hxe, hπe⟩ := hπ.isLocalHomeomorph x
  obtain ⟨c, hc⟩ := hX x
  refine ⟨e.symm.trans c, ?_⟩
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hπe]
  exact ⟨e.map_source hxe, by rw [mem_preimage, e.left_inv hxe]; exact hc⟩

/-- Locally Euclidean spaces are locally compact. -/
theorem LocallyEuclidean.locallyCompactSpace {k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    (hX : LocallyEuclidean k X) : LocallyCompactSpace X := by
  -- the charts form an atlas modelled on (locally compact) `ℝ^(k+2)`
  rw [locallyEuclidean_iff_exists_openPartialHomeomorph] at hX
  choose c hc using hX
  let : ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) X :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hc
      chart_mem_atlas := mem_range_self }
  exact ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (k + 2))) X

/-- In a locally compact space, coherent local families in degree `k + 2` are local
orientations. -/
theorem isLocalOrientation_of_locallyRepresented {k : ℕ} {X : Type} [TopologicalSpace X]
    [LocallyCompactSpace X] {s : LocalFamily X (k + 2)} (hs : LocallyRepresented s) :
    IsLocalOrientation k s := by
  intro x
  obtain ⟨K, hK, a, ha⟩ := hs x
  -- shrink the representing neighbourhood to a compact one and restrict the class
  obtain ⟨B, hB, hBK, hBc⟩ := local_compact_nhds hK
  refine ⟨B, hBc, hB, localize hBK (k + 2) a, fun y hy => ?_⟩
  rw [← localizePoint_eq_toPoint, ← LinearMap.comp_apply, localizePoint_trans]
  exact ha y (hBK hy)

/-- A covering of an open subset of `ℝ^(k+2)` has a locally Euclidean target. -/
theorem locallyEuclidean_of_covering {k : ℕ} {Y : Type} [TopologicalSpace Y]
    (A : Set (EuclideanSpace ℝ (Fin (k + 2)))) (hA : IsOpen A) (f : A → Y)
    (hf : IsCoveringMap f) (hs : Surjective f) : LocallyEuclidean k Y :=
  (locallyEuclidean_of_isOpen hA).of_isCoveringMap hf hs

end Submission.Obl.hs304_newman_cyclic_rigidity.Cyclic.Relative
