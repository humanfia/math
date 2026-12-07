-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/SheetRepresentation.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.NativeOpen
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.Region
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.SheetNative
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.Sheets

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Topology Manifold
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_sheet_representation, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SheetRepresentation.lean:10-57, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Topology Manifold | open scoped ContDiff
/-- Write a native smooth chart on an open neighborhood as a smooth Euclidean
chart in a single injective developing-map sheet. -/
theorem exists_sheet_representation
    {Y : Type*} [TopologicalSpace Y] {q : Y → E}
    (hq : IsLocalHomeomorph q) (U : TopologicalSpace.Opens Y) :
    letI := sheetStructure hq
    ∀ (e : PartialDiffeomorph (𝓘(ℝ, E)) (𝓘(ℝ, ℂ × ℝ)) U (ℂ × ℝ) ∞)
      (x : U), x ∈ e.source →
    ∃ (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)),
      IsOpen O ∧ x.val ∈ O ∧ InjOn q O ∧ q '' O = φ.source ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      ∀ y ∈ O, ∃ w : U, w.val = y ∧ w ∈ e.source ∧ φ (q y) = e w := by
  letI := sheetStructure hq
  letI := sheet_isManifold hq
  intro e x hx
  let t := restrictNativeChart (nativeSheetChart hq x.val) U ⟨x⟩
  have hxt : x ∈ t.source := by
    simpa only [t, restrictNativeChart_source, mem_preimage] using mem_nativeSheetChart_source hq x.val
  have htq (w : U) : t w = q w.val := nativeSheetChart_apply hq x.val w.val
  let c := t.symm.trans e
  let O : Set Y := (Subtype.val : U → Y) '' (e.source ∩ t.source)
  have hO : IsOpen O := U.isOpen.isOpenMap_subtype_val _ (e.open_source.inter t.open_source)
  have him : q '' O = c.source := by
    ext p
    constructor
    · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
      change q w.val ∈ t.target ∧ t.symm (q w.val) ∈ e.source
      rw [← htq]
      have hl : t.symm (t w) = w := t.left_inv' hw.2
      exact ⟨t.map_source' hw.2, by rw [hl]; exact hw.1⟩
    · intro hp
      change p ∈ t.target ∧ t.symm p ∈ e.source at hp
      refine ⟨(t.symm p).val, ⟨t.symm p, ⟨hp.2, t.map_target' hp.1⟩, rfl⟩, ?_⟩
      rw [← htq]
      exact t.right_inv' hp.1
  refine ⟨O, c.toOpenPartialHomeomorph, hO, ⟨x, ⟨hx, hxt⟩, rfl⟩, ?_, him,
    c.contMDiffOn.contDiffOn, c.symm.contMDiffOn.contDiffOn, ?_⟩
  · rintro y ⟨w, hw, rfl⟩ y' ⟨w', hw', rfl⟩ heq
    apply congrArg Subtype.val
    apply t.toOpenPartialHomeomorph.injOn hw.2 hw'.2
    change t w = t w'
    rw [htq, htq]
    exact heq
  · rintro y ⟨w, hw, rfl⟩
    refine ⟨w, rfl, hw.1, ?_⟩
    change e (t.symm (q w.val)) = e w
    rw [← htq]
    exact congrArg e (t.left_inv' hw.2)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
