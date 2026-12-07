
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Collisions
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.CrossingConnected
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.NormalCrossings
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.OneManifold
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SheetTopology

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.realCrossAxis, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrossingCurves.lean:13-26, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingCurves.lean (namespace renamed).
/-- The unconstrained coordinate axis is a copy of the real line. -/
noncomputable def realCrossAxis : ℝ ≃ₜ crossAxis False where
  toFun t := ⟨((t : ℂ), 0), by simp [crossAxis]⟩
  invFun v := v.1.1.re
  left_inv t := by simp
  right_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · apply Complex.ext
      · rfl
      · exact v.property.1.symm
    · exact v.property.2.1.symm
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_open_real_of_piece, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrossingCurves.lean:28-43, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingCurves.lean (namespace renamed).
/-- An open coordinate piece of a space supplies a real neighbourhood of each
of its points. -/
theorem exists_open_real_of_piece {Z : Type*} [TopologicalSpace Z]
    {P : Set Z} (hP : IsOpen P) {f : P → ℝ} (hf : IsOpenEmbedding f)
    (x : Z) (hx : x ∈ P) :
    ∃ U : Set Z, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ ℝ) := by
  have : Nonempty P := ⟨⟨x, hx⟩⟩
  letI : ChartedSpace ℝ P := hf.singletonChartedSpace
  obtain ⟨V, hV, hxV, ⟨e⟩⟩ :=
    OneManifold.exists_open_homeomorph_real (⟨x, hx⟩ : P)
  let F : V → Z := fun z => z.1.1
  have hF : IsEmbedding F := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  refine ⟨Subtype.val '' V, hP.isOpenEmbedding_subtypeVal.isOpenMap V hV,
    ⟨⟨x, hx⟩, hxV, rfl⟩, ⟨?_⟩⟩
  have hrange : range F = Subtype.val '' V := by ext z; simp [F]
  exact (Homeomorph.setCongr hrange.symm).trans (hF.toHomeomorph.symm.trans e)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_open_real_in_open, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrossingCurves.lean:45-70, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingCurves.lean (namespace renamed).
/-- A real neighbourhood can be shrunk into any open subspace. -/
theorem exists_open_real_in_open {Z : Type*} [TopologicalSpace Z]
    {C : Set Z} (hC : IsOpen C) (x : C)
    (hx : ∃ U : Set Z, IsOpen U ∧ x.val ∈ U ∧ Nonempty (U ≃ₜ ℝ)) :
    ∃ U : Set C, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ ℝ) := by
  obtain ⟨U, hU, hxU, ⟨e⟩⟩ := hx
  let P : Set C := Subtype.val ⁻¹' U
  have hP : IsOpen P := hU.preimage continuous_subtype_val
  let f : P → U := fun z => ⟨z.1.1, z.2⟩
  have hf : IsOpenEmbedding f := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    · intro a b hab
      exact Subtype.ext (Subtype.ext (congrArg (fun y : U => (y : Z)) hab))
    · intro W hW
      have heq : f '' W = Subtype.val ⁻¹' (Subtype.val '' (Subtype.val '' W)) := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z.1, ⟨z, hz, rfl⟩, rfl⟩
        · rintro ⟨z, ⟨w, hw, rfl⟩, hwy⟩
          exact ⟨w, hw, Subtype.ext hwy⟩
      rw [heq]
      exact (hC.isOpenEmbedding_subtypeVal.isOpenMap _
        (hP.isOpenEmbedding_subtypeVal.isOpenMap W hW)).preimage continuous_subtype_val
  exact exists_open_real_of_piece hP (e.isOpenEmbedding.comp hf) x hxU

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.NormalCrossings.exists_open_real_at, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrossingCurves.lean:75-101, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingCurves.lean (namespace renamed).
/-- A double point with interior parameters has a neighbourhood homeomorphic
to the real line in the ordered double-point locus. -/
theorem NormalCrossings.exists_open_real_at
    (hn : NormalCrossings q ρ d) (hq : IsLocalHomeomorph q)
    (hd : GoodImmersion q ρ d) (zw : collisionPairs id d)
    (hz : ‖(zw.1.1 : ℂ)‖ < 1) :
    ∃ W : Set (collisionPairs id d), IsOpen W ∧ zw ∈ W ∧ Nonempty (W ≃ₜ ℝ) := by
  obtain ⟨U, V, O, φ, hU, hV, hzU, hwV, hdis, hiU, hiV, hcover,
    hO, hzO, hqi, hsource, hzero, hφ, hφinv, hint, hbdry⟩ :=
    hn zw.1.1 zw.1.2 zw.2.1 zw.2.2
  have hSO : d '' U ∩ d '' V ⊆ O := by
    rintro _ ⟨⟨z, hz, rfl⟩, _⟩
    exact (show z ∈ d ⁻¹' O from hcover ▸ Or.inl hz)
  have hSC : ∀ y ∈ O, y ∈ d '' U ∩ d '' V ↔ φ (q y) ∈ crossAxis False := by
    intro y hy
    obtain ⟨h₁, h₂⟩ := hint hz y hy
    simp only [mem_inter_iff, h₁, h₂, crossAxis, mem_ofPred_eq, false_implies, and_true]
    exact and_comm
  let e := (crossingPatchHomeomorph hd hV hdis hcover hiU).trans
    (coordinateLocusHomeomorph hq hO hqi φ hsource hSO hSC)
  have hinc : IsOpenEmbedding (Set.inclusion (inter_subset_right :
      φ.target ∩ crossAxis False ⊆ crossAxis False)) := by
    apply IsOpenEmbedding.inclusion
    simpa only [Set.preimage_inter, Subtype.coe_preimage_self, inter_univ] using
      φ.open_target.preimage (continuous_subtype_val : Continuous ((↑) : crossAxis False → ℂ × ℝ))
  have hf := realCrossAxis.symm.isOpenEmbedding.comp (hinc.comp e.isOpenEmbedding)
  exact exists_open_real_of_piece (isOpen_crossingPatch hU hV) hf zw ⟨hzU, hwV⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
