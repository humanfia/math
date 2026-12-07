
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Collisions
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ImmersionCompact

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.isEmbedding_of_two_sheet_partition, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SheetTopology.lean:14-50, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/SheetTopology.lean (namespace renamed).
/-- For a closed map, an injective member of a disjoint open partition of a
full inverse image is embedded. This gives genuine inverse sheet charts. -/
theorem isEmbedding_of_two_sheet_partition (f : C(A, B)) (hclosed : IsClosedMap f)
    {U V : Set A} {O : Set B} (hV : IsOpen V) (hdis : Disjoint U V)
    (hcover : f ⁻¹' O = U ∪ V) (hi : InjOn f U) : IsEmbedding (U.domRestrict f) := by
  have hmap : MapsTo f U O := by
    intro x hx
    change x ∈ f ⁻¹' O
    rw [hcover]
    exact Or.inl hx
  let F : U → O := fun x => ⟨f x, hmap x.property⟩
  have hFcont : Continuous F := (f.continuous.comp continuous_subtype_val).subtype_mk _
  have hFinj : Function.Injective F := by
    intro x y hxy
    exact Subtype.ext (hi x.property y.property (congrArg Subtype.val hxy))
  have hFclosed : IsClosedMap F := by
    intro C hC
    obtain ⟨D, hD, hCD⟩ := isClosed_induced_iff.mp hC
    have heq : F '' C = Subtype.val ⁻¹' (f '' (D \ V)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x, ⟨?_, ?_⟩, rfl⟩
        · exact (show x ∈ Subtype.val ⁻¹' D from hCD.symm ▸ hx)
        · exact fun hxV => disjoint_left.mp hdis x.property hxV
      · rintro ⟨x, ⟨hxD, hxV⟩, hxy⟩
        have hxO : x ∈ f ⁻¹' O := by
          change f x ∈ O
          rw [hxy]
          exact y.property
        have hxU : x ∈ U := (hcover ▸ hxO).resolve_right hxV
        refine ⟨⟨x, hxU⟩, ?_, Subtype.ext hxy⟩
        exact hCD ▸ (show (⟨x, hxU⟩ : U) ∈ Subtype.val ⁻¹' D from hxD)
    rw [heq]
    exact (hclosed _ (hD.inter hV.isClosed_compl)).preimage continuous_subtype_val
  exact IsEmbedding.subtypeVal.comp
    (IsClosedEmbedding.of_continuous_injective_isClosedMap hFcont hFinj hFclosed).isEmbedding

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.GoodImmersion.collision_fst_isEmbedding, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SheetTopology.lean:55-69, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/SheetTopology.lean (namespace renamed).
/-- A double-point relation of a compact immersion embeds by either parameter coordinate. -/
theorem GoodImmersion.collision_fst_isEmbedding (hd : GoodImmersion q ρ d) :
    IsEmbedding (fun zw : collisionPairs id d => zw.1.1) := by
  have : CompactSpace (collisionPairs id d) :=
    isCompact_iff_compactSpace.mp hd.2.2.2.isCompact_collisionPairs
  apply ((continuous_fst.comp continuous_subtype_val).isClosedEmbedding ?_).isEmbedding
  intro a b hab
  change a.1.1 = b.1.1 at hab
  apply Subtype.ext
  apply Prod.ext hab
  have h₁ : d a.1.1 = d b.1.2 := hab ▸ b.2.2
  rcases hd.1 a.1.1 a.1.2 b.1.2 a.2.2 h₁ with h | h | h
  · exact (a.2.1 h).elim
  · exact (b.2.1 (hab ▸ h)).elim
  · exact h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.crossingPatch, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SheetTopology.lean:71-73, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/SheetTopology.lean (namespace renamed).
/-- Ordered double points lying in the selected two parameter sheets. -/
def crossingPatch (d : C(Disk, Y)) (U V : Set Disk) : Set (collisionPairs id d) :=
  {zw | zw.1.1 ∈ U ∧ zw.1.2 ∈ V}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.isOpen_crossingPatch, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SheetTopology.lean:75-78, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/SheetTopology.lean (namespace renamed).
theorem isOpen_crossingPatch {U V : Set Disk} (hU : IsOpen U) (hV : IsOpen V) :
    IsOpen (crossingPatch d U V) :=
  (hU.preimage (continuous_fst.comp continuous_subtype_val)).inter
    (hV.preimage (continuous_snd.comp continuous_subtype_val))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.crossingPatchHomeomorph, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SheetTopology.lean:80-102, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/SheetTopology.lean (namespace renamed).
/-- On two separate sheets, the collision relation is homeomorphic to the
intersection of the two embedded sheet images. -/
noncomputable def crossingPatchHomeomorph (hd : GoodImmersion q ρ d)
    {U V : Set Disk} {O : Set Y} (hV : IsOpen V) (hdis : Disjoint U V)
    (hcover : d ⁻¹' O = U ∪ V) (hi : InjOn d U) :
    crossingPatch d U V ≃ₜ ↥(d '' U ∩ d '' V) := by
  let first : crossingPatch d U V → U := fun zw => ⟨zw.1.1.1, zw.2.1⟩
  have hfirst : IsEmbedding first :=
    IsEmbedding.subtypeVal.of_comp_iff.mp
      (hd.collision_fst_isEmbedding.comp IsEmbedding.subtypeVal)
  let F : crossingPatch d U V → Y := fun zw => d zw.1.1.1
  have hF : IsEmbedding F :=
    (isEmbedding_of_two_sheet_partition d d.continuous.isClosedMap hV hdis hcover hi).comp hfirst
  have hrange : range F = d '' U ∩ d '' V := by
    ext x
    constructor
    · rintro ⟨zw, rfl⟩
      exact ⟨⟨zw.1.1.1, zw.2.1, rfl⟩,
        ⟨zw.1.1.2, zw.2.2, zw.1.2.2.symm⟩⟩
    · rintro ⟨⟨z, hz, hzx⟩, ⟨w, hw, hwx⟩⟩
      have hne : z ≠ w := fun h => disjoint_left.mp hdis hz (h ▸ hw)
      exact ⟨⟨⟨(z, w), hne, hzx.trans hwx.symm⟩, hz, hw⟩, hzx⟩
  exact hF.toHomeomorph.trans (Homeomorph.setCongr hrange)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
