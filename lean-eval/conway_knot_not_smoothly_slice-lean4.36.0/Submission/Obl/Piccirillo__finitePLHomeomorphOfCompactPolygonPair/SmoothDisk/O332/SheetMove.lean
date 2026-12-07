import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Topology
variable {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.TwoSheetPatch, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SheetMove.lean:12-24, lib 73afa41051ce.
/-- The whole inverse image of an ambient open set consists of two disjoint
open parameter patches on which the map is injective. A patch may be empty. -/
structure TwoSheetPatch (d : C(A, Y)) where
  U : Set A
  V : Set A
  O : Set Y
  open_U : IsOpen U
  open_V : IsOpen V
  open_O : IsOpen O
  disjoint : Disjoint U V
  inj_U : InjOn d U
  inj_V : InjOn d V
  cover : d ⁻¹' O = U ∪ V

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_twoSheetPatch, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SheetMove.lean:26-61, lib 73afa41051ce.
/-- Compactness isolates the complete two-point fiber inside prescribed, disjoint
parameter patches and a prescribed ambient open neighborhood. -/
theorem exists_twoSheetPatch [CompactSpace A] [T2Space Y]
    {d : C(A, Y)} (hd : AtMostDouble d) {z w : A} (hne : z ≠ w) (heq : d z = d w)
    {U V : Set A} (hU : IsOpen U) (hV : IsOpen V) (hz : z ∈ U) (hw : w ∈ V)
    (hdis : Disjoint U V) (hiU : InjOn d U) (hiV : InjOn d V)
    {O : Set Y} (hO : IsOpen O) (hzO : d z ∈ O) :
    ∃ P : TwoSheetPatch d, z ∈ P.U ∧ w ∈ P.V ∧ P.U ⊆ U ∧ P.V ⊆ V ∧ P.O ⊆ O := by
  let W := O \ d '' (U ∪ V)ᶜ
  have hW : IsOpen W := hO.inter
    (((hU.union hV).isClosed_compl.isCompact.image d.continuous).isClosed.isOpen_compl)
  have hzW : d z ∈ W := by
    refine ⟨hzO, ?_⟩
    rintro ⟨v, hv, hvz⟩
    rcases hd z w v heq hvz.symm with h | h | h
    · exact hne h
    · exact hv (Or.inl (h ▸ hz))
    · exact hv (Or.inr (h ▸ hw))
  let U' := U ∩ d ⁻¹' W
  let V' := V ∩ d ⁻¹' W
  have hcover : d ⁻¹' W = U' ∪ V' := by
    ext v
    constructor
    · intro hv
      have huv : v ∈ U ∪ V := by
        by_contra hn
        exact hv.2 ⟨v, hn, rfl⟩
      rcases huv with hu | hv'
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hv', hv⟩
    · rintro (hv | hv) <;> exact hv.2
  refine ⟨⟨U', V', W, hU.inter (hW.preimage d.continuous),
    hV.inter (hW.preimage d.continuous), hW,
    hdis.mono inter_subset_left inter_subset_left,
    hiU.mono inter_subset_left, hiV.mono inter_subset_left, hcover⟩,
    ⟨hz, hzW⟩, ⟨hw, show d w ∈ W from heq ▸ hzW⟩, inter_subset_left, inter_subset_left, sdiff_subset⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Topology
variable {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
namespace TwoSheetPatch
variable {d : C(A, Y)} (P : TwoSheetPatch d)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.TwoSheetPatch.mapsTo_U, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SheetMove.lean:66-70, lib 73afa41051ce.
lemma mapsTo_U : MapsTo d P.U P.O := by
  intro z hz
  change z ∈ d ⁻¹' P.O
  rw [P.cover]
  exact Or.inl hz

end TwoSheetPatch
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
