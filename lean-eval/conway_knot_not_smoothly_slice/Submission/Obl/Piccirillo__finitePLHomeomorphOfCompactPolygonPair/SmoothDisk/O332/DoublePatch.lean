import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Charts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SheetMove

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set
variable {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {z w : Disk}
namespace DoubleChart
variable (C : DoubleChart q ρ d z w)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.DoubleChart.toPatch, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/DoublePatch.lean:16-26, lib 73afa41051ce.
def toPatch : TwoSheetPatch d where
  U := C.first.U
  V := C.second.U
  O := C.first.O
  open_U := C.first.open_U
  open_V := C.second.open_U
  open_O := C.first.open_O
  disjoint := C.disjoint
  inj_U := C.first.inj_d
  inj_V := C.second.inj_d
  cover := C.cover

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.DoubleChart.restrictAmbient, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/DoublePatch.lean:28-42, lib 73afa41051ce.
def restrictAmbient (hq : IsLocalHomeomorph q) {W : Set Y}
    (hW : IsOpen W) (hzW : d z ∈ W) (hwW : d w ∈ W) (hWO : W ⊆ C.first.O) :
    DoubleChart q ρ d z w where
  first := C.first.restrictAmbient hq hW hzW hWO
  second := C.second.restrictAmbient hq hW hwW (C.same_open ▸ hWO)
  same_open := rfl
  disjoint := C.disjoint.mono inter_subset_left inter_subset_left
  cover := by
    ext v
    constructor
    · intro hv
      have hvo : v ∈ d ⁻¹' C.first.O := hWO hv
      rw [C.cover] at hvo
      exact hvo.elim (fun h => Or.inl ⟨h, hv⟩) (fun h => Or.inr ⟨h, hv⟩)
    · rintro (hv | hv) <;> exact hv.2

end DoubleChart
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set
variable {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {z w : Disk}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.GoodImmersion.exists_level_doubleChart, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/DoublePatch.lean:46-58, lib 73afa41051ce.
theorem GoodImmersion.exists_level_doubleChart {requireEssential : Bool} [T2Space Y] (hd : GoodImmersion q ρ d requireEssential)
    (hq : IsLocalHomeomorph q) (hρ : Continuous ρ) (hne : z ≠ w) (heq : d z = d w) :
    ∃ C : DoubleChart q ρ d z w,
      ‖(z : ℂ)‖ = 1 ∨ ∀ x ∈ C.first.O, ρ (q x) ≠ 0 := by
  obtain ⟨C⟩ := hd.nonempty_doubleChart hq hρ hne heq
  by_cases hz : ‖(z : ℂ)‖ = 1
  · exact ⟨C, Or.inl hz⟩
  · let W : Set Y := C.first.O ∩ {x | ρ (q x) ≠ 0}
    have hW : IsOpen W := C.first.open_O.inter
      (isClosed_eq (hρ.comp hq.continuous) continuous_const).isOpen_compl
    have hzW : d z ∈ W := ⟨C.first.mem_O, fun h => hz ((hd.2.1 z).mp h)⟩
    let C' := C.restrictAmbient hq hW hzW (heq ▸ hzW) inter_subset_left
    exact ⟨C', Or.inr (fun _ hx => hx.2)⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
