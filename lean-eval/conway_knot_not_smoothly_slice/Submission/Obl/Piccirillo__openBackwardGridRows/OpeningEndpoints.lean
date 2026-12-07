import Submission.Obl.Piccirillo__openBackwardGridRows.OpeningPolygons
import Submission.Lib.GridReturnMarks

namespace Submission.Obl.Piccirillo__openBackwardGridRows

open Set LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.RectangularDiagrams Submission.Lib.GridReturnMarks

noncomputable section

private abbrev seg (a b : R3) := segment ℝ a b

private theorem merge_seg (F : ℝ →ᵃ[ℝ] R3) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    seg (F a) (F b) ∪ seg (F b) (F c) = seg (F a) (F c) := by
  unfold seg
  rw [←image_segment ℝ F, ←image_segment ℝ F, ←image_segment ℝ F, ←image_union,
    segment_eq_Icc hab,segment_eq_Icc hbc,segment_eq_Icc (hab.trans hbc),Icc_union_Icc_eq_Icc hab hbc]

private theorem merge_seg_rest (F : ℝ →ᵃ[ℝ] R3) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (W : Set R3) : seg (F a) (F b) ∪ (seg (F b) (F c) ∪ W) = seg (F a) (F c) ∪ W := by
  rw [←union_assoc,merge_seg F hab hbc]

private def rowImage (p : ℕ → R3) : Set R3 := ⋃ j : Fin 8, seg (p j.val) (p (j.val+1))

private theorem rowImage_eq (p : ℕ → R3) : rowImage p = seg (p 0) (p 1) ∪
    (seg (p 1) (p 2) ∪ (seg (p 2) (p 3) ∪ (seg (p 3) (p 4) ∪
    (seg (p 4) (p 5) ∪ (seg (p 5) (p 6) ∪ (seg (p 6) (p 7) ∪ seg (p 7) (p 8))))))) := by
  ext z
  simp [rowImage,Fin.exists_fin_succ]

private theorem rowImage_straight (F : ℝ →ᵃ[ℝ] R3) :
    rowImage (fun j => F (rowFraction j)) = seg (F 0) (F 1) := by
  rw [rowImage_eq]
  norm_num only [rowFraction]
  simp (disch := norm_num) only [merge_seg F]

variable (G : Grid)

private def groundLine (c : G.Slot) : ℝ →ᵃ[ℝ] R3 :=
  AffineMap.lineMap (gridPoint G (c,.row) 0) (gridPoint G (c,.row) 1)

private theorem groundLine_apply (c : G.Slot) (u : ℝ) :
    groundLine G c u = mkR3 (rowX G c) 0 (-(mix c.val (G.next c).val u)) := by
  rw [groundLine,gridPoint_lineMap]
  simp only [gridPoint,colZ,mix]
  congr 1
  ring

private theorem rowPoint_ground (s : ℝ) (c : G.Slot) (h : s = 0 ∨ ¬ G.next c < c)
    (j : ℕ) (hj : j ≤ 8) : rowPoint G s c j 0 = groundLine G c (rowFraction j) := by
  rw [groundLine_apply]
  by_cases hba : (G.next c).val < c.val
  · obtain rfl : s = 0 := h.resolve_right (not_not.mpr hba)
    interval_cases j <;> simp [rowPoint,openingHeight,openingTime,rowSample,mix,hba,bendHeight]
  · simp [rowPoint,openingHeight,openingTime,rowSample,mix,hba]

private def connectors (c : G.Slot) : Set R3 :=
  seg (gridPoint G (c,.down) 0) (gridPoint G (c,.down) 1) ∪
  (seg (gridPoint G (c,.column) 0) (gridPoint G (c,.column) 1) ∪
  seg (gridPoint G (c,.up) 0) (gridPoint G (c,.up) 1))

private theorem openingBlockImage_eq (s : ℝ) (c : G.Slot) :
    openingBlockImage G s c = rowImage (fun j => rowPoint G s c j 0) ∪ connectors G c := by
  rw [openingBlockImage,iUnion_sum]
  congr 1
  · simp only [rowImage,openingPoint,rowPoint_next]
  · ext z
    simp only [mem_iUnion,connectors,mem_union]
    constructor
    · rintro ⟨k,h⟩; cases k <;> tauto
    · rintro (h|h|h)
      · exact ⟨.down,h⟩
      · exact ⟨.column,h⟩
      · exact ⟨.up,h⟩

private theorem groundBlockImage_eq (c : G.Slot) : groundBlockImage G c =
    seg (gridPoint G (c,.row) 0) (gridPoint G (c,.row) 1) ∪ connectors G c := by
  ext z
  simp only [groundBlockImage,mem_iUnion,connectors,mem_union]
  constructor
  · rintro ⟨k,h⟩; cases k <;> tauto
  · rintro (h|h|h|h)
    · exact ⟨.row,h⟩
    · exact ⟨.down,h⟩
    · exact ⟨.column,h⟩
    · exact ⟨.up,h⟩

theorem opening_ground (s : ℝ) (c : G.Slot) (h : s = 0 ∨ ¬ G.next c < c) :
    openingBlockImage G s c = groundBlockImage G c := by
  rw [openingBlockImage_eq,groundBlockImage_eq]
  congr 1
  have eq := rowImage_straight (groundLine G c)
  rw [rowImage_eq] at eq ⊢
  simp (disch := decide) only [rowPoint_ground G s c h]
  simpa only [groundLine,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one] using eq

private def riseLine (c : G.Slot) : ℝ →ᵃ[ℝ] R3 :=
  AffineMap.lineMap (mkR3 (rowX G c) 0 (-(G.size.val : ℝ))) (mkR3 (rowX G c) 1 (-(G.size.val : ℝ)))

private theorem riseLine_apply (c : G.Slot) (w : ℝ) :
    riseLine G c w = mkR3 (rowX G c) w (-(G.size.val : ℝ)) := by
  ext i
  fin_cases i <;> simp [riseLine,AffineMap.lineMap_apply_module,mkR3,PiLp.add_apply,PiLp.smul_apply] <;> ring

private theorem opening_detour (c : G.Slot) (h : G.next c < c) :
    rowImage (fun j => rowPoint G 1 c j 0) =
      seg (mkR3 (rowX G c) 0 (colZ G c)) (riseLine G c 0) ∪
      (seg (riseLine G c 0) (riseLine G c 100) ∪
      (seg (riseLine G c 100) (mkR3 (rowX G c) 100 1) ∪
      (seg (mkR3 (rowX G c) 100 1) (mkR3 (rowX G c) 0 1) ∪
       seg (mkR3 (rowX G c) 0 1) (mkR3 (rowX G c) 0 (colZ G (G.next c)))))) := by
  have hba : (G.next c).val < c.val := h
  rw [rowImage_eq]
  simp only [rowPoint_first,rowPoint_last]
  have rising (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 5) :
      rowPoint G 1 c j 0 = riseLine G c (bendHeight 1 j) := by
    rw [riseLine_apply]
    interval_cases j <;> simp [rowPoint,rowSample,openingTime,openingHeight,mix,hba,openedTime]
  have top : rowPoint G 1 c 6 0 = mkR3 (rowX G c) 100 1 := by
    simp [rowPoint,rowSample,openingTime,openingHeight,mix,hba,openedTime,bendHeight]
  have shoulder : rowPoint G 1 c 7 0 = mkR3 (rowX G c) 0 1 := by
    simp [rowPoint,rowSample,openingTime,openingHeight,mix,hba,openedTime,bendHeight]
  simp (disch := decide) only [rising,top,shoulder]
  norm_num only [bendHeight]
  simp (disch := norm_num) only [merge_seg_rest (riseLine G c)]

theorem opening_final (c : G.Slot) : openingBlockImage G 1 c =
    ⋃ e ∈ (openedBlock G c).zip (openedBlock G c).tail, segment ℝ e.1 e.2 := by
  by_cases h : G.next c < c
  · rw [openingBlockImage_eq,opening_detour G c h]
    ext z
    simp [openedBlock,h,Grid.corners,connectors,riseLine_apply,colZ,rowX,
      gridPoint,mix,seg,Set.mem_union]
    tauto
  · rw [opening_ground G 1 c (.inr h),groundBlockImage_eq]
    ext z
    simp [openedBlock,h,Grid.corners,connectors,colZ,rowX,gridPoint,mix,seg,Set.mem_union]

end

end Submission.Obl.Piccirillo__openBackwardGridRows
