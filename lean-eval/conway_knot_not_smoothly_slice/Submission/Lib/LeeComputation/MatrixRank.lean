-- Adapted from: here:o005
import Mathlib

namespace Submission.Lib.LeeComputation

open Submodule Module Set

private abbrev Col (n : ℕ) := Fin n → ℚ

private def clearColumn {n : ℕ} (v : Col n) (i : Fin n) (w : Col n) : Col n :=
  if w i = 0 then w else
    let a := w i / v i
    let col := Vector.ofFn fun j => w j - a * v j
    fun j => col[j]

private theorem clear_eq {n : ℕ} (v : Col n) (i : Fin n) (w : Col n) :
    clearColumn v i w = w - (w i / v i) • v := by
  ext j
  by_cases h : w i = 0 <;> simp [clearColumn, h, smul_eq_mul]

private def pivotRank {n : ℕ} : (l : List (Col n)) → ℕ
  | [] => 0
  | v :: l =>
    match (List.finRange n).find? (fun i => decide (v i ≠ 0)) with
    | none => pivotRank l
    | some i => 1 + pivotRank (l.map (clearColumn v i))
termination_by l => l.length

private abbrev columnSpan {n : ℕ} (l : List (Col n)) := span ℚ {w | w ∈ l}

private theorem pivot_step {n : ℕ} (v : Col n) (i : Fin n) (hi : v i ≠ 0)
    (l : List (Col n)) :
    finrank ℚ (columnSpan (v :: l)) = 1 + finrank ℚ (columnSpan (l.map (clearColumn v i))) := by
  let W := columnSpan (l.map (clearColumn v i))
  have hclear (w : Col n) (hw : w ∈ l) : clearColumn v i w ∈ W :=
    subset_span (List.mem_map_of_mem hw)
  have hv : v ∈ (ℚ ∙ v) := mem_span_singleton_self v
  have hspace : columnSpan (v :: l) = (ℚ ∙ v) ⊔ W := by
    apply le_antisymm
    · refine span_le.mpr fun w hw => ?_
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact mem_sup_left hv
      · have h := add_mem (mem_sup_right (hclear w hw') : _ ∈ (ℚ ∙ v) ⊔ W)
          (mem_sup_left (smul_mem _ (w i / v i) hv))
        rwa [clear_eq, sub_add_cancel] at h
    · apply sup_le
      · rw [span_singleton_le_iff_mem]
        exact subset_span List.mem_cons_self
      · refine span_le.mpr fun x hx => ?_
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
        rw [clear_eq]
        exact sub_mem (subset_span (List.mem_cons_of_mem _ hw))
          (smul_mem _ _ (subset_span List.mem_cons_self))
  have hker : W ≤ LinearMap.ker (LinearMap.proj i : (Fin n → ℚ) →ₗ[ℚ] ℚ) := by
    refine span_le.mpr fun x hx => ?_
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
    change clearColumn v i w i = 0
    simp [clear_eq, smul_eq_mul, hi]
  have hd : Disjoint W (ℚ ∙ v) := disjoint_span_singleton_of_notMem (fun h => hi (hker h))
  rw [hspace]
  have hv' : v ≠ 0 := fun h => hi (congrFun h i)
  have hdim := finrank_sup_add_finrank_inf_eq (ℚ ∙ v) W
  rw [show (ℚ ∙ v) ⊓ W = ⊥ from hd.symm.eq_bot, finrank_bot, add_zero,
    finrank_span_singleton hv'] at hdim
  exact hdim

private theorem pivotRank_correct {n : ℕ} (l : List (Col n)) :
    pivotRank l = finrank ℚ (columnSpan l) := by
  cases l with
  | nil =>
    have h : {w : Col n | w ∈ ([] : List (Col n))} = ∅ := by ext; simp
    rw [pivotRank, columnSpan, h, span_empty, finrank_bot]
  | cons v l =>
    rw [pivotRank]
    split
    next he =>
      have hv : v = 0 := by
        ext i
        simpa using List.find?_eq_none.mp he i (List.mem_finRange i)
      have hs : columnSpan (v :: l) = columnSpan l := by
        rw [hv]
        apply le_antisymm <;> apply span_le.mpr <;> intro x hx
        · rcases List.mem_cons.mp hx with rfl | h
          · exact zero_mem _
          · exact subset_span h
        · exact subset_span (List.mem_cons_of_mem _ hx)
      rw [hs, pivotRank_correct l]
    next i he =>
      rw [pivot_step v i (by simpa using List.find?_some he), pivotRank_correct (l.map _)]
termination_by l.length

/-- Exact column elimination for finite rational matrices. The ordering of the
finite index sets can be chosen computationally inside a truncation since the
returned integer is certified to equal the intrinsic rank. -/
def computedMatrixRank {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℚ) : {r : ℕ // r = A.rank} :=
  (Fintype.truncEquivFin I).recOnSubsingleton fun ei =>
    (Fintype.truncEquivFin J).recOnSubsingleton fun ej => by
      let M := A.reindex ei ej
      let l := List.ofFn M.col
      refine ⟨pivotRank l, ?_⟩
      have h : {w | w ∈ l} = range M.col := by ext; simp [l]
      rw [pivotRank_correct, columnSpan, h, ← Matrix.rank_eq_finrank_span_cols]
      exact Matrix.rank_reindex ei ej A

end Submission.Lib.LeeComputation
