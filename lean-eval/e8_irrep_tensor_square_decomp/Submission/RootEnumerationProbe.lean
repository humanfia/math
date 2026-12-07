import Submission.TensorRecurrenceData

namespace Submission.RootEnumerationProbe

open Submission.TensorRecurrenceData

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def boolBits (s : Fin 8 → Bool) : BitVec 8 :=
  (BitVec.ofBoolListLE (List.ofFn s)).cast (by simp)

def boolCode (s : Fin 8 → Bool) : Fin 256 :=
  ⟨(boolBits s).toNat, by
    simpa using (boolBits s).isLt⟩

theorem boolCode_testBit (s : Fin 8 → Bool) (i : Fin 8) :
    (boolCode s).val.testBit i = s i := by
  change
    (BitVec.ofBoolListLE (List.ofFn s)).getLsbD i = s i
  rw [BitVec.getLsbD_ofBoolListLE]
  calc
    (List.ofFn s).getD i false = (List.ofFn s)[i] :=
      List.getD_eq_getElem (by simp)
    _ = s i := by simp

theorem bits_injective :
    Function.Injective
      (fun n : Fin 256 => fun i : Fin 8 => n.val.testBit i) := by
  intro n m h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · exact congrFun h ⟨i, hi⟩
  · have hp : 2 ^ 8 ≤ 2 ^ i :=
      Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt hi)
    have hn : n.val < 2 ^ i := by
      norm_num at hp
      exact lt_of_lt_of_le n.isLt hp
    have hm : m.val < 2 ^ i := by
      norm_num at hp
      exact lt_of_lt_of_le m.isLt hp
    rw [Nat.testBit_eq_false_of_lt hn,
      Nat.testBit_eq_false_of_lt hm]

theorem mem_pairIndices (p : E8RootSystem.PairIndex) :
    (Sum.inl p : E8RootSystem.Index) ∈ pairIndices := by
  rcases p with ⟨i, j, hij, si, sj⟩
  rw [pairIndices]
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
  refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
  rw [dif_pos hij]
  refine List.mem_flatMap.mpr
    ⟨si, by cases si <;> simp, ?_⟩
  exact List.mem_map.mpr
    ⟨sj, by cases sj <;> simp, rfl⟩

theorem mem_halfIndices (p : E8RootSystem.HalfIndex) :
    (Sum.inr p : E8RootSystem.Index) ∈ halfIndices := by
  rcases p with ⟨s, hs⟩
  let n := boolCode s
  have hn : n ∈ List.finRange 256 := List.mem_finRange n
  have hsfun : (fun i : Fin 8 => n.val.testBit i) = s := by
    funext i
    exact boolCode_testBit s i
  rw [halfIndices, List.mem_filterMap]
  refine ⟨n, hn, ?_⟩
  have hparity :
      Even ((Finset.univ.filter fun i =>
        n.val.testBit (i : Fin 8) = false).card) := by
    have hfilter :
        (Finset.univ.filter fun i : Fin 8 =>
          n.val.testBit i = false) =
        Finset.univ.filter fun i : Fin 8 =>
          s i = false := by
      apply Finset.filter_congr
      intro i _
      rw [congrFun hsfun i]
    rw [hfilter]
    exact hs
  simp [hparity, hsfun]

theorem pairIndices_nodup : pairIndices.Nodup := by
  decide

theorem halfIndices_nodup : halfIndices.Nodup := by
  rw [halfIndices]
  apply List.Nodup.filterMap
  · intro n m b hbn hbm
    simp only [Option.mem_def] at hbn hbm
    split at hbn <;> split at hbm
    · have hb := hbn.trans hbm.symm
      have hsub := Sum.inr.inj hb
      exact bits_injective (congrArg Subtype.val hsub)
    all_goals contradiction
  · exact List.nodup_finRange 256

theorem allIndices_nodup :
    (pairIndices ++ halfIndices).Nodup := by
  apply pairIndices_nodup.append halfIndices_nodup
  rw [List.disjoint_left]
  intro a haPair haHalf
  cases a with
  | inl p =>
    rw [halfIndices, List.mem_filterMap] at haHalf
    obtain ⟨n, _, hn⟩ := haHalf
    dsimp only at hn
    split at hn <;> contradiction
  | inr p =>
    simp [pairIndices] at haPair

theorem positiveRootArray_nodup :
    positiveRootArray.toList.Nodup := by
  simpa [positiveRootArray] using
    allIndices_nodup.filter
      (fun a => decide (a ∈ HighestWeightData.positiveRoots))

theorem mem_allIndices (a : E8RootSystem.Index) :
    a ∈ pairIndices ++ halfIndices := by
  cases a with
  | inl p => exact List.mem_append_left _ (mem_pairIndices p)
  | inr p => exact List.mem_append_right _ (mem_halfIndices p)

theorem positiveRootArray_toFinset :
    positiveRootArray.toList.toFinset =
      HighestWeightData.positiveRoots := by
  apply Finset.ext
  intro a
  by_cases ha : a ∈ HighestWeightData.positiveRoots
  · have hall : a ∈ pairIndices ∨ a ∈ halfIndices :=
      List.mem_append.mp (mem_allIndices a)
    simp [positiveRootArray, ha, hall]
  · simp [positiveRootArray, ha]

end Submission.RootEnumerationProbe
