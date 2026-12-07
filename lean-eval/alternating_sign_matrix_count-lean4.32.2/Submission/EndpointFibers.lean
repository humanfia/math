import Submission.EndpointChains

open LeanEval.Combinatorics.AlternatingSignMatrix
open Matrix

namespace Submission.Helpers

def fullSubsetChainToPattern (N : ℕ)
    (T : SubsetChain N N (fullSubset N)) :
    InterlacingPattern N :=
  interlacingPatternOfSubsetRows T.1 T.property.2

def patternToFullSubsetChain {N : ℕ}
    (C : InterlacingPattern N) :
    SubsetChain N N (fullSubset N) :=
  ⟨fun r => stageSubset C r, by
    refine ⟨?_, stageSubset_interlaces C⟩
    apply Subtype.ext
    ext j
    simp [stageSubset, stageSupport, fullSubset,
      C.property.2.2.1 j]⟩

@[simp]
lemma fullSubsetChainToPattern_patternToFullSubsetChain
    {N : ℕ} (C : InterlacingPattern N) :
    fullSubsetChainToPattern N (patternToFullSubsetChain C) = C := by
  apply Subtype.ext
  funext r j
  exact subsetIndicator_stageSubset C r j

@[simp]
lemma patternToFullSubsetChain_fullSubsetChainToPattern
    {N : ℕ} (T : SubsetChain N N (fullSubset N)) :
    patternToFullSubsetChain (fullSubsetChainToPattern N T) = T := by
  apply Subtype.ext
  funext r
  apply Subtype.ext
  ext j
  simp only [patternToFullSubsetChain, stageSubset, stageSupport,
    Finset.mem_filter, Finset.mem_univ, true_and,
    fullSubsetChainToPattern, interlacingPatternOfSubsetRows,
    subsetRowsData]
  simp [subsetIndicator]

def fullSubsetChainPatternEquiv (N : ℕ) :
    SubsetChain N N (fullSubset N) ≃ InterlacingPattern N where
  toFun := fullSubsetChainToPattern N
  invFun := patternToFullSubsetChain
  left_inv := patternToFullSubsetChain_fullSubsetChainToPattern
  right_inv := fullSubsetChainToPattern_patternToFullSubsetChain

def fullStrictChainASMEquiv (n : ℕ) :
    StrictSubsetChain (fullSubset (n + 1)) ≃ ASMatrix (n + 1) :=
  (subsetStrictChainEquiv (fullSubset (n + 1))).symm.trans
    ((fullSubsetChainPatternEquiv (n + 1)).trans
      (asmEquivInterlacing (n + 1)).symm)

def rightBoundaryASMEquiv (n : ℕ) :
    ASMatrix (n + 1) ≃ ASMatrix (n + 1) where
  toFun A := reverseRowsASM (transposeASM A)
  invFun A := transposeASM (reverseRowsASM A)
  left_inv A := by
    change
      transposeASM (reverseRowsASM
        (reverseRowsASM (transposeASM A))) = A
    rw [reverseRowsASM_involutive, transposeASM_involutive]
  right_inv A := by
    change
      reverseRowsASM (transposeASM
        (transposeASM (reverseRowsASM A))) = A
    rw [transposeASM_involutive, reverseRowsASM_involutive]

@[simp]
lemma rightBoundary_firstStage
    {n : ℕ} (A : ASMatrix (n + 1)) (k : Fin (n + 1)) :
    (asmEquivInterlacing (n + 1) (rightBoundaryASMEquiv n A)).1 1 k =
      A.1 k (Fin.last n) := by
  change
    colPartialSum (reverseRowsASM (transposeASM A)).1 k 0 =
      A.1 k (Fin.last n)
  rw [colPartialSum_zero]
  rfl

noncomputable def rightStagePosition
    {n : ℕ} (A : ASMatrix (n + 1)) :
    Fin (n + 1) :=
  firstStagePosition
    (asmEquivInterlacing (n + 1) (rightBoundaryASMEquiv n A))

lemma rightStagePosition_spec
    {n : ℕ} (A : ASMatrix (n + 1)) :
    A.1 (rightStagePosition A) (Fin.last n) = 1 := by
  rw [← rightBoundary_firstStage A]
  exact firstStagePosition_spec
    (asmEquivInterlacing (n + 1) (rightBoundaryASMEquiv n A))

lemma rightStage_one_unique
    {n : ℕ} (A : ASMatrix (n + 1))
    {k j : Fin (n + 1)}
    (hk : A.1 k (Fin.last n) = 1)
    (hj : A.1 j (Fin.last n) = 1) :
    j = k := by
  let C :=
    asmEquivInterlacing (n + 1) (rightBoundaryASMEquiv n A)
  apply firstStage_one_unique C
  · simpa only [C, rightBoundary_firstStage] using hk
  · simpa only [C, rightBoundary_firstStage] using hj

noncomputable def rightRefinedSigmaEquiv (n : ℕ) :
    ASMatrix (n + 1) ≃
      (Σ k : Fin (n + 1), RightRefinedASM n k) where
  toFun A :=
    ⟨rightStagePosition A, A, rightStagePosition_spec A⟩
  invFun A := A.2.1
  left_inv A := rfl
  right_inv A := by
    rcases A with ⟨k, A⟩
    have hk : rightStagePosition A.1 = k :=
      rightStage_one_unique A.1 A.property
        (rightStagePosition_spec A.1)
    have hp : ∀ X : ASMatrix (n + 1),
        (X.1 (rightStagePosition A.1) (Fin.last n) = 1) ↔
          (X.1 k (Fin.last n) = 1) := by
      intro X
      rw [hk]
    exact Sigma.ext hk ((Subtype.heq_iff_coe_eq hp).2 rfl)

noncomputable def fullStrictChainRightSigmaEquiv (n : ℕ) :
    StrictSubsetChain (fullSubset (n + 1)) ≃
      (Σ k : Fin (n + 1), RightRefinedASM n k) :=
  (fullStrictChainASMEquiv n).trans (rightRefinedSigmaEquiv n)

@[simp]
lemma fullStrictChainASMEquiv_apply
    {n : ℕ} (T : StrictSubsetChain (fullSubset (n + 1)))
    (i j : Fin (n + 1)) :
    (fullStrictChainASMEquiv n T).1 i j =
      subsetIndicator
          (strictRowToSubset
            ⟨T.1 i.succ, T.property.1 i.succ⟩) j -
        subsetIndicator
          (strictRowToSubset
            ⟨T.1 i.castSucc, T.property.1 i.castSucc⟩) j :=
  rfl

@[simp]
lemma rightRefinedSigmaEquiv_underlying
    (n : ℕ) (A : ASMatrix (n + 1)) :
    ((rightRefinedSigmaEquiv n A).2.1 : ASMatrix (n + 1)) = A := by
  rfl

@[simp]
lemma fullStrictChainRightSigmaEquiv_underlying
    (n : ℕ) (T : StrictSubsetChain (fullSubset (n + 1))) :
    ((fullStrictChainRightSigmaEquiv n T).2.1 :
        ASMatrix (n + 1)) =
      fullStrictChainASMEquiv n T := by
  exact rightRefinedSigmaEquiv_underlying n
    (fullStrictChainASMEquiv n T)

def boundaryStage {n : ℕ} (k : Fin (n + 1))
    (u : Fin (n - k.1 + 1)) : Fin (n + 2) :=
  ⟨k.1 + 1 + u.1, by omega⟩

def boundaryLastIndex {n : ℕ} (k : Fin (n + 1))
    (u : Fin (n - k.1 + 1)) :
    Fin (boundaryStage k u).1 :=
  ⟨k.1 + u.1, by
    simp only [boundaryStage]
    omega⟩

@[simp]
lemma boundaryStage_val {n : ℕ} (k : Fin (n + 1))
    (u : Fin (n - k.1 + 1)) :
    (boundaryStage k u).1 = k.1 + 1 + u.1 :=
  rfl

@[simp]
lemma boundaryLastIndex_val {n : ℕ} (k : Fin (n + 1))
    (u : Fin (n - k.1 + 1)) :
    (boundaryLastIndex k u).1 = k.1 + u.1 :=
  rfl

lemma strictChain_row_cast
    {N m : ℕ} {bottom : SizedSubset N m}
    (T : StrictSubsetChain bottom)
    {r s : Fin (m + 1)} (h : r = s) (j : Fin r.1) :
    T.1 r j =
      T.1 s (Fin.cast (congrArg Fin.val h) j) := by
  subst s
  rfl

lemma strictChain_boundary_step
    {n N : ℕ} {bottom : SizedSubset N (n + 1)}
    (T : StrictSubsetChain bottom) (k : Fin (n + 1))
    (u : Fin (n - k.1)) :
    T.1 (boundaryStage k u.castSucc)
          (boundaryLastIndex k u.castSucc) ≤
      T.1 (boundaryStage k u.succ)
          (boundaryLastIndex k u.succ) := by
  let i : Fin (n + 1) :=
    ⟨k.1 + 1 + u.1, by omega⟩
  let j : Fin i.1 :=
    ⟨k.1 + u.1, by
      dsimp only [i]
      omega⟩
  have hinter := (T.property.2.2 i j).2
  have hprevStage :
      boundaryStage k u.castSucc = i.castSucc := by
    apply Fin.ext
    rfl
  have hnextStage :
      boundaryStage k u.succ = i.succ := by
    apply Fin.ext
    change k.1 + 1 + (u.1 + 1) = (k.1 + 1 + u.1) + 1
    omega
  have hprevIndex :
      Fin.cast (congrArg Fin.val hprevStage)
          (boundaryLastIndex k u.castSucc) = j := by
    apply Fin.ext
    rfl
  have hnextIndex :
      Fin.cast (congrArg Fin.val hnextStage)
          (boundaryLastIndex k u.succ) = j.succ := by
    apply Fin.ext
    rfl
  calc
    T.1 (boundaryStage k u.castSucc)
          (boundaryLastIndex k u.castSucc) =
        T.1 i.castSucc
          (Fin.cast (congrArg Fin.val hprevStage)
            (boundaryLastIndex k u.castSucc)) :=
      strictChain_row_cast T hprevStage
        (boundaryLastIndex k u.castSucc)
    _ = T.1 i.castSucc j := by rw [hprevIndex]
    _ ≤ T.1 i.succ j.succ := hinter
    _ = T.1 i.succ
          (Fin.cast (congrArg Fin.val hnextStage)
            (boundaryLastIndex k u.succ)) := by
      rw [hnextIndex]
    _ = T.1 (boundaryStage k u.succ)
          (boundaryLastIndex k u.succ) :=
      (strictChain_row_cast T hnextStage
        (boundaryLastIndex k u.succ)).symm

lemma strictChain_boundary_monotone
    {n N : ℕ} {bottom : SizedSubset N (n + 1)}
    (T : StrictSubsetChain bottom) (k : Fin (n + 1)) :
    Monotone (fun u : Fin (n - k.1 + 1) =>
      T.1 (boundaryStage k u) (boundaryLastIndex k u)) :=
  Fin.monotone_iff_le_succ.2 (strictChain_boundary_step T k)

lemma fullStrictChain_activation
    {n : ℕ} (T : StrictSubsetChain (fullSubset (n + 1))) :
    let data := fullStrictChainRightSigmaEquiv n T
    T.1 (boundaryStage data.1 0)
        (boundaryLastIndex data.1 0) = Fin.last n := by
  let data := fullStrictChainRightSigmaEquiv n T
  let k := data.1
  have hentry := data.2.property
  rw [fullStrictChainRightSigmaEquiv_underlying] at hentry
  rw [fullStrictChainASMEquiv_apply] at hentry
  have hnext :
      subsetIndicator
          (strictRowToSubset
            ⟨T.1 k.succ, T.property.1 k.succ⟩)
          (Fin.last n) = 1 := by
    rcases subsetIndicator_zero_or_one
        (strictRowToSubset
          ⟨T.1 k.succ, T.property.1 k.succ⟩)
        (Fin.last n) with hzero | hone
    · rw [hzero] at hentry
      rcases subsetIndicator_zero_or_one
          (strictRowToSubset
            ⟨T.1 k.castSucc, T.property.1 k.castSucc⟩)
          (Fin.last n) with hprev | hprev <;>
        rw [hprev] at hentry <;> omega
    · exact hone
  have hmem :
      Fin.last n ∈
        (strictRowToSubset
          ⟨T.1 k.succ, T.property.1 k.succ⟩).1 := by
    by_contra hnot
    change
      (if Fin.last n ∈
          (strictRowToSubset
            ⟨T.1 k.succ, T.property.1 k.succ⟩).1
        then 1 else 0) = 1 at hnext
    rw [if_neg hnot] at hnext
    norm_num at hnext
  rcases Finset.mem_image.mp hmem with ⟨q, hq, hqval⟩
  have hqlast : q = Fin.last k.1 := by
    by_contra hne
    have hlt : q < Fin.last k.1 :=
      lt_of_le_of_ne (Fin.le_last q) hne
    have hstrict := T.property.1 k.succ hlt
    have hstrictVal :
        (T.1 k.succ q).1 <
          (T.1 k.succ (Fin.last k.1)).1 := hstrict
    have hqval' :
        (T.1 k.succ q).1 = n := by
      exact congrArg Fin.val hqval
    rw [hqval'] at hstrictVal
    exact (Nat.not_lt_of_ge
      (Nat.le_of_lt_succ
        (T.1 k.succ (Fin.last k.1)).2)) hstrictVal
  change
    T.1 k.succ (Fin.last k.1) = Fin.last n
  rw [← hqlast]
  exact hqval

lemma fullStrictChain_boundary_last
    {n : ℕ} (T : StrictSubsetChain (fullSubset (n + 1))) :
    let data := fullStrictChainRightSigmaEquiv n T
    ∀ u : Fin (n - data.1.1 + 1),
      T.1 (boundaryStage data.1 u)
          (boundaryLastIndex data.1 u) = Fin.last n := by
  let data := fullStrictChainRightSigmaEquiv n T
  change
    ∀ u : Fin (n - data.1.1 + 1),
      T.1 (boundaryStage data.1 u)
          (boundaryLastIndex data.1 u) = Fin.last n
  intro u
  induction u using Fin.induction with
  | zero =>
      exact fullStrictChain_activation T
  | succ u ih =>
      let i : Fin (n + 1) :=
        ⟨data.1.1 + 1 + u.1, by omega⟩
      let j : Fin i.1 :=
        ⟨data.1.1 + u.1, by
          dsimp only [i]
          omega⟩
      have hinter := (T.property.2.2 i j).2
      have hprevStage :
          boundaryStage data.1 u.castSucc = i.castSucc := by
        apply Fin.ext
        rfl
      have hnextStage :
          boundaryStage data.1 u.succ = i.succ := by
        apply Fin.ext
        change
          data.1.1 + 1 + (u.1 + 1) =
            (data.1.1 + 1 + u.1) + 1
        omega
      have hprevIndex :
          Fin.cast (congrArg Fin.val hprevStage)
              (boundaryLastIndex data.1 u.castSucc) =
            j := by
        apply Fin.ext
        rfl
      have hnextIndex :
          Fin.cast (congrArg Fin.val hnextStage)
              (boundaryLastIndex data.1 u.succ) =
            j.succ := by
        apply Fin.ext
        rfl
      have ih' :
          T.1 i.castSucc j = Fin.last n := by
        calc
          T.1 i.castSucc j =
              T.1 i.castSucc
                (Fin.cast (congrArg Fin.val hprevStage)
                  (boundaryLastIndex data.1 u.castSucc)) := by
              rw [hprevIndex]
          _ = T.1 (boundaryStage data.1 u.castSucc)
                (boundaryLastIndex data.1 u.castSucc) :=
              (strictChain_row_cast T hprevStage
                (boundaryLastIndex data.1 u.castSucc)).symm
          _ = Fin.last n := ih
      have hnextLe :
          T.1 i.castSucc j ≤ T.1 i.succ j.succ := hinter
      rw [ih'] at hnextLe
      have hle :
          (T.1 i.succ j.succ).1 ≤ n :=
        Nat.le_of_lt_succ
          (T.1 i.succ j.succ).2
      have hge : n ≤ (T.1 i.succ j.succ).1 := hnextLe
      have hnative : T.1 i.succ j.succ = Fin.last n := by
        apply Fin.ext
        exact Nat.le_antisymm hle hge
      calc
        T.1 (boundaryStage data.1 u.succ)
              (boundaryLastIndex data.1 u.succ) =
            T.1 i.succ
              (Fin.cast (congrArg Fin.val hnextStage)
                (boundaryLastIndex data.1 u.succ)) :=
          strictChain_row_cast T hnextStage
            (boundaryLastIndex data.1 u.succ)
        _ = T.1 i.succ j.succ := by rw [hnextIndex]
        _ = Fin.last n := hnative

noncomputable def extendedRightData
    {n R : ℕ} (T : StrictSubsetChain (extendedBottom n R)) :
    Σ k : Fin (n + 1), RightRefinedASM n k :=
  fullStrictChainRightSigmaEquiv n (clampStrictChain T)

noncomputable def extendedBoundaryValue
    {n R : ℕ} (T : StrictSubsetChain (extendedBottom n R))
    (u : Fin (n - (extendedRightData T).1.1 + 1)) :
    Fin (n + R + 1) :=
  T.1 (boundaryStage (extendedRightData T).1 u)
    (boundaryLastIndex (extendedRightData T).1 u)

lemma clampFin_extendedBoundaryValue
    {n R : ℕ} (T : StrictSubsetChain (extendedBottom n R))
    (u : Fin (n - (extendedRightData T).1.1 + 1)) :
    clampFin n R (extendedBoundaryValue T u) = Fin.last n := by
  simpa only [extendedRightData, extendedBoundaryValue,
    clampStrictChain, clampedStrictRows] using
    fullStrictChain_boundary_last (clampStrictChain T) u

lemma extendedBoundaryValue_ge
    {n R : ℕ} (T : StrictSubsetChain (extendedBottom n R))
    (u : Fin (n - (extendedRightData T).1.1 + 1)) :
    n ≤ (extendedBoundaryValue T u).1 := by
  have h := congrArg Fin.val
    (clampFin_extendedBoundaryValue T u)
  simp only [clampFin_val, Fin.val_last] at h
  omega

noncomputable def extendedBoundaryOffset
    {n R : ℕ} (T : StrictSubsetChain (extendedBottom n R))
    (u : Fin (n - (extendedRightData T).1.1 + 1)) :
    Fin (R + 1) :=
  ⟨(extendedBoundaryValue T u).1 - n, by
    have hupper := (extendedBoundaryValue T u).2
    omega⟩

lemma extendedBoundaryOffset_monotone
    {n R : ℕ} (T : StrictSubsetChain (extendedBottom n R)) :
    Monotone (extendedBoundaryOffset T) := by
  intro u v huv
  apply Fin.le_iff_val_le_val.mpr
  exact Nat.sub_le_sub_right
    (Fin.le_iff_val_le_val.mp
      (strictChain_boundary_monotone T
        (extendedRightData T).1 huv)) n

noncomputable def extendedDecoration
    {n R : ℕ} (T : StrictSubsetChain (extendedBottom n R)) :
    WeakSequence (R + 1) (n - (extendedRightData T).1.1) :=
  ⟨fun u => extendedBoundaryOffset T u.castSucc, by
    intro u v huv
    exact extendedBoundaryOffset_monotone T
      (Fin.castSucc_le_castSucc_iff.2 huv)⟩

noncomputable def extendedChainFiberData
    {n R : ℕ} (T : StrictSubsetChain (extendedBottom n R)) :
    Σ k : Fin (n + 1),
      RightRefinedASM n k × WeakSequence (R + 1) (n - k.1) :=
  ⟨(extendedRightData T).1, (extendedRightData T).2,
    extendedDecoration T⟩

end Submission.Helpers
