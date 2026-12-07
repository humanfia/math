import Submission.EndpointFibers

open LeanEval.Combinatorics.AlternatingSignMatrix
open Matrix

namespace Submission.Helpers

abbrev ExtendedChainFiber (n R : ℕ) :=
  Σ k : Fin (n + 1),
    RightRefinedASM n k × WeakSequence (R + 1) (n - k.1)

noncomputable def fiberBaseChain
    {n R : ℕ} (D : ExtendedChainFiber n R) :
    StrictSubsetChain (fullSubset (n + 1)) :=
  (fullStrictChainRightSigmaEquiv n).symm ⟨D.1, D.2.1⟩

def fiberStageOffset
    {n R : ℕ} (D : ExtendedChainFiber n R)
    (r : Fin (n + 2)) : Fin (R + 1) :=
  if hlast : r.1 = n + 1 then
    Fin.last R
  else if hactive : D.1.1 < r.1 then
    D.2.2.1 ⟨r.1 - D.1.1 - 1, by omega⟩
  else
    0

@[simp]
lemma fiberStageOffset_last
    {n R : ℕ} (D : ExtendedChainFiber n R) :
    fiberStageOffset D (Fin.last (n + 1)) = Fin.last R := by
  simp [fiberStageOffset]

lemma fiberStageOffset_eq_zero
    {n R : ℕ} (D : ExtendedChainFiber n R)
    (r : Fin (n + 2)) (hr : r.1 ≤ D.1.1) :
    fiberStageOffset D r = 0 := by
  have hlast : r.1 ≠ n + 1 := by omega
  have hactive : ¬D.1.1 < r.1 := by omega
  simp [fiberStageOffset, hlast, hactive]

lemma fiberStageOffset_eq_decoration
    {n R : ℕ} (D : ExtendedChainFiber n R)
    (r : Fin (n + 2)) (hactive : D.1.1 < r.1)
    (hlast : r.1 < n + 1) :
    fiberStageOffset D r =
      D.2.2.1 ⟨r.1 - D.1.1 - 1, by omega⟩ := by
  simp [fiberStageOffset, Nat.ne_of_lt hlast, hactive]

lemma fiberStageOffset_monotone
    {n R : ℕ} (D : ExtendedChainFiber n R) :
    Monotone (fiberStageOffset D) := by
  intro r s hrs
  have hrsVal : r.1 ≤ s.1 := Fin.le_iff_val_le_val.mp hrs
  by_cases hsLast : s.1 = n + 1
  · rw [show s = Fin.last (n + 1) by
      apply Fin.ext
      exact hsLast]
    rw [fiberStageOffset_last]
    exact Fin.le_last _
  · have hsLt : s.1 < n + 1 := by omega
    have hrLt : r.1 < n + 1 := lt_of_le_of_lt hrsVal hsLt
    by_cases hrActive : D.1.1 < r.1
    · have hsActive : D.1.1 < s.1 :=
        lt_of_lt_of_le hrActive hrsVal
      rw [fiberStageOffset_eq_decoration D r hrActive hrLt,
        fiberStageOffset_eq_decoration D s hsActive hsLt]
      apply D.2.2.property
      apply Fin.le_iff_val_le_val.mpr
      exact Nat.sub_le_sub_right
        (Nat.sub_le_sub_right hrsVal D.1.1) 1
    · have hrBefore : r.1 ≤ D.1.1 := by omega
      rw [fiberStageOffset_eq_zero D r hrBefore]
      exact Fin.zero_le _

def liftFiberValue
    {n R : ℕ} (D : ExtendedChainFiber n R)
    (r : Fin (n + 2)) (x : Fin (n + 1)) :
    Fin (n + R + 1) :=
  if hx : x.1 < n then
    ⟨x.1, by omega⟩
  else
    ⟨n + (fiberStageOffset D r).1, by
      have hoffset := (fiberStageOffset D r).2
      omega⟩

noncomputable def liftFiberRows
    {n R : ℕ} (D : ExtendedChainFiber n R)
    (r : Fin (n + 2)) : Fin r.1 → Fin (n + R + 1) :=
  fun j => liftFiberValue D r ((fiberBaseChain D).1 r j)

lemma strictChain_nonlast_lt
    {n m : ℕ} {bottom : SizedSubset (n + 1) m}
    (T : StrictSubsetChain bottom)
    (r : Fin (m + 1)) (j : Fin r.1)
    (hj : j.1 + 1 < r.1) :
    (T.1 r j).1 < n := by
  let q : Fin r.1 := ⟨j.1 + 1, hj⟩
  have hstrict := T.property.1 r
    (show j < q by
      apply Fin.lt_def.mpr
      dsimp only [q]
      omega)
  have hstrictVal :
      (T.1 r j).1 < (T.1 r q).1 :=
    Fin.lt_def.mp hstrict
  have hupper := (T.1 r q).2
  omega

lemma liftFiberRows_strictMono
    {n R : ℕ} (D : ExtendedChainFiber n R)
    (r : Fin (n + 2)) :
    StrictMono (liftFiberRows D r) := by
  intro i j hij
  have hbase := (fiberBaseChain D).property.1 r hij
  have hbaseVal :
      ((fiberBaseChain D).1 r i).1 <
        ((fiberBaseChain D).1 r j).1 :=
    Fin.lt_def.mp hbase
  have hi :
      ((fiberBaseChain D).1 r i).1 < n := by
    have hjUpper := ((fiberBaseChain D).1 r j).2
    omega
  apply Fin.lt_def.mpr
  simp only [liftFiberRows, liftFiberValue]
  rw [dif_pos hi]
  by_cases hj :
      ((fiberBaseChain D).1 r j).1 < n
  · rw [dif_pos hj]
    exact hbaseVal
  · rw [dif_neg hj]
    change
      ((fiberBaseChain D).1 r i).1 <
        n + (fiberStageOffset D r).1
    omega

lemma liftFiberRows_last
    {n R : ℕ} (D : ExtendedChainFiber n R) :
    ∀ j : Fin (n + 1),
      liftFiberRows D (Fin.last (n + 1))
          (finLastDomain (n + 1) j) =
        sortedPositions (extendedBottom n R) j := by
  intro j
  have hbase := (fiberBaseChain D).property.2.1 j
  have hfull :
      sortedPositions (fullSubset (n + 1)) j = j :=
    congrFun (sortedPositions_fullSubset (n + 1)) j
  have hbase' :
      (fiberBaseChain D).1 (Fin.last (n + 1))
          (finLastDomain (n + 1) j) = j :=
    hbase.trans hfull
  rw [sortedPositions_extendedBottom]
  simp only [liftFiberRows]
  rw [hbase']
  by_cases hj : j.1 < n
  · simp [liftFiberValue, extendedBottomRow, hj]
  · have hjVal : j.1 = n := by omega
    apply Fin.ext
    simp [liftFiberValue, extendedBottomRow, hjVal]

lemma liftFiberRows_interlaces
    {n R : ℕ} (D : ExtendedChainFiber n R)
    (i : Fin (n + 1)) :
    CoordinateInterlaces
      (liftFiberRows D i.castSucc)
      (liftFiberRows D i.succ) := by
  intro j
  have hinter := (fiberBaseChain D).property.2.2 i j
  have hleftLow :
      ((fiberBaseChain D).1 i.succ j.castSucc).1 < n :=
    strictChain_nonlast_lt (fiberBaseChain D) i.succ j.castSucc (by
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega)
  constructor
  · have hinterVal := Fin.le_iff_val_le_val.mp hinter.1
    apply Fin.le_iff_val_le_val.mpr
    simp only [liftFiberRows, liftFiberValue]
    rw [dif_pos hleftLow]
    by_cases hupper :
        ((fiberBaseChain D).1 i.castSucc j).1 < n
    · rw [dif_pos hupper]
      exact hinterVal
    · rw [dif_neg hupper]
      change
        ((fiberBaseChain D).1 i.succ j.castSucc).1 ≤
          n + (fiberStageOffset D i.castSucc).1
      omega
  · have hinterVal := Fin.le_iff_val_le_val.mp hinter.2
    apply Fin.le_iff_val_le_val.mpr
    simp only [liftFiberRows, liftFiberValue]
    by_cases hupper :
        ((fiberBaseChain D).1 i.castSucc j).1 < n
    · rw [dif_pos hupper]
      by_cases hright :
          ((fiberBaseChain D).1 i.succ j.succ).1 < n
      · rw [dif_pos hright]
        exact hinterVal
      · rw [dif_neg hright]
        change
          ((fiberBaseChain D).1 i.castSucc j).1 ≤
            n + (fiberStageOffset D i.succ).1
        omega
    · have hupperVal :
          ((fiberBaseChain D).1 i.castSucc j).1 = n := by
        have hbound := ((fiberBaseChain D).1 i.castSucc j).2
        omega
      have hrightVal :
          ((fiberBaseChain D).1 i.succ j.succ).1 = n := by
        have hbound := ((fiberBaseChain D).1 i.succ j.succ).2
        omega
      have hright :
          ¬((fiberBaseChain D).1 i.succ j.succ).1 < n := by
        omega
      rw [dif_neg hupper, dif_neg hright]
      change
        n + (fiberStageOffset D i.castSucc).1 ≤
          n + (fiberStageOffset D i.succ).1
      exact Nat.add_le_add_left
        (Fin.le_iff_val_le_val.mp
          (fiberStageOffset_monotone D
            (Fin.castSucc_le_succ i))) n

noncomputable def liftStrictChain
    {n R : ℕ} (D : ExtendedChainFiber n R) :
    StrictSubsetChain (extendedBottom n R) :=
  ⟨liftFiberRows D, by
    exact ⟨liftFiberRows_strictMono D, liftFiberRows_last D,
      liftFiberRows_interlaces D⟩⟩

lemma clampFin_liftFiberValue
    {n R : ℕ} (D : ExtendedChainFiber n R)
    (r : Fin (n + 2)) (x : Fin (n + 1)) :
    clampFin n R (liftFiberValue D r x) = x := by
  apply Fin.ext
  by_cases hx : x.1 < n
  · simp [clampFin, liftFiberValue, hx, Nat.min_eq_left hx.le]
  · have hxVal : x.1 = n := by
      have hbound := x.2
      omega
    simp [clampFin, liftFiberValue, hxVal]

@[simp]
lemma clampStrictChain_liftStrictChain
    {n R : ℕ} (D : ExtendedChainFiber n R) :
    clampStrictChain (liftStrictChain D) = fiberBaseChain D := by
  apply Subtype.ext
  funext r j
  exact clampFin_liftFiberValue D r ((fiberBaseChain D).1 r j)

@[simp]
lemma fullStrictChainRightSigmaEquiv_fiberBaseChain
    {n R : ℕ} (D : ExtendedChainFiber n R) :
    fullStrictChainRightSigmaEquiv n (fiberBaseChain D) =
      ⟨D.1, D.2.1⟩ :=
  (fullStrictChainRightSigmaEquiv n).apply_symm_apply
    ⟨D.1, D.2.1⟩

@[simp]
lemma extendedRightData_liftStrictChain
    {n R : ℕ} (D : ExtendedChainFiber n R) :
    extendedRightData (liftStrictChain D) = ⟨D.1, D.2.1⟩ := by
  simp [extendedRightData]

lemma fiberStageOffset_boundary_castSucc
    {n R : ℕ} (D : ExtendedChainFiber n R)
    (u : Fin (n - D.1.1)) :
    fiberStageOffset D (boundaryStage D.1 u.castSucc) =
      D.2.2.1 u := by
  have hactive :
      D.1.1 < (boundaryStage D.1 u.castSucc).1 := by
    simp only [boundaryStage_val, Fin.val_castSucc]
    omega
  have hlast :
      (boundaryStage D.1 u.castSucc).1 < n + 1 := by
    simp only [boundaryStage_val, Fin.val_castSucc]
    have hu := u.2
    omega
  rw [fiberStageOffset_eq_decoration D
    (boundaryStage D.1 u.castSucc) hactive hlast]
  apply congrArg D.2.2.1
  apply Fin.ext
  simp only [boundaryStage_val, Fin.val_castSucc]
  omega

lemma fiberBaseChain_boundary_last
    {n R : ℕ} (D : ExtendedChainFiber n R)
    (u : Fin (n - D.1.1 + 1)) :
    (fiberBaseChain D).1 (boundaryStage D.1 u)
        (boundaryLastIndex D.1 u) = Fin.last n := by
  let data :=
    fullStrictChainRightSigmaEquiv n (fiberBaseChain D)
  have hdata : data = ⟨D.1, D.2.1⟩ :=
    fullStrictChainRightSigmaEquiv_fiberBaseChain D
  have h :
      ∀ v : Fin (n - data.1.1 + 1),
        (fiberBaseChain D).1 (boundaryStage data.1 v)
          (boundaryLastIndex data.1 v) = Fin.last n :=
    fullStrictChain_boundary_last (fiberBaseChain D)
  rw [hdata] at h
  exact h u

lemma liftFiberValue_boundary_last_offset
    {n R : ℕ} (D : ExtendedChainFiber n R)
    (u : Fin (n - D.1.1)) :
    (liftFiberValue D (boundaryStage D.1 u.castSucc)
        (Fin.last n)).1 - n =
      (D.2.2.1 u).1 := by
  simp [liftFiberValue, fiberStageOffset_boundary_castSucc]

lemma liftDecorationLength_eq
    {n R : ℕ} (D : ExtendedChainFiber n R) :
    n - (extendedRightData (liftStrictChain D)).1.1 =
      n - D.1.1 := by
  have hk :
      (extendedRightData (liftStrictChain D)).1 = D.1 :=
    congrArg Sigma.fst (extendedRightData_liftStrictChain D)
  rw [hk]

noncomputable def liftDecorationIndex
    {n R : ℕ} (D : ExtendedChainFiber n R)
    (u : Fin
      (n - (extendedRightData (liftStrictChain D)).1.1)) :
    Fin (n - D.1.1) :=
  Fin.cast (liftDecorationLength_eq D) u

@[simp]
lemma liftDecorationIndex_val
    {n R : ℕ} (D : ExtendedChainFiber n R)
    (u : Fin
      (n - (extendedRightData (liftStrictChain D)).1.1)) :
    (liftDecorationIndex D u).1 = u.1 :=
  rfl

lemma boundaryStage_liftDecorationIndex
    {n R : ℕ} (D : ExtendedChainFiber n R)
    (u : Fin
      (n - (extendedRightData (liftStrictChain D)).1.1)) :
    boundaryStage (extendedRightData (liftStrictChain D)).1
        u.castSucc =
      boundaryStage D.1 (liftDecorationIndex D u).castSucc := by
  have hk :
      (extendedRightData (liftStrictChain D)).1 = D.1 :=
    congrArg Sigma.fst (extendedRightData_liftStrictChain D)
  apply Fin.ext
  simp only [boundaryStage_val, Fin.val_castSucc,
    liftDecorationIndex_val]
  have hkVal := congrArg Fin.val hk
  omega

lemma extendedDecoration_liftStrictChain_apply
    {n R : ℕ} (D : ExtendedChainFiber n R)
    (u : Fin
      (n - (extendedRightData (liftStrictChain D)).1.1)) :
    (extendedDecoration (liftStrictChain D)).1 u =
      D.2.2.1 (liftDecorationIndex D u) := by
  let data := extendedRightData (liftStrictChain D)
  let r := boundaryStage data.1 u.castSucc
  let j := boundaryLastIndex data.1 u.castSucc
  have hclamp :=
    clampFin_extendedBoundaryValue (liftStrictChain D) u.castSucc
  change
    clampFin n R
      (liftFiberValue D r ((fiberBaseChain D).1 r j)) =
        Fin.last n at hclamp
  have hbase :
      (fiberBaseChain D).1 r j = Fin.last n := by
    rw [← clampFin_liftFiberValue D r
      ((fiberBaseChain D).1 r j)]
    exact hclamp
  apply Fin.ext
  change
    (liftFiberValue D r ((fiberBaseChain D).1 r j)).1 - n =
      (D.2.2.1 (liftDecorationIndex D u)).1
  rw [hbase]
  have hr :
      r =
        boundaryStage D.1 (liftDecorationIndex D u).castSucc := by
    exact boundaryStage_liftDecorationIndex D u
  rw [hr]
  exact liftFiberValue_boundary_last_offset D
    (liftDecorationIndex D u)

lemma weakSequence_heq_of_cast
    {N m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (f : WeakSequence N m₁) (g : WeakSequence N m₂)
    (h : ∀ u, f.1 u = g.1 (Fin.cast hm u)) :
    HEq f g := by
  subst m₂
  apply heq_of_eq
  apply Subtype.ext
  funext u
  simpa using h u

lemma extendedDecoration_liftStrictChain_heq
    {n R : ℕ} (D : ExtendedChainFiber n R) :
    HEq (extendedDecoration (liftStrictChain D)) D.2.2 := by
  let m₁ :=
    n - (extendedRightData (liftStrictChain D)).1.1
  let m₂ := n - D.1.1
  have hm : m₁ = m₂ := liftDecorationLength_eq D
  apply weakSequence_heq_of_cast hm
  intro u
  rw [extendedDecoration_liftStrictChain_apply D u]
  apply congrArg D.2.2.1
  apply Fin.ext
  rfl

universe u v

lemma prod_heq_of_heq
    {α α' : Type u} {β β' : Type v}
    {a : α} {b : β} {a' : α'} {b' : β'}
    (ha : HEq a a') (hb : HEq b b') :
    HEq (a, b) (a', b') := by
  cases ha
  cases hb
  rfl

@[simp]
lemma extendedChainFiberData_liftStrictChain
    {n R : ℕ} (D : ExtendedChainFiber n R) :
    extendedChainFiberData (liftStrictChain D) = D := by
  unfold extendedChainFiberData
  have hdata :
      extendedRightData (liftStrictChain D) =
        ⟨D.1, D.2.1⟩ :=
    extendedRightData_liftStrictChain D
  apply Sigma.ext_iff.mpr
  exact ⟨(Sigma.ext_iff.mp hdata).1,
    prod_heq_of_heq (Sigma.ext_iff.mp hdata).2
      (extendedDecoration_liftStrictChain_heq D)⟩

lemma fullStrictChain_before_activation
    {n : ℕ} (T : StrictSubsetChain (fullSubset (n + 1))) :
    let data := fullStrictChainRightSigmaEquiv n T
    ∀ j : Fin data.1.1,
      (T.1 data.1.castSucc j).1 < n := by
  let data := fullStrictChainRightSigmaEquiv n T
  let k := data.1
  change
    ∀ j : Fin data.1.1,
      (T.1 data.1.castSucc j).1 < n
  have hentry := data.2.property
  rw [fullStrictChainRightSigmaEquiv_underlying] at hentry
  rw [fullStrictChainASMEquiv_apply] at hentry
  have hprev :
      subsetIndicator
          (strictRowToSubset
          ⟨T.1 k.castSucc, T.property.1 k.castSucc⟩)
          (Fin.last n) = 0 := by
    rcases subsetIndicator_zero_or_one
        (strictRowToSubset
          ⟨T.1 k.succ, T.property.1 k.succ⟩)
        (Fin.last n) with hnext | hnext <;>
      rcases subsetIndicator_zero_or_one
        (strictRowToSubset
          ⟨T.1 k.castSucc, T.property.1 k.castSucc⟩)
        (Fin.last n) with hprev | hprev <;>
      rw [hnext, hprev] at hentry <;>
      omega
  intro j
  by_contra hnot
  have hjVal : (T.1 k.castSucc j).1 = n := by
    have hbound := (T.1 k.castSucc j).2
    exact Nat.le_antisymm (Nat.le_of_lt_succ hbound)
      (Nat.le_of_not_gt hnot)
  have hjLast : T.1 k.castSucc j = Fin.last n := by
    apply Fin.ext
    exact hjVal
  have hmem :
      Fin.last n ∈
        (strictRowToSubset
          ⟨T.1 k.castSucc, T.property.1 k.castSucc⟩).1 := by
    apply Finset.mem_image.mpr
    exact ⟨j, Finset.mem_univ j, hjLast⟩
  change
    (if Fin.last n ∈
        (strictRowToSubset
          ⟨T.1 k.castSucc, T.property.1 k.castSucc⟩).1
      then 1 else 0) = 0 at hprev
  rw [if_pos hmem] at hprev
  norm_num at hprev

def strictChainLastEntry
    {N m : ℕ} {bottom : SizedSubset N m}
    (T : StrictSubsetChain bottom) (q : Fin m) :
    Fin N :=
  T.1 q.succ (Fin.last q.1)

lemma strictChainLastEntry_monotone
    {N m : ℕ} {bottom : SizedSubset N (m + 1)}
    (T : StrictSubsetChain bottom) :
    Monotone (strictChainLastEntry T) := by
  apply Fin.monotone_iff_le_succ.2
  intro q
  let i : Fin (m + 1) := q.succ
  let j : Fin i.1 := Fin.last q.1
  have hinter := (T.property.2.2 i j).2
  have hleftStage : q.castSucc.succ = i.castSucc := by
    apply Fin.ext
    rfl
  have hrightStage : q.succ.succ = i.succ := by
    rfl
  have hleftIndex :
      Fin.cast (congrArg Fin.val hleftStage)
          (Fin.last q.castSucc.1) = j := by
    apply Fin.ext
    rfl
  have hrightIndex :
      Fin.cast (congrArg Fin.val hrightStage)
          (Fin.last q.succ.1) = j.succ := by
    apply Fin.ext
    rfl
  calc
    strictChainLastEntry T q.castSucc =
        T.1 i.castSucc
          (Fin.cast (congrArg Fin.val hleftStage)
            (Fin.last q.castSucc.1)) :=
      strictChain_row_cast T hleftStage
        (Fin.last q.castSucc.1)
    _ = T.1 i.castSucc j := by rw [hleftIndex]
    _ ≤ T.1 i.succ j.succ := hinter
    _ = T.1 i.succ
          (Fin.cast (congrArg Fin.val hrightStage)
            (Fin.last q.succ.1)) := by
      rw [hrightIndex]
    _ = strictChainLastEntry T q.succ :=
      (strictChain_row_cast T hrightStage
        (Fin.last q.succ.1)).symm

def stagePred {m : ℕ} (r : Fin (m + 1))
    (hr : 0 < r.1) : Fin m :=
  ⟨r.1 - 1, by omega⟩

def nonemptyRowLastIndex {m : ℕ} (r : Fin (m + 1))
    (hr : 0 < r.1) : Fin r.1 :=
  ⟨r.1 - 1, by omega⟩

lemma strictChainLastEntry_stagePred
    {N m : ℕ} {bottom : SizedSubset N m}
    (T : StrictSubsetChain bottom)
    (r : Fin (m + 1)) (hr : 0 < r.1) :
    strictChainLastEntry T (stagePred r hr) =
      T.1 r (nonemptyRowLastIndex r hr) := by
  have hstage : (stagePred r hr).succ = r := by
    apply Fin.ext
    simp only [stagePred, Fin.val_succ]
    omega
  calc
    strictChainLastEntry T (stagePred r hr) =
        T.1 r
          (Fin.cast (congrArg Fin.val hstage)
            (Fin.last (stagePred r hr).1)) :=
      strictChain_row_cast T hstage
        (Fin.last (stagePred r hr).1)
    _ = T.1 r (nonemptyRowLastIndex r hr) := by
      congr 1

lemma fullStrictChain_activation_lt_stage
    {n : ℕ} (T : StrictSubsetChain (fullSubset (n + 1)))
    {r : Fin (n + 2)} {j : Fin r.1}
    (hj : T.1 r j = Fin.last n) :
    (fullStrictChainRightSigmaEquiv n T).1.1 < r.1 := by
  let data := fullStrictChainRightSigmaEquiv n T
  let k := data.1
  by_contra hnot
  have hrPos : 0 < r.1 := by
    exact Nat.zero_lt_of_lt j.2
  have hrLe : r.1 ≤ k.1 := Nat.le_of_not_gt hnot
  have hkPos : 0 < k.1 := lt_of_lt_of_le hrPos hrLe
  have hrowLast :
      T.1 r (nonemptyRowLastIndex r hrPos) = Fin.last n := by
    have hindex :
        j ≤ nonemptyRowLastIndex r hrPos := by
      apply Fin.le_iff_val_le_val.mpr
      dsimp only [nonemptyRowLastIndex]
      omega
    have hle := (T.property.1 r).monotone hindex
    rw [hj] at hle
    apply Fin.ext
    exact Nat.le_antisymm
      (Nat.le_of_lt_succ
        (T.1 r (nonemptyRowLastIndex r hrPos)).2)
      (Fin.le_iff_val_le_val.mp hle)
  have hrEntry :
      strictChainLastEntry T (stagePred r hrPos) =
        Fin.last n := by
    rw [strictChainLastEntry_stagePred T r hrPos]
    exact hrowLast
  have hkBefore :
      (T.1 k.castSucc
        (nonemptyRowLastIndex k.castSucc hkPos)).1 < n := by
    exact fullStrictChain_before_activation T
      (nonemptyRowLastIndex k.castSucc hkPos)
  have hkEntryLow :
      (strictChainLastEntry T
        (stagePred k.castSucc hkPos)).1 < n := by
    rw [strictChainLastEntry_stagePred T k.castSucc hkPos]
    exact hkBefore
  have hpredLe :
      stagePred r hrPos ≤ stagePred k.castSucc hkPos := by
    apply Fin.le_iff_val_le_val.mpr
    simp only [stagePred]
    exact Nat.sub_le_sub_right hrLe 1
  have hmono :=
    strictChainLastEntry_monotone T hpredLe
  rw [hrEntry] at hmono
  have hnLe :
      n ≤ (strictChainLastEntry T
        (stagePred k.castSucc hkPos)).1 :=
    Fin.le_iff_val_le_val.mp hmono
  omega

@[simp]
lemma fiberBaseChain_extendedChainFiberData
    {n R : ℕ} (T : StrictSubsetChain (extendedBottom n R)) :
    fiberBaseChain (extendedChainFiberData T) =
      clampStrictChain T := by
  change
    (fullStrictChainRightSigmaEquiv n).symm
        (fullStrictChainRightSigmaEquiv n (clampStrictChain T)) =
      clampStrictChain T
  exact (fullStrictChainRightSigmaEquiv n).symm_apply_apply
    (clampStrictChain T)

lemma fiberStageOffset_extendedChainFiberData_of_high
    {n R : ℕ} (T : StrictSubsetChain (extendedBottom n R))
    (r : Fin (n + 2)) (j : Fin r.1)
    (hhigh : n ≤ (T.1 r j).1)
    (hnonbottom : r.1 < n + 1) :
    (fiberStageOffset (extendedChainFiberData T) r).1 =
      (T.1 r j).1 - n := by
  let D := extendedChainFiberData T
  let k := D.1
  have hclamp :
      clampFin n R (T.1 r j) = Fin.last n := by
    apply Fin.ext
    simp only [clampFin_val, Fin.val_last]
    exact Nat.min_eq_right hhigh
  have hbase :
      (clampStrictChain T).1 r j = Fin.last n := by
    exact hclamp
  have hklt : k.1 < r.1 := by
    change
      (fullStrictChainRightSigmaEquiv n
        (clampStrictChain T)).1.1 < r.1
    exact fullStrictChain_activation_lt_stage
      (clampStrictChain T) hbase
  have hjLast : j.1 + 1 = r.1 := by
    by_contra hne
    have hnonlast : j.1 + 1 < r.1 := by omega
    have hlt := strictExtendedChain_nonlast_lt
      T r j hnonlast
    omega
  let u : Fin (n - k.1) :=
    ⟨r.1 - k.1 - 1, by omega⟩
  have hstage :
      boundaryStage k u.castSucc = r := by
    apply Fin.ext
    simp only [boundaryStage_val, Fin.val_castSucc]
    dsimp only [u]
    omega
  have hindex :
      Fin.cast (congrArg Fin.val hstage)
          (boundaryLastIndex k u.castSucc) = j := by
    apply Fin.ext
    change k.1 + u.1 = j.1
    dsimp only [u]
    omega
  have hboundary :
      extendedBoundaryValue T u.castSucc = T.1 r j := by
    change
      T.1 (boundaryStage k u.castSucc)
          (boundaryLastIndex k u.castSucc) =
        T.1 r j
    calc
      T.1 (boundaryStage k u.castSucc)
            (boundaryLastIndex k u.castSucc) =
          T.1 r
            (Fin.cast (congrArg Fin.val hstage)
              (boundaryLastIndex k u.castSucc)) :=
        strictChain_row_cast T hstage
          (boundaryLastIndex k u.castSucc)
      _ = T.1 r j := by rw [hindex]
  have hoffset :=
    fiberStageOffset_eq_decoration D r hklt hnonbottom
  rw [hoffset]
  have hu :
      (⟨r.1 - k.1 - 1, by omega⟩ :
        Fin (n - k.1)) = u := by
    rfl
  rw [hu]
  change (extendedBoundaryOffset T u.castSucc).1 =
    (T.1 r j).1 - n
  change (extendedBoundaryValue T u.castSucc).1 - n =
    (T.1 r j).1 - n
  rw [hboundary]

lemma fiberStageOffset_extendedChainFiberData_bottom
    {n R : ℕ} (T : StrictSubsetChain (extendedBottom n R))
    (j : Fin (n + 1))
    (hhigh :
      n ≤ (T.1 (Fin.last (n + 1)) j).1) :
    (fiberStageOffset (extendedChainFiberData T)
        (Fin.last (n + 1))).1 =
      (T.1 (Fin.last (n + 1)) j).1 - n := by
  have hbottom := T.property.2.1 j
  have hindex :
      finLastDomain (n + 1) j = j := by
    apply Fin.ext
    rfl
  have hsorted :
      sortedPositions (extendedBottom n R) j =
        extendedBottomRow n R j :=
    congrFun (sortedPositions_extendedBottom n R) j
  have hbottom' :
      T.1 (Fin.last (n + 1)) j =
        extendedBottomRow n R j :=
    (congrArg (T.1 (Fin.last (n + 1))) hindex.symm).trans
      (hbottom.trans hsorted)
  have hjNot : ¬j.1 < n := by
    intro hj
    have hrow :
        extendedBottomRow n R j =
          ⟨j.1, by omega⟩ := by
      simp [extendedBottomRow, hj]
    rw [hrow] at hbottom'
    have hval := congrArg Fin.val hbottom'
    change (T.1 (Fin.last (n + 1)) j).1 = j.1 at hval
    omega
  have hjVal : j.1 = n := by omega
  have hrow :
      extendedBottomRow n R j =
        ⟨n + R, by omega⟩ := by
    simp [extendedBottomRow, hjNot]
  rw [hrow] at hbottom'
  have hbottomVal := congrArg Fin.val hbottom'
  change
    (T.1 (Fin.last (n + 1)) j).1 = n + R at hbottomVal
  rw [fiberStageOffset_last]
  simp only [Fin.val_last]
  omega

@[simp]
lemma liftStrictChain_extendedChainFiberData
    {n R : ℕ} (T : StrictSubsetChain (extendedBottom n R)) :
    liftStrictChain (extendedChainFiberData T) = T := by
  apply Subtype.ext
  funext r j
  apply Fin.ext
  change
    (liftFiberValue (extendedChainFiberData T) r
      ((fiberBaseChain (extendedChainFiberData T)).1 r j)).1 =
        (T.1 r j).1
  rw [fiberBaseChain_extendedChainFiberData]
  change
    (liftFiberValue (extendedChainFiberData T) r
      (clampFin n R (T.1 r j))).1 = (T.1 r j).1
  by_cases hlow : (T.1 r j).1 < n
  · have hclamp :
        clampFin n R (T.1 r j) =
          ⟨(T.1 r j).1, by omega⟩ := by
      apply Fin.ext
      exact clampFin_eq_of_lt hlow
    rw [hclamp]
    simp [liftFiberValue, hlow]
  · have hhigh : n ≤ (T.1 r j).1 :=
      Nat.le_of_not_gt hlow
    have hclamp :
        clampFin n R (T.1 r j) = Fin.last n := by
      apply Fin.ext
      simp only [clampFin_val, Fin.val_last]
      exact Nat.min_eq_right hhigh
    rw [hclamp]
    simp only [liftFiberValue, Fin.val_last]
    rw [dif_neg (Nat.lt_irrefl n)]
    change
      n + (fiberStageOffset
        (extendedChainFiberData T) r).1 = (T.1 r j).1
    have hoffset :
        (fiberStageOffset (extendedChainFiberData T) r).1 =
          (T.1 r j).1 - n := by
      by_cases hbottom : r.1 = n + 1
      · have hr : r = Fin.last (n + 1) := by
          apply Fin.ext
          exact hbottom
        subst r
        exact fiberStageOffset_extendedChainFiberData_bottom
          T j hhigh
      · have hnonbottom : r.1 < n + 1 := by
          have hbound := r.2
          omega
        exact fiberStageOffset_extendedChainFiberData_of_high
          T r j hhigh hnonbottom
    rw [hoffset]
    omega

noncomputable def extendedChainFiberEquiv (n R : ℕ) :
    StrictSubsetChain (extendedBottom n R) ≃
      ExtendedChainFiber n R where
  toFun := extendedChainFiberData
  invFun := liftStrictChain
  left_inv := liftStrictChain_extendedChainFiberData
  right_inv := extendedChainFiberData_liftStrictChain

end Submission.Helpers
