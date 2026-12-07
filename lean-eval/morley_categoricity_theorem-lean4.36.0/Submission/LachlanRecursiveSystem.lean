import Submission.LachlanPredecessorLimit

namespace Submission.ModelTheory.Lachlan.AlephOneClosure

open Cardinal FirstOrder FirstOrder.Language Vaughtian
open AlephOneBackAndForth
open Vaughtian.TwoCardinal

noncomputable section

variable {L : Language.{0, 0}} {T : L.Theory}

abbrev ClosedPrefix (seed : VaughtianPair T) (stage : AlephOneIndex) :=
  PredecessorPrefix seed (Order.succ stage)

def closedIndexMap {first last : AlephOneIndex} (hfirstLast : first ≤ last) :
    Set.Iio (Order.succ first) → Set.Iio (Order.succ last) :=
  fun index => ⟨index.1,
    (Order.le_of_lt_succ index.2).trans hfirstLast |>.trans_lt (Order.lt_succ last)⟩

@[simp]
theorem closedIndexMap_value {first last : AlephOneIndex} (hfirstLast : first ≤ last)
    (index : Set.Iio (Order.succ first)) :
    (closedIndexMap hfirstLast index).1 = index.1 := rfl

def ClosedPrefix.restrict {seed : VaughtianPair T} {first last : AlephOneIndex}
    (family : ClosedPrefix seed last) (hfirstLast : first ≤ last) :
    ClosedPrefix seed first where
  state := fun stage => family.state (closedIndexMap hfirstLast stage)
  anchor := ⟨first, Order.lt_succ first⟩
  transition := fun earlier later hearlierLater =>
    family.transition (closedIndexMap hfirstLast earlier)
      (closedIndexMap hfirstLast later) hearlierLater
  transition_reflects := fun earlier later hearlierLater =>
    family.transition_reflects (closedIndexMap hfirstLast earlier)
      (closedIndexMap hfirstLast later) hearlierLater
  transition_self_small := by
    intro stage
    exact family.transition_self_small (closedIndexMap hfirstLast stage)
  transition_self_large := by
    intro stage
    exact family.transition_self_large (closedIndexMap hfirstLast stage)
  transition_comp_small := by
    intro earlier middle later hearlierMiddle hmiddleLater
    exact family.transition_comp_small hearlierMiddle hmiddleLater
  transition_comp_large := by
    intro earlier middle later hearlierMiddle hmiddleLater
    exact family.transition_comp_large hearlierMiddle hmiddleLater
  cumulative_small := by
    intro earlier later hearlierLater
    exact family.cumulative_small (closedIndexMap hfirstLast earlier)
      (closedIndexMap hfirstLast later) hearlierLater
  cumulative_large := by
    intro earlier later hearlierLater
    exact family.cumulative_large (closedIndexMap hfirstLast earlier)
      (closedIndexMap hfirstLast later) hearlierLater
  indexMap := fun earlier later hearlierLater =>
    family.indexMap (closedIndexMap hfirstLast earlier)
      (closedIndexMap hfirstLast later) hearlierLater
  indexMap_self := by
    intro stage
    exact family.indexMap_self (closedIndexMap hfirstLast stage)
  indexMap_comp := by
    intro earlier middle later hearlierMiddle hmiddleLater
    exact family.indexMap_comp hearlierMiddle hmiddleLater
  source_map := by
    intro earlier later hearlierLater
    exact family.source_map (closedIndexMap hfirstLast earlier)
      (closedIndexMap hfirstLast later) hearlierLater
  target_map := by
    intro earlier later hearlierLater
    exact family.target_map (closedIndexMap hfirstLast earlier)
      (closedIndexMap hfirstLast later) hearlierLater

@[simp]
theorem ClosedPrefix.restrict_state {seed : VaughtianPair T}
    {first last : AlephOneIndex} (family : ClosedPrefix seed last)
    (hfirstLast : first ≤ last) (stage : Set.Iio (Order.succ first)) :
    (family.restrict hfirstLast).state stage =
      family.state (closedIndexMap hfirstLast stage) := rfl

structure PrefixCone {seed : VaughtianPair T} {bound : AlephOneIndex}
    (family : PredecessorPrefix seed bound) where
  state : AlephOneMapState seed
  transition : ∀ stage, PairExtension (family.state stage).pair state.pair
  transition_reflects : ∀ stage, (transition stage).ReflectsPredicate
  transition_comp_small : ∀ {first last} (hfirstLast : first ≤ last) element,
    (transition last).smallEmbedding
        ((family.transition first last hfirstLast).smallEmbedding element) =
      (transition first).smallEmbedding element
  transition_comp_large : ∀ {first last} (hfirstLast : first ≤ last) element,
    (transition last).largeEmbedding
        ((family.transition first last hfirstLast).largeEmbedding element) =
      (transition first).largeEmbedding element
  cumulative_small : ∀ stage element,
    state.extension.smallEmbedding element =
      (transition stage).smallEmbedding
        ((family.state stage).extension.smallEmbedding element)
  cumulative_large : ∀ stage element,
    state.extension.largeEmbedding element =
      (transition stage).largeEmbedding
        ((family.state stage).extension.largeEmbedding element)
  indexMap : ∀ stage,
    (family.state stage).partialMap.index → state.partialMap.index
  indexMap_injective : ∀ stage, Function.Injective (indexMap stage)
  indexMap_comp : ∀ {first last} (hfirstLast : first ≤ last) index,
    indexMap last (family.indexMap first last hfirstLast index) = indexMap first index
  source_map : ∀ stage index,
    state.partialMap.sourceTuple (indexMap stage index) =
      (transition stage).smallEmbedding
        ((family.state stage).partialMap.sourceTuple index)
  target_map : ∀ stage index,
    state.partialMap.targetTuple (indexMap stage index) =
      (transition stage).largeEmbedding
        ((family.state stage).partialMap.targetTuple index)

def PredecessorLimitResult.toPrefixCone {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    {family : PredecessorPrefix seed bound} (result : PredecessorLimitResult family) :
    PrefixCone family where
  state := result.state
  transition := result.transition
  transition_reflects := result.transition_reflects
  transition_comp_small hfirstLast element := by
    exact congrArg
      (fun extension : PairExtension (family.state _).pair result.state.pair =>
        extension.smallEmbedding element)
      (result.transition_comp hfirstLast)
  transition_comp_large hfirstLast element := by
    exact congrArg
      (fun extension : PairExtension (family.state _).pair result.state.pair =>
        extension.largeEmbedding element)
      (result.transition_comp hfirstLast)
  cumulative_small stage element := by
    exact congrArg
      (fun extension : PairExtension seed result.state.pair =>
        extension.smallEmbedding element)
      (result.cumulative stage).symm
  cumulative_large stage element := by
    exact congrArg
      (fun extension : PairExtension seed result.state.pair =>
        extension.largeEmbedding element)
      (result.cumulative stage).symm
  indexMap := result.indexMap
  indexMap_injective := result.indexMap_injective
  indexMap_comp := result.indexMap_comp
  source_map := result.source_map
  target_map := result.target_map

def predecessorLift {bound : AlephOneIndex} :
    Set.Iio bound → Set.Iio (Order.succ bound) :=
  fun stage => ⟨stage.1, stage.2.trans (Order.lt_succ bound)⟩

def predecessorTop (bound : AlephOneIndex) : Set.Iio (Order.succ bound) :=
  ⟨bound, Order.lt_succ bound⟩

@[simp]
theorem predecessorLift_value {bound : AlephOneIndex} (stage : Set.Iio bound) :
    (predecessorLift stage).1 = stage.1 := rfl

@[simp]
theorem predecessorTop_value (bound : AlephOneIndex) :
    (predecessorTop bound).1 = bound := rfl

def predecessorCode {bound : AlephOneIndex} (stage : Set.Iio (Order.succ bound)) :
    Set.Iio bound ⊕ Unit := by
  classical
  by_cases hstage : stage.1 < bound
  · exact .inl ⟨stage.1, hstage⟩
  · exact .inr ()

theorem predecessorCode_inl_value {bound : AlephOneIndex}
    (stage : Set.Iio (Order.succ bound)) (old : Set.Iio bound)
    (hcode : predecessorCode stage = .inl old) : stage.1 = old.1 := by
  unfold predecessorCode at hcode
  split at hcode
  · exact congrArg Subtype.val (Sum.inl.inj hcode)
  · contradiction

theorem predecessorCode_inr_value {bound : AlephOneIndex}
    (stage : Set.Iio (Order.succ bound)) (hcode : predecessorCode stage = .inr ()) :
    stage.1 = bound := by
  unfold predecessorCode at hcode
  split at hcode
  · contradiction
  · rename_i hstage
    exact le_antisymm (Order.le_of_lt_succ stage.2) (le_of_not_gt hstage)

@[simp]
theorem predecessorCode_lift {bound : AlephOneIndex} (stage : Set.Iio bound) :
    predecessorCode (predecessorLift stage) = .inl stage := by
  unfold predecessorCode
  split
  · congr 2
  · rename_i hstage
    change ¬ stage.1 < bound at hstage
    exact (hstage stage.2).elim

@[simp]
theorem predecessorCode_top (bound : AlephOneIndex) :
    predecessorCode (predecessorTop bound) = .inr () := by
  unfold predecessorCode
  split
  · rename_i hbound
    change bound < bound at hbound
    exact (lt_irrefl _ hbound).elim
  · rfl

def predecessorCodeValue (bound : AlephOneIndex) : Set.Iio bound ⊕ Unit → AlephOneIndex
  | .inl old => old.1
  | .inr _ => bound

theorem predecessorCode_value {bound : AlephOneIndex}
    (stage : Set.Iio (Order.succ bound)) :
    predecessorCodeValue bound (predecessorCode stage) = stage.1 := by
  unfold predecessorCode
  split
  · rfl
  · rename_i hstage
    exact (le_antisymm (Order.le_of_lt_succ stage.2) (le_of_not_gt hstage)).symm

def appendedStateCode {seed : VaughtianPair T} {bound : AlephOneIndex}
    (family : PredecessorPrefix seed bound) (cone : PrefixCone family) :
    Set.Iio bound ⊕ Unit → AlephOneMapState seed
  | .inl old => family.state old
  | .inr _ => cone.state

def appendedState {seed : VaughtianPair T} {bound : AlephOneIndex}
    (family : PredecessorPrefix seed bound) (cone : PrefixCone family)
    (stage : Set.Iio (Order.succ bound)) : AlephOneMapState seed :=
  appendedStateCode family cone (predecessorCode stage)

@[simp]
theorem appendedState_lift {seed : VaughtianPair T} {bound : AlephOneIndex}
    (family : PredecessorPrefix seed bound) (cone : PrefixCone family)
    (stage : Set.Iio bound) :
    appendedState family cone (predecessorLift stage) = family.state stage := by
  simp [appendedState, appendedStateCode]

@[simp]
theorem appendedState_top {seed : VaughtianPair T} {bound : AlephOneIndex}
    (family : PredecessorPrefix seed bound) (cone : PrefixCone family) :
    appendedState family cone (predecessorTop bound) = cone.state := by
  simp [appendedState, appendedStateCode]

def appendedTransitionCode {seed : VaughtianPair T} {bound : AlephOneIndex}
    (family : PredecessorPrefix seed bound) (cone : PrefixCone family)
    (first last : Set.Iio bound ⊕ Unit)
    (hfirstLast : predecessorCodeValue bound first ≤ predecessorCodeValue bound last) :
    PairExtension (appendedStateCode family cone first).pair
      (appendedStateCode family cone last).pair := by
  cases first with
  | inl firstOld =>
      cases last with
      | inl lastOld => exact family.transition firstOld lastOld hfirstLast
      | inr _ => exact cone.transition firstOld
  | inr _ =>
      cases last with
      | inl lastOld => exact (not_le_of_gt lastOld.2 hfirstLast).elim
      | inr _ => exact PairExtension.refl cone.state.pair

def appendedIndexMapCode {seed : VaughtianPair T} {bound : AlephOneIndex}
    (family : PredecessorPrefix seed bound) (cone : PrefixCone family)
    (first last : Set.Iio bound ⊕ Unit)
    (hfirstLast : predecessorCodeValue bound first ≤ predecessorCodeValue bound last) :
    (appendedStateCode family cone first).partialMap.index →
      (appendedStateCode family cone last).partialMap.index := by
  cases first with
  | inl firstOld =>
      cases last with
      | inl lastOld => exact family.indexMap firstOld lastOld hfirstLast
      | inr _ => exact cone.indexMap firstOld
  | inr _ =>
      cases last with
      | inl lastOld => exact (not_le_of_gt lastOld.2 hfirstLast).elim
      | inr _ => exact id

def appendedTransition {seed : VaughtianPair T} {bound : AlephOneIndex}
    (family : PredecessorPrefix seed bound) (cone : PrefixCone family)
    (first last : Set.Iio (Order.succ bound)) (hfirstLast : first ≤ last) :
    PairExtension (appendedState family cone first).pair
      (appendedState family cone last).pair :=
  appendedTransitionCode family cone (predecessorCode first) (predecessorCode last) (by
    rw [predecessorCode_value, predecessorCode_value]
    exact hfirstLast)

def appendedIndexMap {seed : VaughtianPair T} {bound : AlephOneIndex}
    (family : PredecessorPrefix seed bound) (cone : PrefixCone family)
    (first last : Set.Iio (Order.succ bound)) (hfirstLast : first ≤ last) :
    (appendedState family cone first).partialMap.index →
      (appendedState family cone last).partialMap.index :=
  appendedIndexMapCode family cone (predecessorCode first) (predecessorCode last) (by
    rw [predecessorCode_value, predecessorCode_value]
    exact hfirstLast)

theorem appendedTransitionCode_reflects {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : PredecessorPrefix seed bound)
    (cone : PrefixCone family) (first last : Set.Iio bound ⊕ Unit)
    (hfirstLast : predecessorCodeValue bound first ≤ predecessorCodeValue bound last) :
    (appendedTransitionCode family cone first last hfirstLast).ReflectsPredicate := by
  cases first with
  | inl firstOld =>
      cases last with
      | inl lastOld => exact family.transition_reflects firstOld lastOld hfirstLast
      | inr _ => exact cone.transition_reflects firstOld
  | inr _ =>
      cases last with
      | inl lastOld => exact (not_le_of_gt lastOld.2 hfirstLast).elim
      | inr _ => exact PairExtension.reflectsPredicate_refl cone.state.pair

theorem appendedTransitionCode_self_small {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : PredecessorPrefix seed bound)
    (cone : PrefixCone family) (stage : Set.Iio bound ⊕ Unit)
    (element : (appendedStateCode family cone stage).pair.small) :
    (appendedTransitionCode family cone stage stage le_rfl).smallEmbedding element =
      element := by
  cases stage with
  | inl old => exact family.transition_self_small old element
  | inr _ => rfl

theorem appendedTransitionCode_self_large {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : PredecessorPrefix seed bound)
    (cone : PrefixCone family) (stage : Set.Iio bound ⊕ Unit)
    (element : (appendedStateCode family cone stage).pair.large) :
    (appendedTransitionCode family cone stage stage le_rfl).largeEmbedding element =
      element := by
  cases stage with
  | inl old => exact family.transition_self_large old element
  | inr _ => rfl

theorem appendedTransitionCode_comp_small {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : PredecessorPrefix seed bound)
    (cone : PrefixCone family) {first middle last : Set.Iio bound ⊕ Unit}
    (hfirstMiddle : predecessorCodeValue bound first ≤ predecessorCodeValue bound middle)
    (hmiddleLast : predecessorCodeValue bound middle ≤ predecessorCodeValue bound last)
    (element : (appendedStateCode family cone first).pair.small) :
    (appendedTransitionCode family cone middle last hmiddleLast).smallEmbedding
        ((appendedTransitionCode family cone first middle hfirstMiddle).smallEmbedding element) =
      (appendedTransitionCode family cone first last
        (hfirstMiddle.trans hmiddleLast)).smallEmbedding element := by
  cases first with
  | inl firstOld =>
      cases middle with
      | inl middleOld =>
          cases last with
          | inl lastOld =>
              exact family.transition_comp_small hfirstMiddle hmiddleLast element
          | inr _ => exact cone.transition_comp_small hfirstMiddle element
      | inr _ =>
          cases last with
          | inl lastOld => exact (not_le_of_gt lastOld.2 hmiddleLast).elim
          | inr _ => rfl
  | inr _ =>
      cases middle with
      | inl middleOld => exact (not_le_of_gt middleOld.2 hfirstMiddle).elim
      | inr _ =>
          cases last with
          | inl lastOld => exact (not_le_of_gt lastOld.2 hmiddleLast).elim
          | inr _ => rfl

theorem appendedTransitionCode_comp_large {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : PredecessorPrefix seed bound)
    (cone : PrefixCone family) {first middle last : Set.Iio bound ⊕ Unit}
    (hfirstMiddle : predecessorCodeValue bound first ≤ predecessorCodeValue bound middle)
    (hmiddleLast : predecessorCodeValue bound middle ≤ predecessorCodeValue bound last)
    (element : (appendedStateCode family cone first).pair.large) :
    (appendedTransitionCode family cone middle last hmiddleLast).largeEmbedding
        ((appendedTransitionCode family cone first middle hfirstMiddle).largeEmbedding element) =
      (appendedTransitionCode family cone first last
        (hfirstMiddle.trans hmiddleLast)).largeEmbedding element := by
  cases first with
  | inl firstOld =>
      cases middle with
      | inl middleOld =>
          cases last with
          | inl lastOld =>
              exact family.transition_comp_large hfirstMiddle hmiddleLast element
          | inr _ => exact cone.transition_comp_large hfirstMiddle element
      | inr _ =>
          cases last with
          | inl lastOld => exact (not_le_of_gt lastOld.2 hmiddleLast).elim
          | inr _ => rfl
  | inr _ =>
      cases middle with
      | inl middleOld => exact (not_le_of_gt middleOld.2 hfirstMiddle).elim
      | inr _ =>
          cases last with
          | inl lastOld => exact (not_le_of_gt lastOld.2 hmiddleLast).elim
          | inr _ => rfl

theorem appendedTransitionCode_cumulative_small {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : PredecessorPrefix seed bound)
    (cone : PrefixCone family) (first last : Set.Iio bound ⊕ Unit)
    (hfirstLast : predecessorCodeValue bound first ≤ predecessorCodeValue bound last)
    (element : seed.small) :
    (appendedStateCode family cone last).extension.smallEmbedding element =
      (appendedTransitionCode family cone first last hfirstLast).smallEmbedding
        ((appendedStateCode family cone first).extension.smallEmbedding element) := by
  cases first with
  | inl firstOld =>
      cases last with
      | inl lastOld => exact family.cumulative_small firstOld lastOld hfirstLast element
      | inr _ => exact cone.cumulative_small firstOld element
  | inr _ =>
      cases last with
      | inl lastOld => exact (not_le_of_gt lastOld.2 hfirstLast).elim
      | inr _ => rfl

theorem appendedTransitionCode_cumulative_large {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : PredecessorPrefix seed bound)
    (cone : PrefixCone family) (first last : Set.Iio bound ⊕ Unit)
    (hfirstLast : predecessorCodeValue bound first ≤ predecessorCodeValue bound last)
    (element : seed.large) :
    (appendedStateCode family cone last).extension.largeEmbedding element =
      (appendedTransitionCode family cone first last hfirstLast).largeEmbedding
        ((appendedStateCode family cone first).extension.largeEmbedding element) := by
  cases first with
  | inl firstOld =>
      cases last with
      | inl lastOld => exact family.cumulative_large firstOld lastOld hfirstLast element
      | inr _ => exact cone.cumulative_large firstOld element
  | inr _ =>
      cases last with
      | inl lastOld => exact (not_le_of_gt lastOld.2 hfirstLast).elim
      | inr _ => rfl

theorem appendedIndexMapCode_self {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : PredecessorPrefix seed bound)
    (cone : PrefixCone family) (stage : Set.Iio bound ⊕ Unit)
    (index : (appendedStateCode family cone stage).partialMap.index) :
    appendedIndexMapCode family cone stage stage le_rfl index = index := by
  cases stage with
  | inl old => exact family.indexMap_self old index
  | inr _ => rfl

theorem appendedIndexMapCode_comp {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : PredecessorPrefix seed bound)
    (cone : PrefixCone family) {first middle last : Set.Iio bound ⊕ Unit}
    (hfirstMiddle : predecessorCodeValue bound first ≤ predecessorCodeValue bound middle)
    (hmiddleLast : predecessorCodeValue bound middle ≤ predecessorCodeValue bound last)
    (index : (appendedStateCode family cone first).partialMap.index) :
    appendedIndexMapCode family cone middle last hmiddleLast
        (appendedIndexMapCode family cone first middle hfirstMiddle index) =
      appendedIndexMapCode family cone first last (hfirstMiddle.trans hmiddleLast) index := by
  cases first with
  | inl firstOld =>
      cases middle with
      | inl middleOld =>
          cases last with
          | inl lastOld => exact family.indexMap_comp hfirstMiddle hmiddleLast index
          | inr _ => exact cone.indexMap_comp hfirstMiddle index
      | inr _ =>
          cases last with
          | inl lastOld => exact (not_le_of_gt lastOld.2 hmiddleLast).elim
          | inr _ => rfl
  | inr _ =>
      cases middle with
      | inl middleOld => exact (not_le_of_gt middleOld.2 hfirstMiddle).elim
      | inr _ =>
          cases last with
          | inl lastOld => exact (not_le_of_gt lastOld.2 hmiddleLast).elim
          | inr _ => rfl

theorem appendedIndexMapCode_source {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : PredecessorPrefix seed bound)
    (cone : PrefixCone family) (first last : Set.Iio bound ⊕ Unit)
    (hfirstLast : predecessorCodeValue bound first ≤ predecessorCodeValue bound last)
    (index : (appendedStateCode family cone first).partialMap.index) :
    (appendedStateCode family cone last).partialMap.sourceTuple
        (appendedIndexMapCode family cone first last hfirstLast index) =
      (appendedTransitionCode family cone first last hfirstLast).smallEmbedding
        ((appendedStateCode family cone first).partialMap.sourceTuple index) := by
  cases first with
  | inl firstOld =>
      cases last with
      | inl lastOld => exact family.source_map firstOld lastOld hfirstLast index
      | inr _ => exact cone.source_map firstOld index
  | inr _ =>
      cases last with
      | inl lastOld => exact (not_le_of_gt lastOld.2 hfirstLast).elim
      | inr _ => rfl

theorem appendedIndexMapCode_target {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : PredecessorPrefix seed bound)
    (cone : PrefixCone family) (first last : Set.Iio bound ⊕ Unit)
    (hfirstLast : predecessorCodeValue bound first ≤ predecessorCodeValue bound last)
    (index : (appendedStateCode family cone first).partialMap.index) :
    (appendedStateCode family cone last).partialMap.targetTuple
        (appendedIndexMapCode family cone first last hfirstLast index) =
      (appendedTransitionCode family cone first last hfirstLast).largeEmbedding
        ((appendedStateCode family cone first).partialMap.targetTuple index) := by
  cases first with
  | inl firstOld =>
      cases last with
      | inl lastOld => exact family.target_map firstOld lastOld hfirstLast index
      | inr _ => exact cone.target_map firstOld index
  | inr _ =>
      cases last with
      | inl lastOld => exact (not_le_of_gt lastOld.2 hfirstLast).elim
      | inr _ => rfl

def appendPrefix {seed : VaughtianPair T} {bound : AlephOneIndex}
    (family : PredecessorPrefix seed bound) (cone : PrefixCone family) :
    PredecessorPrefix seed (Order.succ bound) where
  state := appendedState family cone
  anchor := predecessorTop bound
  transition := appendedTransition family cone
  transition_reflects first last hfirstLast :=
    appendedTransitionCode_reflects family cone (predecessorCode first)
      (predecessorCode last) (by
        rw [predecessorCode_value, predecessorCode_value]
        exact hfirstLast)
  transition_self_small stage :=
    appendedTransitionCode_self_small family cone (predecessorCode stage)
  transition_self_large stage :=
    appendedTransitionCode_self_large family cone (predecessorCode stage)
  transition_comp_small hfirstMiddle hmiddleLast :=
    appendedTransitionCode_comp_small family cone (by
      rw [predecessorCode_value, predecessorCode_value]
      exact hfirstMiddle) (by
      rw [predecessorCode_value, predecessorCode_value]
      exact hmiddleLast)
  transition_comp_large hfirstMiddle hmiddleLast :=
    appendedTransitionCode_comp_large family cone (by
      rw [predecessorCode_value, predecessorCode_value]
      exact hfirstMiddle) (by
      rw [predecessorCode_value, predecessorCode_value]
      exact hmiddleLast)
  cumulative_small first last hfirstLast :=
    appendedTransitionCode_cumulative_small family cone (predecessorCode first)
      (predecessorCode last) (by
        rw [predecessorCode_value, predecessorCode_value]
        exact hfirstLast)
  cumulative_large first last hfirstLast :=
    appendedTransitionCode_cumulative_large family cone (predecessorCode first)
      (predecessorCode last) (by
        rw [predecessorCode_value, predecessorCode_value]
        exact hfirstLast)
  indexMap := appendedIndexMap family cone
  indexMap_self stage :=
    appendedIndexMapCode_self family cone (predecessorCode stage)
  indexMap_comp hfirstMiddle hmiddleLast :=
    appendedIndexMapCode_comp family cone (by
      rw [predecessorCode_value, predecessorCode_value]
      exact hfirstMiddle) (by
      rw [predecessorCode_value, predecessorCode_value]
      exact hmiddleLast)
  source_map first last hfirstLast :=
    appendedIndexMapCode_source family cone (predecessorCode first)
      (predecessorCode last) (by
        rw [predecessorCode_value, predecessorCode_value]
        exact hfirstLast)
  target_map first last hfirstLast :=
    appendedIndexMapCode_target family cone (predecessorCode first)
      (predecessorCode last) (by
        rw [predecessorCode_value, predecessorCode_value]
        exact hfirstLast)

def PredecessorPrefix.closedBatchRequest {seed : VaughtianPair T}
    {stage : AlephOneIndex} (family : PredecessorPrefix seed (Order.succ stage)) :
    DiagonalBatchCode stage →
      Sum (family.state (predecessorTop stage)).pair.small
        (family.state (predecessorTop stage)).pair.large
  | ((birth, code), .source) =>
      .inl ((family.transition (iicToIioSucc stage birth) (predecessorTop stage)
        birth.2).smallEmbedding
          (sourceEnumeration (family.state (iicToIioSucc stage birth)) code))
  | ((birth, code), .target) =>
      .inr ((family.transition (iicToIioSucc stage birth) (predecessorTop stage)
        birth.2).largeEmbedding
          (targetEnumeration (family.state (iicToIioSucc stage birth)) code))

def closePrefixBatchResult {seed : VaughtianPair T} {stage : AlephOneIndex}
    (family : PredecessorPrefix seed (Order.succ stage)) (hL : L.card ≤ ℵ₀) :
    BatchClosureResult (family.state (predecessorTop stage)) stage
      family.closedBatchRequest :=
  closeDiagonalBatch (family.state (predecessorTop stage)) hL stage
    family.closedBatchRequest

def closePrefixBatchCone {seed : VaughtianPair T} {stage : AlephOneIndex}
    (family : PredecessorPrefix seed (Order.succ stage)) (hL : L.card ≤ ℵ₀) :
    PrefixCone family := by
  let result := closePrefixBatchResult family hL
  let top := predecessorTop stage
  letI : Nonempty (Set.Iio (Order.succ stage)) := ⟨family.anchor⟩
  let toTop : ∀ old : Set.Iio (Order.succ stage), old ≤ top := fun old =>
    show old.1 ≤ top.1 from Order.le_of_lt_succ old.2
  exact
    { state := result.state
      transition := fun old => result.transition.comp (family.transition old top (toTop old))
      transition_reflects := fun old =>
        result.reflects.comp (family.transition_reflects old top (toTop old))
      transition_comp_small := by
        intro first last hfirstLast element
        change result.transition.smallEmbedding
            ((family.transition last top (toTop last)).smallEmbedding
              ((family.transition first last hfirstLast).smallEmbedding element)) =
          result.transition.smallEmbedding
            ((family.transition first top (toTop first)).smallEmbedding element)
        exact congrArg result.transition.smallEmbedding
          (family.transition_comp_small hfirstLast (toTop last) element)
      transition_comp_large := by
        intro first last hfirstLast element
        change result.transition.largeEmbedding
            ((family.transition last top (toTop last)).largeEmbedding
              ((family.transition first last hfirstLast).largeEmbedding element)) =
          result.transition.largeEmbedding
            ((family.transition first top (toTop first)).largeEmbedding element)
        exact congrArg result.transition.largeEmbedding
          (family.transition_comp_large hfirstLast (toTop last) element)
      cumulative_small := by
        intro old element
        change result.state.extension.smallEmbedding element =
          result.transition.smallEmbedding
            ((family.transition old top (toTop old)).smallEmbedding
              ((family.state old).extension.smallEmbedding element))
        calc
          result.state.extension.smallEmbedding element =
              result.transition.smallEmbedding
                ((family.state top).extension.smallEmbedding element) := rfl
          _ = result.transition.smallEmbedding
              ((family.transition old top (toTop old)).smallEmbedding
                ((family.state old).extension.smallEmbedding element)) :=
            congrArg result.transition.smallEmbedding
              (family.cumulative_small old top (toTop old) element)
      cumulative_large := by
        intro old element
        change result.state.extension.largeEmbedding element =
          result.transition.largeEmbedding
            ((family.transition old top (toTop old)).largeEmbedding
              ((family.state old).extension.largeEmbedding element))
        calc
          result.state.extension.largeEmbedding element =
              result.transition.largeEmbedding
                ((family.state top).extension.largeEmbedding element) := rfl
          _ = result.transition.largeEmbedding
              ((family.transition old top (toTop old)).largeEmbedding
                ((family.state old).extension.largeEmbedding element)) :=
            congrArg result.transition.largeEmbedding
              (family.cumulative_large old top (toTop old) element)
      indexMap := fun old index => result.oldIndex (family.indexMap old top (toTop old) index)
      indexMap_injective := fun old =>
        result.oldIndex_injective.comp (family.indexMap_injective (toTop old))
      indexMap_comp := by
        intro first last hfirstLast index
        exact congrArg result.oldIndex
          (family.indexMap_comp hfirstLast (toTop last) index)
      source_map := by
        intro old index
        calc
          result.state.partialMap.sourceTuple
              (result.oldIndex (family.indexMap old top (toTop old) index)) =
              result.transition.smallEmbedding
                ((family.state top).partialMap.sourceTuple
                  (family.indexMap old top (toTop old) index)) :=
            result.source_old _
          _ = result.transition.smallEmbedding
              ((family.transition old top (toTop old)).smallEmbedding
                ((family.state old).partialMap.sourceTuple index)) :=
            congrArg result.transition.smallEmbedding
              (family.source_map old top (toTop old) index)
      target_map := by
        intro old index
        calc
          result.state.partialMap.targetTuple
              (result.oldIndex (family.indexMap old top (toTop old) index)) =
              result.transition.largeEmbedding
                ((family.state top).partialMap.targetTuple
                  (family.indexMap old top (toTop old) index)) :=
            result.target_old _
          _ = result.transition.largeEmbedding
              ((family.transition old top (toTop old)).largeEmbedding
                ((family.state old).partialMap.targetTuple index)) :=
            congrArg result.transition.largeEmbedding
              (family.target_map old top (toTop old) index) }

def closePrefixSuccessor {seed : VaughtianPair T} {stage : AlephOneIndex}
    (family : PredecessorPrefix seed (Order.succ stage)) (hL : L.card ≤ ℵ₀) :
    PredecessorPrefix seed (Order.succ (Order.succ stage)) :=
  appendPrefix family (closePrefixBatchCone family hL)

@[simp]
theorem closePrefixSuccessor_top {seed : VaughtianPair T}
    {stage : AlephOneIndex} (family : PredecessorPrefix seed (Order.succ stage))
    (hL : L.card ≤ ℵ₀) :
    (closePrefixSuccessor family hL).state (predecessorTop (Order.succ stage)) =
      (closePrefixBatchResult family hL).state := by
  exact appendedState_top family (closePrefixBatchCone family hL)

def transportStateTarget {seed : VaughtianPair T} {source target : AlephOneMapState seed}
    (hsourceTarget : source = target) {base : VaughtianPair T}
    (extension : PairExtension base target.pair) : PairExtension base source.pair := by
  rw [hsourceTarget]
  exact extension

theorem transportStateTarget_source_coverage {seed : VaughtianPair T}
    {source target : AlephOneMapState seed} (hsourceTarget : source = target)
    {base : VaughtianPair T} (extension : PairExtension base target.pair)
    (element : base.small)
    (hcoverage : ∃ index : target.partialMap.index,
      target.partialMap.sourceTuple index = extension.smallEmbedding element) :
    ∃ index : source.partialMap.index,
      source.partialMap.sourceTuple index =
        (transportStateTarget hsourceTarget extension).smallEmbedding element := by
  cases hsourceTarget
  exact hcoverage

theorem transportStateTarget_target_coverage {seed : VaughtianPair T}
    {source target : AlephOneMapState seed} (hsourceTarget : source = target)
    {base : VaughtianPair T} (extension : PairExtension base target.pair)
    (element : base.large)
    (hcoverage : ∃ index : target.partialMap.index,
      target.partialMap.targetTuple index = extension.largeEmbedding element) :
    ∃ index : source.partialMap.index,
      source.partialMap.targetTuple index =
        (transportStateTarget hsourceTarget extension).largeEmbedding element := by
  cases hsourceTarget
  exact hcoverage

def closePrefixSuccessorTransition {seed : VaughtianPair T}
    {stage : AlephOneIndex} (family : PredecessorPrefix seed (Order.succ stage))
    (hL : L.card ≤ ℵ₀) :
    PairExtension (family.state (predecessorTop stage)).pair
      ((closePrefixSuccessor family hL).state
        (predecessorTop (Order.succ stage))).pair :=
  transportStateTarget (closePrefixSuccessor_top family hL)
    (closePrefixBatchResult family hL).transition

theorem closePrefixSuccessor_covers {seed : VaughtianPair T}
    {stage : AlephOneIndex} (family : PredecessorPrefix seed (Order.succ stage))
    (hL : L.card ≤ ℵ₀) (code : DiagonalBatchCode stage) :
    match family.closedBatchRequest code with
    | .inl element =>
        ∃ index : (closePrefixBatchResult family hL).state.partialMap.index,
          (closePrefixBatchResult family hL).state.partialMap.sourceTuple index =
            (closePrefixBatchResult family hL).transition.smallEmbedding element
    | .inr element =>
        ∃ index : (closePrefixBatchResult family hL).state.partialMap.index,
          (closePrefixBatchResult family hL).state.partialMap.targetTuple index =
            (closePrefixBatchResult family hL).transition.largeEmbedding element := by
  cases hrequest : family.closedBatchRequest code <;>
    simpa [hrequest] using (closePrefixBatchResult family hL).covers code

theorem closePrefixSuccessor_covers_top {seed : VaughtianPair T}
    {stage : AlephOneIndex} (family : PredecessorPrefix seed (Order.succ stage))
    (hL : L.card ≤ ℵ₀) (code : DiagonalBatchCode stage) :
    match family.closedBatchRequest code with
    | .inl element =>
        ∃ index : ((closePrefixSuccessor family hL).state
            (predecessorTop (Order.succ stage))).partialMap.index,
          ((closePrefixSuccessor family hL).state
              (predecessorTop (Order.succ stage))).partialMap.sourceTuple index =
            (closePrefixSuccessorTransition family hL).smallEmbedding element
    | .inr element =>
        ∃ index : ((closePrefixSuccessor family hL).state
            (predecessorTop (Order.succ stage))).partialMap.index,
          ((closePrefixSuccessor family hL).state
              (predecessorTop (Order.succ stage))).partialMap.targetTuple index =
            (closePrefixSuccessorTransition family hL).largeEmbedding element := by
  cases hrequest : family.closedBatchRequest code with
  | inl element =>
      exact transportStateTarget_source_coverage
        (closePrefixSuccessor_top family hL)
        (closePrefixBatchResult family hL).transition element (by
          simpa [hrequest] using (closePrefixBatchResult family hL).covers code)
  | inr element =>
      exact transportStateTarget_target_coverage
        (closePrefixSuccessor_top family hL)
        (closePrefixBatchResult family hL).transition element (by
          simpa [hrequest] using (closePrefixBatchResult family hL).covers code)

def initialPrefix (seed : VaughtianPair T)
    (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁) :
    PredecessorPrefix seed (Order.succ (⊥ : AlephOneIndex)) where
  state := fun _ => initialState seed hsmall hlarge
  anchor := predecessorTop ⊥
  transition := fun _ _ _ => PairExtension.refl seed
  transition_reflects := fun _ _ _ => PairExtension.reflectsPredicate_refl seed
  transition_self_small := by intros; rfl
  transition_self_large := by intros; rfl
  transition_comp_small := by intros; rfl
  transition_comp_large := by intros; rfl
  cumulative_small := by intros; rfl
  cumulative_large := by intros; rfl
  indexMap := fun _ _ _ => id
  indexMap_self := by intros; rfl
  indexMap_comp := by intros; rfl
  source_map := by intros; rfl
  target_map := by intros; rfl

@[simp]
theorem initialPrefix_top (seed : VaughtianPair T)
    (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁) :
    (initialPrefix seed hsmall hlarge).state (predecessorTop ⊥) =
      initialState seed hsmall hlarge := rfl

def closePrefixLimit {seed : VaughtianPair T} {bound : AlephOneIndex}
    [Nonempty (Set.Iio bound)] (family : PredecessorPrefix seed bound) :
    PredecessorPrefix seed (Order.succ bound) :=
  appendPrefix family (closePredecessorPrefix family).toPrefixCone

@[simp]
theorem closePrefixLimit_top {seed : VaughtianPair T} {bound : AlephOneIndex}
    [Nonempty (Set.Iio bound)] (family : PredecessorPrefix seed bound) :
    (closePrefixLimit family).state (predecessorTop bound) =
      (closePredecessorPrefix family).state :=
  appendedState_top family (closePredecessorPrefix family).toPrefixCone

end

end Submission.ModelTheory.Lachlan.AlephOneClosure
