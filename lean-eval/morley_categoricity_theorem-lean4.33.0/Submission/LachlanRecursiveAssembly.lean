import Submission.LachlanRecursiveSystem

namespace Submission.ModelTheory.Lachlan.AlephOneClosure

open Cardinal FirstOrder FirstOrder.Language Vaughtian
open AlephOneBackAndForth
open Vaughtian.TwoCardinal

noncomputable section

variable {L : Language.{0, 0}} {T : L.Theory}

def transportPairExtensionStates {seed : VaughtianPair T}
    {source₁ source₂ target₁ target₂ : AlephOneMapState seed}
    (hsource : source₁ = source₂) (htarget : target₁ = target₂)
    (extension : PairExtension source₂.pair target₂.pair) :
    PairExtension source₁.pair target₁.pair := by
  rw [hsource, htarget]
  exact extension

def transportIndexMapStates {seed : VaughtianPair T}
    {source₁ source₂ target₁ target₂ : AlephOneMapState seed}
    (hsource : source₁ = source₂) (htarget : target₁ = target₂)
    (indexMap : source₂.partialMap.index → target₂.partialMap.index) :
    source₁.partialMap.index → target₁.partialMap.index := by
  rw [hsource, htarget]
  exact indexMap

def transportSmallState {seed : VaughtianPair T}
    {first second : AlephOneMapState seed} (hequal : first = second) :
    first.pair.small → second.pair.small :=
  cast (congrArg (fun state : AlephOneMapState seed => ↥state.pair.small) hequal)

def transportLargeState {seed : VaughtianPair T}
    {first second : AlephOneMapState seed} (hequal : first = second) :
    first.pair.large → second.pair.large :=
  cast (congrArg (fun state : AlephOneMapState seed => ↥state.pair.large) hequal)

theorem transportPairExtensionStates_small {seed : VaughtianPair T}
    {source₁ source₂ target₁ target₂ : AlephOneMapState seed}
    (hsource : source₁ = source₂) (htarget : target₁ = target₂)
    (extension : PairExtension source₂.pair target₂.pair) (element : source₁.pair.small) :
    (transportPairExtensionStates hsource htarget extension).smallEmbedding element =
      transportSmallState htarget.symm
        (extension.smallEmbedding (transportSmallState hsource element)) := by
  subst source₂
  subst target₂
  rfl

theorem transportPairExtensionStates_large {seed : VaughtianPair T}
    {source₁ source₂ target₁ target₂ : AlephOneMapState seed}
    (hsource : source₁ = source₂) (htarget : target₁ = target₂)
    (extension : PairExtension source₂.pair target₂.pair) (element : source₁.pair.large) :
    (transportPairExtensionStates hsource htarget extension).largeEmbedding element =
      transportLargeState htarget.symm
        (extension.largeEmbedding (transportLargeState hsource element)) := by
  subst source₂
  subst target₂
  rfl

theorem pairExtension_ext {source target : VaughtianPair T}
    {first second : PairExtension source target}
    (hsmall : ∀ element, first.smallEmbedding element = second.smallEmbedding element)
    (hlarge : ∀ element, first.largeEmbedding element = second.largeEmbedding element) :
    first = second := by
  cases first with
  | mk firstSmall firstLarge firstCommutes =>
      cases second with
      | mk secondSmall secondLarge secondCommutes =>
          have hsmallEmbedding : firstSmall = secondSmall :=
            FirstOrder.Language.ElementaryEmbedding.ext hsmall
          have hlargeEmbedding : firstLarge = secondLarge :=
            FirstOrder.Language.ElementaryEmbedding.ext hlarge
          subst secondSmall
          subst secondLarge
          rfl

theorem transportPairExtensionStates_trans {seed : VaughtianPair T}
    {source₁ source₂ source₃ target₁ target₂ target₃ : AlephOneMapState seed}
    (hsource₁₂ : source₁ = source₂) (hsource₂₃ : source₂ = source₃)
    (htarget₁₂ : target₁ = target₂) (htarget₂₃ : target₂ = target₃)
    (extension : PairExtension source₃.pair target₃.pair) :
    transportPairExtensionStates hsource₁₂ htarget₁₂
        (transportPairExtensionStates hsource₂₃ htarget₂₃ extension) =
      transportPairExtensionStates (hsource₁₂.trans hsource₂₃)
        (htarget₁₂.trans htarget₂₃) extension := by
  subst source₂
  subst source₃
  subst target₂
  subst target₃
  rfl

theorem transportPairExtensionStates_comp_small {seed : VaughtianPair T}
    {source₁ source₂ middle₁ middle₂ target : AlephOneMapState seed}
    (hsource : source₁ = source₂) (hmiddle : middle₁ = middle₂)
    (first : PairExtension source₂.pair middle₂.pair)
    (second : PairExtension middle₂.pair target.pair)
    (direct : PairExtension source₂.pair target.pair)
    (hcomp : ∀ element,
      second.smallEmbedding (first.smallEmbedding element) = direct.smallEmbedding element)
    (element : source₁.pair.small) :
    (transportPairExtensionStates hmiddle rfl second).smallEmbedding
        ((transportPairExtensionStates hsource hmiddle first).smallEmbedding element) =
      (transportPairExtensionStates hsource rfl direct).smallEmbedding element := by
  subst source₂
  subst middle₂
  exact hcomp element

theorem transportPairExtensionStates_comp_large {seed : VaughtianPair T}
    {source₁ source₂ middle₁ middle₂ target : AlephOneMapState seed}
    (hsource : source₁ = source₂) (hmiddle : middle₁ = middle₂)
    (first : PairExtension source₂.pair middle₂.pair)
    (second : PairExtension middle₂.pair target.pair)
    (direct : PairExtension source₂.pair target.pair)
    (hcomp : ∀ element,
      second.largeEmbedding (first.largeEmbedding element) = direct.largeEmbedding element)
    (element : source₁.pair.large) :
    (transportPairExtensionStates hmiddle rfl second).largeEmbedding
        ((transportPairExtensionStates hsource hmiddle first).largeEmbedding element) =
      (transportPairExtensionStates hsource rfl direct).largeEmbedding element := by
  subst source₂
  subst middle₂
  exact hcomp element

theorem transportPairExtensionStates_reflects {seed : VaughtianPair T}
    {source₁ source₂ target₁ target₂ : AlephOneMapState seed}
    (hsource : source₁ = source₂) (htarget : target₁ = target₂)
    (extension : PairExtension source₂.pair target₂.pair)
    (hreflects : extension.ReflectsPredicate) :
    (transportPairExtensionStates hsource htarget extension).ReflectsPredicate := by
  subst source₂
  subst target₂
  exact hreflects

theorem transportPairExtensionStates_cumulative_small {seed : VaughtianPair T}
    {source₁ source₂ target : AlephOneMapState seed} (hsource : source₁ = source₂)
    (extension : PairExtension source₂.pair target.pair)
    (hcumulative : ∀ element,
      target.extension.smallEmbedding element =
        extension.smallEmbedding (source₂.extension.smallEmbedding element))
    (element : seed.small) :
    target.extension.smallEmbedding element =
      (transportPairExtensionStates hsource rfl extension).smallEmbedding
        (source₁.extension.smallEmbedding element) := by
  subst source₂
  exact hcumulative element

theorem transportPairExtensionStates_cumulative_large {seed : VaughtianPair T}
    {source₁ source₂ target : AlephOneMapState seed} (hsource : source₁ = source₂)
    (extension : PairExtension source₂.pair target.pair)
    (hcumulative : ∀ element,
      target.extension.largeEmbedding element =
        extension.largeEmbedding (source₂.extension.largeEmbedding element))
    (element : seed.large) :
    target.extension.largeEmbedding element =
      (transportPairExtensionStates hsource rfl extension).largeEmbedding
        (source₁.extension.largeEmbedding element) := by
  subst source₂
  exact hcumulative element

theorem transportIndexMapStates_trans {seed : VaughtianPair T}
    {source₁ source₂ source₃ target₁ target₂ target₃ : AlephOneMapState seed}
    (hsource₁₂ : source₁ = source₂) (hsource₂₃ : source₂ = source₃)
    (htarget₁₂ : target₁ = target₂) (htarget₂₃ : target₂ = target₃)
    (indexMap : source₃.partialMap.index → target₃.partialMap.index) :
    transportIndexMapStates hsource₁₂ htarget₁₂
        (transportIndexMapStates hsource₂₃ htarget₂₃ indexMap) =
      transportIndexMapStates (hsource₁₂.trans hsource₂₃)
        (htarget₁₂.trans htarget₂₃) indexMap := by
  subst source₂
  subst source₃
  subst target₂
  subst target₃
  rfl

theorem transportIndexMapStates_comp {seed : VaughtianPair T}
    {source₁ source₂ middle₁ middle₂ target : AlephOneMapState seed}
    (hsource : source₁ = source₂) (hmiddle : middle₁ = middle₂)
    (first : source₂.partialMap.index → middle₂.partialMap.index)
    (second : middle₂.partialMap.index → target.partialMap.index)
    (direct : source₂.partialMap.index → target.partialMap.index)
    (hcomp : ∀ index, second (first index) = direct index)
    (index : source₁.partialMap.index) :
    transportIndexMapStates hmiddle rfl second
        (transportIndexMapStates hsource hmiddle first index) =
      transportIndexMapStates hsource rfl direct index := by
  subst source₂
  subst middle₂
  exact hcomp index

theorem transported_source_map {seed : VaughtianPair T}
    {source₁ source₂ target : AlephOneMapState seed} (hsource : source₁ = source₂)
    (extension : PairExtension source₂.pair target.pair)
    (indexMap : source₂.partialMap.index → target.partialMap.index)
    (hmap : ∀ index,
      target.partialMap.sourceTuple (indexMap index) =
        extension.smallEmbedding (source₂.partialMap.sourceTuple index))
    (index : source₁.partialMap.index) :
    target.partialMap.sourceTuple
        (transportIndexMapStates hsource rfl indexMap index) =
      (transportPairExtensionStates hsource rfl extension).smallEmbedding
        (source₁.partialMap.sourceTuple index) := by
  subst source₂
  exact hmap index

theorem transported_target_map {seed : VaughtianPair T}
    {source₁ source₂ target : AlephOneMapState seed} (hsource : source₁ = source₂)
    (extension : PairExtension source₂.pair target.pair)
    (indexMap : source₂.partialMap.index → target.partialMap.index)
    (hmap : ∀ index,
      target.partialMap.targetTuple (indexMap index) =
        extension.largeEmbedding (source₂.partialMap.targetTuple index))
    (index : source₁.partialMap.index) :
    target.partialMap.targetTuple
        (transportIndexMapStates hsource rfl indexMap index) =
      (transportPairExtensionStates hsource rfl extension).largeEmbedding
        (source₁.partialMap.targetTuple index) := by
  subst source₂
  exact hmap index

structure PrefixAgreement {seed : VaughtianPair T} {stage : AlephOneIndex}
    (first second : ClosedPrefix seed stage) : Prop where
  state_eq : ∀ index, first.state index = second.state index
  transition_small : ∀ earlier later (hearlierLater : earlier ≤ later)
    (element : (first.state earlier).pair.small),
    (first.transition earlier later hearlierLater).smallEmbedding element =
      (transportPairExtensionStates (state_eq earlier) (state_eq later)
        (second.transition earlier later hearlierLater)).smallEmbedding element
  transition_large : ∀ earlier later (hearlierLater : earlier ≤ later)
    (element : (first.state earlier).pair.large),
    (first.transition earlier later hearlierLater).largeEmbedding element =
      (transportPairExtensionStates (state_eq earlier) (state_eq later)
        (second.transition earlier later hearlierLater)).largeEmbedding element
  indexMap_eq : ∀ earlier later (hearlierLater : earlier ≤ later)
    (index : (first.state earlier).partialMap.index),
    first.indexMap earlier later hearlierLater index =
      transportIndexMapStates (state_eq earlier) (state_eq later)
        (second.indexMap earlier later hearlierLater) index

theorem PrefixAgreement.refl {seed : VaughtianPair T} {stage : AlephOneIndex}
    (family : ClosedPrefix seed stage) : PrefixAgreement family family where
  state_eq := fun _ => rfl
  transition_small := by intros; rfl
  transition_large := by intros; rfl
  indexMap_eq := by intros; rfl

theorem PrefixAgreement.of_eq {seed : VaughtianPair T} {stage : AlephOneIndex}
    {first second : ClosedPrefix seed stage} (hequal : first = second) :
    PrefixAgreement first second := by
  subst second
  exact .refl first

theorem PrefixAgreement.transition_eq {seed : VaughtianPair T}
    {stage : AlephOneIndex} {first second : ClosedPrefix seed stage}
    (agreement : PrefixAgreement first second) (earlier later : Set.Iio (Order.succ stage))
    (hearlierLater : earlier ≤ later) :
    first.transition earlier later hearlierLater =
      transportPairExtensionStates (agreement.state_eq earlier)
        (agreement.state_eq later) (second.transition earlier later hearlierLater) :=
  pairExtension_ext
    (agreement.transition_small earlier later hearlierLater)
    (agreement.transition_large earlier later hearlierLater)

theorem PrefixAgreement.indexMap_fun_eq {seed : VaughtianPair T}
    {stage : AlephOneIndex} {first second : ClosedPrefix seed stage}
    (agreement : PrefixAgreement first second) (earlier later : Set.Iio (Order.succ stage))
    (hearlierLater : earlier ≤ later) :
    first.indexMap earlier later hearlierLater =
      transportIndexMapStates (agreement.state_eq earlier)
        (agreement.state_eq later) (second.indexMap earlier later hearlierLater) :=
  funext (agreement.indexMap_eq earlier later hearlierLater)

def closedTerminalState {seed : VaughtianPair T} {stage : AlephOneIndex}
    (family : ClosedPrefix seed stage) : AlephOneMapState seed :=
  family.state (predecessorTop stage)

structure CompatibleClosedFamily (seed : VaughtianPair T) (bound : AlephOneIndex) where
  closed : ∀ stage : Set.Iio bound, ClosedPrefix seed stage.1
  anchor : Set.Iio bound
  compatible : ∀ first last (hfirstLast : first ≤ last),
    PrefixAgreement ((closed last).restrict hfirstLast) (closed first)

def compatibleTransition {seed : VaughtianPair T} {bound : AlephOneIndex}
    (family : CompatibleClosedFamily seed bound) (first last : Set.Iio bound)
    (hfirstLast : first ≤ last) :
    PairExtension (closedTerminalState (family.closed first)).pair
      (closedTerminalState (family.closed last)).pair :=
  transportPairExtensionStates
    ((family.compatible first last hfirstLast).state_eq (predecessorTop first.1)).symm rfl
    ((family.closed last).transition
      (closedIndexMap hfirstLast (predecessorTop first.1))
      (predecessorTop last.1) hfirstLast)

def compatibleIndexMap {seed : VaughtianPair T} {bound : AlephOneIndex}
    (family : CompatibleClosedFamily seed bound) (first last : Set.Iio bound)
    (hfirstLast : first ≤ last) :
    (closedTerminalState (family.closed first)).partialMap.index →
      (closedTerminalState (family.closed last)).partialMap.index :=
  transportIndexMapStates
    ((family.compatible first last hfirstLast).state_eq (predecessorTop first.1)).symm rfl
    ((family.closed last).indexMap
      (closedIndexMap hfirstLast (predecessorTop first.1))
      (predecessorTop last.1) hfirstLast)

theorem compatibleTransition_self_small {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : CompatibleClosedFamily seed bound)
    (stage : Set.Iio bound) (element : (closedTerminalState (family.closed stage)).pair.small) :
    (compatibleTransition family stage stage le_rfl).smallEmbedding element = element := by
  simp only [compatibleTransition]
  exact (family.closed stage).transition_self_small _ element

theorem compatibleTransition_self_large {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : CompatibleClosedFamily seed bound)
    (stage : Set.Iio bound) (element : (closedTerminalState (family.closed stage)).pair.large) :
    (compatibleTransition family stage stage le_rfl).largeEmbedding element = element := by
  simp only [compatibleTransition]
  exact (family.closed stage).transition_self_large _ element

theorem compatibleIndexMap_self {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : CompatibleClosedFamily seed bound)
    (stage : Set.Iio bound)
    (index : (closedTerminalState (family.closed stage)).partialMap.index) :
    compatibleIndexMap family stage stage le_rfl index = index := by
  simp only [compatibleIndexMap]
  exact (family.closed stage).indexMap_self _ index

theorem compatibleTransition_as_last {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : CompatibleClosedFamily seed bound)
    {first middle last : Set.Iio bound} (hfirstMiddle : first ≤ middle)
    (hmiddleLast : middle ≤ last) :
    compatibleTransition family first middle hfirstMiddle =
      transportPairExtensionStates
        ((family.compatible first last (hfirstMiddle.trans hmiddleLast)).state_eq
          (predecessorTop first.1)).symm
        ((family.compatible middle last hmiddleLast).state_eq
          (predecessorTop middle.1)).symm
        ((family.closed last).transition
          (closedIndexMap (hfirstMiddle.trans hmiddleLast) (predecessorTop first.1))
          (closedIndexMap hmiddleLast (predecessorTop middle.1)) hfirstMiddle) := by
  let agreement := family.compatible middle last hmiddleLast
  have htransition := agreement.transition_eq
    (closedIndexMap hfirstMiddle (predecessorTop first.1))
    (predecessorTop middle.1) hfirstMiddle
  change compatibleTransition family first middle hfirstMiddle = _
  rw [show (family.closed last).transition
      (closedIndexMap (hfirstMiddle.trans hmiddleLast) (predecessorTop first.1))
      (closedIndexMap hmiddleLast (predecessorTop middle.1)) hfirstMiddle =
        ((family.closed last).restrict hmiddleLast).transition
          (closedIndexMap hfirstMiddle (predecessorTop first.1))
          (predecessorTop middle.1) hfirstMiddle from rfl]
  rw [htransition]
  unfold compatibleTransition closedTerminalState
  exact (transportPairExtensionStates_trans
      ((family.compatible first last (hfirstMiddle.trans hmiddleLast)).state_eq
        (predecessorTop first.1)).symm
      (agreement.state_eq
        (closedIndexMap hfirstMiddle (predecessorTop first.1)))
      ((family.compatible middle last hmiddleLast).state_eq
        (predecessorTop middle.1)).symm
      (agreement.state_eq (predecessorTop middle.1))
      ((family.closed middle).transition
        (closedIndexMap hfirstMiddle (predecessorTop first.1))
        (predecessorTop middle.1) hfirstMiddle)).symm

theorem compatibleTransition_comp_small {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : CompatibleClosedFamily seed bound)
    {first middle last : Set.Iio bound} (hfirstMiddle : first ≤ middle)
    (hmiddleLast : middle ≤ last)
    (element : (closedTerminalState (family.closed first)).pair.small) :
    (compatibleTransition family middle last hmiddleLast).smallEmbedding
        ((compatibleTransition family first middle hfirstMiddle).smallEmbedding element) =
      (compatibleTransition family first last (hfirstMiddle.trans hmiddleLast)).smallEmbedding
        element := by
  rw [compatibleTransition_as_last family hfirstMiddle hmiddleLast]
  exact transportPairExtensionStates_comp_small
    ((family.compatible first last (hfirstMiddle.trans hmiddleLast)).state_eq
      (predecessorTop first.1)).symm
    ((family.compatible middle last hmiddleLast).state_eq
      (predecessorTop middle.1)).symm
    ((family.closed last).transition
      (closedIndexMap (hfirstMiddle.trans hmiddleLast) (predecessorTop first.1))
      (closedIndexMap hmiddleLast (predecessorTop middle.1)) hfirstMiddle)
    ((family.closed last).transition
      (closedIndexMap hmiddleLast (predecessorTop middle.1))
      (predecessorTop last.1) hmiddleLast)
    ((family.closed last).transition
      (closedIndexMap (hfirstMiddle.trans hmiddleLast) (predecessorTop first.1))
      (predecessorTop last.1) (hfirstMiddle.trans hmiddleLast))
    ((family.closed last).transition_comp_small hfirstMiddle hmiddleLast) element

theorem compatibleTransition_comp_large {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : CompatibleClosedFamily seed bound)
    {first middle last : Set.Iio bound} (hfirstMiddle : first ≤ middle)
    (hmiddleLast : middle ≤ last)
    (element : (closedTerminalState (family.closed first)).pair.large) :
    (compatibleTransition family middle last hmiddleLast).largeEmbedding
        ((compatibleTransition family first middle hfirstMiddle).largeEmbedding element) =
      (compatibleTransition family first last (hfirstMiddle.trans hmiddleLast)).largeEmbedding
        element := by
  rw [compatibleTransition_as_last family hfirstMiddle hmiddleLast]
  exact transportPairExtensionStates_comp_large
    ((family.compatible first last (hfirstMiddle.trans hmiddleLast)).state_eq
      (predecessorTop first.1)).symm
    ((family.compatible middle last hmiddleLast).state_eq
      (predecessorTop middle.1)).symm
    ((family.closed last).transition
      (closedIndexMap (hfirstMiddle.trans hmiddleLast) (predecessorTop first.1))
      (closedIndexMap hmiddleLast (predecessorTop middle.1)) hfirstMiddle)
    ((family.closed last).transition
      (closedIndexMap hmiddleLast (predecessorTop middle.1))
      (predecessorTop last.1) hmiddleLast)
    ((family.closed last).transition
      (closedIndexMap (hfirstMiddle.trans hmiddleLast) (predecessorTop first.1))
      (predecessorTop last.1) (hfirstMiddle.trans hmiddleLast))
    ((family.closed last).transition_comp_large hfirstMiddle hmiddleLast) element

theorem compatibleIndexMap_as_last {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : CompatibleClosedFamily seed bound)
    {first middle last : Set.Iio bound} (hfirstMiddle : first ≤ middle)
    (hmiddleLast : middle ≤ last) :
    compatibleIndexMap family first middle hfirstMiddle =
      transportIndexMapStates
        ((family.compatible first last (hfirstMiddle.trans hmiddleLast)).state_eq
          (predecessorTop first.1)).symm
        ((family.compatible middle last hmiddleLast).state_eq
          (predecessorTop middle.1)).symm
        ((family.closed last).indexMap
          (closedIndexMap (hfirstMiddle.trans hmiddleLast) (predecessorTop first.1))
          (closedIndexMap hmiddleLast (predecessorTop middle.1)) hfirstMiddle) := by
  let agreement := family.compatible middle last hmiddleLast
  have hindexMap := agreement.indexMap_fun_eq
    (closedIndexMap hfirstMiddle (predecessorTop first.1))
    (predecessorTop middle.1) hfirstMiddle
  change compatibleIndexMap family first middle hfirstMiddle = _
  rw [show (family.closed last).indexMap
      (closedIndexMap (hfirstMiddle.trans hmiddleLast) (predecessorTop first.1))
      (closedIndexMap hmiddleLast (predecessorTop middle.1)) hfirstMiddle =
        ((family.closed last).restrict hmiddleLast).indexMap
          (closedIndexMap hfirstMiddle (predecessorTop first.1))
          (predecessorTop middle.1) hfirstMiddle from rfl]
  rw [hindexMap]
  unfold compatibleIndexMap closedTerminalState
  exact (transportIndexMapStates_trans
    ((family.compatible first last (hfirstMiddle.trans hmiddleLast)).state_eq
      (predecessorTop first.1)).symm
    (agreement.state_eq (closedIndexMap hfirstMiddle (predecessorTop first.1)))
    ((family.compatible middle last hmiddleLast).state_eq
      (predecessorTop middle.1)).symm
    (agreement.state_eq (predecessorTop middle.1))
    ((family.closed middle).indexMap
      (closedIndexMap hfirstMiddle (predecessorTop first.1))
      (predecessorTop middle.1) hfirstMiddle)).symm

theorem compatibleIndexMap_comp {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : CompatibleClosedFamily seed bound)
    {first middle last : Set.Iio bound} (hfirstMiddle : first ≤ middle)
    (hmiddleLast : middle ≤ last)
    (index : (closedTerminalState (family.closed first)).partialMap.index) :
    compatibleIndexMap family middle last hmiddleLast
        (compatibleIndexMap family first middle hfirstMiddle index) =
      compatibleIndexMap family first last (hfirstMiddle.trans hmiddleLast) index := by
  rw [compatibleIndexMap_as_last family hfirstMiddle hmiddleLast]
  exact transportIndexMapStates_comp
    ((family.compatible first last (hfirstMiddle.trans hmiddleLast)).state_eq
      (predecessorTop first.1)).symm
    ((family.compatible middle last hmiddleLast).state_eq
      (predecessorTop middle.1)).symm
    ((family.closed last).indexMap
      (closedIndexMap (hfirstMiddle.trans hmiddleLast) (predecessorTop first.1))
      (closedIndexMap hmiddleLast (predecessorTop middle.1)) hfirstMiddle)
    ((family.closed last).indexMap
      (closedIndexMap hmiddleLast (predecessorTop middle.1))
      (predecessorTop last.1) hmiddleLast)
    ((family.closed last).indexMap
      (closedIndexMap (hfirstMiddle.trans hmiddleLast) (predecessorTop first.1))
      (predecessorTop last.1) (hfirstMiddle.trans hmiddleLast))
    ((family.closed last).indexMap_comp hfirstMiddle hmiddleLast) index

theorem compatibleTransition_reflects {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : CompatibleClosedFamily seed bound)
    (first last : Set.Iio bound) (hfirstLast : first ≤ last) :
    (compatibleTransition family first last hfirstLast).ReflectsPredicate := by
  unfold compatibleTransition closedTerminalState
  exact transportPairExtensionStates_reflects _ _ _
    ((family.closed last).transition_reflects _ _ hfirstLast)

theorem compatibleCumulative_small {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : CompatibleClosedFamily seed bound)
    (first last : Set.Iio bound) (hfirstLast : first ≤ last) (element : seed.small) :
    (closedTerminalState (family.closed last)).extension.smallEmbedding element =
      (compatibleTransition family first last hfirstLast).smallEmbedding
        ((closedTerminalState (family.closed first)).extension.smallEmbedding element) := by
  unfold compatibleTransition closedTerminalState
  exact transportPairExtensionStates_cumulative_small _ _
    ((family.closed last).cumulative_small
      (closedIndexMap hfirstLast (predecessorTop first.1))
      (predecessorTop last.1) hfirstLast) element

theorem compatibleCumulative_large {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : CompatibleClosedFamily seed bound)
    (first last : Set.Iio bound) (hfirstLast : first ≤ last) (element : seed.large) :
    (closedTerminalState (family.closed last)).extension.largeEmbedding element =
      (compatibleTransition family first last hfirstLast).largeEmbedding
        ((closedTerminalState (family.closed first)).extension.largeEmbedding element) := by
  unfold compatibleTransition closedTerminalState
  exact transportPairExtensionStates_cumulative_large _ _
    ((family.closed last).cumulative_large
      (closedIndexMap hfirstLast (predecessorTop first.1))
      (predecessorTop last.1) hfirstLast) element

theorem compatibleSourceMap {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : CompatibleClosedFamily seed bound)
    (first last : Set.Iio bound) (hfirstLast : first ≤ last)
    (index : (closedTerminalState (family.closed first)).partialMap.index) :
    (closedTerminalState (family.closed last)).partialMap.sourceTuple
        (compatibleIndexMap family first last hfirstLast index) =
      (compatibleTransition family first last hfirstLast).smallEmbedding
        ((closedTerminalState (family.closed first)).partialMap.sourceTuple index) := by
  unfold compatibleIndexMap compatibleTransition closedTerminalState
  exact transported_source_map _ _ _
    ((family.closed last).source_map
      (closedIndexMap hfirstLast (predecessorTop first.1))
      (predecessorTop last.1) hfirstLast) index

theorem compatibleTargetMap {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : CompatibleClosedFamily seed bound)
    (first last : Set.Iio bound) (hfirstLast : first ≤ last)
    (index : (closedTerminalState (family.closed first)).partialMap.index) :
    (closedTerminalState (family.closed last)).partialMap.targetTuple
        (compatibleIndexMap family first last hfirstLast index) =
      (compatibleTransition family first last hfirstLast).largeEmbedding
        ((closedTerminalState (family.closed first)).partialMap.targetTuple index) := by
  unfold compatibleIndexMap compatibleTransition closedTerminalState
  exact transported_target_map _ _ _
    ((family.closed last).target_map
      (closedIndexMap hfirstLast (predecessorTop first.1))
      (predecessorTop last.1) hfirstLast) index

def CompatibleClosedFamily.toPredecessorPrefix {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : CompatibleClosedFamily seed bound) :
    PredecessorPrefix seed bound where
  state := fun stage => closedTerminalState (family.closed stage)
  anchor := family.anchor
  transition := compatibleTransition family
  transition_reflects := compatibleTransition_reflects family
  transition_self_small := compatibleTransition_self_small family
  transition_self_large := compatibleTransition_self_large family
  transition_comp_small := compatibleTransition_comp_small family
  transition_comp_large := compatibleTransition_comp_large family
  cumulative_small := compatibleCumulative_small family
  cumulative_large := compatibleCumulative_large family
  indexMap := compatibleIndexMap family
  indexMap_self := compatibleIndexMap_self family
  indexMap_comp := compatibleIndexMap_comp family
  source_map := compatibleSourceMap family
  target_map := compatibleTargetMap family

theorem dependentPairExtension_transport {seed : VaughtianPair T} {Code : Type}
    (state : Code → AlephOneMapState seed) (relation : Code → Code → Prop)
    (operation : ∀ first last, relation first last →
      PairExtension (state first).pair (state last).pair)
    {first first' last last' : Code} (hfirst : first = first') (hlast : last = last')
    (hrelation : relation first last) (hrelation' : relation first' last') :
    operation first last hrelation =
      transportPairExtensionStates (congrArg state hfirst) (congrArg state hlast)
        (operation first' last' hrelation') := by
  subst first'
  subst last'
  rfl

theorem dependentIndexMap_transport {seed : VaughtianPair T} {Code : Type}
    (state : Code → AlephOneMapState seed) (relation : Code → Code → Prop)
    (operation : ∀ first last, relation first last →
      (state first).partialMap.index → (state last).partialMap.index)
    {first first' last last' : Code} (hfirst : first = first') (hlast : last = last')
    (hrelation : relation first last) (hrelation' : relation first' last') :
    operation first last hrelation =
      transportIndexMapStates (congrArg state hfirst) (congrArg state hlast)
        (operation first' last' hrelation') := by
  subst first'
  subst last'
  rfl

theorem ClosedPrefix.transition_congr {seed : VaughtianPair T} {stage : AlephOneIndex}
    {first second : ClosedPrefix seed stage} (hequal : first = second)
    (earlier later : Set.Iio (Order.succ stage)) (hearlierLater : earlier ≤ later) :
    first.transition earlier later hearlierLater =
      transportPairExtensionStates
        (congrArg (fun family : ClosedPrefix seed stage => family.state earlier) hequal)
        (congrArg (fun family : ClosedPrefix seed stage => family.state later) hequal)
        (second.transition earlier later hearlierLater) := by
  subst second
  rfl

@[simp]
theorem appendedTransition_lift {seed : VaughtianPair T} {bound : AlephOneIndex}
    (family : PredecessorPrefix seed bound) (cone : PrefixCone family)
    (first last : Set.Iio bound) (hfirstLast : first ≤ last) :
    appendedTransition family cone (predecessorLift first) (predecessorLift last) hfirstLast =
      transportPairExtensionStates (appendedState_lift family cone first)
        (appendedState_lift family cone last) (family.transition first last hfirstLast) := by
  unfold appendedTransition
  simpa only [appendedState, appendedStateCode, appendedTransitionCode] using
    dependentPairExtension_transport (appendedStateCode family cone)
      (fun firstCode lastCode =>
        predecessorCodeValue bound firstCode ≤ predecessorCodeValue bound lastCode)
      (appendedTransitionCode family cone) (predecessorCode_lift first)
      (predecessorCode_lift last) _ hfirstLast

@[simp]
theorem appendedIndexMap_lift {seed : VaughtianPair T} {bound : AlephOneIndex}
    (family : PredecessorPrefix seed bound) (cone : PrefixCone family)
    (first last : Set.Iio bound) (hfirstLast : first ≤ last) :
    appendedIndexMap family cone (predecessorLift first) (predecessorLift last) hfirstLast =
      transportIndexMapStates (appendedState_lift family cone first)
        (appendedState_lift family cone last) (family.indexMap first last hfirstLast) := by
  unfold appendedIndexMap
  simpa only [appendedState, appendedStateCode, appendedIndexMapCode] using
    dependentIndexMap_transport (appendedStateCode family cone)
      (fun firstCode lastCode =>
        predecessorCodeValue bound firstCode ≤ predecessorCodeValue bound lastCode)
      (appendedIndexMapCode family cone) (predecessorCode_lift first)
      (predecessorCode_lift last) _ hfirstLast

theorem appendedTransition_lift_top {seed : VaughtianPair T} {bound : AlephOneIndex}
    (family : PredecessorPrefix seed bound) (cone : PrefixCone family)
    (old : Set.Iio bound) :
    appendedTransition family cone (predecessorLift old) (predecessorTop bound) old.2.le =
      transportPairExtensionStates (appendedState_lift family cone old)
        (appendedState_top family cone) (cone.transition old) := by
  unfold appendedTransition
  simpa only [appendedState, appendedStateCode, appendedTransitionCode] using
    dependentPairExtension_transport (appendedStateCode family cone)
      (fun firstCode lastCode =>
        predecessorCodeValue bound firstCode ≤ predecessorCodeValue bound lastCode)
      (appendedTransitionCode family cone) (predecessorCode_lift old)
      (predecessorCode_top bound) _ old.2.le

def compatibleOldIndex {bound : AlephOneIndex} (stage : Set.Iio bound)
    (index : Set.Iio (Order.succ stage.1)) : Set.Iio bound :=
  ⟨index.1, ((Order.lt_succ_iff (a := index.1) (b := stage.1)).mp index.2).trans_lt stage.2⟩

theorem compatibleStageLe {bound : AlephOneIndex} (stage : Set.Iio bound) : stage.1 ≤ bound := by
  exact le_of_lt (show stage.1 < bound from stage.2)

theorem compatibleOldIndex_le {bound : AlephOneIndex} (stage : Set.Iio bound)
    (index : Set.Iio (Order.succ stage.1)) : compatibleOldIndex stage index ≤ stage := by
  show index.1 ≤ stage.1
  exact (Order.lt_succ_iff (a := index.1) (b := stage.1)).mp index.2

theorem closedIndexMap_eq_predecessorLift {bound : AlephOneIndex}
    (stage : Set.Iio bound) (index : Set.Iio (Order.succ stage.1)) :
    closedIndexMap (compatibleStageLe stage) index =
      predecessorLift (compatibleOldIndex stage index) :=
  Subtype.ext (show index.1 = index.1 from rfl)

theorem closedIndexMap_top_eq {bound : AlephOneIndex} (stage : Set.Iio bound)
    (index : Set.Iio (Order.succ stage.1)) :
    closedIndexMap (compatibleOldIndex_le stage index)
        (predecessorTop (compatibleOldIndex stage index).1) = index :=
  Subtype.ext (show index.1 = index.1 from rfl)

theorem appendCompatible_state {seed : VaughtianPair T} {bound : AlephOneIndex}
    (family : CompatibleClosedFamily seed bound)
    (cone : PrefixCone family.toPredecessorPrefix) (stage : Set.Iio bound)
    (index : Set.Iio (Order.succ stage.1)) :
    (ClosedPrefix.restrict (appendPrefix family.toPredecessorPrefix cone)
      (compatibleStageLe stage)).state index =
      (family.closed stage).state index := by
  rw [ClosedPrefix.restrict_state, closedIndexMap_eq_predecessorLift,
    show (appendPrefix family.toPredecessorPrefix cone).state
      (predecessorLift (compatibleOldIndex stage index)) =
        family.toPredecessorPrefix.state (compatibleOldIndex stage index) from
      appendedState_lift family.toPredecessorPrefix cone (compatibleOldIndex stage index)]
  simpa only [CompatibleClosedFamily.toPredecessorPrefix, closedTerminalState,
    ClosedPrefix.restrict_state, closedIndexMap_top_eq] using
    ((family.compatible (compatibleOldIndex stage index) stage
      (compatibleOldIndex_le stage index)).state_eq
        (predecessorTop (compatibleOldIndex stage index).1)).symm

theorem compatibleOldIndex_mono {bound : AlephOneIndex} (stage : Set.Iio bound)
    {first last : Set.Iio (Order.succ stage.1)} (hfirstLast : first ≤ last) :
    compatibleOldIndex stage first ≤ compatibleOldIndex stage last := hfirstLast

set_option backward.isDefEq.respectTransparency false in
theorem appendCompatible_transition_eq {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : CompatibleClosedFamily seed bound)
    (cone : PrefixCone family.toPredecessorPrefix) (stage : Set.Iio bound)
    (first last : Set.Iio (Order.succ stage.1)) (hfirstLast : first ≤ last) :
    (ClosedPrefix.restrict (appendPrefix family.toPredecessorPrefix cone)
      (compatibleStageLe stage)).transition
        first last hfirstLast =
      transportPairExtensionStates (appendCompatible_state family cone stage first)
        (appendCompatible_state family cone stage last)
        ((family.closed stage).transition first last hfirstLast) := by
  let oldFirst := compatibleOldIndex stage first
  let oldLast := compatibleOldIndex stage last
  have holdFirstLast : oldFirst ≤ oldLast := compatibleOldIndex_mono stage hfirstLast
  have holdLastStage : oldLast ≤ stage := compatibleOldIndex_le stage last
  have hrestricted := dependentPairExtension_transport
    (appendPrefix family.toPredecessorPrefix cone).state (fun left right => left ≤ right)
    (appendPrefix family.toPredecessorPrefix cone).transition
    (closedIndexMap_eq_predecessorLift stage first)
    (closedIndexMap_eq_predecessorLift stage last) hfirstLast holdFirstLast
  have happended := appendedTransition_lift family.toPredecessorPrefix cone
    oldFirst oldLast holdFirstLast
  change (appendPrefix family.toPredecessorPrefix cone).transition
      (predecessorLift oldFirst) (predecessorLift oldLast) holdFirstLast = _ at happended
  change (appendPrefix family.toPredecessorPrefix cone).transition
      (closedIndexMap (compatibleStageLe stage) first)
      (closedIndexMap (compatibleStageLe stage) last)
      hfirstLast = _
  have hcompatible := compatibleTransition_as_last family holdFirstLast holdLastStage
  have hrawFirstLast :
      closedIndexMap (holdFirstLast.trans holdLastStage)
          (predecessorTop oldFirst.1) ≤
        closedIndexMap holdLastStage (predecessorTop oldLast.1) := hfirstLast
  change family.toPredecessorPrefix.transition oldFirst oldLast holdFirstLast =
    transportPairExtensionStates _ _
      ((family.closed stage).transition
        (closedIndexMap (holdFirstLast.trans holdLastStage) (predecessorTop oldFirst.1))
        (closedIndexMap holdLastStage (predecessorTop oldLast.1)) hrawFirstLast) at hcompatible
  rw [hrestricted, happended, hcompatible]
  simp only [appendPrefix]
  rw [transportPairExtensionStates_trans, transportPairExtensionStates_trans]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem appendCompatible_indexMap_fun_eq {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : CompatibleClosedFamily seed bound)
    (cone : PrefixCone family.toPredecessorPrefix) (stage : Set.Iio bound)
    (first last : Set.Iio (Order.succ stage.1)) (hfirstLast : first ≤ last) :
    (ClosedPrefix.restrict (appendPrefix family.toPredecessorPrefix cone)
      (compatibleStageLe stage)).indexMap first last hfirstLast =
      transportIndexMapStates (appendCompatible_state family cone stage first)
        (appendCompatible_state family cone stage last)
        ((family.closed stage).indexMap first last hfirstLast) := by
  let oldFirst := compatibleOldIndex stage first
  let oldLast := compatibleOldIndex stage last
  have holdFirstLast : oldFirst ≤ oldLast := compatibleOldIndex_mono stage hfirstLast
  have holdLastStage : oldLast ≤ stage := compatibleOldIndex_le stage last
  have hrestricted := dependentIndexMap_transport
    (appendPrefix family.toPredecessorPrefix cone).state (fun left right => left ≤ right)
    (appendPrefix family.toPredecessorPrefix cone).indexMap
    (closedIndexMap_eq_predecessorLift stage first)
    (closedIndexMap_eq_predecessorLift stage last) hfirstLast holdFirstLast
  have happended := appendedIndexMap_lift family.toPredecessorPrefix cone
    oldFirst oldLast holdFirstLast
  change (appendPrefix family.toPredecessorPrefix cone).indexMap
      (predecessorLift oldFirst) (predecessorLift oldLast) holdFirstLast = _ at happended
  change (appendPrefix family.toPredecessorPrefix cone).indexMap
      (closedIndexMap (compatibleStageLe stage) first)
      (closedIndexMap (compatibleStageLe stage) last) hfirstLast = _
  have hcompatible := compatibleIndexMap_as_last family holdFirstLast holdLastStage
  have hrawFirstLast :
      closedIndexMap (holdFirstLast.trans holdLastStage)
          (predecessorTop oldFirst.1) ≤
        closedIndexMap holdLastStage (predecessorTop oldLast.1) := hfirstLast
  change family.toPredecessorPrefix.indexMap oldFirst oldLast holdFirstLast =
    transportIndexMapStates _ _
      ((family.closed stage).indexMap
        (closedIndexMap (holdFirstLast.trans holdLastStage) (predecessorTop oldFirst.1))
        (closedIndexMap holdLastStage (predecessorTop oldLast.1)) hrawFirstLast) at hcompatible
  rw [hrestricted, happended, hcompatible]
  simp only [appendPrefix]
  rw [transportIndexMapStates_trans, transportIndexMapStates_trans]
  rfl

theorem appendCompatible_agreement {seed : VaughtianPair T}
    {bound : AlephOneIndex} (family : CompatibleClosedFamily seed bound)
    (cone : PrefixCone family.toPredecessorPrefix) (stage : Set.Iio bound) :
    PrefixAgreement
      (ClosedPrefix.restrict (appendPrefix family.toPredecessorPrefix cone)
        (compatibleStageLe stage))
      (family.closed stage) where
  state_eq := appendCompatible_state family cone stage
  transition_small := by
    intro first last hfirstLast element
    exact congrArg (fun extension => extension.smallEmbedding element)
      (appendCompatible_transition_eq family cone stage first last hfirstLast)
  transition_large := by
    intro first last hfirstLast element
    exact congrArg (fun extension => extension.largeEmbedding element)
      (appendCompatible_transition_eq family cone stage first last hfirstLast)
  indexMap_eq := by
    intro first last hfirstLast index
    exact congrFun (appendCompatible_indexMap_fun_eq family cone stage first last hfirstLast)
      index

theorem ClosedPrefix.restrict_self_agreement {seed : VaughtianPair T}
    {stage : AlephOneIndex} (family : ClosedPrefix seed stage) :
    PrefixAgreement (family.restrict le_rfl) family where
  state_eq := by intros; rfl
  transition_small := by intros; rfl
  transition_large := by intros; rfl
  indexMap_eq := by intros; rfl

def initialPrefixAt (seed : VaughtianPair T)
    (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    {stage : AlephOneIndex} (hstage : IsMin stage) : ClosedPrefix seed stage := by
  have hequal : stage = ⊥ := hstage.eq_bot
  subst stage
  exact initialPrefix seed hsmall hlarge

def closeCompatibleSuccessor {seed : VaughtianPair T}
    {stage predecessor : AlephOneIndex} (hpredecessor : predecessor ⋖ stage)
    (family : CompatibleClosedFamily seed stage) (hL : L.card ≤ ℵ₀) :
    ClosedPrefix seed stage := by
  have hequal : Order.succ predecessor = stage := Order.succ_eq_iff_covBy.mpr hpredecessor
  subst stage
  exact closePrefixSuccessor family.toPredecessorPrefix hL

def closeCompatibleLimit {seed : VaughtianPair T} {stage : AlephOneIndex}
    (hstage : Order.IsSuccLimit stage) (family : CompatibleClosedFamily seed stage) :
    ClosedPrefix seed stage := by
  letI : Nonempty (Set.Iio stage) := hstage.nonempty_Iio.to_subtype
  exact closePrefixLimit family.toPredecessorPrefix

inductive RecursivePrefixBuild (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁) :
    (stage : AlephOneIndex) → ClosedPrefix seed stage → Type 2
  | initial (stage : AlephOneIndex) (hstage : IsMin stage)
      (current : ClosedPrefix seed stage)
      (hcurrent : current = initialPrefixAt seed hsmall hlarge hstage) :
      RecursivePrefixBuild seed hL hsmall hlarge stage current
  | successor (stage predecessor : AlephOneIndex) (hpredecessor : predecessor ⋖ stage)
      (children : ∀ index : Set.Iio stage, ClosedPrefix seed index.1)
      (childBuild : ∀ index : Set.Iio stage,
        RecursivePrefixBuild seed hL hsmall hlarge index.1 (children index))
      (compatible : ∀ first last (hfirstLast : first ≤ last),
        PrefixAgreement ((children last).restrict hfirstLast) (children first))
      (family : CompatibleClosedFamily seed stage)
      (hfamily : family = {
        closed := children
        anchor := ⟨predecessor, hpredecessor.lt⟩
        compatible := compatible
      })
      (current : ClosedPrefix seed stage)
      (hcurrent : current = closeCompatibleSuccessor hpredecessor family hL)
      (hereditary : ∀ index : Set.Iio stage,
        PrefixAgreement (current.restrict (compatibleStageLe index)) (children index)) :
      RecursivePrefixBuild seed hL hsmall hlarge stage current
  | limit (stage : AlephOneIndex) (hstage : Order.IsSuccLimit stage)
      (children : ∀ index : Set.Iio stage, ClosedPrefix seed index.1)
      (childBuild : ∀ index : Set.Iio stage,
        RecursivePrefixBuild seed hL hsmall hlarge index.1 (children index))
      (compatible : ∀ first last (hfirstLast : first ≤ last),
        PrefixAgreement ((children last).restrict hfirstLast) (children first))
      (family : CompatibleClosedFamily seed stage)
      (hfamily : family = {
        closed := children
        anchor := Classical.choice hstage.nonempty_Iio.to_subtype
        compatible := compatible
      })
      (current : ClosedPrefix seed stage)
      (hcurrent : current = closeCompatibleLimit hstage family)
      (hereditary : ∀ index : Set.Iio stage,
        PrefixAgreement (current.restrict (compatibleStageLe index)) (children index)) :
      RecursivePrefixBuild seed hL hsmall hlarge stage current

structure BuiltPrefix (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (stage : AlephOneIndex) : Type 2 where
  family : ClosedPrefix seed stage
  build : RecursivePrefixBuild seed hL hsmall hlarge stage family

theorem BuiltPrefix.family_unique (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁) :
    ∀ (stage : AlephOneIndex)
      (first second : BuiltPrefix seed hL hsmall hlarge stage),
      first.family = second.family := by
  intro stage
  let wf : WellFounded ((· < ·) : AlephOneIndex → AlephOneIndex → Prop) := wellFounded_lt
  induction stage using wf.induction with
  | h stage ih =>
      intro first second
      rcases first with ⟨firstFamily, firstBuild⟩
      rcases second with ⟨secondFamily, secondBuild⟩
      cases firstBuild <;> cases secondBuild
      case initial.initial =>
        rename_i hminFirst hcurrentFirst hminSecond hcurrentSecond
        exact hcurrentFirst.trans hcurrentSecond.symm
      case initial.successor =>
        rename_i hmin hcurrentFirst predecessor hpredecessor children childBuild compatible
          family hfamily hcurrentSecond hereditary
        exact (not_lt_of_ge (hmin hpredecessor.lt.le) hpredecessor.lt).elim
      case initial.limit =>
        rename_i hmin hcurrentFirst hlimit children childBuild compatible family hfamily
          hcurrentSecond hereditary
        exact (hlimit.not_isMin hmin).elim
      case successor.initial =>
        rename_i predecessor hpredecessor children childBuild compatible family hfamily
          hcurrentFirst hereditary hmin hcurrentSecond
        exact (not_lt_of_ge (hmin hpredecessor.lt.le) hpredecessor.lt).elim
      case successor.successor =>
        rename_i predecessorFirst hpredecessorFirst childrenFirst childBuildFirst
          compatibleFirst familyFirst hfamilyFirst hcurrentFirst hereditaryFirst
          predecessorSecond hpredecessorSecond childrenSecond childBuildSecond
          compatibleSecond familySecond hfamilySecond hcurrentSecond hereditarySecond
        have hpredecessor : predecessorFirst = predecessorSecond :=
          Order.succ_injective ((Order.succ_eq_iff_covBy.mpr hpredecessorFirst).trans
            (Order.succ_eq_iff_covBy.mpr hpredecessorSecond).symm)
        subst predecessorSecond
        have hchildren : childrenFirst = childrenSecond := by
          funext index
          exact ih index.1 (show index.1 < stage from index.2)
            ⟨childrenFirst index, childBuildFirst index⟩
            ⟨childrenSecond index, childBuildSecond index⟩
        subst childrenSecond
        have hcompatible : compatibleFirst = compatibleSecond := Subsingleton.elim _ _
        subst compatibleSecond
        have hfamily : familyFirst = familySecond := hfamilyFirst.trans hfamilySecond.symm
        calc
          firstFamily = closeCompatibleSuccessor hpredecessorFirst familyFirst hL := hcurrentFirst
          _ = closeCompatibleSuccessor hpredecessorFirst familySecond hL :=
            congrArg (fun currentFamily =>
              closeCompatibleSuccessor hpredecessorFirst currentFamily hL) hfamily
          _ = secondFamily := hcurrentSecond.symm
      case successor.limit =>
        rename_i predecessor hpredecessor childrenFirst childBuildFirst compatibleFirst
          familyFirst hfamilyFirst hcurrentFirst hereditaryFirst hlimit childrenSecond
          childBuildSecond compatibleSecond familySecond hfamilySecond hcurrentSecond
          hereditarySecond
        have hstrict := hlimit.isSuccPrelimit.succ_lt hpredecessor.lt
        rw [Order.succ_eq_iff_covBy.mpr hpredecessor] at hstrict
        exact (lt_irrefl _ hstrict).elim
      case limit.initial =>
        rename_i hlimit children childBuild compatible family hfamily hcurrentFirst hereditary
          hmin hcurrentSecond
        exact (hlimit.not_isMin hmin).elim
      case limit.successor =>
        rename_i hlimit childrenFirst childBuildFirst compatibleFirst familyFirst hfamilyFirst
          hcurrentFirst hereditaryFirst predecessor hpredecessor childrenSecond childBuildSecond
          compatibleSecond familySecond hfamilySecond hcurrentSecond hereditarySecond
        have hstrict := hlimit.isSuccPrelimit.succ_lt hpredecessor.lt
        rw [Order.succ_eq_iff_covBy.mpr hpredecessor] at hstrict
        exact (lt_irrefl _ hstrict).elim
      case limit.limit =>
        rename_i hlimitFirst childrenFirst childBuildFirst compatibleFirst familyFirst
          hfamilyFirst hcurrentFirst hereditaryFirst hlimitSecond childrenSecond
          childBuildSecond compatibleSecond familySecond hfamilySecond hcurrentSecond
          hereditarySecond
        have hchildren : childrenFirst = childrenSecond := by
          funext index
          exact ih index.1 (show index.1 < stage from index.2)
            ⟨childrenFirst index, childBuildFirst index⟩
            ⟨childrenSecond index, childBuildSecond index⟩
        subst childrenSecond
        have hcompatible : compatibleFirst = compatibleSecond := Subsingleton.elim _ _
        subst compatibleSecond
        have hfamily : familyFirst = familySecond := hfamilyFirst.trans hfamilySecond.symm
        calc
          firstFamily = closeCompatibleLimit hlimitFirst familyFirst := hcurrentFirst
          _ = closeCompatibleLimit hlimitFirst familySecond :=
            congrArg (closeCompatibleLimit hlimitFirst) hfamily
          _ = secondFamily := hcurrentSecond.symm

theorem BuiltPrefix.restrict_agreement {seed : VaughtianPair T}
    {hL : L.card ≤ ℵ₀} {hsmall : #seed.small = ℵ₁} {hlarge : #seed.large = ℵ₁}
    {first last : AlephOneIndex} (hfirstLast : first ≤ last)
    (firstBuilt : BuiltPrefix seed hL hsmall hlarge first)
    (lastBuilt : BuiltPrefix seed hL hsmall hlarge last) :
    PrefixAgreement (lastBuilt.family.restrict hfirstLast) firstBuilt.family := by
  by_cases hstrict : first < last
  · rcases lastBuilt with ⟨lastFamily, lastBuild⟩
    cases lastBuild with
    | initial _ hmin _ _ =>
        exact (not_lt_of_ge (hmin hstrict.le) hstrict).elim
    | successor _ _ _ children childBuild _ _ _ _ _ hereditary =>
        let index : Set.Iio last := ⟨first, hstrict⟩
        have hfamily := BuiltPrefix.family_unique seed hL hsmall hlarge first
          ⟨children index, childBuild index⟩ firstBuilt
        rw [← hfamily]
        exact hereditary index
    | limit _ _ children childBuild _ _ _ _ _ hereditary =>
        let index : Set.Iio last := ⟨first, hstrict⟩
        have hfamily := BuiltPrefix.family_unique seed hL hsmall hlarge first
          ⟨children index, childBuild index⟩ firstBuilt
        rw [← hfamily]
        exact hereditary index
  · have hequal : first = last := le_antisymm hfirstLast (le_of_not_gt hstrict)
    subst last
    have hfamily := BuiltPrefix.family_unique seed hL hsmall hlarge first firstBuilt lastBuilt
    rw [← hfamily]
    exact ClosedPrefix.restrict_self_agreement _

noncomputable def recursiveBuiltPrefixAux (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (stage : AlephOneIndex) (access : Acc (· < ·) stage) :
    BuiltPrefix seed hL hsmall hlarge stage :=
  access.rec (motive := fun current _ => BuiltPrefix seed hL hsmall hlarge current)
    (fun current smaller recursive => by
      cases hkind : stageKind current with
      | initial hcurrent =>
          let family := initialPrefixAt seed hsmall hlarge hcurrent
          exact ⟨family, .initial current hcurrent family rfl⟩
      | successor predecessor hpredecessor =>
          have hequal : Order.succ predecessor = current :=
            Order.succ_eq_iff_covBy.mpr hpredecessor
          subst current
          let children : ∀ index : Set.Iio (Order.succ predecessor),
              ClosedPrefix seed index.1 :=
            fun index => (recursive index.1 index.2).family
          let childBuild : ∀ index : Set.Iio (Order.succ predecessor),
              RecursivePrefixBuild seed hL hsmall hlarge index.1 (children index) :=
            fun index => (recursive index.1 index.2).build
          let compatible : ∀ first last (hfirstLast : first ≤ last),
              PrefixAgreement ((children last).restrict hfirstLast) (children first) :=
            fun first last hfirstLast =>
              BuiltPrefix.restrict_agreement hfirstLast
                (recursive first.1 first.2) (recursive last.1 last.2)
          let family : CompatibleClosedFamily seed (Order.succ predecessor) := {
            closed := children
            anchor := predecessorTop predecessor
            compatible := compatible
          }
          let result := closePrefixSuccessor family.toPredecessorPrefix hL
          have hcurrentResult : result =
              closeCompatibleSuccessor hpredecessor family hL := by
            unfold closeCompatibleSuccessor
            rfl
          have hereditary : ∀ index : Set.Iio (Order.succ predecessor),
              PrefixAgreement (ClosedPrefix.restrict result (compatibleStageLe index))
                (children index) :=
            appendCompatible_agreement family
              (closePrefixBatchCone family.toPredecessorPrefix hL)
          exact ⟨result, .successor (Order.succ predecessor) predecessor hpredecessor
            children childBuild compatible family rfl result hcurrentResult hereditary⟩
      | limit hcurrent =>
          let children : ∀ index : Set.Iio current, ClosedPrefix seed index.1 :=
            fun index => (recursive index.1 index.2).family
          let childBuild : ∀ index : Set.Iio current,
              RecursivePrefixBuild seed hL hsmall hlarge index.1 (children index) :=
            fun index => (recursive index.1 index.2).build
          let compatible : ∀ first last (hfirstLast : first ≤ last),
              PrefixAgreement ((children last).restrict hfirstLast) (children first) :=
            fun first last hfirstLast =>
              BuiltPrefix.restrict_agreement hfirstLast
                (recursive first.1 first.2) (recursive last.1 last.2)
          let family : CompatibleClosedFamily seed current := {
            closed := children
            anchor := Classical.choice hcurrent.nonempty_Iio.to_subtype
            compatible := compatible
          }
          letI : Nonempty (Set.Iio current) := hcurrent.nonempty_Iio.to_subtype
          let result := closePrefixLimit family.toPredecessorPrefix
          have hcurrentResult : result = closeCompatibleLimit hcurrent family := by
            unfold closeCompatibleLimit
            rfl
          have hereditary : ∀ index : Set.Iio current,
              PrefixAgreement (ClosedPrefix.restrict result (compatibleStageLe index))
                (children index) :=
            appendCompatible_agreement family
              (closePredecessorPrefix family.toPredecessorPrefix).toPrefixCone
          exact ⟨result, .limit current hcurrent children childBuild compatible family rfl
            result hcurrentResult hereditary⟩)

noncomputable def recursiveBuiltPrefix (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (stage : AlephOneIndex) : BuiltPrefix seed hL hsmall hlarge stage :=
  recursiveBuiltPrefixAux seed hL hsmall hlarge stage (wellFounded_lt.apply stage)

noncomputable def recursivePrefix (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (stage : AlephOneIndex) : ClosedPrefix seed stage :=
  (recursiveBuiltPrefix seed hL hsmall hlarge stage).family

theorem recursivePrefix_agreement (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    {first last : AlephOneIndex} (hfirstLast : first ≤ last) :
    PrefixAgreement
      ((recursivePrefix seed hL hsmall hlarge last).restrict hfirstLast)
      (recursivePrefix seed hL hsmall hlarge first) :=
  BuiltPrefix.restrict_agreement hfirstLast
    (recursiveBuiltPrefix seed hL hsmall hlarge first)
    (recursiveBuiltPrefix seed hL hsmall hlarge last)

noncomputable def recursiveClosedFamilyThrough (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (last : AlephOneIndex) : CompatibleClosedFamily seed (Order.succ last) where
  closed := fun index => recursivePrefix seed hL hsmall hlarge index.1
  anchor := predecessorTop last
  compatible := fun _ _ hfirstLater =>
    recursivePrefix_agreement seed hL hsmall hlarge hfirstLater

noncomputable def recursiveState (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (stage : AlephOneIndex) : AlephOneMapState seed :=
  closedTerminalState (recursivePrefix seed hL hsmall hlarge stage)

noncomputable def recursiveTransition (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (first last : AlephOneIndex) (hfirstLast : first ≤ last) :
    PairExtension (recursiveState seed hL hsmall hlarge first).pair
      (recursiveState seed hL hsmall hlarge last).pair :=
  compatibleTransition (recursiveClosedFamilyThrough seed hL hsmall hlarge last)
    (closedIndexMap hfirstLast (predecessorTop first)) (predecessorTop last) hfirstLast

noncomputable def recursiveIndexMap (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (first last : AlephOneIndex) (hfirstLast : first ≤ last) :
    (recursiveState seed hL hsmall hlarge first).partialMap.index →
      (recursiveState seed hL hsmall hlarge last).partialMap.index :=
  compatibleIndexMap (recursiveClosedFamilyThrough seed hL hsmall hlarge last)
    (closedIndexMap hfirstLast (predecessorTop first)) (predecessorTop last) hfirstLast

theorem recursivePrefix_initial (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁) :
    recursivePrefix seed hL hsmall hlarge ⊥ = initialPrefix seed hsmall hlarge := by
  exact BuiltPrefix.family_unique seed hL hsmall hlarge ⊥
    (recursiveBuiltPrefix seed hL hsmall hlarge ⊥)
    ⟨initialPrefix seed hsmall hlarge,
      .initial ⊥ isMin_bot (initialPrefix seed hsmall hlarge) rfl⟩

theorem recursiveTransition_reflects (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (first last : AlephOneIndex) (hfirstLast : first ≤ last) :
    (recursiveTransition seed hL hsmall hlarge first last hfirstLast).ReflectsPredicate :=
  compatibleTransition_reflects (recursiveClosedFamilyThrough seed hL hsmall hlarge last)
    _ _ hfirstLast

theorem recursiveTransition_self_small (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (stage : AlephOneIndex) (element : (recursiveState seed hL hsmall hlarge stage).pair.small) :
    (recursiveTransition seed hL hsmall hlarge stage stage le_rfl).smallEmbedding element =
      element :=
  compatibleTransition_self_small (recursiveClosedFamilyThrough seed hL hsmall hlarge stage)
    (predecessorTop stage) element

theorem recursiveTransition_self_large (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (stage : AlephOneIndex) (element : (recursiveState seed hL hsmall hlarge stage).pair.large) :
    (recursiveTransition seed hL hsmall hlarge stage stage le_rfl).largeEmbedding element =
      element :=
  compatibleTransition_self_large (recursiveClosedFamilyThrough seed hL hsmall hlarge stage)
    (predecessorTop stage) element

theorem recursiveTransition_comp_small (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    {first middle last : AlephOneIndex} (hfirstMiddle : first ≤ middle)
    (hmiddleLast : middle ≤ last)
    (element : (recursiveState seed hL hsmall hlarge first).pair.small) :
    (recursiveTransition seed hL hsmall hlarge middle last hmiddleLast).smallEmbedding
        ((recursiveTransition seed hL hsmall hlarge first middle hfirstMiddle).smallEmbedding
          element) =
      (recursiveTransition seed hL hsmall hlarge first last
        (hfirstMiddle.trans hmiddleLast)).smallEmbedding element := by
  convert compatibleTransition_comp_small
      (recursiveClosedFamilyThrough seed hL hsmall hlarge last)
      (first := closedIndexMap (hfirstMiddle.trans hmiddleLast) (predecessorTop first))
      (middle := closedIndexMap hmiddleLast (predecessorTop middle))
      (last := predecessorTop last) hfirstMiddle hmiddleLast element using 1 <;>
    simp only [recursiveTransition, recursiveClosedFamilyThrough, compatibleTransition,
      recursiveState, closedTerminalState, predecessorTop_value, closedIndexMap_value]
  all_goals rfl

theorem recursiveTransition_comp_large (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    {first middle last : AlephOneIndex} (hfirstMiddle : first ≤ middle)
    (hmiddleLast : middle ≤ last)
    (element : (recursiveState seed hL hsmall hlarge first).pair.large) :
    (recursiveTransition seed hL hsmall hlarge middle last hmiddleLast).largeEmbedding
        ((recursiveTransition seed hL hsmall hlarge first middle hfirstMiddle).largeEmbedding
          element) =
      (recursiveTransition seed hL hsmall hlarge first last
        (hfirstMiddle.trans hmiddleLast)).largeEmbedding element := by
  convert compatibleTransition_comp_large
      (recursiveClosedFamilyThrough seed hL hsmall hlarge last)
      (first := closedIndexMap (hfirstMiddle.trans hmiddleLast) (predecessorTop first))
      (middle := closedIndexMap hmiddleLast (predecessorTop middle))
      (last := predecessorTop last) hfirstMiddle hmiddleLast element using 1 <;>
    simp only [recursiveTransition, recursiveClosedFamilyThrough, compatibleTransition,
      recursiveState, closedTerminalState, predecessorTop_value, closedIndexMap_value]
  all_goals rfl

theorem recursiveCumulative_small (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (stage : AlephOneIndex) (element : seed.small) :
    (recursiveState seed hL hsmall hlarge stage).extension.smallEmbedding element =
      (recursiveTransition seed hL hsmall hlarge ⊥ stage bot_le).smallEmbedding
        ((recursiveState seed hL hsmall hlarge ⊥).extension.smallEmbedding element) := by
  have hindex : closedIndexMap (bot_le : (⊥ : AlephOneIndex) ≤ stage)
      (predecessorTop ⊥) ≤ predecessorTop stage := by
    change (⊥ : AlephOneIndex) ≤ stage
    exact bot_le
  convert compatibleCumulative_small
      (recursiveClosedFamilyThrough seed hL hsmall hlarge stage)
      (closedIndexMap bot_le (predecessorTop ⊥)) (predecessorTop stage) hindex element using 1 <;>
    simp only [recursiveTransition, recursiveClosedFamilyThrough, compatibleTransition,
      recursiveState, closedTerminalState, predecessorTop_value, closedIndexMap_value]
  all_goals rfl

theorem recursiveCumulative_large (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (stage : AlephOneIndex) (element : seed.large) :
    (recursiveState seed hL hsmall hlarge stage).extension.largeEmbedding element =
      (recursiveTransition seed hL hsmall hlarge ⊥ stage bot_le).largeEmbedding
        ((recursiveState seed hL hsmall hlarge ⊥).extension.largeEmbedding element) := by
  have hindex : closedIndexMap (bot_le : (⊥ : AlephOneIndex) ≤ stage)
      (predecessorTop ⊥) ≤ predecessorTop stage := by
    change (⊥ : AlephOneIndex) ≤ stage
    exact bot_le
  convert compatibleCumulative_large
      (recursiveClosedFamilyThrough seed hL hsmall hlarge stage)
      (closedIndexMap bot_le (predecessorTop ⊥)) (predecessorTop stage) hindex element using 1 <;>
    simp only [recursiveTransition, recursiveClosedFamilyThrough, compatibleTransition,
      recursiveState, closedTerminalState, predecessorTop_value, closedIndexMap_value]
  all_goals rfl

theorem recursiveIndexMap_self (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (stage : AlephOneIndex)
    (index : (recursiveState seed hL hsmall hlarge stage).partialMap.index) :
    recursiveIndexMap seed hL hsmall hlarge stage stage le_rfl index = index :=
  compatibleIndexMap_self (recursiveClosedFamilyThrough seed hL hsmall hlarge stage)
    (predecessorTop stage) index

theorem recursiveIndexMap_comp (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    {first middle last : AlephOneIndex} (hfirstMiddle : first ≤ middle)
    (hmiddleLast : middle ≤ last)
    (index : (recursiveState seed hL hsmall hlarge first).partialMap.index) :
    recursiveIndexMap seed hL hsmall hlarge middle last hmiddleLast
        (recursiveIndexMap seed hL hsmall hlarge first middle hfirstMiddle index) =
      recursiveIndexMap seed hL hsmall hlarge first last
        (hfirstMiddle.trans hmiddleLast) index := by
  convert compatibleIndexMap_comp
      (recursiveClosedFamilyThrough seed hL hsmall hlarge last)
      (first := closedIndexMap (hfirstMiddle.trans hmiddleLast) (predecessorTop first))
      (middle := closedIndexMap hmiddleLast (predecessorTop middle))
      (last := predecessorTop last) hfirstMiddle hmiddleLast index using 1 <;>
    simp only [recursiveIndexMap, recursiveClosedFamilyThrough, compatibleIndexMap,
      recursiveState, closedTerminalState, predecessorTop_value, closedIndexMap_value]
  all_goals rfl

theorem recursiveSourceMap (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (first last : AlephOneIndex) (hfirstLast : first ≤ last)
    (index : (recursiveState seed hL hsmall hlarge first).partialMap.index) :
    (recursiveState seed hL hsmall hlarge last).partialMap.sourceTuple
        (recursiveIndexMap seed hL hsmall hlarge first last hfirstLast index) =
      (recursiveTransition seed hL hsmall hlarge first last hfirstLast).smallEmbedding
        ((recursiveState seed hL hsmall hlarge first).partialMap.sourceTuple index) := by
  convert compatibleSourceMap (recursiveClosedFamilyThrough seed hL hsmall hlarge last)
      (closedIndexMap hfirstLast (predecessorTop first)) (predecessorTop last)
      hfirstLast index using 1 <;>
    simp only [recursiveIndexMap, recursiveTransition, recursiveClosedFamilyThrough,
      compatibleIndexMap, compatibleTransition, recursiveState, closedTerminalState,
      predecessorTop_value, closedIndexMap_value]
  all_goals rfl

theorem recursiveTargetMap (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (first last : AlephOneIndex) (hfirstLast : first ≤ last)
    (index : (recursiveState seed hL hsmall hlarge first).partialMap.index) :
    (recursiveState seed hL hsmall hlarge last).partialMap.targetTuple
        (recursiveIndexMap seed hL hsmall hlarge first last hfirstLast index) =
      (recursiveTransition seed hL hsmall hlarge first last hfirstLast).largeEmbedding
        ((recursiveState seed hL hsmall hlarge first).partialMap.targetTuple index) := by
  convert compatibleTargetMap (recursiveClosedFamilyThrough seed hL hsmall hlarge last)
      (closedIndexMap hfirstLast (predecessorTop first)) (predecessorTop last)
      hfirstLast index using 1 <;>
    simp only [recursiveIndexMap, recursiveTransition, recursiveClosedFamilyThrough,
      compatibleIndexMap, compatibleTransition, recursiveState, closedTerminalState,
      predecessorTop_value, closedIndexMap_value]
  all_goals rfl

theorem recursiveState_initial (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁) :
    recursiveState seed hL hsmall hlarge ⊥ = initialState seed hsmall hlarge := by
  unfold recursiveState closedTerminalState
  rw [recursivePrefix_initial]
  exact initialPrefix_top seed hsmall hlarge

noncomputable def recursiveMapSystem (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁) :
    AlephOneMapSystem seed where
  state := recursiveState seed hL hsmall hlarge
  seed_small_card := hsmall
  seed_large_card := hlarge
  base_state := recursiveState_initial seed hL hsmall hlarge
  transition := recursiveTransition seed hL hsmall hlarge
  transition_reflects := recursiveTransition_reflects seed hL hsmall hlarge
  transition_self_small := recursiveTransition_self_small seed hL hsmall hlarge
  transition_self_large := recursiveTransition_self_large seed hL hsmall hlarge
  transition_comp_small := recursiveTransition_comp_small seed hL hsmall hlarge
  transition_comp_large := recursiveTransition_comp_large seed hL hsmall hlarge
  cumulative_small := recursiveCumulative_small seed hL hsmall hlarge
  cumulative_large := recursiveCumulative_large seed hL hsmall hlarge
  indexMap := recursiveIndexMap seed hL hsmall hlarge
  indexMap_self := recursiveIndexMap_self seed hL hsmall hlarge
  indexMap_comp := recursiveIndexMap_comp seed hL hsmall hlarge
  source_map := recursiveSourceMap seed hL hsmall hlarge
  target_map := recursiveTargetMap seed hL hsmall hlarge

theorem recursivePrefix_successor (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (stage : AlephOneIndex) :
    recursivePrefix seed hL hsmall hlarge (Order.succ stage) =
      closePrefixSuccessor
        (recursiveClosedFamilyThrough seed hL hsmall hlarge stage).toPredecessorPrefix hL := by
  let family := recursiveClosedFamilyThrough seed hL hsmall hlarge stage
  let result := closePrefixSuccessor family.toPredecessorPrefix hL
  have hpredecessor : stage ⋖ Order.succ stage := Order.succ_eq_iff_covBy.mp rfl
  have hcurrent : result = closeCompatibleSuccessor hpredecessor family hL := by
    unfold closeCompatibleSuccessor
    rfl
  have hereditary : ∀ index : Set.Iio (Order.succ stage),
      PrefixAgreement (ClosedPrefix.restrict result (compatibleStageLe index))
        (family.closed index) :=
    appendCompatible_agreement family (closePrefixBatchCone family.toPredecessorPrefix hL)
  let built : BuiltPrefix seed hL hsmall hlarge (Order.succ stage) :=
    ⟨result, .successor (Order.succ stage) stage hpredecessor family.closed
      (fun index => (recursiveBuiltPrefix seed hL hsmall hlarge index.1).build)
      family.compatible family rfl result hcurrent hereditary⟩
  exact BuiltPrefix.family_unique seed hL hsmall hlarge (Order.succ stage)
    (recursiveBuiltPrefix seed hL hsmall hlarge (Order.succ stage)) built

theorem recursiveState_successor (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (stage : AlephOneIndex) :
    recursiveState seed hL hsmall hlarge (Order.succ stage) =
      (closePrefixSuccessor
        (recursiveClosedFamilyThrough seed hL hsmall hlarge stage).toPredecessorPrefix hL).state
          (predecessorTop (Order.succ stage)) := by
  unfold recursiveState closedTerminalState
  rw [recursivePrefix_successor]

theorem recursiveBatchRequest_eq (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (stage : AlephOneIndex) :
    (recursiveClosedFamilyThrough seed hL hsmall hlarge stage).toPredecessorPrefix.closedBatchRequest =
      (recursiveMapSystem seed hL hsmall hlarge).batchRequest stage := by
  funext code
  rcases code with ⟨⟨birth, code⟩, direction⟩
  cases direction <;>
    rfl

theorem closePrefixBatchCone_transition_top_eq {seed : VaughtianPair T}
    {stage : AlephOneIndex} (family : PredecessorPrefix seed (Order.succ stage))
    (hL : L.card ≤ ℵ₀) :
    (closePrefixBatchCone family hL).transition (predecessorTop stage) =
      (closePrefixBatchResult family hL).transition := by
  apply pairExtension_ext
  · intro element
    change (closePrefixBatchResult family hL).transition.smallEmbedding
        ((family.transition (predecessorTop stage) (predecessorTop stage) _).smallEmbedding
          element) = _
    rw [family.transition_self_small]
    rfl
  · intro element
    change (closePrefixBatchResult family hL).transition.largeEmbedding
        ((family.transition (predecessorTop stage) (predecessorTop stage) _).largeEmbedding
          element) = _
    rw [family.transition_self_large]
    rfl

theorem transportStateTarget_eq_transportPair {seed : VaughtianPair T}
    {base source target : AlephOneMapState seed} (hsourceTarget : source = target)
    (extension : PairExtension base.pair target.pair) :
    transportStateTarget hsourceTarget extension =
      transportPairExtensionStates rfl hsourceTarget extension := by
  subst target
  rfl

theorem closePrefixSuccessor_transition_top_eq {seed : VaughtianPair T}
    {stage : AlephOneIndex} (family : PredecessorPrefix seed (Order.succ stage))
    (hL : L.card ≤ ℵ₀) :
    (closePrefixSuccessor family hL).transition
        (predecessorLift (predecessorTop stage))
        (predecessorTop (Order.succ stage)) (Order.le_succ stage) =
      transportPairExtensionStates
        (appendedState_lift family (closePrefixBatchCone family hL) (predecessorTop stage))
        rfl (closePrefixSuccessorTransition family hL) := by
  change appendedTransition family (closePrefixBatchCone family hL)
      (predecessorLift (predecessorTop stage))
      (predecessorTop (Order.succ stage)) (Order.le_succ stage) = _
  rw [appendedTransition_lift_top, closePrefixBatchCone_transition_top_eq]
  unfold closePrefixSuccessorTransition
  rw [transportStateTarget_eq_transportPair]
  rw [transportPairExtensionStates_trans]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem recursiveTransition_successor_eq (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (stage : AlephOneIndex) :
    recursiveTransition seed hL hsmall hlarge stage (Order.succ stage)
        (Order.le_succ stage) =
      transportPairExtensionStates rfl
        (recursiveState_successor seed hL hsmall hlarge stage)
        (closePrefixSuccessorTransition
          (recursiveClosedFamilyThrough seed hL hsmall hlarge stage).toPredecessorPrefix hL) := by
  let family := recursiveClosedFamilyThrough seed hL hsmall hlarge stage
  let currentPrefix := recursivePrefix seed hL hsmall hlarge (Order.succ stage)
  let closed := closePrefixSuccessor family.toPredecessorPrefix hL
  let earlier := closedIndexMap (Order.le_succ stage) (predecessorTop stage)
  let lifted := predecessorLift (predecessorTop stage)
  let top := predecessorTop (Order.succ stage)
  have hraw : earlier ≤ top := by
    change stage ≤ Order.succ stage
    exact Order.le_succ stage
  have hlifted : lifted ≤ top := Order.le_succ stage
  have hindex : earlier = lifted := Subtype.ext rfl
  have hpref : currentPrefix = closed := recursivePrefix_successor seed hL hsmall hlarge stage
  let agreement := recursivePrefix_agreement seed hL hsmall hlarge (Order.le_succ stage)
  have hsource : recursiveState seed hL hsmall hlarge stage = currentPrefix.state earlier :=
    (agreement.state_eq (predecessorTop stage)).symm
  have htarget : recursiveState seed hL hsmall hlarge (Order.succ stage) = currentPrefix.state top := rfl
  have hprefSource : currentPrefix.state earlier = closed.state earlier :=
    congrArg (fun current : ClosedPrefix seed (Order.succ stage) => current.state earlier) hpref
  have hprefTarget : currentPrefix.state top = closed.state top :=
    congrArg (fun current : ClosedPrefix seed (Order.succ stage) => current.state top) hpref
  have hprefixTransition : currentPrefix.transition earlier top hraw =
      transportPairExtensionStates hprefSource hprefTarget
        (closed.transition earlier top hraw) :=
    ClosedPrefix.transition_congr hpref earlier top hraw
  have hindexSource : closed.state earlier = closed.state lifted :=
    congrArg closed.state hindex
  have hindexTransition : closed.transition earlier top hraw =
      transportPairExtensionStates hindexSource rfl
        (closed.transition lifted top hlifted) :=
    dependentPairExtension_transport closed.state (fun first last => first ≤ last)
      closed.transition hindex rfl hraw hlifted
  have hcloseTransition : closed.transition lifted top hlifted =
      transportPairExtensionStates
        (appendedState_lift family.toPredecessorPrefix
          (closePrefixBatchCone family.toPredecessorPrefix hL) (predecessorTop stage))
        rfl (closePrefixSuccessorTransition family.toPredecessorPrefix hL) :=
    closePrefixSuccessor_transition_top_eq family.toPredecessorPrefix hL
  change transportPairExtensionStates hsource htarget
      (currentPrefix.transition earlier top hraw) = _
  calc
    transportPairExtensionStates hsource htarget (currentPrefix.transition earlier top hraw) =
        transportPairExtensionStates hsource htarget
          (transportPairExtensionStates hprefSource hprefTarget
            (closed.transition earlier top hraw)) :=
      congrArg (fun extension => transportPairExtensionStates hsource htarget extension)
        hprefixTransition
    _ = transportPairExtensionStates (hsource.trans hprefSource)
        (htarget.trans hprefTarget) (closed.transition earlier top hraw) :=
      transportPairExtensionStates_trans hsource hprefSource htarget hprefTarget _
    _ = transportPairExtensionStates (hsource.trans hprefSource)
        (htarget.trans hprefTarget)
          (transportPairExtensionStates hindexSource rfl
            (closed.transition lifted top hlifted)) :=
      congrArg (fun extension => transportPairExtensionStates
        (hsource.trans hprefSource) (htarget.trans hprefTarget) extension)
        hindexTransition
    _ = transportPairExtensionStates ((hsource.trans hprefSource).trans hindexSource)
        ((htarget.trans hprefTarget).trans rfl) (closed.transition lifted top hlifted) :=
      transportPairExtensionStates_trans (hsource.trans hprefSource) hindexSource
        (htarget.trans hprefTarget) rfl _
    _ = transportPairExtensionStates ((hsource.trans hprefSource).trans hindexSource)
        ((htarget.trans hprefTarget).trans rfl)
          (transportPairExtensionStates
            (appendedState_lift family.toPredecessorPrefix
              (closePrefixBatchCone family.toPredecessorPrefix hL) (predecessorTop stage))
            rfl (closePrefixSuccessorTransition family.toPredecessorPrefix hL)) :=
      congrArg (fun extension => transportPairExtensionStates
        ((hsource.trans hprefSource).trans hindexSource)
        ((htarget.trans hprefTarget).trans rfl) extension) hcloseTransition
    _ = transportPairExtensionStates
        (((hsource.trans hprefSource).trans hindexSource).trans
          (appendedState_lift family.toPredecessorPrefix
            (closePrefixBatchCone family.toPredecessorPrefix hL) (predecessorTop stage)))
        (((htarget.trans hprefTarget).trans rfl).trans rfl)
          (closePrefixSuccessorTransition family.toPredecessorPrefix hL) :=
      transportPairExtensionStates_trans ((hsource.trans hprefSource).trans hindexSource)
        (appendedState_lift family.toPredecessorPrefix
          (closePrefixBatchCone family.toPredecessorPrefix hL) (predecessorTop stage))
        ((htarget.trans hprefTarget).trans rfl) rfl _
    _ = transportPairExtensionStates rfl
        (recursiveState_successor seed hL hsmall hlarge stage)
          (closePrefixSuccessorTransition family.toPredecessorPrefix hL) := rfl

theorem recursiveMapSystem_source_coverage (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (stage : AlephOneIndex) (code : DiagonalBatchCode stage)
    (element : (recursiveMapSystem seed hL hsmall hlarge).state stage |>.pair.small)
    (hrequest : (recursiveMapSystem seed hL hsmall hlarge).batchRequest stage code =
      .inl element) :
    ∃ index : ((recursiveMapSystem seed hL hsmall hlarge).state
        (Order.succ stage)).partialMap.index,
      ((recursiveMapSystem seed hL hsmall hlarge).state
          (Order.succ stage)).partialMap.sourceTuple index =
        ((recursiveMapSystem seed hL hsmall hlarge).transition stage (Order.succ stage)
          (Order.le_succ stage)).smallEmbedding element := by
  let family := recursiveClosedFamilyThrough seed hL hsmall hlarge stage
  have hfamilyRequest : family.toPredecessorPrefix.closedBatchRequest code = .inl element :=
    (congrFun (recursiveBatchRequest_eq seed hL hsmall hlarge stage) code).trans hrequest
  have hcoverage :
      ∃ index : ((closePrefixSuccessor family.toPredecessorPrefix hL).state
          (predecessorTop (Order.succ stage))).partialMap.index,
        ((closePrefixSuccessor family.toPredecessorPrefix hL).state
            (predecessorTop (Order.succ stage))).partialMap.sourceTuple index =
          (closePrefixSuccessorTransition family.toPredecessorPrefix hL).smallEmbedding element := by
    simpa only [hfamilyRequest] using
      closePrefixSuccessor_covers_top family.toPredecessorPrefix hL code
  have htransport := transportStateTarget_source_coverage
    (recursiveState_successor seed hL hsmall hlarge stage)
    (closePrefixSuccessorTransition family.toPredecessorPrefix hL) element hcoverage
  rw [transportStateTarget_eq_transportPair] at htransport
  rw [← recursiveTransition_successor_eq seed hL hsmall hlarge stage] at htransport
  exact htransport

theorem recursiveMapSystem_target_coverage (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (stage : AlephOneIndex) (code : DiagonalBatchCode stage)
    (element : (recursiveMapSystem seed hL hsmall hlarge).state stage |>.pair.large)
    (hrequest : (recursiveMapSystem seed hL hsmall hlarge).batchRequest stage code =
      .inr element) :
    ∃ index : ((recursiveMapSystem seed hL hsmall hlarge).state
        (Order.succ stage)).partialMap.index,
      ((recursiveMapSystem seed hL hsmall hlarge).state
          (Order.succ stage)).partialMap.targetTuple index =
        ((recursiveMapSystem seed hL hsmall hlarge).transition stage (Order.succ stage)
          (Order.le_succ stage)).largeEmbedding element := by
  let family := recursiveClosedFamilyThrough seed hL hsmall hlarge stage
  have hfamilyRequest : family.toPredecessorPrefix.closedBatchRequest code = .inr element :=
    (congrFun (recursiveBatchRequest_eq seed hL hsmall hlarge stage) code).trans hrequest
  have hcoverage :
      ∃ index : ((closePrefixSuccessor family.toPredecessorPrefix hL).state
          (predecessorTop (Order.succ stage))).partialMap.index,
        ((closePrefixSuccessor family.toPredecessorPrefix hL).state
            (predecessorTop (Order.succ stage))).partialMap.targetTuple index =
          (closePrefixSuccessorTransition family.toPredecessorPrefix hL).largeEmbedding element := by
    simpa only [hfamilyRequest] using
      closePrefixSuccessor_covers_top family.toPredecessorPrefix hL code
  have htransport := transportStateTarget_target_coverage
    (recursiveState_successor seed hL hsmall hlarge stage)
    (closePrefixSuccessorTransition family.toPredecessorPrefix hL) element hcoverage
  rw [transportStateTarget_eq_transportPair] at htransport
  rw [← recursiveTransition_successor_eq seed hL hsmall hlarge stage] at htransport
  exact htransport

theorem recursiveMapSystem_covers (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (stage : AlephOneIndex) (code : DiagonalBatchCode stage) :
    match (recursiveMapSystem seed hL hsmall hlarge).batchRequest stage code with
    | .inl element =>
        ∃ index : ((recursiveMapSystem seed hL hsmall hlarge).state
            (Order.succ stage)).partialMap.index,
          ((recursiveMapSystem seed hL hsmall hlarge).state
              (Order.succ stage)).partialMap.sourceTuple index =
            ((recursiveMapSystem seed hL hsmall hlarge).transition stage (Order.succ stage)
              (Order.le_succ stage)).smallEmbedding element
    | .inr element =>
        ∃ index : ((recursiveMapSystem seed hL hsmall hlarge).state
            (Order.succ stage)).partialMap.index,
          ((recursiveMapSystem seed hL hsmall hlarge).state
              (Order.succ stage)).partialMap.targetTuple index =
            ((recursiveMapSystem seed hL hsmall hlarge).transition stage (Order.succ stage)
              (Order.le_succ stage)).largeEmbedding element := by
  cases hrequest : (recursiveMapSystem seed hL hsmall hlarge).batchRequest stage code with
  | inl element =>
      exact recursiveMapSystem_source_coverage seed hL hsmall hlarge stage code element hrequest
  | inr element =>
      exact recursiveMapSystem_target_coverage seed hL hsmall hlarge stage code element hrequest


end

end Submission.ModelTheory.Lachlan.AlephOneClosure
