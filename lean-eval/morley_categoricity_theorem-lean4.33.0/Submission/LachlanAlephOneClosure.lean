import Submission.LachlanAlephOne

namespace Submission.ModelTheory.Lachlan.AlephOneClosure

open Cardinal FirstOrder FirstOrder.Language Vaughtian
open AlephOneBackAndForth
open AlephOneBackAndForth.CountableMapRequest
open Vaughtian.TwoCardinal

noncomputable section

variable {L : Language.{0, 0}} {T : L.Theory}

abbrev ParameterIndex (pair : VaughtianPair T) := Set.range pair.parameters

def parameterIndex (pair : VaughtianPair T) (index : Fin pair.arity) :
    ParameterIndex pair :=
  ⟨pair.parameters index, ⟨index, rfl⟩⟩

def parameterPartialMap (pair : VaughtianPair T) :
    CountablePartialElementaryMap pair.small pair.large where
  index := ParameterIndex pair
  index_countable := Cardinal.mk_range_le.trans (by
    rw [Cardinal.mk_fin]
    exact Cardinal.natCast_lt_aleph0.le)
  sourceTuple := fun index => index.1
  targetTuple := pair.embedding ∘ fun index => index.1
  source_injective := Subtype.val_injective
  target_injective := pair.embedding.injective.comp Subtype.val_injective
  type_eq := (typeOf_elementaryEmbedding pair.embedding fun index : ParameterIndex pair =>
    index.1).symm

@[simp]
theorem parameterPartialMap_source (pair : VaughtianPair T)
    (index : Fin pair.arity) :
    (parameterPartialMap pair).sourceTuple (parameterIndex pair index) =
      pair.parameters index := rfl

@[simp]
theorem parameterPartialMap_target (pair : VaughtianPair T)
    (index : Fin pair.arity) :
    (parameterPartialMap pair).targetTuple (parameterIndex pair index) =
      pair.embedding (pair.parameters index) := rfl

structure AlephOneMapState (seed : VaughtianPair T) where
  pair : VaughtianPair T
  extension : PairExtension seed pair
  reflects : extension.ReflectsPredicate
  small_card : #pair.small = ℵ₁
  large_card : #pair.large = ℵ₁
  arity_eq : pair.arity = seed.arity
  formula_heq : HEq pair.formula seed.formula
  parameters_heq : HEq pair.parameters
    (extension.smallEmbedding ∘ seed.parameters)
  partialMap : CountablePartialElementaryMap pair.small pair.large

def initialState (seed : VaughtianPair T)
    (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁) :
    AlephOneMapState seed where
  pair := seed
  extension := PairExtension.refl seed
  reflects := PairExtension.reflectsPredicate_refl seed
  small_card := hsmall
  large_card := hlarge
  arity_eq := rfl
  formula_heq := HEq.rfl
  parameters_heq := HEq.rfl
  partialMap := parameterPartialMap seed

@[simp]
theorem initialState_source_parameter (seed : VaughtianPair T)
    (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (index : Fin seed.arity) :
    (initialState seed hsmall hlarge).partialMap.sourceTuple
        (parameterIndex seed index) = seed.parameters index := rfl

@[simp]
theorem initialState_target_parameter (seed : VaughtianPair T)
    (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (index : Fin seed.arity) :
    (initialState seed hsmall hlarge).partialMap.targetTuple
        (parameterIndex seed index) = seed.embedding (seed.parameters index) := rfl

def AlephOneMapState.advance {seed : VaughtianPair T}
    (state : AlephOneMapState seed)
    (successor : MapSuccessorResult state.pair state.partialMap) :
    AlephOneMapState seed where
  pair := successor.target
  extension := successor.extension.comp state.extension
  reflects := successor.reflects.comp state.reflects
  small_card := successor.target_small_card
  large_card := successor.target_large_card
  arity_eq := successor.arity_eq.trans state.arity_eq
  formula_heq := successor.formula_heq.trans state.formula_heq
  parameters_heq := successor.parameters_heq.trans
    (Vaughtian.PairScheduling.elementaryEmbedding_comp_heq
      successor.extension.smallEmbedding (congrArg Fin state.arity_eq)
      state.parameters_heq)
  partialMap := successor.extendedMap

@[simp]
theorem AlephOneMapState.advance_source_old {seed : VaughtianPair T}
    (state : AlephOneMapState seed)
    (successor : MapSuccessorResult state.pair state.partialMap)
    (index : state.partialMap.index) :
    (state.advance successor).partialMap.sourceTuple (successor.oldIndex index) =
      successor.extension.smallEmbedding (state.partialMap.sourceTuple index) :=
  successor.source_old index

@[simp]
theorem AlephOneMapState.advance_target_old {seed : VaughtianPair T}
    (state : AlephOneMapState seed)
    (successor : MapSuccessorResult state.pair state.partialMap)
    (index : state.partialMap.index) :
    (state.advance successor).partialMap.targetTuple (successor.oldIndex index) =
      successor.extension.largeEmbedding (state.partialMap.targetTuple index) :=
  successor.target_old index

noncomputable def AlephOneMapState.sourceSuccessor {seed : VaughtianPair T}
    (state : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    (element : state.pair.small) :
    MapSuccessorResult state.pair state.partialMap :=
  Classical.choose (exists_sourceSuccessor state.pair hL state.small_card
    state.large_card state.partialMap element)

noncomputable def AlephOneMapState.sourceSuccessorIndex {seed : VaughtianPair T}
    (state : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    (element : state.pair.small) :
    (state.sourceSuccessor hL element).extendedMap.index :=
  Classical.choose (Classical.choose_spec (exists_sourceSuccessor state.pair hL
    state.small_card state.large_card state.partialMap element))

theorem AlephOneMapState.sourceSuccessor_covers {seed : VaughtianPair T}
    (state : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    (element : state.pair.small) :
    (state.sourceSuccessor hL element).extendedMap.sourceTuple
        (state.sourceSuccessorIndex hL element) =
      (state.sourceSuccessor hL element).extension.smallEmbedding element :=
  Classical.choose_spec (Classical.choose_spec (exists_sourceSuccessor state.pair hL
    state.small_card state.large_card state.partialMap element))

noncomputable def AlephOneMapState.targetSuccessor {seed : VaughtianPair T}
    (state : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    (element : state.pair.large) :
    MapSuccessorResult state.pair state.partialMap :=
  Classical.choose (exists_targetSuccessor state.pair hL state.small_card
    state.large_card state.partialMap element)

noncomputable def AlephOneMapState.targetSuccessorIndex {seed : VaughtianPair T}
    (state : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    (element : state.pair.large) :
    (state.targetSuccessor hL element).extendedMap.index :=
  Classical.choose (Classical.choose_spec (exists_targetSuccessor state.pair hL
    state.small_card state.large_card state.partialMap element))

theorem AlephOneMapState.targetSuccessor_covers {seed : VaughtianPair T}
    (state : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    (element : state.pair.large) :
    (state.targetSuccessor hL element).extendedMap.targetTuple
        (state.targetSuccessorIndex hL element) =
      (state.targetSuccessor hL element).extension.largeEmbedding element :=
  Classical.choose_spec (Classical.choose_spec (exists_targetSuccessor state.pair hL
    state.small_card state.large_card state.partialMap element))

noncomputable def AlephOneMapState.extendSource {seed : VaughtianPair T}
    (state : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    (element : state.pair.small) : AlephOneMapState seed :=
  state.advance (state.sourceSuccessor hL element)

noncomputable def AlephOneMapState.extendTarget {seed : VaughtianPair T}
    (state : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    (element : state.pair.large) : AlephOneMapState seed :=
  state.advance (state.targetSuccessor hL element)

structure AlephOneMapSystem (seed : VaughtianPair T) where
  state : AlephOneIndex → AlephOneMapState seed
  seed_small_card : #seed.small = ℵ₁
  seed_large_card : #seed.large = ℵ₁
  base_state : state ⊥ = initialState seed seed_small_card seed_large_card
  transition : ∀ first last, first ≤ last →
    PairExtension (state first).pair (state last).pair
  transition_reflects : ∀ first last (hfirstLast : first ≤ last),
    (transition first last hfirstLast).ReflectsPredicate
  transition_self_small : ∀ stage element,
    (transition stage stage le_rfl).smallEmbedding element = element
  transition_self_large : ∀ stage element,
    (transition stage stage le_rfl).largeEmbedding element = element
  transition_comp_small : ∀ {first middle last}
    (hfirstMiddle : first ≤ middle) (hmiddleLast : middle ≤ last) element,
    (transition middle last hmiddleLast).smallEmbedding
        ((transition first middle hfirstMiddle).smallEmbedding element) =
      (transition first last (hfirstMiddle.trans hmiddleLast)).smallEmbedding element
  transition_comp_large : ∀ {first middle last}
    (hfirstMiddle : first ≤ middle) (hmiddleLast : middle ≤ last) element,
    (transition middle last hmiddleLast).largeEmbedding
        ((transition first middle hfirstMiddle).largeEmbedding element) =
      (transition first last (hfirstMiddle.trans hmiddleLast)).largeEmbedding element
  cumulative_small : ∀ stage element,
    (state stage).extension.smallEmbedding element =
      (transition ⊥ stage bot_le).smallEmbedding
        ((state ⊥).extension.smallEmbedding element)
  cumulative_large : ∀ stage element,
    (state stage).extension.largeEmbedding element =
      (transition ⊥ stage bot_le).largeEmbedding
        ((state ⊥).extension.largeEmbedding element)
  indexMap : ∀ first last, first ≤ last →
    (state first).partialMap.index → (state last).partialMap.index
  indexMap_self : ∀ stage index,
    indexMap stage stage le_rfl index = index
  indexMap_comp : ∀ {first middle last}
    (hfirstMiddle : first ≤ middle) (hmiddleLast : middle ≤ last) index,
    indexMap middle last hmiddleLast
        (indexMap first middle hfirstMiddle index) =
      indexMap first last (hfirstMiddle.trans hmiddleLast) index
  source_map : ∀ first last (hfirstLast : first ≤ last) index,
    (state last).partialMap.sourceTuple
        (indexMap first last hfirstLast index) =
      (transition first last hfirstLast).smallEmbedding
        ((state first).partialMap.sourceTuple index)
  target_map : ∀ first last (hfirstLast : first ≤ last) index,
    (state last).partialMap.targetTuple
        (indexMap first last hfirstLast index) =
      (transition first last hfirstLast).largeEmbedding
        ((state first).partialMap.targetTuple index)

theorem AlephOneMapSystem.indexMap_injective {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) {first last : AlephOneIndex}
    (hfirstLast : first ≤ last) :
    Function.Injective (system.indexMap first last hfirstLast) := by
  intro left right hequal
  apply (system.state first).partialMap.source_injective
  apply (system.transition first last hfirstLast).smallEmbedding.injective
  rw [← system.source_map first last hfirstLast left,
    ← system.source_map first last hfirstLast right, hequal]

theorem AlephOneMapSystem.source_parameter_persists
    {seed : VaughtianPair T} (system : AlephOneMapSystem seed)
    (stage : AlephOneIndex) (parameter : Fin seed.arity) :
    ∃ index : (system.state stage).partialMap.index,
      (system.state stage).partialMap.sourceTuple index =
        (system.state stage).extension.smallEmbedding
          (seed.parameters parameter) := by
  obtain ⟨baseIndex, hbase⟩ :
      ∃ index : (system.state ⊥).partialMap.index,
        (system.state ⊥).partialMap.sourceTuple index =
          (system.state ⊥).extension.smallEmbedding
            (seed.parameters parameter) := by
    rw [system.base_state]
    exact ⟨parameterIndex seed parameter, rfl⟩
  refine ⟨system.indexMap ⊥ stage bot_le baseIndex, ?_⟩
  calc
    (system.state stage).partialMap.sourceTuple
        (system.indexMap ⊥ stage bot_le baseIndex) =
        (system.transition ⊥ stage bot_le).smallEmbedding
          ((system.state ⊥).partialMap.sourceTuple baseIndex) :=
      system.source_map ⊥ stage bot_le baseIndex
    _ = (system.transition ⊥ stage bot_le).smallEmbedding
        ((system.state ⊥).extension.smallEmbedding
          (seed.parameters parameter)) := congrArg _ hbase
    _ = (system.state stage).extension.smallEmbedding
        (seed.parameters parameter) := (system.cumulative_small stage _).symm

theorem AlephOneMapSystem.target_parameter_persists
    {seed : VaughtianPair T} (system : AlephOneMapSystem seed)
    (stage : AlephOneIndex) (parameter : Fin seed.arity) :
    ∃ index : (system.state stage).partialMap.index,
      (system.state stage).partialMap.targetTuple index =
        (system.state stage).extension.largeEmbedding
          (seed.embedding (seed.parameters parameter)) := by
  obtain ⟨baseIndex, hbase⟩ :
      ∃ index : (system.state ⊥).partialMap.index,
        (system.state ⊥).partialMap.targetTuple index =
          (system.state ⊥).extension.largeEmbedding
            (seed.embedding (seed.parameters parameter)) := by
    rw [system.base_state]
    exact ⟨parameterIndex seed parameter, rfl⟩
  refine ⟨system.indexMap ⊥ stage bot_le baseIndex, ?_⟩
  calc
    (system.state stage).partialMap.targetTuple
        (system.indexMap ⊥ stage bot_le baseIndex) =
        (system.transition ⊥ stage bot_le).largeEmbedding
          ((system.state ⊥).partialMap.targetTuple baseIndex) :=
      system.target_map ⊥ stage bot_le baseIndex
    _ = (system.transition ⊥ stage bot_le).largeEmbedding
        ((system.state ⊥).extension.largeEmbedding
          (seed.embedding (seed.parameters parameter))) := congrArg _ hbase
    _ = (system.state stage).extension.largeEmbedding
        (seed.embedding (seed.parameters parameter)) :=
      (system.cumulative_large stage _).symm

noncomputable def sourceEnumeration {seed : VaughtianPair T}
    (state : AlephOneMapState seed) : AlephOneIndex ≃ state.pair.small :=
  Classical.choice (Cardinal.eq.mp (alephOneIndex_card.trans state.small_card.symm))

noncomputable def targetEnumeration {seed : VaughtianPair T}
    (state : AlephOneMapState seed) : AlephOneIndex ≃ state.pair.large :=
  Classical.choice (Cardinal.eq.mp (alephOneIndex_card.trans state.large_card.symm))

def iicToIioSucc (stage : AlephOneIndex) :
    Set.Iic stage ↪ Set.Iio (Order.succ stage) where
  toFun index := ⟨index.1, index.2.trans_lt (Order.lt_succ stage)⟩
  inj' := by
    intro left right hequal
    apply Subtype.ext
    exact congrArg (fun index : Set.Iio (Order.succ stage) => index.1) hequal

instance iicCountable (stage : AlephOneIndex) : Countable (Set.Iic stage) :=
  (iicToIioSucc stage).injective.countable

set_option backward.isDefEq.respectTransparency false in
inductive RequestDirection
  | source
  | target
  deriving DecidableEq, Fintype

abbrev DiagonalBatchCode (stage : AlephOneIndex) :=
  (Set.Iic stage × Set.Iic stage) × RequestDirection

instance diagonalBatchCodeCountable (stage : AlephOneIndex) :
    Countable (DiagonalBatchCode stage) := inferInstance

theorem diagonalBatchCode_card_le (stage : AlephOneIndex) :
    #(DiagonalBatchCode stage) ≤ ℵ₀ :=
  Cardinal.mk_le_aleph0_iff.mpr inferInstance

def AlephOneMapSystem.batchRequest {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (stage : AlephOneIndex) :
    DiagonalBatchCode stage →
      Sum (system.state stage).pair.small (system.state stage).pair.large
  | ((birth, code), .source) =>
      Sum.inl ((system.transition birth stage birth.2).smallEmbedding
        (sourceEnumeration (system.state birth) code))
  | ((birth, code), .target) =>
      Sum.inr ((system.transition birth stage birth.2).largeEmbedding
        (targetEnumeration (system.state birth) code))

theorem AlephOneMapSystem.source_eventually_scheduled
    {seed : VaughtianPair T} (system : AlephOneMapSystem seed)
    (birth : AlephOneIndex) (element : (system.state birth).pair.small) :
    ∃ stage : AlephOneIndex, ∃ hbirth : birth ≤ stage,
      Sum.inl ((system.transition birth stage hbirth).smallEmbedding element) ∈
        Set.range (system.batchRequest stage) := by
  let code := (sourceEnumeration (system.state birth)).symm element
  let stage := max birth code
  let requestCode : DiagonalBatchCode stage :=
    ((⟨birth, le_max_left birth code⟩, ⟨code, le_max_right birth code⟩),
      RequestDirection.source)
  refine ⟨stage, le_max_left birth code, requestCode, ?_⟩
  simp [AlephOneMapSystem.batchRequest, requestCode, code, stage]

theorem AlephOneMapSystem.target_eventually_scheduled
    {seed : VaughtianPair T} (system : AlephOneMapSystem seed)
    (birth : AlephOneIndex) (element : (system.state birth).pair.large) :
    ∃ stage : AlephOneIndex, ∃ hbirth : birth ≤ stage,
      Sum.inr ((system.transition birth stage hbirth).largeEmbedding element) ∈
        Set.range (system.batchRequest stage) := by
  let code := (targetEnumeration (system.state birth)).symm element
  let stage := max birth code
  let requestCode : DiagonalBatchCode stage :=
    ((⟨birth, le_max_left birth code⟩, ⟨code, le_max_right birth code⟩),
      RequestDirection.target)
  refine ⟨stage, le_max_left birth code, requestCode, ?_⟩
  simp [AlephOneMapSystem.batchRequest, requestCode, code, stage]

end

end Submission.ModelTheory.Lachlan.AlephOneClosure
