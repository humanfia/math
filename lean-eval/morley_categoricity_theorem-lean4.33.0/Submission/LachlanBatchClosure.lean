import Submission.LachlanAlephOneClosure

namespace Submission.ModelTheory.Lachlan.AlephOneClosure

open Cardinal FirstOrder FirstOrder.Language Vaughtian
open AlephOneBackAndForth
open AlephOneBackAndForth.CountableMapRequest
open Vaughtian.TwoCardinal

noncomputable section

variable {L : Language.{0, 0}} {T : L.Theory}

instance diagonalBatchCodeNonempty (stage : AlephOneIndex) :
    Nonempty (DiagonalBatchCode stage) :=
  ⟨((⟨stage, show stage ≤ stage from le_rfl⟩,
      ⟨stage, show stage ≤ stage from le_rfl⟩), RequestDirection.source)⟩

def diagonalBatchEnumeration (stage : AlephOneIndex) :
    ℕ → DiagonalBatchCode stage :=
  Classical.choose (exists_surjective_nat (DiagonalBatchCode stage))

theorem diagonalBatchEnumeration_surjective (stage : AlephOneIndex) :
    Function.Surjective (diagonalBatchEnumeration stage) :=
  Classical.choose_spec (exists_surjective_nat (DiagonalBatchCode stage))

structure BatchStage {seed : VaughtianPair T}
    (base : AlephOneMapState seed) where
  state : AlephOneMapState seed
  transition : PairExtension base.pair state.pair
  reflects : transition.ReflectsPredicate
  arity_eq : state.pair.arity = base.pair.arity
  formula_heq : HEq state.pair.formula base.pair.formula
  parameters_heq : HEq state.pair.parameters
    (transition.smallEmbedding ∘ base.pair.parameters)
  oldIndex : base.partialMap.index → state.partialMap.index
  source_old : ∀ index,
    state.partialMap.sourceTuple (oldIndex index) =
      transition.smallEmbedding (base.partialMap.sourceTuple index)
  target_old : ∀ index,
    state.partialMap.targetTuple (oldIndex index) =
      transition.largeEmbedding (base.partialMap.targetTuple index)

def BatchStage.initial {seed : VaughtianPair T}
    (base : AlephOneMapState seed) : BatchStage base where
  state := base
  transition := PairExtension.refl base.pair
  reflects := PairExtension.reflectsPredicate_refl base.pair
  arity_eq := rfl
  formula_heq := HEq.rfl
  parameters_heq := HEq.rfl
  oldIndex := id
  source_old := by intro index; rfl
  target_old := by intro index; rfl

def BatchStage.nextResult {seed : VaughtianPair T}
    {base : AlephOneMapState seed} (stage : BatchStage base)
    (hL : L.card ≤ ℵ₀) : Sum base.pair.small base.pair.large →
      MapSuccessorResult stage.state.pair stage.state.partialMap
  | .inl element =>
      stage.state.sourceSuccessor hL (stage.transition.smallEmbedding element)
  | .inr element =>
      stage.state.targetSuccessor hL (stage.transition.largeEmbedding element)

def BatchStage.nextIndex {seed : VaughtianPair T}
    {base : AlephOneMapState seed} (stage : BatchStage base)
    (hL : L.card ≤ ℵ₀) (request : Sum base.pair.small base.pair.large) :
    (stage.nextResult hL request).extendedMap.index :=
  match request with
  | .inl element =>
      stage.state.sourceSuccessorIndex hL (stage.transition.smallEmbedding element)
  | .inr element =>
      stage.state.targetSuccessorIndex hL (stage.transition.largeEmbedding element)

theorem BatchStage.next_covers_source {seed : VaughtianPair T}
    {base : AlephOneMapState seed} (stage : BatchStage base)
    (hL : L.card ≤ ℵ₀) (element : base.pair.small) :
    (stage.nextResult hL (.inl element)).extendedMap.sourceTuple
        (stage.nextIndex hL (.inl element)) =
      (stage.nextResult hL (.inl element)).extension.smallEmbedding
        (stage.transition.smallEmbedding element) :=
  stage.state.sourceSuccessor_covers hL (stage.transition.smallEmbedding element)

theorem BatchStage.next_covers_target {seed : VaughtianPair T}
    {base : AlephOneMapState seed} (stage : BatchStage base)
    (hL : L.card ≤ ℵ₀) (element : base.pair.large) :
    (stage.nextResult hL (.inr element)).extendedMap.targetTuple
        (stage.nextIndex hL (.inr element)) =
      (stage.nextResult hL (.inr element)).extension.largeEmbedding
        (stage.transition.largeEmbedding element) :=
  stage.state.targetSuccessor_covers hL (stage.transition.largeEmbedding element)

set_option backward.isDefEq.respectTransparency false in
def BatchStage.advance {seed : VaughtianPair T}
    {base : AlephOneMapState seed} (stage : BatchStage base)
    (hL : L.card ≤ ℵ₀) (request : Sum base.pair.small base.pair.large) :
    BatchStage base :=
  let successor := stage.nextResult hL request
  {
    state := stage.state.advance successor
    transition := successor.extension.comp stage.transition
    reflects := successor.reflects.comp stage.reflects
    arity_eq := successor.arity_eq.trans stage.arity_eq
    formula_heq := successor.formula_heq.trans stage.formula_heq
    parameters_heq := successor.parameters_heq.trans
      (Vaughtian.PairScheduling.elementaryEmbedding_comp_heq
        successor.extension.smallEmbedding (congrArg Fin stage.arity_eq)
        stage.parameters_heq)
    oldIndex := successor.oldIndex ∘ stage.oldIndex
    source_old := by
      intro index
      rw [Function.comp_apply, AlephOneMapState.advance_source_old,
        stage.source_old]
      rfl
    target_old := by
      intro index
      rw [Function.comp_apply, AlephOneMapState.advance_target_old,
        stage.target_old]
      rfl
  }

theorem BatchStage.advance_covers_source {seed : VaughtianPair T}
    {base : AlephOneMapState seed} (stage : BatchStage base)
    (hL : L.card ≤ ℵ₀) (request : Sum base.pair.small base.pair.large)
    (element : base.pair.small) (hrequest : request = .inl element) :
    ∃ index : (stage.advance hL request).state.partialMap.index,
      (stage.advance hL request).state.partialMap.sourceTuple index =
        (stage.advance hL request).transition.smallEmbedding element := by
  cases request with
  | inl requestElement =>
      cases Sum.inl.inj hrequest
      exact ⟨stage.nextIndex hL (.inl element), stage.next_covers_source hL element⟩
  | inr requestElement =>
      cases hrequest

theorem BatchStage.advance_covers_target {seed : VaughtianPair T}
    {base : AlephOneMapState seed} (stage : BatchStage base)
    (hL : L.card ≤ ℵ₀) (request : Sum base.pair.small base.pair.large)
    (element : base.pair.large) (hrequest : request = .inr element) :
    ∃ index : (stage.advance hL request).state.partialMap.index,
      (stage.advance hL request).state.partialMap.targetTuple index =
        (stage.advance hL request).transition.largeEmbedding element := by
  cases request with
  | inl requestElement =>
      cases hrequest
  | inr requestElement =>
      cases Sum.inr.inj hrequest
      exact ⟨stage.nextIndex hL (.inr element), stage.next_covers_target hL element⟩

def batchStages {seed : VaughtianPair T} (base : AlephOneMapState seed)
    (hL : L.card ≤ ℵ₀) {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) : ℕ → BatchStage base
  | 0 => BatchStage.initial base
  | stage + 1 =>
      (batchStages base hL request stage).advance hL
        (request (diagonalBatchEnumeration batch stage))

def batchStepResult {seed : VaughtianPair T} (base : AlephOneMapState seed)
    (hL : L.card ≤ ℵ₀) {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ) :
    MapSuccessorResult (batchStages base hL request stage).state.pair
      (batchStages base hL request stage).state.partialMap :=
  (batchStages base hL request stage).nextResult hL
    (request (diagonalBatchEnumeration batch stage))

def batchStepExtension {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ) :
    PairExtension (batchStages base hL request stage).state.pair
      (batchStages base hL request (stage + 1)).state.pair :=
  (batchStepResult base hL request stage).extension

def batchStepIndex {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ) :
    (batchStages base hL request stage).state.partialMap.index →
      (batchStages base hL request (stage + 1)).state.partialMap.index :=
  (batchStepResult base hL request stage).oldIndex

@[simp]
theorem batchStep_source_old {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ)
    (index : (batchStages base hL request stage).state.partialMap.index) :
    (batchStages base hL request (stage + 1)).state.partialMap.sourceTuple
        (batchStepIndex base hL request stage index) =
      (batchStepExtension base hL request stage).smallEmbedding
        ((batchStages base hL request stage).state.partialMap.sourceTuple index) :=
  (batchStepResult base hL request stage).source_old index

@[simp]
theorem batchStep_target_old {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ)
    (index : (batchStages base hL request stage).state.partialMap.index) :
    (batchStages base hL request (stage + 1)).state.partialMap.targetTuple
        (batchStepIndex base hL request stage index) =
      (batchStepExtension base hL request stage).largeEmbedding
        ((batchStages base hL request stage).state.partialMap.targetTuple index) :=
  (batchStepResult base hL request stage).target_old index

theorem batchStepIndex_injective {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ) :
    Function.Injective (batchStepIndex base hL request stage) := by
  intro left right hequal
  apply (batchStages base hL request stage).state.partialMap.source_injective
  apply (batchStepExtension base hL request stage).smallEmbedding.injective
  rw [← batchStep_source_old base hL request stage left,
    ← batchStep_source_old base hL request stage right, hequal]

def batchSmallTransition {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (first last : ℕ)
    (hfirstLast : first ≤ last) :
    (batchStages base hL request first).state.pair.small ↪ₑ[L]
      (batchStages base hL request last).state.pair.small :=
  Nat.leRecOn hfirstLast
    (@fun stage embedding =>
      (batchStepExtension base hL request stage).smallEmbedding.comp embedding)
    (ElementaryEmbedding.refl L _)

def batchLargeTransition {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (first last : ℕ)
    (hfirstLast : first ≤ last) :
    (batchStages base hL request first).state.pair.large ↪ₑ[L]
      (batchStages base hL request last).state.pair.large :=
  Nat.leRecOn hfirstLast
    (@fun stage embedding =>
      (batchStepExtension base hL request stage).largeEmbedding.comp embedding)
    (ElementaryEmbedding.refl L _)

def batchIndexTransition {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (first last : ℕ)
    (hfirstLast : first ≤ last) :
    (batchStages base hL request first).state.partialMap.index →
      (batchStages base hL request last).state.partialMap.index :=
  Nat.leRecOn hfirstLast
    (@fun stage indexMap => batchStepIndex base hL request stage ∘ indexMap) id

@[simp]
theorem coe_batchSmallTransition {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (first last : ℕ)
    (hfirstLast : first ≤ last) :
    (batchSmallTransition base hL request first last hfirstLast :
      (batchStages base hL request first).state.pair.small →
        (batchStages base hL request last).state.pair.small) =
      Nat.leRecOn hfirstLast
        (@fun stage => (batchStepExtension base hL request stage).smallEmbedding) := by
  obtain ⟨offset, rfl⟩ := Nat.exists_eq_add_of_le hfirstLast
  ext element
  induction offset with
  | zero => simp [batchSmallTransition, Nat.leRecOn_self]
  | succ offset ih =>
      rw [Nat.leRecOn_succ le_self_add, batchSmallTransition,
        Nat.leRecOn_succ le_self_add, ← batchSmallTransition,
        ElementaryEmbedding.comp_apply, ih]

@[simp]
theorem coe_batchLargeTransition {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (first last : ℕ)
    (hfirstLast : first ≤ last) :
    (batchLargeTransition base hL request first last hfirstLast :
      (batchStages base hL request first).state.pair.large →
        (batchStages base hL request last).state.pair.large) =
      Nat.leRecOn hfirstLast
        (@fun stage => (batchStepExtension base hL request stage).largeEmbedding) := by
  obtain ⟨offset, rfl⟩ := Nat.exists_eq_add_of_le hfirstLast
  ext element
  induction offset with
  | zero => simp [batchLargeTransition, Nat.leRecOn_self]
  | succ offset ih =>
      rw [Nat.leRecOn_succ le_self_add, batchLargeTransition,
        Nat.leRecOn_succ le_self_add, ← batchLargeTransition,
        ElementaryEmbedding.comp_apply, ih]

@[simp]
theorem coe_batchIndexTransition {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (first last : ℕ)
    (hfirstLast : first ≤ last) :
    batchIndexTransition base hL request first last hfirstLast =
      Nat.leRecOn hfirstLast
        (@fun stage => batchStepIndex base hL request stage) := by
  obtain ⟨offset, rfl⟩ := Nat.exists_eq_add_of_le hfirstLast
  funext index
  induction offset with
  | zero => simp [batchIndexTransition, Nat.leRecOn_self]
  | succ offset ih =>
      rw [Nat.leRecOn_succ le_self_add, batchIndexTransition,
        Nat.leRecOn_succ le_self_add, ← batchIndexTransition,
        Function.comp_apply, ih]

theorem batchTransition_commutes {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (first last : ℕ)
    (hfirstLast : first ≤ last)
    (element : (batchStages base hL request first).state.pair.small) :
    (batchStages base hL request last).state.pair.embedding
        (batchSmallTransition base hL request first last hfirstLast element) =
      batchLargeTransition base hL request first last hfirstLast
        ((batchStages base hL request first).state.pair.embedding element) := by
  induction last, hfirstLast using Nat.le_induction with
  | base => simp [batchSmallTransition, batchLargeTransition, Nat.leRecOn_self]
  | succ last hfirstLast ih =>
      rw [batchSmallTransition, batchLargeTransition,
        Nat.leRecOn_succ hfirstLast, Nat.leRecOn_succ hfirstLast,
        ← batchSmallTransition, ← batchLargeTransition,
        ElementaryEmbedding.comp_apply, ElementaryEmbedding.comp_apply]
      rw [(batchStepExtension base hL request last).commutes, ih]

theorem batchTransition_source_map {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (first last : ℕ)
    (hfirstLast : first ≤ last)
    (index : (batchStages base hL request first).state.partialMap.index) :
    (batchStages base hL request last).state.partialMap.sourceTuple
        (batchIndexTransition base hL request first last hfirstLast index) =
      batchSmallTransition base hL request first last hfirstLast
        ((batchStages base hL request first).state.partialMap.sourceTuple index) := by
  induction last, hfirstLast using Nat.le_induction with
  | base => simp [batchSmallTransition, batchIndexTransition, Nat.leRecOn_self]
  | succ last hfirstLast ih =>
      rw [batchIndexTransition, Nat.leRecOn_succ hfirstLast,
        ← batchIndexTransition, Function.comp_apply, batchStep_source_old,
        batchSmallTransition, Nat.leRecOn_succ hfirstLast,
        ← batchSmallTransition, ElementaryEmbedding.comp_apply, ih]

theorem batchTransition_target_map {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (first last : ℕ)
    (hfirstLast : first ≤ last)
    (index : (batchStages base hL request first).state.partialMap.index) :
    (batchStages base hL request last).state.partialMap.targetTuple
        (batchIndexTransition base hL request first last hfirstLast index) =
      batchLargeTransition base hL request first last hfirstLast
        ((batchStages base hL request first).state.partialMap.targetTuple index) := by
  induction last, hfirstLast using Nat.le_induction with
  | base => simp [batchLargeTransition, batchIndexTransition, Nat.leRecOn_self]
  | succ last hfirstLast ih =>
      rw [batchIndexTransition, Nat.leRecOn_succ hfirstLast,
        ← batchIndexTransition, Function.comp_apply, batchStep_target_old,
        batchLargeTransition, Nat.leRecOn_succ hfirstLast,
        ← batchLargeTransition, ElementaryEmbedding.comp_apply, ih]

theorem batchIndexTransition_injective {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (first last : ℕ)
    (hfirstLast : first ≤ last) :
    Function.Injective
      (batchIndexTransition base hL request first last hfirstLast) := by
  intro left right hequal
  apply (batchStages base hL request first).state.partialMap.source_injective
  apply (batchSmallTransition base hL request first last hfirstLast).injective
  rw [← batchTransition_source_map base hL request first last hfirstLast left,
    ← batchTransition_source_map base hL request first last hfirstLast right,
    hequal]

set_option backward.isDefEq.respectTransparency false in
theorem batchStage_transition_small {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ)
    (element : base.pair.small) :
    (batchStages base hL request stage).transition.smallEmbedding element =
      batchSmallTransition base hL request 0 stage (Nat.zero_le stage) element := by
  induction stage with
  | zero => rfl
  | succ stage ih =>
      rw [batchSmallTransition, Nat.leRecOn_succ (Nat.zero_le stage),
        ← batchSmallTransition, ElementaryEmbedding.comp_apply, ← ih]
      rfl

set_option backward.isDefEq.respectTransparency false in
theorem batchStage_transition_large {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ)
    (element : base.pair.large) :
    (batchStages base hL request stage).transition.largeEmbedding element =
      batchLargeTransition base hL request 0 stage (Nat.zero_le stage) element := by
  induction stage with
  | zero => rfl
  | succ stage ih =>
      rw [batchLargeTransition, Nat.leRecOn_succ (Nat.zero_le stage),
        ← batchLargeTransition, ElementaryEmbedding.comp_apply, ← ih]
      rfl

set_option backward.isDefEq.respectTransparency false in
theorem batchStage_oldIndex {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ)
    (index : base.partialMap.index) :
    (batchStages base hL request stage).oldIndex index =
      batchIndexTransition base hL request 0 stage (Nat.zero_le stage) index := by
  induction stage with
  | zero => rfl
  | succ stage ih =>
      rw [batchIndexTransition, Nat.leRecOn_succ (Nat.zero_le stage),
        ← batchIndexTransition, Function.comp_apply, ← ih]
      rfl

theorem batch_request_source_covered {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large)
    (code : DiagonalBatchCode batch) (element : base.pair.small)
    (hrequest : request code = .inl element) :
    ∃ (stage : ℕ)
        (index : (batchStages base hL request stage).state.partialMap.index),
      (batchStages base hL request stage).state.partialMap.sourceTuple index =
        (batchStages base hL request stage).transition.smallEmbedding element := by
  obtain ⟨stage, hstage⟩ := diagonalBatchEnumeration_surjective batch code
  refine ⟨stage + 1, ?_⟩
  have hrequest' : request (diagonalBatchEnumeration batch stage) = .inl element := by
    rw [hstage, hrequest]
  exact (batchStages base hL request stage).advance_covers_source hL
    (request (diagonalBatchEnumeration batch stage)) element hrequest'

theorem batch_request_target_covered {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large)
    (code : DiagonalBatchCode batch) (element : base.pair.large)
    (hrequest : request code = .inr element) :
    ∃ (stage : ℕ)
        (index : (batchStages base hL request stage).state.partialMap.index),
      (batchStages base hL request stage).state.partialMap.targetTuple index =
        (batchStages base hL request stage).transition.largeEmbedding element := by
  obtain ⟨stage, hstage⟩ := diagonalBatchEnumeration_surjective batch code
  refine ⟨stage + 1, ?_⟩
  have hrequest' : request (diagonalBatchEnumeration batch stage) = .inr element := by
    rw [hstage, hrequest]
  exact (batchStages base hL request stage).advance_covers_target hL
    (request (diagonalBatchEnumeration batch stage)) element hrequest'

abbrev batchSmallSystemMap {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :=
  DirectedSystem.natLERec
    (fun stage => (batchStepExtension base hL request stage).smallEmbedding.toEmbedding)

abbrev batchLargeSystemMap {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :=
  DirectedSystem.natLERec
    (fun stage => (batchStepExtension base hL request stage).largeEmbedding.toEmbedding)

theorem batchSmallTransition_toEmbedding_eq_systemMap {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (first last : ℕ)
    (hfirstLast : first ≤ last) :
    (batchSmallTransition base hL request first last hfirstLast).toEmbedding =
      batchSmallSystemMap base hL request first last hfirstLast := by
  ext element
  rw [show (batchSmallTransition base hL request first last hfirstLast).toEmbedding
      element = batchSmallTransition base hL request first last hfirstLast element from rfl,
    congrFun (coe_batchSmallTransition base hL request first last hfirstLast) element,
    DirectedSystem.coe_natLERec]
  rfl

theorem batchLargeTransition_toEmbedding_eq_systemMap {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (first last : ℕ)
    (hfirstLast : first ≤ last) :
    (batchLargeTransition base hL request first last hfirstLast).toEmbedding =
      batchLargeSystemMap base hL request first last hfirstLast := by
  ext element
  rw [show (batchLargeTransition base hL request first last hfirstLast).toEmbedding
      element = batchLargeTransition base hL request first last hfirstLast element from rfl,
    congrFun (coe_batchLargeTransition base hL request first last hfirstLast) element,
    DirectedSystem.coe_natLERec]
  rfl

abbrev BatchSmallLimit {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :=
  L.DirectLimit (fun stage => (batchStages base hL request stage).state.pair.small)
    (batchSmallSystemMap base hL request)

abbrev BatchLargeLimit {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :=
  L.DirectLimit (fun stage => (batchStages base hL request stage).state.pair.large)
    (batchLargeSystemMap base hL request)

def batchSmallStageEmbedding {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ) :
    (batchStages base hL request stage).state.pair.small ↪ₑ[L]
      BatchSmallLimit base hL request :=
  Submission.ModelTheory.DefinableChain.directLimitElementaryEmbedding
    (batchSmallSystemMap base hL request) (batchSmallTransition base hL request)
    (batchSmallTransition_toEmbedding_eq_systemMap base hL request) stage

def batchLargeStageEmbedding {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ) :
    (batchStages base hL request stage).state.pair.large ↪ₑ[L]
      BatchLargeLimit base hL request :=
  Submission.ModelTheory.DefinableChain.directLimitElementaryEmbedding
    (batchLargeSystemMap base hL request) (batchLargeTransition base hL request)
    (batchLargeTransition_toEmbedding_eq_systemMap base hL request) stage

def batchStageToLargeLimit {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ) :
    (batchStages base hL request stage).state.pair.small ↪[L]
      BatchLargeLimit base hL request :=
  (batchLargeStageEmbedding base hL request stage).toEmbedding.comp
    (batchStages base hL request stage).state.pair.embedding.toEmbedding

theorem batchStageToLargeLimit_compatible {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (first last : ℕ)
    (hfirstLast : first ≤ last)
    (element : (batchStages base hL request first).state.pair.small) :
    batchStageToLargeLimit base hL request last
        (batchSmallSystemMap base hL request first last hfirstLast element) =
      batchStageToLargeLimit base hL request first element := by
  have hsmall := congrArg (fun embedding => embedding element)
    (batchSmallTransition_toEmbedding_eq_systemMap base hL request first last hfirstLast)
  have hlarge := congrArg
    (fun embedding => embedding
      ((batchStages base hL request first).state.pair.embedding element))
    (batchLargeTransition_toEmbedding_eq_systemMap base hL request first last hfirstLast)
  change batchLargeTransition base hL request first last hfirstLast
      ((batchStages base hL request first).state.pair.embedding element) =
    batchLargeSystemMap base hL request first last hfirstLast
      ((batchStages base hL request first).state.pair.embedding element) at hlarge
  change batchLargeStageEmbedding base hL request last
      ((batchStages base hL request last).state.pair.embedding
        (batchSmallSystemMap base hL request first last hfirstLast element)) =
    batchLargeStageEmbedding base hL request first
      ((batchStages base hL request first).state.pair.embedding element)
  rw [← hsmall]
  change batchLargeStageEmbedding base hL request last
      ((batchStages base hL request last).state.pair.embedding
        (batchSmallTransition base hL request first last hfirstLast element)) = _
  rw [batchTransition_commutes base hL request first last hfirstLast]
  change DirectLimit.of L ℕ
      (fun stage => (batchStages base hL request stage).state.pair.large)
      (batchLargeSystemMap base hL request) last
        (batchLargeTransition base hL request first last hfirstLast
          ((batchStages base hL request first).state.pair.embedding element)) = _
  rw [hlarge]
  exact DirectLimit.of_f

def batchLimitEmbeddingHom {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    BatchSmallLimit base hL request ↪[L] BatchLargeLimit base hL request :=
  FirstOrder.Language.DirectLimit.lift L ℕ
    (fun stage => (batchStages base hL request stage).state.pair.small)
    (batchSmallSystemMap base hL request) (batchStageToLargeLimit base hL request)
    (batchStageToLargeLimit_compatible base hL request)

@[simp]
theorem batchLimitEmbeddingHom_stage {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ)
    (element : (batchStages base hL request stage).state.pair.small) :
    batchLimitEmbeddingHom base hL request
        (batchSmallStageEmbedding base hL request stage element) =
      batchLargeStageEmbedding base hL request stage
        ((batchStages base hL request stage).state.pair.embedding element) := by
  exact FirstOrder.Language.DirectLimit.lift_of
    (batchStageToLargeLimit base hL request)
    (batchStageToLargeLimit_compatible base hL request) element

def batchLimitElementaryEmbedding {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    BatchSmallLimit base hL request ↪ₑ[L] BatchLargeLimit base hL request where
  toFun := batchLimitEmbeddingHom base hL request
  map_formula' arity formula tuple := by
    obtain ⟨stage, stageTuple, htuple⟩ :=
      DirectLimit.exists_quotient_mk'_sigma_mk'_eq
        (fun stage => (batchStages base hL request stage).state.pair.small)
        (batchSmallSystemMap base hL request) tuple
    rw [htuple]
    change formula.Realize
        (batchLimitEmbeddingHom base hL request ∘
          batchSmallStageEmbedding base hL request stage ∘ stageTuple) ↔
      formula.Realize (batchSmallStageEmbedding base hL request stage ∘ stageTuple)
    have hmappedTuple :
        batchLimitEmbeddingHom base hL request ∘
            batchSmallStageEmbedding base hL request stage ∘ stageTuple =
          batchLargeStageEmbedding base hL request stage ∘
            (batchStages base hL request stage).state.pair.embedding ∘ stageTuple := by
      funext index
      exact batchLimitEmbeddingHom_stage base hL request stage (stageTuple index)
    rw [hmappedTuple]
    have hlargeFormula := (batchLargeStageEmbedding base hL request stage).map_formula
      formula ((batchStages base hL request stage).state.pair.embedding ∘ stageTuple)
    have hpairFormula :=
      (batchStages base hL request stage).state.pair.embedding.map_formula formula stageTuple
    have hsmallFormula := (batchSmallStageEmbedding base hL request stage).map_formula
      formula stageTuple
    exact hlargeFormula.trans (hpairFormula.trans hsmallFormula.symm)

theorem batchSmallStageEmbedding_transition {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (first last : ℕ)
    (hfirstLast : first ≤ last)
    (element : (batchStages base hL request first).state.pair.small) :
    batchSmallStageEmbedding base hL request last
        (batchSmallTransition base hL request first last hfirstLast element) =
      batchSmallStageEmbedding base hL request first element := by
  have hsystem := congrArg (fun embedding => embedding element)
    (batchSmallTransition_toEmbedding_eq_systemMap base hL request first last hfirstLast)
  change DirectLimit.of L ℕ
      (fun stage => (batchStages base hL request stage).state.pair.small)
      (batchSmallSystemMap base hL request) last
        (batchSmallTransition base hL request first last hfirstLast element) = _
  change batchSmallTransition base hL request first last hfirstLast element =
      batchSmallSystemMap base hL request first last hfirstLast element at hsystem
  rw [hsystem]
  exact DirectLimit.of_f

theorem batchLargeStageEmbedding_transition {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (first last : ℕ)
    (hfirstLast : first ≤ last)
    (element : (batchStages base hL request first).state.pair.large) :
    batchLargeStageEmbedding base hL request last
        (batchLargeTransition base hL request first last hfirstLast element) =
      batchLargeStageEmbedding base hL request first element := by
  have hsystem := congrArg (fun embedding => embedding element)
    (batchLargeTransition_toEmbedding_eq_systemMap base hL request first last hfirstLast)
  change DirectLimit.of L ℕ
      (fun stage => (batchStages base hL request stage).state.pair.large)
      (batchLargeSystemMap base hL request) last
        (batchLargeTransition base hL request first last hfirstLast element) = _
  change batchLargeTransition base hL request first last hfirstLast element =
      batchLargeSystemMap base hL request first last hfirstLast element at hsystem
  rw [hsystem]
  exact DirectLimit.of_f

theorem batchSmallStageEmbedding_step {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ)
    (element : (batchStages base hL request stage).state.pair.small) :
    batchSmallStageEmbedding base hL request (stage + 1)
        ((batchStepExtension base hL request stage).smallEmbedding element) =
      batchSmallStageEmbedding base hL request stage element := by
  have hsystem : batchSmallSystemMap base hL request stage (stage + 1)
      (Nat.le_succ stage) element =
        (batchStepExtension base hL request stage).smallEmbedding element := by
    rw [batchSmallSystemMap, DirectedSystem.coe_natLERec]
    simp [Nat.leRecOn_succ, Nat.leRecOn_self]
  change DirectLimit.of L ℕ
      (fun stage => (batchStages base hL request stage).state.pair.small)
      (batchSmallSystemMap base hL request) (stage + 1)
        ((batchStepExtension base hL request stage).smallEmbedding element) = _
  rw [← hsystem]
  exact DirectLimit.of_f

theorem batchLargeStageEmbedding_step {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ)
    (element : (batchStages base hL request stage).state.pair.large) :
    batchLargeStageEmbedding base hL request (stage + 1)
        ((batchStepExtension base hL request stage).largeEmbedding element) =
      batchLargeStageEmbedding base hL request stage element := by
  have hsystem : batchLargeSystemMap base hL request stage (stage + 1)
      (Nat.le_succ stage) element =
        (batchStepExtension base hL request stage).largeEmbedding element := by
    rw [batchLargeSystemMap, DirectedSystem.coe_natLERec]
    simp [Nat.leRecOn_succ, Nat.leRecOn_self]
  change DirectLimit.of L ℕ
      (fun stage => (batchStages base hL request stage).state.pair.large)
      (batchLargeSystemMap base hL request) (stage + 1)
        ((batchStepExtension base hL request stage).largeEmbedding element) = _
  rw [← hsystem]
  exact DirectLimit.of_f

theorem batchSmallStageEmbedding_extension {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ)
    (element : base.pair.small) :
    batchSmallStageEmbedding base hL request stage
        ((batchStages base hL request stage).transition.smallEmbedding element) =
      batchSmallStageEmbedding base hL request 0 element := by
  rw [batchStage_transition_small]
  exact batchSmallStageEmbedding_transition base hL request 0 stage
    (Nat.zero_le stage) element

theorem batchLargeStageEmbedding_extension {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ)
    (element : base.pair.large) :
    batchLargeStageEmbedding base hL request stage
        ((batchStages base hL request stage).transition.largeEmbedding element) =
      batchLargeStageEmbedding base hL request 0 element := by
  rw [batchStage_transition_large]
  exact batchLargeStageEmbedding_transition base hL request 0 stage
    (Nat.zero_le stage) element

def batchSmallLimitModel {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) : Theory.ModelType.{0, 0, 0} T where
  Carrier := BatchSmallLimit base hL request
  struc := inferInstance
  nonempty' := ⟨batchSmallStageEmbedding base hL request 0
    (Classical.choice (inferInstance : Nonempty base.pair.small))⟩
  is_model := ((batchSmallStageEmbedding base hL request 0).theory_model_iff T).mp
    base.pair.small.is_model

def batchLargeLimitModel {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) : Theory.ModelType.{0, 0, 0} T where
  Carrier := BatchLargeLimit base hL request
  struc := inferInstance
  nonempty' := ⟨batchLargeStageEmbedding base hL request 0
    (Classical.choice (inferInstance : Nonempty base.pair.large))⟩
  is_model := ((batchLargeStageEmbedding base hL request 0).theory_model_iff T).mp
    base.pair.large.is_model

def batchLimitPairEmbedding {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    batchSmallLimitModel base hL request ↪ₑ[L]
      batchLargeLimitModel base hL request :=
  batchLimitElementaryEmbedding base hL request

theorem batchSmallLimit_card_eq {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    #(batchSmallLimitModel base hL request) = ℵ₁ := by
  apply le_antisymm
  · calc
      #(batchSmallLimitModel base hL request) ≤
          #(Σ stage, (batchStages base hL request stage).state.pair.small) :=
        Cardinal.mk_quotient_le
      _ = Cardinal.sum
          (fun stage => #((batchStages base hL request stage).state.pair.small)) :=
        Cardinal.mk_sigma _
      _ = Cardinal.sum (fun _ : ℕ => ℵ₁) := by
        congr 1
        funext stage
        exact (batchStages base hL request stage).state.small_card
      _ = #ℕ * ℵ₁ := Cardinal.sum_const' ℕ ℵ₁
      _ = ℵ₁ := by
        rw [Cardinal.mk_nat, Cardinal.mul_eq_right Cardinal.aleph0_lt_aleph_one.le
          Cardinal.aleph0_lt_aleph_one.le aleph0_pos.ne']
  · calc
      ℵ₁ = #base.pair.small := base.small_card.symm
      _ ≤ #(batchSmallLimitModel base hL request) := Cardinal.mk_le_of_injective
        (batchSmallStageEmbedding base hL request 0).injective

theorem batchLargeLimit_card_eq {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    #(batchLargeLimitModel base hL request) = ℵ₁ := by
  apply le_antisymm
  · calc
      #(batchLargeLimitModel base hL request) ≤
          #(Σ stage, (batchStages base hL request stage).state.pair.large) :=
        Cardinal.mk_quotient_le
      _ = Cardinal.sum
          (fun stage => #((batchStages base hL request stage).state.pair.large)) :=
        Cardinal.mk_sigma _
      _ = Cardinal.sum (fun _ : ℕ => ℵ₁) := by
        congr 1
        funext stage
        exact (batchStages base hL request stage).state.large_card
      _ = #ℕ * ℵ₁ := Cardinal.sum_const' ℕ ℵ₁
      _ = ℵ₁ := by
        rw [Cardinal.mk_nat, Cardinal.mul_eq_right Cardinal.aleph0_lt_aleph_one.le
          Cardinal.aleph0_lt_aleph_one.le aleph0_pos.ne']
  · calc
      ℵ₁ = #base.pair.large := base.large_card.symm
      _ ≤ #(batchLargeLimitModel base hL request) := Cardinal.mk_le_of_injective
        (batchLargeStageEmbedding base hL request 0).injective

theorem batchLimitPairEmbedding_not_surjective {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    ¬Function.Surjective (batchLimitPairEmbedding base hL request) := by
  intro hsurjective
  obtain ⟨preimage, hpreimage⟩ := hsurjective
    (batchLargeStageEmbedding base hL request 0
      (outsidePoint base.pair))
  change batchLimitPairEmbedding base hL request preimage =
    batchLargeStageEmbedding base hL request 0
      (outsidePoint base.pair) at hpreimage
  obtain ⟨stage, stageElement, hstageElement⟩ := DirectLimit.exists_of preimage
  have hstageElement' :
      batchSmallStageEmbedding base hL request stage stageElement = preimage :=
    hstageElement
  have hmappedStage :
      batchLimitPairEmbedding base hL request
          (batchSmallStageEmbedding base hL request stage stageElement) =
        batchLargeStageEmbedding base hL request 0
          (outsidePoint base.pair) := by
    rw [hstageElement']
    exact hpreimage
  have hlimitEquality :
      batchLargeStageEmbedding base hL request stage
          ((batchStages base hL request stage).state.pair.embedding stageElement) =
        batchLargeStageEmbedding base hL request 0
          (outsidePoint base.pair) := by
    exact (batchLimitEmbeddingHom_stage base hL request stage stageElement).symm.trans
      hmappedStage
  have hstageEquality :
      (batchStages base hL request stage).state.pair.embedding stageElement =
        (batchStages base hL request stage).transition.largeEmbedding
          (outsidePoint base.pair) := by
    apply (batchLargeStageEmbedding base hL request stage).injective
    rw [hlimitEquality, batchLargeStageEmbedding_extension]
  obtain ⟨sourceElement, hsourceElement⟩ :=
    (batchStages base hL request stage).reflects
      (outsidePoint base.pair) stageElement hstageEquality
  exact outsidePoint_not_mem base.pair
    ⟨sourceElement, hsourceElement⟩

def batchTransportedDistinguishedData {seed : VaughtianPair T}
    {base : AlephOneMapState seed} (stage : BatchStage base) :
    Vaughtian.PairScheduling.DistinguishedData L stage.state.pair.small where
  arity := base.pair.arity
  formula := base.pair.formula
  parameters := stage.transition.smallEmbedding ∘ base.pair.parameters

theorem batchStage_distinguishedData_eq {seed : VaughtianPair T}
    {base : AlephOneMapState seed} (stage : BatchStage base) :
    Vaughtian.PairScheduling.pairDistinguishedData stage.state.pair =
      batchTransportedDistinguishedData stage := by
  apply Vaughtian.PairScheduling.DistinguishedData.eq_of_fields
  · exact stage.arity_eq
  · exact stage.formula_heq
  · exact stage.parameters_heq

def batchLimitParameters {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    Fin base.pair.arity → batchSmallLimitModel base hL request :=
  batchSmallStageEmbedding base hL request 0 ∘ base.pair.parameters

set_option backward.isDefEq.respectTransparency false in
theorem batchLimit_noNewSolutions {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large)
    (element : batchLargeLimitModel base hL request)
    (hrealize : base.pair.formula.Realize
      (Sum.elim (fun _ : Fin 1 => element)
        (batchLimitPairEmbedding base hL request ∘
          batchLimitParameters base hL request))) :
    ∃ source : batchSmallLimitModel base hL request,
      batchLimitPairEmbedding base hL request source = element := by
  obtain ⟨stage, stageElement, hstageElement⟩ := DirectLimit.exists_of element
  have hstageElement' :
      batchLargeStageEmbedding base hL request stage stageElement = element :=
    hstageElement
  let stageParameters : Fin base.pair.arity →
      (batchStages base hL request stage).state.pair.small :=
    (batchStages base hL request stage).transition.smallEmbedding ∘
      base.pair.parameters
  let stageTuple : Fin 1 ⊕ Fin base.pair.arity →
      (batchStages base hL request stage).state.pair.large :=
    Sum.elim (fun _ : Fin 1 => stageElement)
      ((batchStages base hL request stage).state.pair.embedding ∘ stageParameters)
  have htuple : batchLargeStageEmbedding base hL request stage ∘ stageTuple =
      Sum.elim (fun _ : Fin 1 => element)
        (batchLimitPairEmbedding base hL request ∘
          batchLimitParameters base hL request) := by
    funext index
    cases index with
    | inl position =>
        change batchLargeStageEmbedding base hL request stage stageElement = element
        exact hstageElement'
    | inr parameter =>
        change batchLargeStageEmbedding base hL request stage
            ((batchStages base hL request stage).state.pair.embedding
              ((batchStages base hL request stage).transition.smallEmbedding
                (base.pair.parameters parameter))) =
          batchLimitPairEmbedding base hL request
            (batchSmallStageEmbedding base hL request 0
              (base.pair.parameters parameter))
        rw [(batchStages base hL request stage).transition.commutes,
          batchLargeStageEmbedding_extension]
        exact (batchLimitEmbeddingHom_stage base hL request 0
          (base.pair.parameters parameter)).symm
  have htargetRealize : base.pair.formula.Realize
      (batchLargeStageEmbedding base hL request stage ∘ stageTuple) := by
    rw [htuple]
    exact hrealize
  have hstageRealize : base.pair.formula.Realize stageTuple :=
    ((batchLargeStageEmbedding base hL request stage).map_formula
      base.pair.formula stageTuple).mp htargetRealize
  have hstageNoNew := Vaughtian.PairScheduling.pair_noNewSolutions
    (batchStages base hL request stage).state.pair
  rw [batchStage_distinguishedData_eq] at hstageNoNew
  obtain ⟨stageSource, hstageSource⟩ :=
    hstageNoNew stageElement hstageRealize
  refine ⟨batchSmallStageEmbedding base hL request stage stageSource, ?_⟩
  have hmappedSource :
      batchLimitPairEmbedding base hL request
          (batchSmallStageEmbedding base hL request stage stageSource) =
        batchLargeStageEmbedding base hL request stage stageElement := by
    calc
      batchLimitPairEmbedding base hL request
          (batchSmallStageEmbedding base hL request stage stageSource) =
        batchLargeStageEmbedding base hL request stage
          ((batchStages base hL request stage).state.pair.embedding stageSource) :=
        batchLimitEmbeddingHom_stage base hL request stage stageSource
      _ = batchLargeStageEmbedding base hL request stage stageElement :=
        congrArg _ hstageSource
  exact hmappedSource.trans hstageElement'

theorem batchLimit_formulaSolutions_infinite {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    Infinite (FormulaSolution (batchSmallLimitModel base hL request)
      base.pair.formula (batchLimitParameters base hL request)) := by
  letI : Infinite
      (FormulaSolution base.pair.small base.pair.formula base.pair.parameters) :=
    base.pair.infinite
  let initialEmbedding : base.pair.small ↪ₑ[L]
      batchSmallLimitModel base hL request :=
    batchSmallStageEmbedding base hL request 0
  let solutionMap := Submission.ModelTheory.DefinableChain.formulaSolutionEmbedding
    initialEmbedding base.pair.formula base.pair.parameters
  exact Infinite.of_injective solutionMap solutionMap.injective

def batchLimitPair {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) : VaughtianPair T where
  small := batchSmallLimitModel base hL request
  large := batchLargeLimitModel base hL request
  embedding := batchLimitPairEmbedding base hL request
  proper := batchLimitPairEmbedding_not_surjective base hL request
  arity := base.pair.arity
  formula := base.pair.formula
  parameters := batchLimitParameters base hL request
  infinite := batchLimit_formulaSolutions_infinite base hL request
  noNewSolutions := batchLimit_noNewSolutions base hL request

def batchStageToLimitExtension {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ) :
    PairExtension (batchStages base hL request stage).state.pair
      (batchLimitPair base hL request) where
  smallEmbedding := batchSmallStageEmbedding base hL request stage
  largeEmbedding := batchLargeStageEmbedding base hL request stage
  commutes := batchLimitEmbeddingHom_stage base hL request stage

def batchLimitExtension {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    PairExtension base.pair (batchLimitPair base hL request) :=
  batchStageToLimitExtension base hL request 0

theorem batchLimitExtension_reflectsPredicate {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    (batchLimitExtension base hL request).ReflectsPredicate := by
  intro element targetElement hequal
  obtain ⟨stage, stageElement, hstageElement⟩ := DirectLimit.exists_of targetElement
  have hstageElement' :
      batchSmallStageEmbedding base hL request stage stageElement = targetElement :=
    hstageElement
  have hmappedStage :
      batchLimitPairEmbedding base hL request
          (batchSmallStageEmbedding base hL request stage stageElement) =
        batchLargeStageEmbedding base hL request 0 element := by
    rw [hstageElement']
    exact hequal
  have hlimitEquality :
      batchLargeStageEmbedding base hL request stage
          ((batchStages base hL request stage).state.pair.embedding stageElement) =
        batchLargeStageEmbedding base hL request 0 element := by
    exact (batchLimitEmbeddingHom_stage base hL request stage stageElement).symm.trans
      hmappedStage
  have hstageEquality :
      (batchStages base hL request stage).state.pair.embedding stageElement =
        (batchStages base hL request stage).transition.largeEmbedding element := by
    apply (batchLargeStageEmbedding base hL request stage).injective
    rw [hlimitEquality, batchLargeStageEmbedding_extension]
  exact (batchStages base hL request stage).reflects element stageElement hstageEquality

theorem batchStageToLimitExtension_comp_transition {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ) :
    (batchStageToLimitExtension base hL request stage).comp
        (batchStages base hL request stage).transition =
      batchLimitExtension base hL request := by
  rw [PairExtension.mk.injEq]
  constructor
  · apply ElementaryEmbedding.ext
    intro element
    exact batchSmallStageEmbedding_extension base hL request stage element
  · apply ElementaryEmbedding.ext
    intro element
    exact batchLargeStageEmbedding_extension base hL request stage element

abbrev BatchStageIndexSigma {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :=
  Σ stage, (batchStages base hL request stage).state.partialMap.index

def batchStageGraph {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    BatchStageIndexSigma base hL request →
      BatchSmallLimit base hL request × BatchLargeLimit base hL request
  | ⟨stage, index⟩ =>
      (batchSmallStageEmbedding base hL request stage
          ((batchStages base hL request stage).state.partialMap.sourceTuple index),
        batchLargeStageEmbedding base hL request stage
          ((batchStages base hL request stage).state.partialMap.targetTuple index))

abbrev BatchLimitIndex {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :=
  Set.range (batchStageGraph base hL request)

theorem batchStageGraph_source_eq_target_eq {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large)
    (first second : ℕ)
    (firstIndex : (batchStages base hL request first).state.partialMap.index)
    (secondIndex : (batchStages base hL request second).state.partialMap.index)
    (hsource :
      batchSmallStageEmbedding base hL request first
          ((batchStages base hL request first).state.partialMap.sourceTuple firstIndex) =
        batchSmallStageEmbedding base hL request second
          ((batchStages base hL request second).state.partialMap.sourceTuple secondIndex)) :
    batchLargeStageEmbedding base hL request first
        ((batchStages base hL request first).state.partialMap.targetTuple firstIndex) =
      batchLargeStageEmbedding base hL request second
        ((batchStages base hL request second).state.partialMap.targetTuple secondIndex) := by
  let common := max first second
  have hfirst : first ≤ common := le_max_left first second
  have hsecond : second ≤ common := le_max_right first second
  have hsourceCommon :
      batchSmallTransition base hL request first common hfirst
          ((batchStages base hL request first).state.partialMap.sourceTuple firstIndex) =
        batchSmallTransition base hL request second common hsecond
          ((batchStages base hL request second).state.partialMap.sourceTuple secondIndex) := by
    apply (batchSmallStageEmbedding base hL request common).injective
    rw [batchSmallStageEmbedding_transition, batchSmallStageEmbedding_transition, hsource]
  have hindexCommon :
      batchIndexTransition base hL request first common hfirst firstIndex =
        batchIndexTransition base hL request second common hsecond secondIndex := by
    apply (batchStages base hL request common).state.partialMap.source_injective
    rw [batchTransition_source_map, batchTransition_source_map, hsourceCommon]
  calc
    batchLargeStageEmbedding base hL request first
        ((batchStages base hL request first).state.partialMap.targetTuple firstIndex) =
      batchLargeStageEmbedding base hL request common
        (batchLargeTransition base hL request first common hfirst
          ((batchStages base hL request first).state.partialMap.targetTuple firstIndex)) :=
      (batchLargeStageEmbedding_transition base hL request first common hfirst _).symm
    _ = batchLargeStageEmbedding base hL request common
        ((batchStages base hL request common).state.partialMap.targetTuple
          (batchIndexTransition base hL request first common hfirst firstIndex)) := by
      rw [batchTransition_target_map]
    _ = batchLargeStageEmbedding base hL request common
        ((batchStages base hL request common).state.partialMap.targetTuple
          (batchIndexTransition base hL request second common hsecond secondIndex)) := by
      rw [hindexCommon]
    _ = batchLargeStageEmbedding base hL request common
        (batchLargeTransition base hL request second common hsecond
          ((batchStages base hL request second).state.partialMap.targetTuple secondIndex)) := by
      rw [batchTransition_target_map]
    _ = batchLargeStageEmbedding base hL request second
        ((batchStages base hL request second).state.partialMap.targetTuple secondIndex) :=
      batchLargeStageEmbedding_transition base hL request second common hsecond _

theorem batchStageGraph_target_eq_source_eq {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large)
    (first second : ℕ)
    (firstIndex : (batchStages base hL request first).state.partialMap.index)
    (secondIndex : (batchStages base hL request second).state.partialMap.index)
    (htarget :
      batchLargeStageEmbedding base hL request first
          ((batchStages base hL request first).state.partialMap.targetTuple firstIndex) =
        batchLargeStageEmbedding base hL request second
          ((batchStages base hL request second).state.partialMap.targetTuple secondIndex)) :
    batchSmallStageEmbedding base hL request first
        ((batchStages base hL request first).state.partialMap.sourceTuple firstIndex) =
      batchSmallStageEmbedding base hL request second
        ((batchStages base hL request second).state.partialMap.sourceTuple secondIndex) := by
  let common := max first second
  have hfirst : first ≤ common := le_max_left first second
  have hsecond : second ≤ common := le_max_right first second
  have htargetCommon :
      batchLargeTransition base hL request first common hfirst
          ((batchStages base hL request first).state.partialMap.targetTuple firstIndex) =
        batchLargeTransition base hL request second common hsecond
          ((batchStages base hL request second).state.partialMap.targetTuple secondIndex) := by
    apply (batchLargeStageEmbedding base hL request common).injective
    rw [batchLargeStageEmbedding_transition, batchLargeStageEmbedding_transition, htarget]
  have hindexCommon :
      batchIndexTransition base hL request first common hfirst firstIndex =
        batchIndexTransition base hL request second common hsecond secondIndex := by
    apply (batchStages base hL request common).state.partialMap.target_injective
    rw [batchTransition_target_map, batchTransition_target_map, htargetCommon]
  calc
    batchSmallStageEmbedding base hL request first
        ((batchStages base hL request first).state.partialMap.sourceTuple firstIndex) =
      batchSmallStageEmbedding base hL request common
        (batchSmallTransition base hL request first common hfirst
          ((batchStages base hL request first).state.partialMap.sourceTuple firstIndex)) :=
      (batchSmallStageEmbedding_transition base hL request first common hfirst _).symm
    _ = batchSmallStageEmbedding base hL request common
        ((batchStages base hL request common).state.partialMap.sourceTuple
          (batchIndexTransition base hL request first common hfirst firstIndex)) := by
      rw [batchTransition_source_map]
    _ = batchSmallStageEmbedding base hL request common
        ((batchStages base hL request common).state.partialMap.sourceTuple
          (batchIndexTransition base hL request second common hsecond secondIndex)) := by
      rw [hindexCommon]
    _ = batchSmallStageEmbedding base hL request common
        (batchSmallTransition base hL request second common hsecond
          ((batchStages base hL request second).state.partialMap.sourceTuple secondIndex)) := by
      rw [batchTransition_source_map]
    _ = batchSmallStageEmbedding base hL request second
        ((batchStages base hL request second).state.partialMap.sourceTuple secondIndex) :=
      batchSmallStageEmbedding_transition base hL request second common hsecond _

def batchIndexToLimit {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ)
    (index : (batchStages base hL request stage).state.partialMap.index) :
    BatchLimitIndex base hL request :=
  ⟨batchStageGraph base hL request ⟨stage, index⟩, ⟨⟨stage, index⟩, rfl⟩⟩

def batchLimitSourceTuple {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    BatchLimitIndex base hL request → BatchSmallLimit base hL request :=
  fun index => index.1.1

def batchLimitTargetTuple {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    BatchLimitIndex base hL request → BatchLargeLimit base hL request :=
  fun index => index.1.2

@[simp]
theorem batchLimitSourceTuple_stage {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ)
    (index : (batchStages base hL request stage).state.partialMap.index) :
    batchLimitSourceTuple base hL request (batchIndexToLimit base hL request stage index) =
      batchSmallStageEmbedding base hL request stage
        ((batchStages base hL request stage).state.partialMap.sourceTuple index) := rfl

@[simp]
theorem batchLimitTargetTuple_stage {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ)
    (index : (batchStages base hL request stage).state.partialMap.index) :
    batchLimitTargetTuple base hL request (batchIndexToLimit base hL request stage index) =
      batchLargeStageEmbedding base hL request stage
        ((batchStages base hL request stage).state.partialMap.targetTuple index) := rfl

theorem batchLimitSourceTuple_injective {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    Function.Injective (batchLimitSourceTuple base hL request) := by
  intro left right hequal
  obtain ⟨⟨first, firstIndex⟩, hleft⟩ := left.2
  obtain ⟨⟨second, secondIndex⟩, hright⟩ := right.2
  have hleftSource :
      batchSmallStageEmbedding base hL request first
          ((batchStages base hL request first).state.partialMap.sourceTuple firstIndex) =
        batchLimitSourceTuple base hL request left := by
    simpa [batchStageGraph, batchLimitSourceTuple] using congrArg Prod.fst hleft
  have hrightSource :
      batchSmallStageEmbedding base hL request second
          ((batchStages base hL request second).state.partialMap.sourceTuple secondIndex) =
        batchLimitSourceTuple base hL request right := by
    simpa [batchStageGraph, batchLimitSourceTuple] using congrArg Prod.fst hright
  have hleftTarget :
      batchLargeStageEmbedding base hL request first
          ((batchStages base hL request first).state.partialMap.targetTuple firstIndex) =
        left.1.2 := by
    simpa [batchStageGraph] using congrArg Prod.snd hleft
  have hrightTarget :
      batchLargeStageEmbedding base hL request second
          ((batchStages base hL request second).state.partialMap.targetTuple secondIndex) =
        right.1.2 := by
    simpa [batchStageGraph] using congrArg Prod.snd hright
  apply Subtype.ext
  apply Prod.ext
  · exact hequal
  · have hsourceStage :
        batchSmallStageEmbedding base hL request first
            ((batchStages base hL request first).state.partialMap.sourceTuple firstIndex) =
          batchSmallStageEmbedding base hL request second
            ((batchStages base hL request second).state.partialMap.sourceTuple secondIndex) := by
      calc
        batchSmallStageEmbedding base hL request first
            ((batchStages base hL request first).state.partialMap.sourceTuple firstIndex) =
          batchLimitSourceTuple base hL request left := hleftSource
        _ = batchLimitSourceTuple base hL request right := hequal
        _ = batchSmallStageEmbedding base hL request second
            ((batchStages base hL request second).state.partialMap.sourceTuple secondIndex) :=
          hrightSource.symm
    have htargetStage := batchStageGraph_source_eq_target_eq base hL request
      first second firstIndex secondIndex hsourceStage
    calc
      left.1.2 = batchLargeStageEmbedding base hL request first
          ((batchStages base hL request first).state.partialMap.targetTuple firstIndex) :=
        hleftTarget.symm
      _ = batchLargeStageEmbedding base hL request second
          ((batchStages base hL request second).state.partialMap.targetTuple secondIndex) :=
        htargetStage
      _ = right.1.2 := hrightTarget

theorem batchLimitTargetTuple_injective {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    Function.Injective (batchLimitTargetTuple base hL request) := by
  intro left right hequal
  obtain ⟨⟨first, firstIndex⟩, hleft⟩ := left.2
  obtain ⟨⟨second, secondIndex⟩, hright⟩ := right.2
  have hleftSource :
      batchSmallStageEmbedding base hL request first
          ((batchStages base hL request first).state.partialMap.sourceTuple firstIndex) =
        left.1.1 := by
    simpa [batchStageGraph] using congrArg Prod.fst hleft
  have hrightSource :
      batchSmallStageEmbedding base hL request second
          ((batchStages base hL request second).state.partialMap.sourceTuple secondIndex) =
        right.1.1 := by
    simpa [batchStageGraph] using congrArg Prod.fst hright
  have hleftTarget :
      batchLargeStageEmbedding base hL request first
          ((batchStages base hL request first).state.partialMap.targetTuple firstIndex) =
        batchLimitTargetTuple base hL request left := by
    simpa [batchStageGraph, batchLimitTargetTuple] using congrArg Prod.snd hleft
  have hrightTarget :
      batchLargeStageEmbedding base hL request second
          ((batchStages base hL request second).state.partialMap.targetTuple secondIndex) =
        batchLimitTargetTuple base hL request right := by
    simpa [batchStageGraph, batchLimitTargetTuple] using congrArg Prod.snd hright
  apply Subtype.ext
  apply Prod.ext
  · have htargetStage :
        batchLargeStageEmbedding base hL request first
            ((batchStages base hL request first).state.partialMap.targetTuple firstIndex) =
          batchLargeStageEmbedding base hL request second
            ((batchStages base hL request second).state.partialMap.targetTuple secondIndex) := by
      calc
        batchLargeStageEmbedding base hL request first
            ((batchStages base hL request first).state.partialMap.targetTuple firstIndex) =
          batchLimitTargetTuple base hL request left := hleftTarget
        _ = batchLimitTargetTuple base hL request right := hequal
        _ = batchLargeStageEmbedding base hL request second
            ((batchStages base hL request second).state.partialMap.targetTuple secondIndex) :=
          hrightTarget.symm
    have hsourceStage := batchStageGraph_target_eq_source_eq base hL request
      first second firstIndex secondIndex htargetStage
    calc
      left.1.1 = batchSmallStageEmbedding base hL request first
          ((batchStages base hL request first).state.partialMap.sourceTuple firstIndex) :=
        hleftSource.symm
      _ = batchSmallStageEmbedding base hL request second
          ((batchStages base hL request second).state.partialMap.sourceTuple secondIndex) :=
        hsourceStage
      _ = right.1.1 := hrightSource
  · exact hequal

theorem batchLimitIndex_countable {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    #(BatchLimitIndex base hL request) ≤ ℵ₀ := by
  calc
    #(BatchLimitIndex base hL request) ≤ #(BatchStageIndexSigma base hL request) :=
      Cardinal.mk_range_le
    _ = Cardinal.sum
        (fun stage => #((batchStages base hL request stage).state.partialMap.index)) :=
      Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : ℕ => ℵ₀) :=
      Cardinal.sum_le_sum _ _ fun stage =>
        (batchStages base hL request stage).state.partialMap.index_countable
    _ = #ℕ * ℵ₀ := Cardinal.sum_const' ℕ ℵ₀
    _ = ℵ₀ := by
      rw [Cardinal.mk_nat, Cardinal.mul_eq_right le_rfl le_rfl aleph0_pos.ne']

noncomputable def batchLimitRepresentative {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large)
    (index : BatchLimitIndex base hL request) :
    BatchStageIndexSigma base hL request :=
  Classical.choose index.2

theorem batchLimitRepresentative_spec {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large)
    (index : BatchLimitIndex base hL request) :
    batchStageGraph base hL request
        (batchLimitRepresentative base hL request index) = index.1 :=
  Classical.choose_spec index.2

instance batchSmallLimitNonempty {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    Nonempty (BatchSmallLimit base hL request) :=
  ⟨batchSmallStageEmbedding base hL request 0
    (Classical.choice (inferInstance : Nonempty base.pair.small))⟩

instance batchLargeLimitNonempty {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    Nonempty (BatchLargeLimit base hL request) :=
  ⟨batchLargeStageEmbedding base hL request 0
    (Classical.choice (inferInstance : Nonempty base.pair.large))⟩

instance batchSmallLimitIsModel {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    BatchSmallLimit base hL request ⊨ T :=
  ((batchSmallStageEmbedding base hL request 0).theory_model_iff T).mp
    base.pair.small.is_model

instance batchLargeLimitIsModel {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    BatchLargeLimit base hL request ⊨ T :=
  ((batchLargeStageEmbedding base hL request 0).theory_model_iff T).mp
    base.pair.large.is_model

theorem batchLimit_formula_realize_iff {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large)
    (formula : L.Formula (BatchLimitIndex base hL request)) :
    formula.Realize (batchLimitSourceTuple base hL request) ↔
      formula.Realize (batchLimitTargetTuple base hL request) := by
  classical
  let common : ℕ := formula.freeVarFinset.sup fun index =>
    (batchLimitRepresentative base hL request index).1
  have representative_le (index : formula.freeVarFinset) :
      (batchLimitRepresentative base hL request index.1).1 ≤ common := by
    change (batchLimitRepresentative base hL request index.1).1 ≤
      formula.freeVarFinset.sup fun index =>
        (batchLimitRepresentative base hL request index).1
    exact Finset.le_sup
      (f := fun index => (batchLimitRepresentative base hL request index).1) index.2
  let commonIndex : formula.freeVarFinset →
      (batchStages base hL request common).state.partialMap.index := fun index =>
    batchIndexTransition base hL request
      (batchLimitRepresentative base hL request index.1).1 common
      (representative_le index)
      (batchLimitRepresentative base hL request index.1).2
  have hsourceTuple :
      batchLimitSourceTuple base hL request ∘
          (fun index : formula.freeVarFinset => index.1) =
        batchSmallStageEmbedding base hL request common ∘
          ((batchStages base hL request common).state.partialMap.sourceTuple ∘
            commonIndex) := by
    funext index
    let representative := batchLimitRepresentative base hL request index.1
    have hrepresentative := batchLimitRepresentative_spec base hL request index.1
    have hsourceRepresentative :
        batchSmallStageEmbedding base hL request representative.1
            ((batchStages base hL request representative.1).state.partialMap.sourceTuple
              representative.2) =
          batchLimitSourceTuple base hL request index.1 := by
      simpa [representative, batchStageGraph, batchLimitSourceTuple] using
        congrArg Prod.fst hrepresentative
    change batchLimitSourceTuple base hL request index.1 =
      batchSmallStageEmbedding base hL request common
        ((batchStages base hL request common).state.partialMap.sourceTuple
          (commonIndex index))
    calc
      batchLimitSourceTuple base hL request index.1 =
          batchSmallStageEmbedding base hL request representative.1
            ((batchStages base hL request representative.1).state.partialMap.sourceTuple
              representative.2) := hsourceRepresentative.symm
      _ = batchSmallStageEmbedding base hL request common
          (batchSmallTransition base hL request representative.1 common
            (representative_le index)
            ((batchStages base hL request representative.1).state.partialMap.sourceTuple
              representative.2)) :=
        (batchSmallStageEmbedding_transition base hL request representative.1 common
          (representative_le index) _).symm
      _ = batchSmallStageEmbedding base hL request common
          ((batchStages base hL request common).state.partialMap.sourceTuple
            (commonIndex index)) := by
        rw [batchTransition_source_map]
  have htargetTuple :
      batchLimitTargetTuple base hL request ∘
          (fun index : formula.freeVarFinset => index.1) =
        batchLargeStageEmbedding base hL request common ∘
          ((batchStages base hL request common).state.partialMap.targetTuple ∘
            commonIndex) := by
    funext index
    let representative := batchLimitRepresentative base hL request index.1
    have hrepresentative := batchLimitRepresentative_spec base hL request index.1
    have htargetRepresentative :
        batchLargeStageEmbedding base hL request representative.1
            ((batchStages base hL request representative.1).state.partialMap.targetTuple
              representative.2) =
          batchLimitTargetTuple base hL request index.1 := by
      simpa [representative, batchStageGraph, batchLimitTargetTuple] using
        congrArg Prod.snd hrepresentative
    change batchLimitTargetTuple base hL request index.1 =
      batchLargeStageEmbedding base hL request common
        ((batchStages base hL request common).state.partialMap.targetTuple
          (commonIndex index))
    calc
      batchLimitTargetTuple base hL request index.1 =
          batchLargeStageEmbedding base hL request representative.1
            ((batchStages base hL request representative.1).state.partialMap.targetTuple
              representative.2) := htargetRepresentative.symm
      _ = batchLargeStageEmbedding base hL request common
          (batchLargeTransition base hL request representative.1 common
            (representative_le index)
            ((batchStages base hL request representative.1).state.partialMap.targetTuple
              representative.2)) :=
        (batchLargeStageEmbedding_transition base hL request representative.1 common
          (representative_le index) _).symm
      _ = batchLargeStageEmbedding base hL request common
          ((batchStages base hL request common).state.partialMap.targetTuple
            (commonIndex index)) := by
        rw [batchTransition_target_map]
  have hstageType :
      T.typeOf
          ((batchStages base hL request common).state.partialMap.sourceTuple ∘
            commonIndex) =
        T.typeOf
          ((batchStages base hL request common).state.partialMap.targetTuple ∘
            commonIndex) :=
    Vaughtian.PairBackAndForth.typeOf_comp_eq
      (batchStages base hL request common).state.partialMap.type_eq commonIndex
  let smallEmbedding : (batchStages base hL request common).state.pair.small ↪ₑ[L]
      batchSmallLimitModel base hL request :=
    batchSmallStageEmbedding base hL request common
  let largeEmbedding : (batchStages base hL request common).state.pair.large ↪ₑ[L]
      batchLargeLimitModel base hL request :=
    batchLargeStageEmbedding base hL request common
  have hsourceTupleModel :
      batchLimitSourceTuple base hL request ∘
          (fun index : formula.freeVarFinset => index.1) =
        smallEmbedding ∘
          ((batchStages base hL request common).state.partialMap.sourceTuple ∘
            commonIndex) := by
    funext index
    exact congrFun hsourceTuple index
  have htargetTupleModel :
      batchLimitTargetTuple base hL request ∘
          (fun index : formula.freeVarFinset => index.1) =
        largeEmbedding ∘
          ((batchStages base hL request common).state.partialMap.targetTuple ∘
            commonIndex) := by
    funext index
    exact congrFun htargetTuple index
  have hmappedType :
      T.typeOf
          (smallEmbedding ∘
            (batchStages base hL request common).state.partialMap.sourceTuple ∘
              commonIndex) =
        T.typeOf
          (largeEmbedding ∘
            (batchStages base hL request common).state.partialMap.targetTuple ∘
              commonIndex) := by
    calc
      T.typeOf
          (smallEmbedding ∘
            (batchStages base hL request common).state.partialMap.sourceTuple ∘
              commonIndex) =
        T.typeOf
          ((batchStages base hL request common).state.partialMap.sourceTuple ∘
            commonIndex) :=
        by
          simpa only [Function.comp_assoc] using
            (typeOf_elementaryEmbedding
              smallEmbedding
              ((batchStages base hL request common).state.partialMap.sourceTuple ∘
                commonIndex))
      _ = T.typeOf
          ((batchStages base hL request common).state.partialMap.targetTuple ∘
            commonIndex) := hstageType
      _ = T.typeOf
          (largeEmbedding ∘
            (batchStages base hL request common).state.partialMap.targetTuple ∘
              commonIndex) :=
        by
          simpa only [Function.comp_assoc] using
            (typeOf_elementaryEmbedding
              largeEmbedding
              ((batchStages base hL request common).state.partialMap.targetTuple ∘
                commonIndex)).symm
  let restrictedFormula : L.Formula formula.freeVarFinset :=
    formula.restrictFreeVar id
  have hfinite := Vaughtian.PairBackAndForth.realize_iff_of_typeOf_eq
    (T := T) hmappedType restrictedFormula
  rw [← hsourceTupleModel, ← htargetTupleModel] at hfinite
  have hsourceRestrict :
      restrictedFormula.Realize
          (batchLimitSourceTuple base hL request ∘
            (fun index : formula.freeVarFinset => index.1)) ↔
        formula.Realize (batchLimitSourceTuple base hL request) := by
    simpa [restrictedFormula, Formula.Realize] using
      (BoundedFormula.realize_restrictFreeVar
        (φ := formula) (f := id)
        (v := batchLimitSourceTuple base hL request ∘
          (fun index : formula.freeVarFinset => index.1))
        (xs := default)
        (batchLimitSourceTuple base hL request) (by intro index; rfl))
  have htargetRestrict :
      restrictedFormula.Realize
          (batchLimitTargetTuple base hL request ∘
            (fun index : formula.freeVarFinset => index.1)) ↔
        formula.Realize (batchLimitTargetTuple base hL request) := by
    simpa [restrictedFormula, Formula.Realize] using
      (BoundedFormula.realize_restrictFreeVar
        (φ := formula) (f := id)
        (v := batchLimitTargetTuple base hL request ∘
          (fun index : formula.freeVarFinset => index.1))
        (xs := default)
        (batchLimitTargetTuple base hL request) (by intro index; rfl))
  exact hsourceRestrict.symm.trans (hfinite.trans htargetRestrict)

theorem batchLimit_type_eq {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    T.typeOf (batchLimitSourceTuple base hL request) =
      T.typeOf (batchLimitTargetTuple base hL request) := by
  letI : Nonempty (BatchSmallLimit base hL request) :=
    ⟨batchSmallStageEmbedding base hL request 0
      (Classical.choice (inferInstance : Nonempty base.pair.small))⟩
  letI : Nonempty (BatchLargeLimit base hL request) :=
    ⟨batchLargeStageEmbedding base hL request 0
      (Classical.choice (inferInstance : Nonempty base.pair.large))⟩
  apply SetLike.ext
  intro sentence
  have hrealize := batchLimit_formula_realize_iff base hL request
    (Formula.equivSentence.symm sentence)
  rw [← Formula.equivSentence.apply_symm_apply sentence]
  simpa only [Theory.CompleteType.formula_mem_typeOf] using hrealize

def batchLimitPartialMap {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    CountablePartialElementaryMap (batchLimitPair base hL request).small
      (batchLimitPair base hL request).large where
  index := BatchLimitIndex base hL request
  index_countable := batchLimitIndex_countable base hL request
  sourceTuple := batchLimitSourceTuple base hL request
  targetTuple := batchLimitTargetTuple base hL request
  source_injective := batchLimitSourceTuple_injective base hL request
  target_injective := batchLimitTargetTuple_injective base hL request
  type_eq := batchLimit_type_eq base hL request

@[simp]
theorem batchLimitPartialMap_source_stage {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ)
    (index : (batchStages base hL request stage).state.partialMap.index) :
    (batchLimitPartialMap base hL request).sourceTuple
        (batchIndexToLimit base hL request stage index) =
      batchSmallStageEmbedding base hL request stage
        ((batchStages base hL request stage).state.partialMap.sourceTuple index) := rfl

@[simp]
theorem batchLimitPartialMap_target_stage {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ)
    (index : (batchStages base hL request stage).state.partialMap.index) :
    (batchLimitPartialMap base hL request).targetTuple
        (batchIndexToLimit base hL request stage index) =
      batchLargeStageEmbedding base hL request stage
        ((batchStages base hL request stage).state.partialMap.targetTuple index) := rfl

theorem batchIndexToLimit_injective {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (stage : ℕ) :
    Function.Injective (batchIndexToLimit base hL request stage) := by
  intro left right hequal
  apply (batchStages base hL request stage).state.partialMap.source_injective
  apply (batchSmallStageEmbedding base hL request stage).injective
  rw [← batchLimitPartialMap_source_stage base hL request stage left,
    ← batchLimitPartialMap_source_stage base hL request stage right, hequal]

def closeBatch {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) : AlephOneMapState seed where
  pair := batchLimitPair base hL request
  extension := (batchLimitExtension base hL request).comp base.extension
  reflects := (batchLimitExtension_reflectsPredicate base hL request).comp base.reflects
  small_card := batchSmallLimit_card_eq base hL request
  large_card := batchLargeLimit_card_eq base hL request
  arity_eq := base.arity_eq
  formula_heq := base.formula_heq
  parameters_heq :=
    Vaughtian.PairScheduling.elementaryEmbedding_comp_heq
      (batchLimitExtension base hL request).smallEmbedding
      (congrArg Fin base.arity_eq) base.parameters_heq
  partialMap := batchLimitPartialMap base hL request

def closeBatchOldIndex {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    base.partialMap.index → (closeBatch base hL request).partialMap.index :=
  batchIndexToLimit base hL request 0

theorem closeBatchOldIndex_injective {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) :
    Function.Injective (closeBatchOldIndex base hL request) :=
  batchIndexToLimit_injective base hL request 0

@[simp]
theorem closeBatch_source_old {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (index : base.partialMap.index) :
    (closeBatch base hL request).partialMap.sourceTuple
        (closeBatchOldIndex base hL request index) =
      (batchLimitExtension base hL request).smallEmbedding
        (base.partialMap.sourceTuple index) := rfl

@[simp]
theorem closeBatch_target_old {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) (index : base.partialMap.index) :
    (closeBatch base hL request).partialMap.targetTuple
        (closeBatchOldIndex base hL request index) =
      (batchLimitExtension base hL request).largeEmbedding
        (base.partialMap.targetTuple index) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem closeBatch_covers_source {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large)
    (code : DiagonalBatchCode batch) (element : base.pair.small)
    (hrequest : request code = .inl element) :
    ∃ index : (closeBatch base hL request).partialMap.index,
      (closeBatch base hL request).partialMap.sourceTuple index =
        (batchLimitExtension base hL request).smallEmbedding element := by
  obtain ⟨stage, index, hindex⟩ :=
    batch_request_source_covered base hL request code element hrequest
  refine ⟨batchIndexToLimit base hL request stage index, ?_⟩
  calc
    (closeBatch base hL request).partialMap.sourceTuple
        (batchIndexToLimit base hL request stage index) =
      (batchStageToLimitExtension base hL request stage).smallEmbedding
        ((batchStages base hL request stage).state.partialMap.sourceTuple index) := rfl
    _ = (batchStageToLimitExtension base hL request stage).smallEmbedding
        ((batchStages base hL request stage).transition.smallEmbedding element) :=
      congrArg _ hindex
    _ = (batchLimitExtension base hL request).smallEmbedding element := by
      exact congrArg
        (fun extension : PairExtension base.pair (batchLimitPair base hL request) =>
          extension.smallEmbedding element)
        (batchStageToLimitExtension_comp_transition base hL request stage)

set_option backward.isDefEq.respectTransparency false in
theorem closeBatch_covers_target {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    {batch : AlephOneIndex}
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large)
    (code : DiagonalBatchCode batch) (element : base.pair.large)
    (hrequest : request code = .inr element) :
    ∃ index : (closeBatch base hL request).partialMap.index,
      (closeBatch base hL request).partialMap.targetTuple index =
        (batchLimitExtension base hL request).largeEmbedding element := by
  obtain ⟨stage, index, hindex⟩ :=
    batch_request_target_covered base hL request code element hrequest
  refine ⟨batchIndexToLimit base hL request stage index, ?_⟩
  calc
    (closeBatch base hL request).partialMap.targetTuple
        (batchIndexToLimit base hL request stage index) =
      (batchStageToLimitExtension base hL request stage).largeEmbedding
        ((batchStages base hL request stage).state.partialMap.targetTuple index) := rfl
    _ = (batchStageToLimitExtension base hL request stage).largeEmbedding
        ((batchStages base hL request stage).transition.largeEmbedding element) :=
      congrArg _ hindex
    _ = (batchLimitExtension base hL request).largeEmbedding element := by
      exact congrArg
        (fun extension : PairExtension base.pair (batchLimitPair base hL request) =>
          extension.largeEmbedding element)
        (batchStageToLimitExtension_comp_transition base hL request stage)

structure BatchClosureResult {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (batch : AlephOneIndex)
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) where
  state : AlephOneMapState seed
  transition : PairExtension base.pair state.pair
  reflects : transition.ReflectsPredicate
  oldIndex : base.partialMap.index → state.partialMap.index
  oldIndex_injective : Function.Injective oldIndex
  source_old : ∀ index,
    state.partialMap.sourceTuple (oldIndex index) =
      transition.smallEmbedding (base.partialMap.sourceTuple index)
  target_old : ∀ index,
    state.partialMap.targetTuple (oldIndex index) =
      transition.largeEmbedding (base.partialMap.targetTuple index)
  covers : ∀ code : DiagonalBatchCode batch,
    match request code with
    | .inl element => ∃ index : state.partialMap.index,
        state.partialMap.sourceTuple index = transition.smallEmbedding element
    | .inr element => ∃ index : state.partialMap.index,
        state.partialMap.targetTuple index = transition.largeEmbedding element

def closeDiagonalBatch {seed : VaughtianPair T}
    (base : AlephOneMapState seed) (hL : L.card ≤ ℵ₀)
    (batch : AlephOneIndex)
    (request : DiagonalBatchCode batch →
      Sum base.pair.small base.pair.large) : BatchClosureResult base batch request where
  state := closeBatch base hL request
  transition := batchLimitExtension base hL request
  reflects := batchLimitExtension_reflectsPredicate base hL request
  oldIndex := closeBatchOldIndex base hL request
  oldIndex_injective := closeBatchOldIndex_injective base hL request
  source_old := closeBatch_source_old base hL request
  target_old := closeBatch_target_old base hL request
  covers := by
    intro code
    cases hrequest : request code with
    | inl element =>
        convert closeBatch_covers_source base hL request code element hrequest using 1
        funext index
        apply propext
        rfl
    | inr element =>
        convert closeBatch_covers_target base hL request code element hrequest using 1
        funext index
        apply propext
        rfl

def AlephOneMapSystem.closeScheduledBatch {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (hL : L.card ≤ ℵ₀)
    (stage : AlephOneIndex) :
    BatchClosureResult (system.state stage) stage (system.batchRequest stage) :=
  closeDiagonalBatch (system.state stage) hL stage (system.batchRequest stage)

end

end Submission.ModelTheory.Lachlan.AlephOneClosure
