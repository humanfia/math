import Submission.LachlanBatchClosure

namespace Submission.ModelTheory.Lachlan.AlephOneClosure

open Cardinal FirstOrder FirstOrder.Language Vaughtian
open AlephOneBackAndForth
open Vaughtian.TwoCardinal

noncomputable section

variable {L : Language.{0, 0}} {T : L.Theory}

structure PredecessorPrefix (seed : VaughtianPair T) (bound : AlephOneIndex) where
  state : Set.Iio bound → AlephOneMapState seed
  anchor : Set.Iio bound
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
  cumulative_small : ∀ first last (hfirstLast : first ≤ last) element,
    (state last).extension.smallEmbedding element =
      (transition first last hfirstLast).smallEmbedding
        ((state first).extension.smallEmbedding element)
  cumulative_large : ∀ first last (hfirstLast : first ≤ last) element,
    (state last).extension.largeEmbedding element =
      (transition first last hfirstLast).largeEmbedding
        ((state first).extension.largeEmbedding element)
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

theorem PredecessorPrefix.indexMap_injective {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)] (family : PredecessorPrefix seed bound)
    {first last : Set.Iio bound} (hfirstLast : first ≤ last) :
    Function.Injective (family.indexMap first last hfirstLast) := by
  intro left right hequal
  apply (family.state first).partialMap.source_injective
  apply (family.transition first last hfirstLast).smallEmbedding.injective
  rw [← family.source_map first last hfirstLast left,
    ← family.source_map first last hfirstLast right, hequal]

def PredecessorPrefix.smallSystem {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)] (family : PredecessorPrefix seed bound) :
    ElementarySystem (T := T) (Set.Iio bound) where
  model stage := (family.state stage).pair.small
  transition first last hfirstLast :=
    (family.transition first last hfirstLast).smallEmbedding
  map_self := family.transition_self_small
  map_map := family.transition_comp_small

def PredecessorPrefix.largeSystem {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)] (family : PredecessorPrefix seed bound) :
    ElementarySystem (T := T) (Set.Iio bound) where
  model stage := (family.state stage).pair.large
  transition first last hfirstLast :=
    (family.transition first last hfirstLast).largeEmbedding
  map_self := family.transition_self_large
  map_map := family.transition_comp_large

instance predecessorSmallDirectedSystem {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)] (family : PredecessorPrefix seed bound) :
    DirectedSystem (fun stage => (family.state stage).pair.small)
      (fun first last hfirstLast => family.smallSystem.systemMap first last hfirstLast) :=
  family.smallSystem.directedSystem

instance predecessorLargeDirectedSystem {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)] (family : PredecessorPrefix seed bound) :
    DirectedSystem (fun stage => (family.state stage).pair.large)
      (fun first last hfirstLast => family.largeSystem.systemMap first last hfirstLast) :=
  family.largeSystem.directedSystem

abbrev PredecessorSmallLimit {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)] (family : PredecessorPrefix seed bound) :=
  family.smallSystem.Limit

abbrev PredecessorLargeLimit {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)] (family : PredecessorPrefix seed bound) :=
  family.largeSystem.Limit

def predecessorSmallStageEmbedding {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)] (family : PredecessorPrefix seed bound)
    (stage : Set.Iio bound) :
    (family.state stage).pair.small ↪ₑ[L] PredecessorSmallLimit family :=
  by
    letI : Nonempty (Set.Iio bound) := ⟨family.anchor⟩
    exact family.smallSystem.limitEmbedding stage

def predecessorLargeStageEmbedding {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)] (family : PredecessorPrefix seed bound)
    (stage : Set.Iio bound) :
    (family.state stage).pair.large ↪ₑ[L] PredecessorLargeLimit family :=
  by
    letI : Nonempty (Set.Iio bound) := ⟨family.anchor⟩
    exact family.largeSystem.limitEmbedding stage

theorem predecessorSmallStageEmbedding_transition {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)] (family : PredecessorPrefix seed bound)
    {first last : Set.Iio bound} (hfirstLast : first ≤ last)
    (element : (family.state first).pair.small) :
    predecessorSmallStageEmbedding family last
        ((family.transition first last hfirstLast).smallEmbedding element) =
      predecessorSmallStageEmbedding family first element :=
  by
    letI : Nonempty (Set.Iio bound) := ⟨family.anchor⟩
    exact family.smallSystem.limitEmbedding_transition hfirstLast element

theorem predecessorLargeStageEmbedding_transition {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)] (family : PredecessorPrefix seed bound)
    {first last : Set.Iio bound} (hfirstLast : first ≤ last)
    (element : (family.state first).pair.large) :
    predecessorLargeStageEmbedding family last
        ((family.transition first last hfirstLast).largeEmbedding element) =
      predecessorLargeStageEmbedding family first element :=
  by
    letI : Nonempty (Set.Iio bound) := ⟨family.anchor⟩
    exact family.largeSystem.limitEmbedding_transition hfirstLast element

def predecessorStageToLargeLimit {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)] (family : PredecessorPrefix seed bound)
    (stage : Set.Iio bound) :
    (family.state stage).pair.small ↪[L] PredecessorLargeLimit family :=
  (predecessorLargeStageEmbedding family stage).toEmbedding.comp
    (family.state stage).pair.embedding.toEmbedding

theorem predecessorStageToLargeLimit_compatible {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)] (family : PredecessorPrefix seed bound)
    {first last : Set.Iio bound} (hfirstLast : first ≤ last)
    (element : (family.state first).pair.small) :
    predecessorStageToLargeLimit family last
        (family.smallSystem.systemMap first last hfirstLast element) =
      predecessorStageToLargeLimit family first element := by
  change predecessorLargeStageEmbedding family last
      ((family.state last).pair.embedding
        ((family.transition first last hfirstLast).smallEmbedding element)) =
    predecessorLargeStageEmbedding family first
      ((family.state first).pair.embedding element)
  rw [(family.transition first last hfirstLast).commutes]
  exact predecessorLargeStageEmbedding_transition family hfirstLast _

def predecessorLimitEmbeddingHom {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)] (family : PredecessorPrefix seed bound) :
    PredecessorSmallLimit family ↪[L] PredecessorLargeLimit family :=
  by
    letI : Nonempty (Set.Iio bound) := ⟨family.anchor⟩
    exact FirstOrder.Language.DirectLimit.lift L (Set.Iio bound)
      (fun stage => (family.state stage).pair.small)
      family.smallSystem.systemMap (predecessorStageToLargeLimit family)
      (fun _ _ h => predecessorStageToLargeLimit_compatible family h)

@[simp]
theorem predecessorLimitEmbeddingHom_stage {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)] (family : PredecessorPrefix seed bound)
    (stage : Set.Iio bound) (element : (family.state stage).pair.small) :
    predecessorLimitEmbeddingHom family
        (predecessorSmallStageEmbedding family stage element) =
      predecessorLargeStageEmbedding family stage
        ((family.state stage).pair.embedding element) := by
  letI : Nonempty (Set.Iio bound) := ⟨family.anchor⟩
  exact FirstOrder.Language.DirectLimit.lift_of
    (predecessorStageToLargeLimit family)
    (fun _ _ h => predecessorStageToLargeLimit_compatible family h) element

def predecessorLimitElementaryEmbedding {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)] (family : PredecessorPrefix seed bound) :
    PredecessorSmallLimit family ↪ₑ[L] PredecessorLargeLimit family where
  toFun := predecessorLimitEmbeddingHom family
  map_formula' arity formula tuple := by
    letI : Nonempty (Set.Iio bound) := ⟨family.anchor⟩
    obtain ⟨stage, stageTuple, htuple⟩ :=
      DirectLimit.exists_quotient_mk'_sigma_mk'_eq
        (fun stage => (family.state stage).pair.small)
        family.smallSystem.systemMap tuple
    rw [htuple]
    change formula.Realize
        (predecessorLimitEmbeddingHom family ∘
          predecessorSmallStageEmbedding family stage ∘ stageTuple) ↔
      formula.Realize (predecessorSmallStageEmbedding family stage ∘ stageTuple)
    have hmappedTuple :
        predecessorLimitEmbeddingHom family ∘
            predecessorSmallStageEmbedding family stage ∘ stageTuple =
          predecessorLargeStageEmbedding family stage ∘
            (family.state stage).pair.embedding ∘ stageTuple := by
      funext index
      exact predecessorLimitEmbeddingHom_stage family stage (stageTuple index)
    rw [hmappedTuple]
    have hlargeFormula := (predecessorLargeStageEmbedding family stage).map_formula
      formula ((family.state stage).pair.embedding ∘ stageTuple)
    have hpairFormula :=
      (family.state stage).pair.embedding.map_formula formula stageTuple
    have hsmallFormula := (predecessorSmallStageEmbedding family stage).map_formula
      formula stageTuple
    exact hlargeFormula.trans (hpairFormula.trans hsmallFormula.symm)

def predecessorSmallLimitModel {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)] (family : PredecessorPrefix seed bound) :
    Theory.ModelType.{0, 0, 0} T := by
  letI : Nonempty (Set.Iio bound) := ⟨family.anchor⟩
  exact family.smallSystem.limitModel

def predecessorLargeLimitModel {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)] (family : PredecessorPrefix seed bound) :
    Theory.ModelType.{0, 0, 0} T := by
  letI : Nonempty (Set.Iio bound) := ⟨family.anchor⟩
  exact family.largeSystem.limitModel

def predecessorLimitPairEmbedding {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)] (family : PredecessorPrefix seed bound) :
    predecessorSmallLimitModel family ↪ₑ[L] predecessorLargeLimitModel family :=
  predecessorLimitElementaryEmbedding family

theorem predecessorSmallStageEmbedding_extension {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) (stage : Set.Iio bound)
    (element : seed.small) :
    predecessorSmallStageEmbedding family stage
        ((family.state stage).extension.smallEmbedding element) =
      predecessorSmallStageEmbedding family family.anchor
        ((family.state family.anchor).extension.smallEmbedding element) := by
  let common := max stage family.anchor
  have hstage : stage ≤ common := le_max_left stage family.anchor
  have hanchor : family.anchor ≤ common := le_max_right stage family.anchor
  calc
    predecessorSmallStageEmbedding family stage
        ((family.state stage).extension.smallEmbedding element) =
      predecessorSmallStageEmbedding family common
        ((family.transition stage common hstage).smallEmbedding
          ((family.state stage).extension.smallEmbedding element)) :=
      (predecessorSmallStageEmbedding_transition family hstage _).symm
    _ = predecessorSmallStageEmbedding family common
        ((family.state common).extension.smallEmbedding element) := by
      rw [family.cumulative_small stage common hstage]
    _ = predecessorSmallStageEmbedding family common
        ((family.transition family.anchor common hanchor).smallEmbedding
          ((family.state family.anchor).extension.smallEmbedding element)) := by
      rw [family.cumulative_small family.anchor common hanchor]
    _ = predecessorSmallStageEmbedding family family.anchor
        ((family.state family.anchor).extension.smallEmbedding element) :=
      predecessorSmallStageEmbedding_transition family hanchor _

theorem predecessorLargeStageEmbedding_extension {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) (stage : Set.Iio bound)
    (element : seed.large) :
    predecessorLargeStageEmbedding family stage
        ((family.state stage).extension.largeEmbedding element) =
      predecessorLargeStageEmbedding family family.anchor
        ((family.state family.anchor).extension.largeEmbedding element) := by
  let common := max stage family.anchor
  have hstage : stage ≤ common := le_max_left stage family.anchor
  have hanchor : family.anchor ≤ common := le_max_right stage family.anchor
  calc
    predecessorLargeStageEmbedding family stage
        ((family.state stage).extension.largeEmbedding element) =
      predecessorLargeStageEmbedding family common
        ((family.transition stage common hstage).largeEmbedding
          ((family.state stage).extension.largeEmbedding element)) :=
      (predecessorLargeStageEmbedding_transition family hstage _).symm
    _ = predecessorLargeStageEmbedding family common
        ((family.state common).extension.largeEmbedding element) := by
      rw [family.cumulative_large stage common hstage]
    _ = predecessorLargeStageEmbedding family common
        ((family.transition family.anchor common hanchor).largeEmbedding
          ((family.state family.anchor).extension.largeEmbedding element)) := by
      rw [family.cumulative_large family.anchor common hanchor]
    _ = predecessorLargeStageEmbedding family family.anchor
        ((family.state family.anchor).extension.largeEmbedding element) :=
      predecessorLargeStageEmbedding_transition family hanchor _

theorem predecessorSmallLimit_card_eq {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) :
    #(predecessorSmallLimitModel family) = ℵ₁ := by
  apply le_antisymm
  · calc
      #(predecessorSmallLimitModel family) ≤
          #(Σ stage, (family.state stage).pair.small) := Cardinal.mk_quotient_le
      _ = Cardinal.sum (fun stage => #((family.state stage).pair.small)) :=
        Cardinal.mk_sigma _
      _ = Cardinal.sum (fun _ : Set.Iio bound => ℵ₁) := by
        congr 1
        funext stage
        exact (family.state stage).small_card
      _ = #(Set.Iio bound) * ℵ₁ := Cardinal.sum_const' (Set.Iio bound) ℵ₁
      _ ≤ ℵ₀ * ℵ₁ := by
        exact mul_le_mul (Cardinal.mk_le_aleph0_iff.mpr inferInstance) le_rfl bot_le bot_le
      _ = ℵ₁ := by
        rw [Cardinal.mul_eq_right Cardinal.aleph0_lt_aleph_one.le
          Cardinal.aleph0_lt_aleph_one.le aleph0_pos.ne']
  · calc
      ℵ₁ = #((family.state family.anchor).pair.small) :=
        (family.state family.anchor).small_card.symm
      _ ≤ #(predecessorSmallLimitModel family) := Cardinal.mk_le_of_injective
        (predecessorSmallStageEmbedding family family.anchor).injective

theorem predecessorLargeLimit_card_eq {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) :
    #(predecessorLargeLimitModel family) = ℵ₁ := by
  apply le_antisymm
  · calc
      #(predecessorLargeLimitModel family) ≤
          #(Σ stage, (family.state stage).pair.large) := Cardinal.mk_quotient_le
      _ = Cardinal.sum (fun stage => #((family.state stage).pair.large)) :=
        Cardinal.mk_sigma _
      _ = Cardinal.sum (fun _ : Set.Iio bound => ℵ₁) := by
        congr 1
        funext stage
        exact (family.state stage).large_card
      _ = #(Set.Iio bound) * ℵ₁ := Cardinal.sum_const' (Set.Iio bound) ℵ₁
      _ ≤ ℵ₀ * ℵ₁ := by
        exact mul_le_mul (Cardinal.mk_le_aleph0_iff.mpr inferInstance) le_rfl bot_le bot_le
      _ = ℵ₁ := by
        rw [Cardinal.mul_eq_right Cardinal.aleph0_lt_aleph_one.le
          Cardinal.aleph0_lt_aleph_one.le aleph0_pos.ne']
  · calc
      ℵ₁ = #((family.state family.anchor).pair.large) :=
        (family.state family.anchor).large_card.symm
      _ ≤ #(predecessorLargeLimitModel family) := Cardinal.mk_le_of_injective
        (predecessorLargeStageEmbedding family family.anchor).injective

set_option backward.isDefEq.respectTransparency false in
theorem predecessorLimit_reflects_at {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) (stage : Set.Iio bound)
    (element : (family.state stage).pair.large)
    (targetElement : PredecessorSmallLimit family)
    (hequal : predecessorLimitElementaryEmbedding family targetElement =
      predecessorLargeStageEmbedding family stage element) :
    ∃ source : (family.state stage).pair.small,
      (family.state stage).pair.embedding source = element := by
  obtain ⟨sourceStage, stageElement, hstageElement⟩ :=
    DirectLimit.exists_of targetElement
  have hstageElement' :
      predecessorSmallStageEmbedding family sourceStage stageElement = targetElement :=
    hstageElement
  have hmappedStage :
      predecessorLimitElementaryEmbedding family
          (predecessorSmallStageEmbedding family sourceStage stageElement) =
        predecessorLargeStageEmbedding family stage element := by
    rw [hstageElement']
    exact hequal
  have hlimitEquality :
      predecessorLargeStageEmbedding family sourceStage
          ((family.state sourceStage).pair.embedding stageElement) =
        predecessorLargeStageEmbedding family stage element := by
    exact (predecessorLimitEmbeddingHom_stage family sourceStage stageElement).symm.trans
      hmappedStage
  let common := max sourceStage stage
  have hsourceStage : sourceStage ≤ common := le_max_left sourceStage stage
  have hstage : stage ≤ common := le_max_right sourceStage stage
  have hcommonEquality :
      (family.transition sourceStage common hsourceStage).largeEmbedding
          ((family.state sourceStage).pair.embedding stageElement) =
        (family.transition stage common hstage).largeEmbedding element := by
    apply (predecessorLargeStageEmbedding family common).injective
    rw [predecessorLargeStageEmbedding_transition,
      predecessorLargeStageEmbedding_transition, hlimitEquality]
  have hpairEquality :
      (family.state common).pair.embedding
          ((family.transition sourceStage common hsourceStage).smallEmbedding stageElement) =
        (family.transition stage common hstage).largeEmbedding element := by
    rw [(family.transition sourceStage common hsourceStage).commutes]
    exact hcommonEquality
  obtain ⟨source, hsource⟩ :=
    family.transition_reflects stage common hstage element
      ((family.transition sourceStage common hsourceStage).smallEmbedding stageElement)
      hpairEquality
  exact ⟨source, hsource⟩

theorem predecessorLimitPairEmbedding_not_surjective {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) :
    ¬Function.Surjective (predecessorLimitPairEmbedding family) := by
  intro hsurjective
  let outside := Vaughtian.outsidePoint (family.state family.anchor).pair
  obtain ⟨preimage, hpreimage⟩ :=
    hsurjective (predecessorLargeStageEmbedding family family.anchor outside)
  change predecessorLimitElementaryEmbedding family preimage =
    predecessorLargeStageEmbedding family family.anchor outside at hpreimage
  obtain ⟨source, hsource⟩ := predecessorLimit_reflects_at family family.anchor
    outside preimage hpreimage
  exact Vaughtian.outsidePoint_not_mem (family.state family.anchor).pair
    ⟨source, hsource⟩

def predecessorTransportedDistinguishedData {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) (stage : Set.Iio bound) :
    Vaughtian.PairScheduling.DistinguishedData L (family.state stage).pair.small where
  arity := seed.arity
  formula := seed.formula
  parameters := (family.state stage).extension.smallEmbedding ∘ seed.parameters

theorem predecessorStage_distinguishedData_eq {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) (stage : Set.Iio bound) :
    Vaughtian.PairScheduling.pairDistinguishedData (family.state stage).pair =
      predecessorTransportedDistinguishedData family stage := by
  apply Vaughtian.PairScheduling.DistinguishedData.eq_of_fields
  · exact (family.state stage).arity_eq
  · exact (family.state stage).formula_heq
  · exact (family.state stage).parameters_heq

def predecessorLimitParameters {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) :
    Fin seed.arity → predecessorSmallLimitModel family :=
  predecessorSmallStageEmbedding family family.anchor ∘
    (family.state family.anchor).extension.smallEmbedding ∘ seed.parameters

set_option backward.isDefEq.respectTransparency false in
theorem predecessorLimit_noNewSolutions {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound)
    (element : predecessorLargeLimitModel family)
    (hrealize : seed.formula.Realize
      (Sum.elim (fun _ : Fin 1 => element)
        (predecessorLimitPairEmbedding family ∘ predecessorLimitParameters family))) :
    ∃ source : predecessorSmallLimitModel family,
      predecessorLimitPairEmbedding family source = element := by
  obtain ⟨stage, stageElement, hstageElement⟩ := DirectLimit.exists_of element
  have hstageElement' :
      predecessorLargeStageEmbedding family stage stageElement = element := hstageElement
  let stageParameters : Fin seed.arity → (family.state stage).pair.small :=
    (family.state stage).extension.smallEmbedding ∘ seed.parameters
  let stageTuple : Fin 1 ⊕ Fin seed.arity → (family.state stage).pair.large :=
    Sum.elim (fun _ : Fin 1 => stageElement)
      ((family.state stage).pair.embedding ∘ stageParameters)
  have htuple : predecessorLargeStageEmbedding family stage ∘ stageTuple =
      Sum.elim (fun _ : Fin 1 => element)
        (predecessorLimitPairEmbedding family ∘ predecessorLimitParameters family) := by
    funext index
    cases index with
    | inl position =>
        change predecessorLargeStageEmbedding family stage stageElement = element
        exact hstageElement'
    | inr parameter =>
        change predecessorLargeStageEmbedding family stage
            ((family.state stage).pair.embedding
              ((family.state stage).extension.smallEmbedding
                (seed.parameters parameter))) =
          predecessorLimitPairEmbedding family
            (predecessorSmallStageEmbedding family family.anchor
              ((family.state family.anchor).extension.smallEmbedding
                (seed.parameters parameter)))
        rw [(family.state stage).extension.commutes,
          predecessorLargeStageEmbedding_extension,
          ← (family.state family.anchor).extension.commutes]
        exact (predecessorLimitEmbeddingHom_stage family family.anchor
          ((family.state family.anchor).extension.smallEmbedding
            (seed.parameters parameter))).symm
  have htargetRealize : seed.formula.Realize
      (predecessorLargeStageEmbedding family stage ∘ stageTuple) := by
    rw [htuple]
    exact hrealize
  have hstageRealize : seed.formula.Realize stageTuple :=
    ((predecessorLargeStageEmbedding family stage).map_formula
      seed.formula stageTuple).mp htargetRealize
  have hstageNoNew := Vaughtian.PairScheduling.pair_noNewSolutions
    (family.state stage).pair
  rw [predecessorStage_distinguishedData_eq] at hstageNoNew
  obtain ⟨stageSource, hstageSource⟩ := hstageNoNew stageElement hstageRealize
  refine ⟨predecessorSmallStageEmbedding family stage stageSource, ?_⟩
  change predecessorLimitElementaryEmbedding family
      (predecessorSmallStageEmbedding family stage stageSource) = element
  calc
    predecessorLimitElementaryEmbedding family
        (predecessorSmallStageEmbedding family stage stageSource) =
      predecessorLargeStageEmbedding family stage
        ((family.state stage).pair.embedding stageSource) :=
      predecessorLimitEmbeddingHom_stage family stage stageSource
    _ = predecessorLargeStageEmbedding family stage stageElement :=
      congrArg _ hstageSource
    _ = element := hstageElement'

theorem predecessorLimit_formulaSolutions_infinite {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) :
    Infinite (FormulaSolution (predecessorSmallLimitModel family)
      seed.formula (predecessorLimitParameters family)) := by
  letI : Infinite (FormulaSolution seed.small seed.formula seed.parameters) :=
    seed.infinite
  let seedEmbedding : seed.small ↪ₑ[L] predecessorSmallLimitModel family :=
    (predecessorSmallStageEmbedding family family.anchor).comp
      (family.state family.anchor).extension.smallEmbedding
  let solutionMap := Submission.ModelTheory.DefinableChain.formulaSolutionEmbedding
    seedEmbedding seed.formula seed.parameters
  exact Infinite.of_injective solutionMap solutionMap.injective

def predecessorLimitPair {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) : VaughtianPair T where
  small := predecessorSmallLimitModel family
  large := predecessorLargeLimitModel family
  embedding := predecessorLimitPairEmbedding family
  proper := predecessorLimitPairEmbedding_not_surjective family
  arity := seed.arity
  formula := seed.formula
  parameters := predecessorLimitParameters family
  infinite := predecessorLimit_formulaSolutions_infinite family
  noNewSolutions := predecessorLimit_noNewSolutions family

def predecessorStageToLimitExtension {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) (stage : Set.Iio bound) :
    PairExtension (family.state stage).pair (predecessorLimitPair family) where
  smallEmbedding := predecessorSmallStageEmbedding family stage
  largeEmbedding := predecessorLargeStageEmbedding family stage
  commutes := predecessorLimitEmbeddingHom_stage family stage

theorem predecessorStageToLimitExtension_reflects {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) (stage : Set.Iio bound) :
    (predecessorStageToLimitExtension family stage).ReflectsPredicate := by
  intro element targetElement hequal
  change predecessorLimitElementaryEmbedding family targetElement =
    predecessorLargeStageEmbedding family stage element at hequal
  exact predecessorLimit_reflects_at family stage element targetElement hequal

def predecessorLimitExtension {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) :
    PairExtension seed (predecessorLimitPair family) :=
  (predecessorStageToLimitExtension family family.anchor).comp
    (family.state family.anchor).extension

theorem predecessorLimitExtension_reflects {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) :
    (predecessorLimitExtension family).ReflectsPredicate :=
  (predecessorStageToLimitExtension_reflects family family.anchor).comp
    (family.state family.anchor).reflects

theorem predecessorStageToLimitExtension_comp_transition {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) {first last : Set.Iio bound}
    (hfirstLast : first ≤ last) :
    (predecessorStageToLimitExtension family last).comp
        (family.transition first last hfirstLast) =
      predecessorStageToLimitExtension family first := by
  rw [PairExtension.mk.injEq]
  constructor
  · apply ElementaryEmbedding.ext
    intro element
    exact predecessorSmallStageEmbedding_transition family hfirstLast element
  · apply ElementaryEmbedding.ext
    intro element
    exact predecessorLargeStageEmbedding_transition family hfirstLast element

theorem predecessorStageToLimitExtension_comp_extension {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) (stage : Set.Iio bound) :
    (predecessorStageToLimitExtension family stage).comp
        (family.state stage).extension = predecessorLimitExtension family := by
  rw [PairExtension.mk.injEq]
  constructor
  · apply ElementaryEmbedding.ext
    intro element
    exact predecessorSmallStageEmbedding_extension family stage element
  · apply ElementaryEmbedding.ext
    intro element
    exact predecessorLargeStageEmbedding_extension family stage element

abbrev PredecessorStageIndexSigma {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) :=
  Σ stage, (family.state stage).partialMap.index

def predecessorStageGraph {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) :
    PredecessorStageIndexSigma family →
      PredecessorSmallLimit family × PredecessorLargeLimit family
  | ⟨stage, index⟩ =>
      (predecessorSmallStageEmbedding family stage
          ((family.state stage).partialMap.sourceTuple index),
        predecessorLargeStageEmbedding family stage
          ((family.state stage).partialMap.targetTuple index))

abbrev PredecessorLimitIndex {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) :=
  Set.range (predecessorStageGraph family)

theorem predecessorStageGraph_source_eq_target_eq {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound)
    (first second : Set.Iio bound)
    (firstIndex : (family.state first).partialMap.index)
    (secondIndex : (family.state second).partialMap.index)
    (hsource :
      predecessorSmallStageEmbedding family first
          ((family.state first).partialMap.sourceTuple firstIndex) =
        predecessorSmallStageEmbedding family second
          ((family.state second).partialMap.sourceTuple secondIndex)) :
    predecessorLargeStageEmbedding family first
        ((family.state first).partialMap.targetTuple firstIndex) =
      predecessorLargeStageEmbedding family second
        ((family.state second).partialMap.targetTuple secondIndex) := by
  let common := max first second
  have hfirst : first ≤ common := le_max_left first second
  have hsecond : second ≤ common := le_max_right first second
  have hsourceCommon :
      (family.transition first common hfirst).smallEmbedding
          ((family.state first).partialMap.sourceTuple firstIndex) =
        (family.transition second common hsecond).smallEmbedding
          ((family.state second).partialMap.sourceTuple secondIndex) := by
    apply (predecessorSmallStageEmbedding family common).injective
    rw [predecessorSmallStageEmbedding_transition,
      predecessorSmallStageEmbedding_transition, hsource]
  have hindexCommon :
      family.indexMap first common hfirst firstIndex =
        family.indexMap second common hsecond secondIndex := by
    apply (family.state common).partialMap.source_injective
    rw [family.source_map, family.source_map, hsourceCommon]
  calc
    predecessorLargeStageEmbedding family first
        ((family.state first).partialMap.targetTuple firstIndex) =
      predecessorLargeStageEmbedding family common
        ((family.transition first common hfirst).largeEmbedding
          ((family.state first).partialMap.targetTuple firstIndex)) :=
      (predecessorLargeStageEmbedding_transition family hfirst _).symm
    _ = predecessorLargeStageEmbedding family common
        ((family.state common).partialMap.targetTuple
          (family.indexMap first common hfirst firstIndex)) := by
      rw [family.target_map]
    _ = predecessorLargeStageEmbedding family common
        ((family.state common).partialMap.targetTuple
          (family.indexMap second common hsecond secondIndex)) := by
      rw [hindexCommon]
    _ = predecessorLargeStageEmbedding family common
        ((family.transition second common hsecond).largeEmbedding
          ((family.state second).partialMap.targetTuple secondIndex)) := by
      rw [family.target_map]
    _ = predecessorLargeStageEmbedding family second
        ((family.state second).partialMap.targetTuple secondIndex) :=
      predecessorLargeStageEmbedding_transition family hsecond _

theorem predecessorStageGraph_target_eq_source_eq {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound)
    (first second : Set.Iio bound)
    (firstIndex : (family.state first).partialMap.index)
    (secondIndex : (family.state second).partialMap.index)
    (htarget :
      predecessorLargeStageEmbedding family first
          ((family.state first).partialMap.targetTuple firstIndex) =
        predecessorLargeStageEmbedding family second
          ((family.state second).partialMap.targetTuple secondIndex)) :
    predecessorSmallStageEmbedding family first
        ((family.state first).partialMap.sourceTuple firstIndex) =
      predecessorSmallStageEmbedding family second
        ((family.state second).partialMap.sourceTuple secondIndex) := by
  let common := max first second
  have hfirst : first ≤ common := le_max_left first second
  have hsecond : second ≤ common := le_max_right first second
  have htargetCommon :
      (family.transition first common hfirst).largeEmbedding
          ((family.state first).partialMap.targetTuple firstIndex) =
        (family.transition second common hsecond).largeEmbedding
          ((family.state second).partialMap.targetTuple secondIndex) := by
    apply (predecessorLargeStageEmbedding family common).injective
    rw [predecessorLargeStageEmbedding_transition,
      predecessorLargeStageEmbedding_transition, htarget]
  have hindexCommon :
      family.indexMap first common hfirst firstIndex =
        family.indexMap second common hsecond secondIndex := by
    apply (family.state common).partialMap.target_injective
    rw [family.target_map, family.target_map, htargetCommon]
  calc
    predecessorSmallStageEmbedding family first
        ((family.state first).partialMap.sourceTuple firstIndex) =
      predecessorSmallStageEmbedding family common
        ((family.transition first common hfirst).smallEmbedding
          ((family.state first).partialMap.sourceTuple firstIndex)) :=
      (predecessorSmallStageEmbedding_transition family hfirst _).symm
    _ = predecessorSmallStageEmbedding family common
        ((family.state common).partialMap.sourceTuple
          (family.indexMap first common hfirst firstIndex)) := by
      rw [family.source_map]
    _ = predecessorSmallStageEmbedding family common
        ((family.state common).partialMap.sourceTuple
          (family.indexMap second common hsecond secondIndex)) := by
      rw [hindexCommon]
    _ = predecessorSmallStageEmbedding family common
        ((family.transition second common hsecond).smallEmbedding
          ((family.state second).partialMap.sourceTuple secondIndex)) := by
      rw [family.source_map]
    _ = predecessorSmallStageEmbedding family second
        ((family.state second).partialMap.sourceTuple secondIndex) :=
      predecessorSmallStageEmbedding_transition family hsecond _

def predecessorIndexToLimit {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) (stage : Set.Iio bound)
    (index : (family.state stage).partialMap.index) :
    PredecessorLimitIndex family :=
  ⟨predecessorStageGraph family ⟨stage, index⟩, ⟨⟨stage, index⟩, rfl⟩⟩

def predecessorLimitSourceTuple {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) :
    PredecessorLimitIndex family → PredecessorSmallLimit family :=
  fun index => index.1.1

def predecessorLimitTargetTuple {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) :
    PredecessorLimitIndex family → PredecessorLargeLimit family :=
  fun index => index.1.2

@[simp]
theorem predecessorLimitSourceTuple_stage {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) (stage : Set.Iio bound)
    (index : (family.state stage).partialMap.index) :
    predecessorLimitSourceTuple family (predecessorIndexToLimit family stage index) =
      predecessorSmallStageEmbedding family stage
        ((family.state stage).partialMap.sourceTuple index) := rfl

@[simp]
theorem predecessorLimitTargetTuple_stage {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) (stage : Set.Iio bound)
    (index : (family.state stage).partialMap.index) :
    predecessorLimitTargetTuple family (predecessorIndexToLimit family stage index) =
      predecessorLargeStageEmbedding family stage
        ((family.state stage).partialMap.targetTuple index) := rfl

theorem predecessorLimitSourceTuple_injective {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) :
    Function.Injective (predecessorLimitSourceTuple family) := by
  intro left right hequal
  obtain ⟨⟨first, firstIndex⟩, hleft⟩ := left.2
  obtain ⟨⟨second, secondIndex⟩, hright⟩ := right.2
  have hleftSource :
      predecessorSmallStageEmbedding family first
          ((family.state first).partialMap.sourceTuple firstIndex) =
        predecessorLimitSourceTuple family left := by
    simpa [predecessorStageGraph, predecessorLimitSourceTuple] using
      congrArg Prod.fst hleft
  have hrightSource :
      predecessorSmallStageEmbedding family second
          ((family.state second).partialMap.sourceTuple secondIndex) =
        predecessorLimitSourceTuple family right := by
    simpa [predecessorStageGraph, predecessorLimitSourceTuple] using
      congrArg Prod.fst hright
  have hleftTarget :
      predecessorLargeStageEmbedding family first
          ((family.state first).partialMap.targetTuple firstIndex) = left.1.2 := by
    simpa [predecessorStageGraph] using congrArg Prod.snd hleft
  have hrightTarget :
      predecessorLargeStageEmbedding family second
          ((family.state second).partialMap.targetTuple secondIndex) = right.1.2 := by
    simpa [predecessorStageGraph] using congrArg Prod.snd hright
  apply Subtype.ext
  apply Prod.ext
  · exact hequal
  · have hsourceStage :
        predecessorSmallStageEmbedding family first
            ((family.state first).partialMap.sourceTuple firstIndex) =
          predecessorSmallStageEmbedding family second
            ((family.state second).partialMap.sourceTuple secondIndex) := by
      calc
        predecessorSmallStageEmbedding family first
            ((family.state first).partialMap.sourceTuple firstIndex) =
          predecessorLimitSourceTuple family left := hleftSource
        _ = predecessorLimitSourceTuple family right := hequal
        _ = predecessorSmallStageEmbedding family second
            ((family.state second).partialMap.sourceTuple secondIndex) := hrightSource.symm
    have htargetStage := predecessorStageGraph_source_eq_target_eq family
      first second firstIndex secondIndex hsourceStage
    calc
      left.1.2 = predecessorLargeStageEmbedding family first
          ((family.state first).partialMap.targetTuple firstIndex) := hleftTarget.symm
      _ = predecessorLargeStageEmbedding family second
          ((family.state second).partialMap.targetTuple secondIndex) := htargetStage
      _ = right.1.2 := hrightTarget

theorem predecessorLimitTargetTuple_injective {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) :
    Function.Injective (predecessorLimitTargetTuple family) := by
  intro left right hequal
  obtain ⟨⟨first, firstIndex⟩, hleft⟩ := left.2
  obtain ⟨⟨second, secondIndex⟩, hright⟩ := right.2
  have hleftSource :
      predecessorSmallStageEmbedding family first
          ((family.state first).partialMap.sourceTuple firstIndex) = left.1.1 := by
    simpa [predecessorStageGraph] using congrArg Prod.fst hleft
  have hrightSource :
      predecessorSmallStageEmbedding family second
          ((family.state second).partialMap.sourceTuple secondIndex) = right.1.1 := by
    simpa [predecessorStageGraph] using congrArg Prod.fst hright
  have hleftTarget :
      predecessorLargeStageEmbedding family first
          ((family.state first).partialMap.targetTuple firstIndex) =
        predecessorLimitTargetTuple family left := by
    simpa [predecessorStageGraph, predecessorLimitTargetTuple] using
      congrArg Prod.snd hleft
  have hrightTarget :
      predecessorLargeStageEmbedding family second
          ((family.state second).partialMap.targetTuple secondIndex) =
        predecessorLimitTargetTuple family right := by
    simpa [predecessorStageGraph, predecessorLimitTargetTuple] using
      congrArg Prod.snd hright
  apply Subtype.ext
  apply Prod.ext
  · have htargetStage :
        predecessorLargeStageEmbedding family first
            ((family.state first).partialMap.targetTuple firstIndex) =
          predecessorLargeStageEmbedding family second
            ((family.state second).partialMap.targetTuple secondIndex) := by
      calc
        predecessorLargeStageEmbedding family first
            ((family.state first).partialMap.targetTuple firstIndex) =
          predecessorLimitTargetTuple family left := hleftTarget
        _ = predecessorLimitTargetTuple family right := hequal
        _ = predecessorLargeStageEmbedding family second
            ((family.state second).partialMap.targetTuple secondIndex) := hrightTarget.symm
    have hsourceStage := predecessorStageGraph_target_eq_source_eq family
      first second firstIndex secondIndex htargetStage
    calc
      left.1.1 = predecessorSmallStageEmbedding family first
          ((family.state first).partialMap.sourceTuple firstIndex) := hleftSource.symm
      _ = predecessorSmallStageEmbedding family second
          ((family.state second).partialMap.sourceTuple secondIndex) := hsourceStage
      _ = right.1.1 := hrightSource
  · exact hequal

theorem predecessorLimitIndex_countable {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) :
    #(PredecessorLimitIndex family) ≤ ℵ₀ := by
  letI : ∀ stage : Set.Iio bound, Countable (family.state stage).partialMap.index :=
    fun stage => Cardinal.mk_le_aleph0_iff.mp
      (family.state stage).partialMap.index_countable
  exact Cardinal.mk_range_le.trans (Cardinal.mk_le_aleph0_iff.mpr inferInstance)

noncomputable def predecessorLimitRepresentative {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound)
    (index : PredecessorLimitIndex family) : PredecessorStageIndexSigma family :=
  Classical.choose index.2

theorem predecessorLimitRepresentative_spec {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound)
    (index : PredecessorLimitIndex family) :
    predecessorStageGraph family (predecessorLimitRepresentative family index) = index.1 :=
  Classical.choose_spec index.2

instance predecessorSmallLimitIsModel {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) : PredecessorSmallLimit family ⊨ T :=
  ((predecessorSmallStageEmbedding family family.anchor).theory_model_iff T).mp
    (family.state family.anchor).pair.small.is_model

instance predecessorLargeLimitIsModel {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) : PredecessorLargeLimit family ⊨ T :=
  ((predecessorLargeStageEmbedding family family.anchor).theory_model_iff T).mp
    (family.state family.anchor).pair.large.is_model

theorem predecessorLimit_formula_realize_iff {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound)
    (formula : L.Formula (PredecessorLimitIndex family)) :
    formula.Realize (predecessorLimitSourceTuple family) ↔
      formula.Realize (predecessorLimitTargetTuple family) := by
  classical
  let stageFunction := fun index : formula.freeVarFinset =>
    (predecessorLimitRepresentative family index.1).1
  let common : Set.Iio bound :=
    Classical.choose (Finite.bddAbove_range stageFunction)
  have common_spec : common ∈ upperBounds (Set.range stageFunction) :=
    Classical.choose_spec (Finite.bddAbove_range stageFunction)
  have representative_le (index : formula.freeVarFinset) :
      (predecessorLimitRepresentative family index.1).1 ≤ common := by
    exact common_spec ⟨index, rfl⟩
  let commonIndex : formula.freeVarFinset →
      (family.state common).partialMap.index := fun index =>
    family.indexMap (predecessorLimitRepresentative family index.1).1 common
      (representative_le index) (predecessorLimitRepresentative family index.1).2
  have hsourceTuple :
      predecessorLimitSourceTuple family ∘
          (fun index : formula.freeVarFinset => index.1) =
        predecessorSmallStageEmbedding family common ∘
          ((family.state common).partialMap.sourceTuple ∘ commonIndex) := by
    funext index
    let representative := predecessorLimitRepresentative family index.1
    have hrepresentative := predecessorLimitRepresentative_spec family index.1
    have hsourceRepresentative :
        predecessorSmallStageEmbedding family representative.1
            ((family.state representative.1).partialMap.sourceTuple representative.2) =
          predecessorLimitSourceTuple family index.1 := by
      simpa [representative, predecessorStageGraph, predecessorLimitSourceTuple] using
        congrArg Prod.fst hrepresentative
    change predecessorLimitSourceTuple family index.1 =
      predecessorSmallStageEmbedding family common
        ((family.state common).partialMap.sourceTuple (commonIndex index))
    calc
      predecessorLimitSourceTuple family index.1 =
          predecessorSmallStageEmbedding family representative.1
            ((family.state representative.1).partialMap.sourceTuple representative.2) :=
        hsourceRepresentative.symm
      _ = predecessorSmallStageEmbedding family common
          ((family.transition representative.1 common (representative_le index)).smallEmbedding
            ((family.state representative.1).partialMap.sourceTuple representative.2)) :=
        (predecessorSmallStageEmbedding_transition family (representative_le index) _).symm
      _ = predecessorSmallStageEmbedding family common
          ((family.state common).partialMap.sourceTuple (commonIndex index)) := by
        rw [family.source_map]
  have htargetTuple :
      predecessorLimitTargetTuple family ∘
          (fun index : formula.freeVarFinset => index.1) =
        predecessorLargeStageEmbedding family common ∘
          ((family.state common).partialMap.targetTuple ∘ commonIndex) := by
    funext index
    let representative := predecessorLimitRepresentative family index.1
    have hrepresentative := predecessorLimitRepresentative_spec family index.1
    have htargetRepresentative :
        predecessorLargeStageEmbedding family representative.1
            ((family.state representative.1).partialMap.targetTuple representative.2) =
          predecessorLimitTargetTuple family index.1 := by
      simpa [representative, predecessorStageGraph, predecessorLimitTargetTuple] using
        congrArg Prod.snd hrepresentative
    change predecessorLimitTargetTuple family index.1 =
      predecessorLargeStageEmbedding family common
        ((family.state common).partialMap.targetTuple (commonIndex index))
    calc
      predecessorLimitTargetTuple family index.1 =
          predecessorLargeStageEmbedding family representative.1
            ((family.state representative.1).partialMap.targetTuple representative.2) :=
        htargetRepresentative.symm
      _ = predecessorLargeStageEmbedding family common
          ((family.transition representative.1 common (representative_le index)).largeEmbedding
            ((family.state representative.1).partialMap.targetTuple representative.2)) :=
        (predecessorLargeStageEmbedding_transition family (representative_le index) _).symm
      _ = predecessorLargeStageEmbedding family common
          ((family.state common).partialMap.targetTuple (commonIndex index)) := by
        rw [family.target_map]
  have hstageType :
      T.typeOf ((family.state common).partialMap.sourceTuple ∘ commonIndex) =
        T.typeOf ((family.state common).partialMap.targetTuple ∘ commonIndex) :=
    Vaughtian.PairBackAndForth.typeOf_comp_eq
      (family.state common).partialMap.type_eq commonIndex
  let smallEmbedding : (family.state common).pair.small ↪ₑ[L]
      predecessorSmallLimitModel family :=
    predecessorSmallStageEmbedding family common
  let largeEmbedding : (family.state common).pair.large ↪ₑ[L]
      predecessorLargeLimitModel family :=
    predecessorLargeStageEmbedding family common
  have hsourceTupleModel :
      predecessorLimitSourceTuple family ∘
          (fun index : formula.freeVarFinset => index.1) =
        smallEmbedding ∘ ((family.state common).partialMap.sourceTuple ∘ commonIndex) := by
    funext index
    exact congrFun hsourceTuple index
  have htargetTupleModel :
      predecessorLimitTargetTuple family ∘
          (fun index : formula.freeVarFinset => index.1) =
        largeEmbedding ∘ ((family.state common).partialMap.targetTuple ∘ commonIndex) := by
    funext index
    exact congrFun htargetTuple index
  have hmappedType :
      T.typeOf (smallEmbedding ∘
          (family.state common).partialMap.sourceTuple ∘ commonIndex) =
        T.typeOf (largeEmbedding ∘
          (family.state common).partialMap.targetTuple ∘ commonIndex) := by
    calc
      T.typeOf (smallEmbedding ∘
          (family.state common).partialMap.sourceTuple ∘ commonIndex) =
        T.typeOf ((family.state common).partialMap.sourceTuple ∘ commonIndex) := by
          simpa only [Function.comp_assoc] using
            (typeOf_elementaryEmbedding smallEmbedding
              ((family.state common).partialMap.sourceTuple ∘ commonIndex))
      _ = T.typeOf ((family.state common).partialMap.targetTuple ∘ commonIndex) :=
        hstageType
      _ = T.typeOf (largeEmbedding ∘
          (family.state common).partialMap.targetTuple ∘ commonIndex) := by
          simpa only [Function.comp_assoc] using
            (typeOf_elementaryEmbedding largeEmbedding
              ((family.state common).partialMap.targetTuple ∘ commonIndex)).symm
  let restrictedFormula : L.Formula formula.freeVarFinset :=
    formula.restrictFreeVar id
  have hfinite := Vaughtian.PairBackAndForth.realize_iff_of_typeOf_eq
    (T := T) hmappedType restrictedFormula
  rw [← hsourceTupleModel, ← htargetTupleModel] at hfinite
  have hsourceRestrict :
      restrictedFormula.Realize
          (predecessorLimitSourceTuple family ∘
            (fun index : formula.freeVarFinset => index.1)) ↔
        formula.Realize (predecessorLimitSourceTuple family) := by
    simpa [restrictedFormula, Formula.Realize] using
      (BoundedFormula.realize_restrictFreeVar
        (φ := formula) (f := id)
        (v := predecessorLimitSourceTuple family ∘
          (fun index : formula.freeVarFinset => index.1))
        (xs := default) (predecessorLimitSourceTuple family) (by intro index; rfl))
  have htargetRestrict :
      restrictedFormula.Realize
          (predecessorLimitTargetTuple family ∘
            (fun index : formula.freeVarFinset => index.1)) ↔
        formula.Realize (predecessorLimitTargetTuple family) := by
    simpa [restrictedFormula, Formula.Realize] using
      (BoundedFormula.realize_restrictFreeVar
        (φ := formula) (f := id)
        (v := predecessorLimitTargetTuple family ∘
          (fun index : formula.freeVarFinset => index.1))
        (xs := default) (predecessorLimitTargetTuple family) (by intro index; rfl))
  exact hsourceRestrict.symm.trans (hfinite.trans htargetRestrict)

theorem predecessorLimit_type_eq {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) :
    T.typeOf (predecessorLimitSourceTuple family) =
      T.typeOf (predecessorLimitTargetTuple family) := by
  apply SetLike.ext
  intro sentence
  have hrealize := predecessorLimit_formula_realize_iff family
    (Formula.equivSentence.symm sentence)
  rw [← Formula.equivSentence.apply_symm_apply sentence]
  simpa only [Theory.CompleteType.formula_mem_typeOf] using hrealize

def predecessorLimitPartialMap {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) :
    CountablePartialElementaryMap (predecessorLimitPair family).small
      (predecessorLimitPair family).large where
  index := PredecessorLimitIndex family
  index_countable := predecessorLimitIndex_countable family
  sourceTuple := predecessorLimitSourceTuple family
  targetTuple := predecessorLimitTargetTuple family
  source_injective := predecessorLimitSourceTuple_injective family
  target_injective := predecessorLimitTargetTuple_injective family
  type_eq := predecessorLimit_type_eq family

@[simp]
theorem predecessorLimitPartialMap_source_stage {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) (stage : Set.Iio bound)
    (index : (family.state stage).partialMap.index) :
    (predecessorLimitPartialMap family).sourceTuple
        (predecessorIndexToLimit family stage index) =
      predecessorSmallStageEmbedding family stage
        ((family.state stage).partialMap.sourceTuple index) := rfl

@[simp]
theorem predecessorLimitPartialMap_target_stage {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) (stage : Set.Iio bound)
    (index : (family.state stage).partialMap.index) :
    (predecessorLimitPartialMap family).targetTuple
        (predecessorIndexToLimit family stage index) =
      predecessorLargeStageEmbedding family stage
        ((family.state stage).partialMap.targetTuple index) := rfl

theorem predecessorIndexToLimit_injective {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) (stage : Set.Iio bound) :
    Function.Injective (predecessorIndexToLimit family stage) := by
  intro left right hequal
  apply (family.state stage).partialMap.source_injective
  apply (predecessorSmallStageEmbedding family stage).injective
  rw [← predecessorLimitPartialMap_source_stage family stage left,
    ← predecessorLimitPartialMap_source_stage family stage right, hequal]

theorem predecessorIndexToLimit_map {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) {first last : Set.Iio bound}
    (hfirstLast : first ≤ last)
    (index : (family.state first).partialMap.index) :
    predecessorIndexToLimit family last
        (family.indexMap first last hfirstLast index) =
      predecessorIndexToLimit family first index := by
  apply Subtype.ext
  apply Prod.ext
  · change predecessorSmallStageEmbedding family last
        ((family.state last).partialMap.sourceTuple
          (family.indexMap first last hfirstLast index)) =
      predecessorSmallStageEmbedding family first
        ((family.state first).partialMap.sourceTuple index)
    rw [family.source_map]
    exact predecessorSmallStageEmbedding_transition family hfirstLast _
  · change predecessorLargeStageEmbedding family last
        ((family.state last).partialMap.targetTuple
          (family.indexMap first last hfirstLast index)) =
      predecessorLargeStageEmbedding family first
        ((family.state first).partialMap.targetTuple index)
    rw [family.target_map]
    exact predecessorLargeStageEmbedding_transition family hfirstLast _

def predecessorLimitState {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) : AlephOneMapState seed where
  pair := predecessorLimitPair family
  extension := predecessorLimitExtension family
  reflects := predecessorLimitExtension_reflects family
  small_card := predecessorSmallLimit_card_eq family
  large_card := predecessorLargeLimit_card_eq family
  arity_eq := rfl
  formula_heq := HEq.rfl
  parameters_heq := HEq.rfl
  partialMap := predecessorLimitPartialMap family

def predecessorToLimitTransition {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) (stage : Set.Iio bound) :
    PairExtension (family.state stage).pair (predecessorLimitState family).pair :=
  predecessorStageToLimitExtension family stage

def predecessorToLimitIndex {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) (stage : Set.Iio bound) :
    (family.state stage).partialMap.index →
      (predecessorLimitState family).partialMap.index :=
  predecessorIndexToLimit family stage

theorem predecessorToLimitIndex_injective {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) (stage : Set.Iio bound) :
    Function.Injective (predecessorToLimitIndex family stage) :=
  predecessorIndexToLimit_injective family stage

@[simp]
theorem predecessorToLimit_source {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) (stage : Set.Iio bound)
    (index : (family.state stage).partialMap.index) :
    (predecessorLimitState family).partialMap.sourceTuple
        (predecessorToLimitIndex family stage index) =
      (predecessorToLimitTransition family stage).smallEmbedding
        ((family.state stage).partialMap.sourceTuple index) := rfl

@[simp]
theorem predecessorToLimit_target {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) (stage : Set.Iio bound)
    (index : (family.state stage).partialMap.index) :
    (predecessorLimitState family).partialMap.targetTuple
        (predecessorToLimitIndex family stage index) =
      (predecessorToLimitTransition family stage).largeEmbedding
        ((family.state stage).partialMap.targetTuple index) := rfl

theorem predecessorToLimitTransition_comp {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) {first last : Set.Iio bound}
    (hfirstLast : first ≤ last) :
    (predecessorToLimitTransition family last).comp
        (family.transition first last hfirstLast) =
      predecessorToLimitTransition family first :=
  predecessorStageToLimitExtension_comp_transition family hfirstLast

theorem predecessorToLimitIndex_comp {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) {first last : Set.Iio bound}
    (hfirstLast : first ≤ last)
    (index : (family.state first).partialMap.index) :
    predecessorToLimitIndex family last
        (family.indexMap first last hfirstLast index) =
      predecessorToLimitIndex family first index :=
  predecessorIndexToLimit_map family hfirstLast index

theorem predecessorLimitState_cumulative {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) (stage : Set.Iio bound) :
    (predecessorToLimitTransition family stage).comp
        (family.state stage).extension =
      (predecessorLimitState family).extension :=
  predecessorStageToLimitExtension_comp_extension family stage

structure PredecessorLimitResult {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) where
  state : AlephOneMapState seed
  transition : ∀ stage, PairExtension (family.state stage).pair state.pair
  transition_reflects : ∀ stage, (transition stage).ReflectsPredicate
  transition_comp : ∀ {first last} (hfirstLast : first ≤ last),
    (transition last).comp (family.transition first last hfirstLast) = transition first
  cumulative : ∀ stage,
    (transition stage).comp (family.state stage).extension = state.extension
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

def closePredecessorPrefix {seed : VaughtianPair T}
    {bound : AlephOneIndex} [Nonempty (Set.Iio bound)]
    (family : PredecessorPrefix seed bound) : PredecessorLimitResult family where
  state := predecessorLimitState family
  transition := predecessorToLimitTransition family
  transition_reflects := predecessorStageToLimitExtension_reflects family
  transition_comp := predecessorToLimitTransition_comp family
  cumulative := predecessorLimitState_cumulative family
  indexMap := predecessorToLimitIndex family
  indexMap_injective := predecessorToLimitIndex_injective family
  indexMap_comp := predecessorToLimitIndex_comp family
  source_map := predecessorToLimit_source family
  target_map := predecessorToLimit_target family

end

end Submission.ModelTheory.Lachlan.AlephOneClosure
