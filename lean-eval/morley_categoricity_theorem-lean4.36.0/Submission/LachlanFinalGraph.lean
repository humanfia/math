import Submission.LachlanRecursiveAssembly

namespace Submission.ModelTheory.Lachlan.AlephOneClosure

open Cardinal FirstOrder FirstOrder.Language Vaughtian
open AlephOneBackAndForth
open Vaughtian.TwoCardinal

noncomputable section

variable {L : Language.{0, 0}} {T : L.Theory}

def AlephOneMapSystem.smallSystem {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) : ElementarySystem (T := T) AlephOneIndex where
  model stage := (system.state stage).pair.small
  transition first last hfirstLast :=
    (system.transition first last hfirstLast).smallEmbedding
  map_self := system.transition_self_small
  map_map := system.transition_comp_small

def AlephOneMapSystem.largeSystem {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) : ElementarySystem (T := T) AlephOneIndex where
  model stage := (system.state stage).pair.large
  transition first last hfirstLast :=
    (system.transition first last hfirstLast).largeEmbedding
  map_self := system.transition_self_large
  map_map := system.transition_comp_large

instance finalSmallDirectedSystem {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) :
    DirectedSystem (fun stage => (system.state stage).pair.small)
      (fun first last hfirstLast => system.smallSystem.systemMap first last hfirstLast) :=
  system.smallSystem.directedSystem

instance finalLargeDirectedSystem {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) :
    DirectedSystem (fun stage => (system.state stage).pair.large)
      (fun first last hfirstLast => system.largeSystem.systemMap first last hfirstLast) :=
  system.largeSystem.directedSystem

abbrev FinalSmallLimit {seed : VaughtianPair T} (system : AlephOneMapSystem seed) :=
  system.smallSystem.Limit

abbrev FinalLargeLimit {seed : VaughtianPair T} (system : AlephOneMapSystem seed) :=
  system.largeSystem.Limit

noncomputable def finalSmallModel {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) : Theory.ModelType.{0, 0, 0} T :=
  system.smallSystem.limitModel

noncomputable def finalLargeModel {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) : Theory.ModelType.{0, 0, 0} T :=
  system.largeSystem.limitModel

noncomputable def finalSmallStageEmbedding {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (stage : AlephOneIndex) :
    (system.state stage).pair.small ↪ₑ[L] finalSmallModel system :=
  system.smallSystem.limitModelEmbedding stage

noncomputable def finalLargeStageEmbedding {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (stage : AlephOneIndex) :
    (system.state stage).pair.large ↪ₑ[L] finalLargeModel system :=
  system.largeSystem.limitModelEmbedding stage

theorem finalSmallStageEmbedding_transition {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) {first last : AlephOneIndex}
    (hfirstLast : first ≤ last) (element : (system.state first).pair.small) :
    finalSmallStageEmbedding system last
        ((system.transition first last hfirstLast).smallEmbedding element) =
      finalSmallStageEmbedding system first element :=
  system.smallSystem.limitEmbedding_transition hfirstLast element

theorem finalLargeStageEmbedding_transition {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) {first last : AlephOneIndex}
    (hfirstLast : first ≤ last) (element : (system.state first).pair.large) :
    finalLargeStageEmbedding system last
        ((system.transition first last hfirstLast).largeEmbedding element) =
      finalLargeStageEmbedding system first element :=
  system.largeSystem.limitEmbedding_transition hfirstLast element

theorem finalSmallModel_card {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) : #(finalSmallModel system) = ℵ₁ := by
  apply le_antisymm
  · calc
      #(finalSmallModel system) ≤ #(Σ stage, (system.state stage).pair.small) :=
        Cardinal.mk_quotient_le
      _ = Cardinal.sum (fun stage => #((system.state stage).pair.small)) :=
        Cardinal.mk_sigma _
      _ = Cardinal.sum (fun _ : AlephOneIndex => ℵ₁) := by
        congr 1
        funext stage
        exact (system.state stage).small_card
      _ = #AlephOneIndex * ℵ₁ := Cardinal.sum_const' AlephOneIndex ℵ₁
      _ = ℵ₁ * ℵ₁ := by rw [alephOneIndex_card]
      _ = ℵ₁ := Cardinal.mul_eq_left Cardinal.aleph0_lt_aleph_one.le le_rfl
        (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one).ne'
  · calc
      ℵ₁ = #((system.state ⊥).pair.small) := (system.state ⊥).small_card.symm
      _ ≤ #(finalSmallModel system) := Cardinal.mk_le_of_injective
        (finalSmallStageEmbedding system ⊥).injective

theorem finalLargeModel_card {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) : #(finalLargeModel system) = ℵ₁ := by
  apply le_antisymm
  · calc
      #(finalLargeModel system) ≤ #(Σ stage, (system.state stage).pair.large) :=
        Cardinal.mk_quotient_le
      _ = Cardinal.sum (fun stage => #((system.state stage).pair.large)) :=
        Cardinal.mk_sigma _
      _ = Cardinal.sum (fun _ : AlephOneIndex => ℵ₁) := by
        congr 1
        funext stage
        exact (system.state stage).large_card
      _ = #AlephOneIndex * ℵ₁ := Cardinal.sum_const' AlephOneIndex ℵ₁
      _ = ℵ₁ * ℵ₁ := by rw [alephOneIndex_card]
      _ = ℵ₁ := Cardinal.mul_eq_left Cardinal.aleph0_lt_aleph_one.le le_rfl
        (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one).ne'
  · calc
      ℵ₁ = #((system.state ⊥).pair.large) := (system.state ⊥).large_card.symm
      _ ≤ #(finalLargeModel system) := Cardinal.mk_le_of_injective
        (finalLargeStageEmbedding system ⊥).injective

abbrev FinalStageIndexSigma {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) :=
  Σ stage, (system.state stage).partialMap.index

def finalStageGraph {seed : VaughtianPair T} (system : AlephOneMapSystem seed) :
    FinalStageIndexSigma system → finalSmallModel system × finalLargeModel system
  | ⟨stage, index⟩ =>
      (finalSmallStageEmbedding system stage
          ((system.state stage).partialMap.sourceTuple index),
        finalLargeStageEmbedding system stage
          ((system.state stage).partialMap.targetTuple index))

abbrev FinalGraphIndex {seed : VaughtianPair T} (system : AlephOneMapSystem seed) :=
  Set.range (finalStageGraph system)

theorem finalStageGraph_source_eq_target_eq {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (first second : AlephOneIndex)
    (firstIndex : (system.state first).partialMap.index)
    (secondIndex : (system.state second).partialMap.index)
    (hsource :
      finalSmallStageEmbedding system first
          ((system.state first).partialMap.sourceTuple firstIndex) =
        finalSmallStageEmbedding system second
          ((system.state second).partialMap.sourceTuple secondIndex)) :
    finalLargeStageEmbedding system first
        ((system.state first).partialMap.targetTuple firstIndex) =
      finalLargeStageEmbedding system second
        ((system.state second).partialMap.targetTuple secondIndex) := by
  let common := max first second
  have hfirst : first ≤ common := le_max_left first second
  have hsecond : second ≤ common := le_max_right first second
  have hsourceCommon :
      (system.transition first common hfirst).smallEmbedding
          ((system.state first).partialMap.sourceTuple firstIndex) =
        (system.transition second common hsecond).smallEmbedding
          ((system.state second).partialMap.sourceTuple secondIndex) := by
    apply (finalSmallStageEmbedding system common).injective
    rw [finalSmallStageEmbedding_transition, finalSmallStageEmbedding_transition, hsource]
  have hindexCommon :
      system.indexMap first common hfirst firstIndex =
        system.indexMap second common hsecond secondIndex := by
    apply (system.state common).partialMap.source_injective
    rw [system.source_map, system.source_map, hsourceCommon]
  calc
    finalLargeStageEmbedding system first
        ((system.state first).partialMap.targetTuple firstIndex) =
      finalLargeStageEmbedding system common
        ((system.transition first common hfirst).largeEmbedding
          ((system.state first).partialMap.targetTuple firstIndex)) :=
      (finalLargeStageEmbedding_transition system hfirst _).symm
    _ = finalLargeStageEmbedding system common
        ((system.state common).partialMap.targetTuple
          (system.indexMap first common hfirst firstIndex)) := by
      rw [system.target_map]
    _ = finalLargeStageEmbedding system common
        ((system.state common).partialMap.targetTuple
          (system.indexMap second common hsecond secondIndex)) := by
      rw [hindexCommon]
    _ = finalLargeStageEmbedding system common
        ((system.transition second common hsecond).largeEmbedding
          ((system.state second).partialMap.targetTuple secondIndex)) := by
      rw [system.target_map]
    _ = finalLargeStageEmbedding system second
        ((system.state second).partialMap.targetTuple secondIndex) :=
      finalLargeStageEmbedding_transition system hsecond _

theorem finalStageGraph_target_eq_source_eq {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (first second : AlephOneIndex)
    (firstIndex : (system.state first).partialMap.index)
    (secondIndex : (system.state second).partialMap.index)
    (htarget :
      finalLargeStageEmbedding system first
          ((system.state first).partialMap.targetTuple firstIndex) =
        finalLargeStageEmbedding system second
          ((system.state second).partialMap.targetTuple secondIndex)) :
    finalSmallStageEmbedding system first
        ((system.state first).partialMap.sourceTuple firstIndex) =
      finalSmallStageEmbedding system second
        ((system.state second).partialMap.sourceTuple secondIndex) := by
  let common := max first second
  have hfirst : first ≤ common := le_max_left first second
  have hsecond : second ≤ common := le_max_right first second
  have htargetCommon :
      (system.transition first common hfirst).largeEmbedding
          ((system.state first).partialMap.targetTuple firstIndex) =
        (system.transition second common hsecond).largeEmbedding
          ((system.state second).partialMap.targetTuple secondIndex) := by
    apply (finalLargeStageEmbedding system common).injective
    rw [finalLargeStageEmbedding_transition, finalLargeStageEmbedding_transition, htarget]
  have hindexCommon :
      system.indexMap first common hfirst firstIndex =
        system.indexMap second common hsecond secondIndex := by
    apply (system.state common).partialMap.target_injective
    rw [system.target_map, system.target_map, htargetCommon]
  calc
    finalSmallStageEmbedding system first
        ((system.state first).partialMap.sourceTuple firstIndex) =
      finalSmallStageEmbedding system common
        ((system.transition first common hfirst).smallEmbedding
          ((system.state first).partialMap.sourceTuple firstIndex)) :=
      (finalSmallStageEmbedding_transition system hfirst _).symm
    _ = finalSmallStageEmbedding system common
        ((system.state common).partialMap.sourceTuple
          (system.indexMap first common hfirst firstIndex)) := by
      rw [system.source_map]
    _ = finalSmallStageEmbedding system common
        ((system.state common).partialMap.sourceTuple
          (system.indexMap second common hsecond secondIndex)) := by
      rw [hindexCommon]
    _ = finalSmallStageEmbedding system common
        ((system.transition second common hsecond).smallEmbedding
          ((system.state second).partialMap.sourceTuple secondIndex)) := by
      rw [system.source_map]
    _ = finalSmallStageEmbedding system second
        ((system.state second).partialMap.sourceTuple secondIndex) :=
      finalSmallStageEmbedding_transition system hsecond _

def finalIndexToLimit {seed : VaughtianPair T} (system : AlephOneMapSystem seed)
    (stage : AlephOneIndex) (index : (system.state stage).partialMap.index) :
    FinalGraphIndex system :=
  ⟨finalStageGraph system ⟨stage, index⟩, ⟨⟨stage, index⟩, rfl⟩⟩

def finalSourceTuple {seed : VaughtianPair T} (system : AlephOneMapSystem seed) :
    FinalGraphIndex system → finalSmallModel system := fun index => index.1.1

def finalTargetTuple {seed : VaughtianPair T} (system : AlephOneMapSystem seed) :
    FinalGraphIndex system → finalLargeModel system := fun index => index.1.2

@[simp]
theorem finalSourceTuple_stage {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (stage : AlephOneIndex)
    (index : (system.state stage).partialMap.index) :
    finalSourceTuple system (finalIndexToLimit system stage index) =
      finalSmallStageEmbedding system stage
        ((system.state stage).partialMap.sourceTuple index) := rfl

@[simp]
theorem finalTargetTuple_stage {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (stage : AlephOneIndex)
    (index : (system.state stage).partialMap.index) :
    finalTargetTuple system (finalIndexToLimit system stage index) =
      finalLargeStageEmbedding system stage
        ((system.state stage).partialMap.targetTuple index) := rfl

theorem finalSourceTuple_injective {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) : Function.Injective (finalSourceTuple system) := by
  intro left right hequal
  obtain ⟨⟨first, firstIndex⟩, hleft⟩ := left.2
  obtain ⟨⟨second, secondIndex⟩, hright⟩ := right.2
  have hleftSource :
      finalSmallStageEmbedding system first
          ((system.state first).partialMap.sourceTuple firstIndex) =
        finalSourceTuple system left := by
    simpa [finalStageGraph, finalSourceTuple] using congrArg Prod.fst hleft
  have hrightSource :
      finalSmallStageEmbedding system second
          ((system.state second).partialMap.sourceTuple secondIndex) =
        finalSourceTuple system right := by
    simpa [finalStageGraph, finalSourceTuple] using congrArg Prod.fst hright
  have hleftTarget :
      finalLargeStageEmbedding system first
          ((system.state first).partialMap.targetTuple firstIndex) = left.1.2 := by
    simpa [finalStageGraph] using congrArg Prod.snd hleft
  have hrightTarget :
      finalLargeStageEmbedding system second
          ((system.state second).partialMap.targetTuple secondIndex) = right.1.2 := by
    simpa [finalStageGraph] using congrArg Prod.snd hright
  apply Subtype.ext
  apply Prod.ext
  · exact hequal
  · calc
      left.1.2 = finalLargeStageEmbedding system first
          ((system.state first).partialMap.targetTuple firstIndex) := hleftTarget.symm
      _ = finalLargeStageEmbedding system second
          ((system.state second).partialMap.targetTuple secondIndex) :=
        finalStageGraph_source_eq_target_eq system first second firstIndex secondIndex
          (hleftSource.trans (hequal.trans hrightSource.symm))
      _ = right.1.2 := hrightTarget

theorem finalTargetTuple_injective {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) : Function.Injective (finalTargetTuple system) := by
  intro left right hequal
  obtain ⟨⟨first, firstIndex⟩, hleft⟩ := left.2
  obtain ⟨⟨second, secondIndex⟩, hright⟩ := right.2
  have hleftSource :
      finalSmallStageEmbedding system first
          ((system.state first).partialMap.sourceTuple firstIndex) = left.1.1 := by
    simpa [finalStageGraph] using congrArg Prod.fst hleft
  have hrightSource :
      finalSmallStageEmbedding system second
          ((system.state second).partialMap.sourceTuple secondIndex) = right.1.1 := by
    simpa [finalStageGraph] using congrArg Prod.fst hright
  have hleftTarget :
      finalLargeStageEmbedding system first
          ((system.state first).partialMap.targetTuple firstIndex) =
        finalTargetTuple system left := by
    simpa [finalStageGraph, finalTargetTuple] using congrArg Prod.snd hleft
  have hrightTarget :
      finalLargeStageEmbedding system second
          ((system.state second).partialMap.targetTuple secondIndex) =
        finalTargetTuple system right := by
    simpa [finalStageGraph, finalTargetTuple] using congrArg Prod.snd hright
  apply Subtype.ext
  apply Prod.ext
  · calc
      left.1.1 = finalSmallStageEmbedding system first
          ((system.state first).partialMap.sourceTuple firstIndex) := hleftSource.symm
      _ = finalSmallStageEmbedding system second
          ((system.state second).partialMap.sourceTuple secondIndex) :=
        finalStageGraph_target_eq_source_eq system first second firstIndex secondIndex
          (hleftTarget.trans (hequal.trans hrightTarget.symm))
      _ = right.1.1 := hrightSource
  · exact hequal

noncomputable def finalRepresentative {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (index : FinalGraphIndex system) :
    FinalStageIndexSigma system :=
  Classical.choose index.2

theorem finalRepresentative_spec {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (index : FinalGraphIndex system) :
    finalStageGraph system (finalRepresentative system index) = index.1 :=
  Classical.choose_spec index.2

theorem finalGraph_formula_realize_iff {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (formula : L.Formula (FinalGraphIndex system)) :
    formula.Realize (finalSourceTuple system) ↔
      formula.Realize (finalTargetTuple system) := by
  classical
  let stageFunction := fun index : formula.freeVarFinset =>
    (finalRepresentative system index.1).1
  let common : AlephOneIndex :=
    Classical.choose (Finite.bddAbove_range stageFunction)
  have common_spec : common ∈ upperBounds (Set.range stageFunction) :=
    Classical.choose_spec (Finite.bddAbove_range stageFunction)
  have representative_le (index : formula.freeVarFinset) :
      (finalRepresentative system index.1).1 ≤ common :=
    common_spec ⟨index, rfl⟩
  let commonIndex : formula.freeVarFinset →
      (system.state common).partialMap.index := fun index =>
    system.indexMap (finalRepresentative system index.1).1 common
      (representative_le index) (finalRepresentative system index.1).2
  have hsourceTuple :
      finalSourceTuple system ∘ (fun index : formula.freeVarFinset => index.1) =
        finalSmallStageEmbedding system common ∘
          ((system.state common).partialMap.sourceTuple ∘ commonIndex) := by
    funext index
    let representative := finalRepresentative system index.1
    have hrepresentative := finalRepresentative_spec system index.1
    have hsourceRepresentative :
        finalSmallStageEmbedding system representative.1
            ((system.state representative.1).partialMap.sourceTuple representative.2) =
          finalSourceTuple system index.1 := by
      simpa [representative, finalStageGraph, finalSourceTuple] using
        congrArg Prod.fst hrepresentative
    change finalSourceTuple system index.1 =
      finalSmallStageEmbedding system common
        ((system.state common).partialMap.sourceTuple (commonIndex index))
    calc
      finalSourceTuple system index.1 =
          finalSmallStageEmbedding system representative.1
            ((system.state representative.1).partialMap.sourceTuple representative.2) :=
        hsourceRepresentative.symm
      _ = finalSmallStageEmbedding system common
          ((system.transition representative.1 common
            (representative_le index)).smallEmbedding
            ((system.state representative.1).partialMap.sourceTuple representative.2)) :=
        (finalSmallStageEmbedding_transition system (representative_le index) _).symm
      _ = finalSmallStageEmbedding system common
          ((system.state common).partialMap.sourceTuple (commonIndex index)) := by
        rw [system.source_map]
  have htargetTuple :
      finalTargetTuple system ∘ (fun index : formula.freeVarFinset => index.1) =
        finalLargeStageEmbedding system common ∘
          ((system.state common).partialMap.targetTuple ∘ commonIndex) := by
    funext index
    let representative := finalRepresentative system index.1
    have hrepresentative := finalRepresentative_spec system index.1
    have htargetRepresentative :
        finalLargeStageEmbedding system representative.1
            ((system.state representative.1).partialMap.targetTuple representative.2) =
          finalTargetTuple system index.1 := by
      simpa [representative, finalStageGraph, finalTargetTuple] using
        congrArg Prod.snd hrepresentative
    change finalTargetTuple system index.1 =
      finalLargeStageEmbedding system common
        ((system.state common).partialMap.targetTuple (commonIndex index))
    calc
      finalTargetTuple system index.1 =
          finalLargeStageEmbedding system representative.1
            ((system.state representative.1).partialMap.targetTuple representative.2) :=
        htargetRepresentative.symm
      _ = finalLargeStageEmbedding system common
          ((system.transition representative.1 common
            (representative_le index)).largeEmbedding
            ((system.state representative.1).partialMap.targetTuple representative.2)) :=
        (finalLargeStageEmbedding_transition system (representative_le index) _).symm
      _ = finalLargeStageEmbedding system common
          ((system.state common).partialMap.targetTuple (commonIndex index)) := by
        rw [system.target_map]
  have hstageType :
      T.typeOf ((system.state common).partialMap.sourceTuple ∘ commonIndex) =
        T.typeOf ((system.state common).partialMap.targetTuple ∘ commonIndex) :=
    Vaughtian.PairBackAndForth.typeOf_comp_eq
      (system.state common).partialMap.type_eq commonIndex
  let smallEmbedding : (system.state common).pair.small ↪ₑ[L] finalSmallModel system :=
    finalSmallStageEmbedding system common
  let largeEmbedding : (system.state common).pair.large ↪ₑ[L] finalLargeModel system :=
    finalLargeStageEmbedding system common
  have hsourceTupleModel :
      finalSourceTuple system ∘ (fun index : formula.freeVarFinset => index.1) =
        smallEmbedding ∘ ((system.state common).partialMap.sourceTuple ∘ commonIndex) := by
    funext index
    exact congrFun hsourceTuple index
  have htargetTupleModel :
      finalTargetTuple system ∘ (fun index : formula.freeVarFinset => index.1) =
        largeEmbedding ∘ ((system.state common).partialMap.targetTuple ∘ commonIndex) := by
    funext index
    exact congrFun htargetTuple index
  have hmappedType :
      T.typeOf (smallEmbedding ∘
          (system.state common).partialMap.sourceTuple ∘ commonIndex) =
        T.typeOf (largeEmbedding ∘
          (system.state common).partialMap.targetTuple ∘ commonIndex) := by
    calc
      T.typeOf (smallEmbedding ∘
          (system.state common).partialMap.sourceTuple ∘ commonIndex) =
        T.typeOf ((system.state common).partialMap.sourceTuple ∘ commonIndex) := by
          simpa only [Function.comp_assoc] using
            (typeOf_elementaryEmbedding smallEmbedding
              ((system.state common).partialMap.sourceTuple ∘ commonIndex))
      _ = T.typeOf ((system.state common).partialMap.targetTuple ∘ commonIndex) :=
        hstageType
      _ = T.typeOf (largeEmbedding ∘
          (system.state common).partialMap.targetTuple ∘ commonIndex) := by
          simpa only [Function.comp_assoc] using
            (typeOf_elementaryEmbedding largeEmbedding
              ((system.state common).partialMap.targetTuple ∘ commonIndex)).symm
  let restrictedFormula : L.Formula formula.freeVarFinset := formula.restrictFreeVar id
  have hfinite := Vaughtian.PairBackAndForth.realize_iff_of_typeOf_eq
    (T := T) hmappedType restrictedFormula
  rw [← hsourceTupleModel, ← htargetTupleModel] at hfinite
  have hsourceRestrict :
      restrictedFormula.Realize
          (finalSourceTuple system ∘
            (fun index : formula.freeVarFinset => index.1)) ↔
        formula.Realize (finalSourceTuple system) := by
    simpa [restrictedFormula, Formula.Realize] using
      (BoundedFormula.realize_restrictFreeVar
        (φ := formula) (f := id)
        (v := finalSourceTuple system ∘
          (fun index : formula.freeVarFinset => index.1))
        (xs := default) (finalSourceTuple system) (by intro index; rfl))
  have htargetRestrict :
      restrictedFormula.Realize
          (finalTargetTuple system ∘
            (fun index : formula.freeVarFinset => index.1)) ↔
        formula.Realize (finalTargetTuple system) := by
    simpa [restrictedFormula, Formula.Realize] using
      (BoundedFormula.realize_restrictFreeVar
        (φ := formula) (f := id)
        (v := finalTargetTuple system ∘
          (fun index : formula.freeVarFinset => index.1))
        (xs := default) (finalTargetTuple system) (by intro index; rfl))
  exact hsourceRestrict.symm.trans (hfinite.trans htargetRestrict)

theorem finalGraph_type_eq {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) :
    T.typeOf (finalSourceTuple system) = T.typeOf (finalTargetTuple system) := by
  apply SetLike.ext
  intro sentence
  have hrealize := finalGraph_formula_realize_iff system
    (Formula.equivSentence.symm sentence)
  rw [← Formula.equivSentence.apply_symm_apply sentence]
  simpa only [Theory.CompleteType.formula_mem_typeOf] using hrealize

set_option backward.isDefEq.respectTransparency false in
theorem finalSourceTuple_surjective {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed)
    (hcoverage : ∀ (stage : AlephOneIndex) (code : DiagonalBatchCode stage)
      (element : (system.state stage).pair.small),
      system.batchRequest stage code = Sum.inl element →
        ∃ index : (system.state (Order.succ stage)).partialMap.index,
          (system.state (Order.succ stage)).partialMap.sourceTuple index =
            (system.transition stage (Order.succ stage)
              (Order.le_succ stage)).smallEmbedding element) :
    Function.Surjective (finalSourceTuple system) := by
  intro finalElement
  obtain ⟨birth, element, hfinalElement⟩ := DirectLimit.exists_of finalElement
  have hfinalElement' : finalSmallStageEmbedding system birth element = finalElement :=
    hfinalElement
  obtain ⟨stage, hbirth, hscheduled⟩ := system.source_eventually_scheduled birth element
  obtain ⟨code, hcode⟩ := hscheduled
  obtain ⟨index, hindex⟩ := hcoverage stage code
    ((system.transition birth stage hbirth).smallEmbedding element) hcode
  refine ⟨finalIndexToLimit system (Order.succ stage) index, ?_⟩
  rw [finalSourceTuple_stage, hindex]
  calc
    finalSmallStageEmbedding system (Order.succ stage)
        ((system.transition stage (Order.succ stage)
          (Order.le_succ stage)).smallEmbedding
          ((system.transition birth stage hbirth).smallEmbedding element)) =
      finalSmallStageEmbedding system (Order.succ stage)
        ((system.transition birth (Order.succ stage)
          (hbirth.trans (Order.le_succ stage))).smallEmbedding element) := by
      rw [system.transition_comp_small]
    _ = finalSmallStageEmbedding system birth element :=
      finalSmallStageEmbedding_transition system
        (hbirth.trans (Order.le_succ stage)) element
    _ = finalElement := hfinalElement'

set_option backward.isDefEq.respectTransparency false in
theorem finalTargetTuple_surjective {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed)
    (hcoverage : ∀ (stage : AlephOneIndex) (code : DiagonalBatchCode stage)
      (element : (system.state stage).pair.large),
      system.batchRequest stage code = Sum.inr element →
        ∃ index : (system.state (Order.succ stage)).partialMap.index,
          (system.state (Order.succ stage)).partialMap.targetTuple index =
            (system.transition stage (Order.succ stage)
              (Order.le_succ stage)).largeEmbedding element) :
    Function.Surjective (finalTargetTuple system) := by
  intro finalElement
  obtain ⟨birth, element, hfinalElement⟩ := DirectLimit.exists_of finalElement
  have hfinalElement' : finalLargeStageEmbedding system birth element = finalElement :=
    hfinalElement
  obtain ⟨stage, hbirth, hscheduled⟩ := system.target_eventually_scheduled birth element
  obtain ⟨code, hcode⟩ := hscheduled
  obtain ⟨index, hindex⟩ := hcoverage stage code
    ((system.transition birth stage hbirth).largeEmbedding element) hcode
  refine ⟨finalIndexToLimit system (Order.succ stage) index, ?_⟩
  rw [finalTargetTuple_stage, hindex]
  calc
    finalLargeStageEmbedding system (Order.succ stage)
        ((system.transition stage (Order.succ stage)
          (Order.le_succ stage)).largeEmbedding
          ((system.transition birth stage hbirth).largeEmbedding element)) =
      finalLargeStageEmbedding system (Order.succ stage)
        ((system.transition birth (Order.succ stage)
          (hbirth.trans (Order.le_succ stage))).largeEmbedding element) := by
      rw [system.transition_comp_large]
    _ = finalLargeStageEmbedding system birth element :=
      finalLargeStageEmbedding_transition system
        (hbirth.trans (Order.le_succ stage)) element
    _ = finalElement := hfinalElement'

theorem recursiveFinalSourceTuple_surjective (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁) :
    Function.Surjective
      (finalSourceTuple (recursiveMapSystem seed hL hsmall hlarge)) :=
  finalSourceTuple_surjective (recursiveMapSystem seed hL hsmall hlarge)
    (recursiveMapSystem_source_coverage seed hL hsmall hlarge)

theorem recursiveFinalTargetTuple_surjective (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁) :
    Function.Surjective
      (finalTargetTuple (recursiveMapSystem seed hL hsmall hlarge)) :=
  finalTargetTuple_surjective (recursiveMapSystem seed hL hsmall hlarge)
    (recursiveMapSystem_target_coverage seed hL hsmall hlarge)

noncomputable def finalSourceEquiv {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed)
    (hsurjective : Function.Surjective (finalSourceTuple system)) :
    FinalGraphIndex system ≃ finalSmallModel system :=
  Equiv.ofBijective (finalSourceTuple system)
    ⟨finalSourceTuple_injective system, hsurjective⟩

noncomputable def finalTargetEquiv {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed)
    (hsurjective : Function.Surjective (finalTargetTuple system)) :
    FinalGraphIndex system ≃ finalLargeModel system :=
  Equiv.ofBijective (finalTargetTuple system)
    ⟨finalTargetTuple_injective system, hsurjective⟩

noncomputable def finalGraphEquiv {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed)
    (hsource : Function.Surjective (finalSourceTuple system))
    (htarget : Function.Surjective (finalTargetTuple system)) :
    finalSmallModel system ≃ finalLargeModel system :=
  (finalSourceEquiv system hsource).symm.trans (finalTargetEquiv system htarget)

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem finalGraphEquiv_source {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed)
    (hsource : Function.Surjective (finalSourceTuple system))
    (htarget : Function.Surjective (finalTargetTuple system))
    (index : FinalGraphIndex system) :
    finalGraphEquiv system hsource htarget (finalSourceTuple system index) =
      finalTargetTuple system index := by
  simp [finalGraphEquiv, finalSourceEquiv, finalTargetEquiv]

set_option backward.isDefEq.respectTransparency false in
theorem finalGraphEquiv_typeOf {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed)
    (hsource : Function.Surjective (finalSourceTuple system))
    (htarget : Function.Surjective (finalTargetTuple system))
    {index : Type} (tuple : index → finalSmallModel system) :
    T.typeOf tuple = T.typeOf (finalGraphEquiv system hsource htarget ∘ tuple) := by
  let coordinates : index → FinalGraphIndex system :=
    (finalSourceEquiv system hsource).symm ∘ tuple
  have hsourceValues : finalSourceTuple system ∘ coordinates = tuple := by
    funext position
    change finalSourceEquiv system hsource
        ((finalSourceEquiv system hsource).symm (tuple position)) = tuple position
    exact (finalSourceEquiv system hsource).apply_symm_apply (tuple position)
  have htargetValues : finalTargetTuple system ∘ coordinates =
      finalGraphEquiv system hsource htarget ∘ tuple := by
    funext position
    simp [coordinates, finalGraphEquiv, finalSourceEquiv, finalTargetEquiv]
  calc
    T.typeOf tuple = T.typeOf (finalSourceTuple system ∘ coordinates) :=
      congrArg T.typeOf hsourceValues.symm
    _ = T.typeOf (finalTargetTuple system ∘ coordinates) :=
      Vaughtian.PairBackAndForth.typeOf_comp_eq (finalGraph_type_eq system) coordinates
    _ = T.typeOf (finalGraphEquiv system hsource htarget ∘ tuple) :=
      congrArg T.typeOf htargetValues

noncomputable def finalGraphElementaryEmbedding {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed)
    (hsource : Function.Surjective (finalSourceTuple system))
    (htarget : Function.Surjective (finalTargetTuple system)) :
    finalSmallModel system ↪ₑ[L] finalLargeModel system where
  toFun := finalGraphEquiv system hsource htarget
  map_formula' := by
    intro arity formula tuple
    exact (Vaughtian.PairBackAndForth.realize_iff_of_typeOf_eq
      (finalGraphEquiv_typeOf system hsource htarget tuple) formula).symm

noncomputable def finalGraphIsomorphism {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed)
    (hsource : Function.Surjective (finalSourceTuple system))
    (htarget : Function.Surjective (finalTargetTuple system)) :
    finalSmallModel system ≃[L] finalLargeModel system := by
  let embedding := finalGraphElementaryEmbedding system hsource htarget
  exact ⟨finalGraphEquiv system hsource htarget, embedding.map_fun, embedding.map_rel⟩

noncomputable def recursiveFinalIsomorphism (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁) :
    finalSmallModel (recursiveMapSystem seed hL hsmall hlarge) ≃[L]
      finalLargeModel (recursiveMapSystem seed hL hsmall hlarge) :=
  finalGraphIsomorphism (recursiveMapSystem seed hL hsmall hlarge)
    (recursiveFinalSourceTuple_surjective seed hL hsmall hlarge)
    (recursiveFinalTargetTuple_surjective seed hL hsmall hlarge)

theorem system_parameter_persists {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (parameter : Fin seed.arity) :
    ∃ index : (system.state ⊥).partialMap.index,
      (system.state ⊥).partialMap.sourceTuple index =
        (system.state ⊥).extension.smallEmbedding (seed.parameters parameter) ∧
      (system.state ⊥).partialMap.targetTuple index =
        (system.state ⊥).extension.largeEmbedding
          (seed.embedding (seed.parameters parameter)) := by
  rw [system.base_state]
  exact ⟨parameterIndex seed parameter, rfl, rfl⟩

noncomputable def systemParameterIndex {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (parameter : Fin seed.arity) :
    (system.state ⊥).partialMap.index :=
  Classical.choose (system_parameter_persists system parameter)

@[simp]
theorem systemParameterIndex_source {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (parameter : Fin seed.arity) :
    (system.state ⊥).partialMap.sourceTuple (systemParameterIndex system parameter) =
      (system.state ⊥).extension.smallEmbedding (seed.parameters parameter) := by
  exact (Classical.choose_spec (system_parameter_persists system parameter)).1

@[simp]
theorem systemParameterIndex_target {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (parameter : Fin seed.arity) :
    (system.state ⊥).partialMap.targetTuple (systemParameterIndex system parameter) =
      (system.state ⊥).extension.largeEmbedding
        (seed.embedding (seed.parameters parameter)) := by
  exact (Classical.choose_spec (system_parameter_persists system parameter)).2

noncomputable def finalSmallParameters {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) : Fin seed.arity → finalSmallModel system :=
  finalSmallStageEmbedding system ⊥ ∘
    (system.state ⊥).extension.smallEmbedding ∘ seed.parameters

noncomputable def finalLargeParameters {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) : Fin seed.arity → finalLargeModel system :=
  finalLargeStageEmbedding system ⊥ ∘
    (system.state ⊥).extension.largeEmbedding ∘ seed.embedding ∘ seed.parameters

theorem finalGraphIsomorphism_parameters {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed)
    (hsource : Function.Surjective (finalSourceTuple system))
    (htarget : Function.Surjective (finalTargetTuple system))
    (parameter : Fin seed.arity) :
    finalGraphIsomorphism system hsource htarget (finalSmallParameters system parameter) =
      finalLargeParameters system parameter := by
  let index := finalIndexToLimit system ⊥ (systemParameterIndex system parameter)
  have hsourceIndex : finalSourceTuple system index = finalSmallParameters system parameter := by
    simp [index, finalSmallParameters, Function.comp_def]
  have htargetIndex : finalTargetTuple system index = finalLargeParameters system parameter := by
    simp [index, finalLargeParameters, Function.comp_def]
  calc
    finalGraphIsomorphism system hsource htarget (finalSmallParameters system parameter) =
      finalGraphEquiv system hsource htarget (finalSourceTuple system index) := by
        rw [hsourceIndex]
        rfl
    _ = finalTargetTuple system index := finalGraphEquiv_source system hsource htarget index
    _ = finalLargeParameters system parameter := htargetIndex

theorem recursiveFinalIsomorphism_parameters (seed : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hsmall : #seed.small = ℵ₁) (hlarge : #seed.large = ℵ₁)
    (parameter : Fin seed.arity) :
    recursiveFinalIsomorphism seed hL hsmall hlarge
        (finalSmallParameters (recursiveMapSystem seed hL hsmall hlarge) parameter) =
      finalLargeParameters (recursiveMapSystem seed hL hsmall hlarge) parameter :=
  finalGraphIsomorphism_parameters (recursiveMapSystem seed hL hsmall hlarge)
    (recursiveFinalSourceTuple_surjective seed hL hsmall hlarge)
    (recursiveFinalTargetTuple_surjective seed hL hsmall hlarge) parameter

def finalStageToLargeLimit {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (stage : AlephOneIndex) :
    (system.state stage).pair.small ↪[L] finalLargeModel system :=
  (finalLargeStageEmbedding system stage).toEmbedding.comp
    (system.state stage).pair.embedding.toEmbedding

theorem finalStageToLargeLimit_compatible {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) {first last : AlephOneIndex}
    (hfirstLast : first ≤ last) (element : (system.state first).pair.small) :
    finalStageToLargeLimit system last
        (system.smallSystem.systemMap first last hfirstLast element) =
      finalStageToLargeLimit system first element := by
  change finalLargeStageEmbedding system last
      ((system.state last).pair.embedding
        ((system.transition first last hfirstLast).smallEmbedding element)) =
    finalLargeStageEmbedding system first ((system.state first).pair.embedding element)
  rw [(system.transition first last hfirstLast).commutes]
  exact finalLargeStageEmbedding_transition system hfirstLast _

def finalLimitEmbeddingHom {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) :
    finalSmallModel system ↪[L] finalLargeModel system :=
  FirstOrder.Language.DirectLimit.lift L AlephOneIndex
    (fun stage => (system.state stage).pair.small)
    system.smallSystem.systemMap (finalStageToLargeLimit system)
    (fun _ _ h => finalStageToLargeLimit_compatible system h)

@[simp]
theorem finalLimitEmbeddingHom_stage {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (stage : AlephOneIndex)
    (element : (system.state stage).pair.small) :
    finalLimitEmbeddingHom system (finalSmallStageEmbedding system stage element) =
      finalLargeStageEmbedding system stage
        ((system.state stage).pair.embedding element) :=
  FirstOrder.Language.DirectLimit.lift_of
    (finalStageToLargeLimit system)
    (fun _ _ h => finalStageToLargeLimit_compatible system h) element

def finalLimitElementaryEmbedding {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) :
    finalSmallModel system ↪ₑ[L] finalLargeModel system where
  toFun := finalLimitEmbeddingHom system
  map_formula' arity formula tuple := by
    obtain ⟨stage, stageTuple, htuple⟩ :=
      DirectLimit.exists_quotient_mk'_sigma_mk'_eq
        (fun stage => (system.state stage).pair.small)
        system.smallSystem.systemMap tuple
    rw [htuple]
    change formula.Realize
        (finalLimitEmbeddingHom system ∘
          finalSmallStageEmbedding system stage ∘ stageTuple) ↔
      formula.Realize (finalSmallStageEmbedding system stage ∘ stageTuple)
    have hmappedTuple :
        finalLimitEmbeddingHom system ∘
            finalSmallStageEmbedding system stage ∘ stageTuple =
          finalLargeStageEmbedding system stage ∘
            (system.state stage).pair.embedding ∘ stageTuple := by
      funext index
      exact finalLimitEmbeddingHom_stage system stage (stageTuple index)
    rw [hmappedTuple]
    have hlargeFormula := (finalLargeStageEmbedding system stage).map_formula
      formula ((system.state stage).pair.embedding ∘ stageTuple)
    have hpairFormula :=
      (system.state stage).pair.embedding.map_formula formula stageTuple
    have hsmallFormula := (finalSmallStageEmbedding system stage).map_formula
      formula stageTuple
    exact hlargeFormula.trans (hpairFormula.trans hsmallFormula.symm)

theorem finalSmallStageEmbedding_extension {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (stage : AlephOneIndex) (element : seed.small) :
    finalSmallStageEmbedding system stage
        ((system.state stage).extension.smallEmbedding element) =
      finalSmallStageEmbedding system ⊥
        ((system.state ⊥).extension.smallEmbedding element) := by
  calc
    finalSmallStageEmbedding system stage
        ((system.state stage).extension.smallEmbedding element) =
      finalSmallStageEmbedding system stage
        ((system.transition ⊥ stage bot_le).smallEmbedding
          ((system.state ⊥).extension.smallEmbedding element)) := by
      rw [system.cumulative_small]
    _ = finalSmallStageEmbedding system ⊥
        ((system.state ⊥).extension.smallEmbedding element) :=
      finalSmallStageEmbedding_transition system bot_le _

theorem finalLargeStageEmbedding_extension {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (stage : AlephOneIndex) (element : seed.large) :
    finalLargeStageEmbedding system stage
        ((system.state stage).extension.largeEmbedding element) =
      finalLargeStageEmbedding system ⊥
        ((system.state ⊥).extension.largeEmbedding element) := by
  calc
    finalLargeStageEmbedding system stage
        ((system.state stage).extension.largeEmbedding element) =
      finalLargeStageEmbedding system stage
        ((system.transition ⊥ stage bot_le).largeEmbedding
          ((system.state ⊥).extension.largeEmbedding element)) := by
      rw [system.cumulative_large]
    _ = finalLargeStageEmbedding system ⊥
        ((system.state ⊥).extension.largeEmbedding element) :=
      finalLargeStageEmbedding_transition system bot_le _

set_option backward.isDefEq.respectTransparency false in
theorem finalLimit_reflects_at {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (stage : AlephOneIndex)
    (element : (system.state stage).pair.large) (targetElement : finalSmallModel system)
    (hequal : finalLimitElementaryEmbedding system targetElement =
      finalLargeStageEmbedding system stage element) :
    ∃ source : (system.state stage).pair.small,
      (system.state stage).pair.embedding source = element := by
  obtain ⟨sourceStage, stageElement, hstageElement⟩ :=
    DirectLimit.exists_of targetElement
  have hstageElement' :
      finalSmallStageEmbedding system sourceStage stageElement = targetElement :=
    hstageElement
  have hmappedStage :
      finalLimitElementaryEmbedding system
          (finalSmallStageEmbedding system sourceStage stageElement) =
        finalLargeStageEmbedding system stage element := by
    rw [hstageElement']
    exact hequal
  have hlimitEquality :
      finalLargeStageEmbedding system sourceStage
          ((system.state sourceStage).pair.embedding stageElement) =
        finalLargeStageEmbedding system stage element :=
    (finalLimitEmbeddingHom_stage system sourceStage stageElement).symm.trans hmappedStage
  let common := max sourceStage stage
  have hsourceStage : sourceStage ≤ common := le_max_left sourceStage stage
  have hstage : stage ≤ common := le_max_right sourceStage stage
  have hcommonEquality :
      (system.transition sourceStage common hsourceStage).largeEmbedding
          ((system.state sourceStage).pair.embedding stageElement) =
        (system.transition stage common hstage).largeEmbedding element := by
    apply (finalLargeStageEmbedding system common).injective
    rw [finalLargeStageEmbedding_transition, finalLargeStageEmbedding_transition,
      hlimitEquality]
  have hpairEquality :
      (system.state common).pair.embedding
          ((system.transition sourceStage common hsourceStage).smallEmbedding stageElement) =
        (system.transition stage common hstage).largeEmbedding element := by
    rw [(system.transition sourceStage common hsourceStage).commutes]
    exact hcommonEquality
  obtain ⟨source, hsource⟩ :=
    system.transition_reflects stage common hstage element
      ((system.transition sourceStage common hsourceStage).smallEmbedding stageElement)
      hpairEquality
  exact ⟨source, hsource⟩

theorem finalLimitEmbedding_not_surjective {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) :
    ¬Function.Surjective (finalLimitElementaryEmbedding system) := by
  intro hsurjective
  let outside := Vaughtian.outsidePoint (system.state ⊥).pair
  obtain ⟨preimage, hpreimage⟩ :=
    hsurjective (finalLargeStageEmbedding system ⊥ outside)
  obtain ⟨source, hsource⟩ := finalLimit_reflects_at system ⊥ outside preimage hpreimage
  exact Vaughtian.outsidePoint_not_mem (system.state ⊥).pair ⟨source, hsource⟩

def finalTransportedDistinguishedData {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (stage : AlephOneIndex) :
    Vaughtian.PairScheduling.DistinguishedData L (system.state stage).pair.small where
  arity := seed.arity
  formula := seed.formula
  parameters := (system.state stage).extension.smallEmbedding ∘ seed.parameters

theorem finalStage_distinguishedData_eq {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (stage : AlephOneIndex) :
    Vaughtian.PairScheduling.pairDistinguishedData (system.state stage).pair =
      finalTransportedDistinguishedData system stage := by
  apply Vaughtian.PairScheduling.DistinguishedData.eq_of_fields
  · exact (system.state stage).arity_eq
  · exact (system.state stage).formula_heq
  · exact (system.state stage).parameters_heq

theorem finalLimit_noNewSolutions {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) (element : finalLargeModel system)
    (hrealize : seed.formula.Realize
      (Sum.elim (fun _ : Fin 1 => element)
        (finalLimitElementaryEmbedding system ∘ finalSmallParameters system))) :
    ∃ source : finalSmallModel system,
      finalLimitElementaryEmbedding system source = element := by
  obtain ⟨stage, stageElement, hstageElement⟩ := DirectLimit.exists_of element
  have hstageElement' : finalLargeStageEmbedding system stage stageElement = element :=
    hstageElement
  let stageParameters : Fin seed.arity → (system.state stage).pair.small :=
    (system.state stage).extension.smallEmbedding ∘ seed.parameters
  let stageTuple : Fin 1 ⊕ Fin seed.arity → (system.state stage).pair.large :=
    Sum.elim (fun _ : Fin 1 => stageElement)
      ((system.state stage).pair.embedding ∘ stageParameters)
  have htuple : finalLargeStageEmbedding system stage ∘ stageTuple =
      Sum.elim (fun _ : Fin 1 => element)
        (finalLimitElementaryEmbedding system ∘ finalSmallParameters system) := by
    funext index
    cases index with
    | inl position =>
        change finalLargeStageEmbedding system stage stageElement = element
        exact hstageElement'
    | inr parameter =>
        change finalLargeStageEmbedding system stage
            ((system.state stage).pair.embedding
              ((system.state stage).extension.smallEmbedding
                (seed.parameters parameter))) =
          finalLimitElementaryEmbedding system
            (finalSmallStageEmbedding system ⊥
              ((system.state ⊥).extension.smallEmbedding
                (seed.parameters parameter)))
        rw [(system.state stage).extension.commutes, finalLargeStageEmbedding_extension,
          ← (system.state ⊥).extension.commutes]
        exact (finalLimitEmbeddingHom_stage system ⊥
          ((system.state ⊥).extension.smallEmbedding
            (seed.parameters parameter))).symm
  have htargetRealize : seed.formula.Realize
      (finalLargeStageEmbedding system stage ∘ stageTuple) := by
    rw [htuple]
    exact hrealize
  have hstageRealize : seed.formula.Realize stageTuple :=
    ((finalLargeStageEmbedding system stage).map_formula seed.formula stageTuple).mp
      htargetRealize
  have hstageNoNew := Vaughtian.PairScheduling.pair_noNewSolutions
    (system.state stage).pair
  rw [finalStage_distinguishedData_eq] at hstageNoNew
  obtain ⟨stageSource, hstageSource⟩ := hstageNoNew stageElement hstageRealize
  refine ⟨finalSmallStageEmbedding system stage stageSource, ?_⟩
  calc
    finalLimitElementaryEmbedding system
        (finalSmallStageEmbedding system stage stageSource) =
      finalLargeStageEmbedding system stage
        ((system.state stage).pair.embedding stageSource) :=
      finalLimitEmbeddingHom_stage system stage stageSource
    _ = finalLargeStageEmbedding system stage stageElement := congrArg _ hstageSource
    _ = element := hstageElement'

theorem finalLimit_formulaSolutions_infinite {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) :
    Infinite (FormulaSolution (finalSmallModel system)
      seed.formula (finalSmallParameters system)) := by
  letI : Infinite (FormulaSolution seed.small seed.formula seed.parameters) := seed.infinite
  let seedEmbedding : seed.small ↪ₑ[L] finalSmallModel system :=
    (finalSmallStageEmbedding system ⊥).comp
      (system.state ⊥).extension.smallEmbedding
  let solutionMap := Submission.ModelTheory.DefinableChain.formulaSolutionEmbedding
    seedEmbedding seed.formula seed.parameters
  exact Infinite.of_injective solutionMap solutionMap.injective

noncomputable def finalLimitPair {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed) : VaughtianPair T where
  small := finalSmallModel system
  large := finalLargeModel system
  embedding := finalLimitElementaryEmbedding system
  proper := finalLimitEmbedding_not_surjective system
  arity := seed.arity
  formula := seed.formula
  parameters := finalSmallParameters system
  infinite := finalLimit_formulaSolutions_infinite system
  noNewSolutions := finalLimit_noNewSolutions system

theorem finalLimitPair_solution_card {seed : VaughtianPair T}
    (system : AlephOneMapSystem seed)
    (hsolutions : #(FormulaSolution seed.small seed.formula seed.parameters) = ℵ₁) :
    #(FormulaSolution (finalLimitPair system).small
      (finalLimitPair system).formula (finalLimitPair system).parameters) = ℵ₁ := by
  apply le_antisymm
  · exact (Cardinal.mk_subtype_le _).trans_eq (finalSmallModel_card system)
  · let seedEmbedding : seed.small ↪ₑ[L] finalSmallModel system :=
      (finalSmallStageEmbedding system ⊥).comp
        (system.state ⊥).extension.smallEmbedding
    let solutionMap := Submission.ModelTheory.DefinableChain.formulaSolutionEmbedding
      seedEmbedding seed.formula seed.parameters
    rw [← hsolutions]
    exact Cardinal.mk_le_of_injective solutionMap.injective

structure AlephOneSelfSimilarVaughtianPair (T : L.Theory) where
  pair : VaughtianPair T
  largeEquivSmall : pair.large ≃[L] pair.small
  fixes_parameters : ∀ parameter,
    largeEquivSmall (pair.embedding (pair.parameters parameter)) = pair.parameters parameter
  small_card : #pair.small = ℵ₁
  large_card : #pair.large = ℵ₁
  solution_card : #(FormulaSolution pair.small pair.formula pair.parameters) = ℵ₁

noncomputable def recursiveSelfSimilarPair
    (cell : Vaughtian.AlephOneVaughtianCell T) (hL : L.card ≤ ℵ₀) :
    AlephOneSelfSimilarVaughtianPair T := by
  let system := recursiveMapSystem cell.pair hL cell.small_card cell.large_card
  let hsource := recursiveFinalSourceTuple_surjective cell.pair hL
    cell.small_card cell.large_card
  let htarget := recursiveFinalTargetTuple_surjective cell.pair hL
    cell.small_card cell.large_card
  let forward := finalGraphIsomorphism system hsource htarget
  refine {
    pair := finalLimitPair system
    largeEquivSmall := forward.symm
    fixes_parameters := ?_
    small_card := finalSmallModel_card system
    large_card := finalLargeModel_card system
    solution_card := finalLimitPair_solution_card system cell.solution_card
  }
  intro parameter
  change forward.symm
      (finalLimitElementaryEmbedding system (finalSmallParameters system parameter)) =
    finalSmallParameters system parameter
  have hembedding :
      finalLimitElementaryEmbedding system (finalSmallParameters system parameter) =
        finalLargeParameters system parameter := by
    change finalLimitEmbeddingHom system (finalSmallParameters system parameter) = _
    change finalLimitEmbeddingHom system
        (finalSmallStageEmbedding system ⊥
          ((system.state ⊥).extension.smallEmbedding
            (cell.pair.parameters parameter))) = _
    rw [finalLimitEmbeddingHom_stage, (system.state ⊥).extension.commutes]
    rfl
  rw [hembedding]
  apply forward.injective
  rw [Language.Equiv.apply_symm_apply]
  exact finalGraphIsomorphism_parameters system hsource htarget parameter |>.symm
