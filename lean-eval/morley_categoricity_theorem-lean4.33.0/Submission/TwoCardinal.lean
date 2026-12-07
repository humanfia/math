import Submission.PairBackAndForth
import Mathlib.CategoryTheory.SmallObject.TransfiniteIteration

namespace Submission.ModelTheory.Vaughtian

open Cardinal FirstOrder FirstOrder.Language

noncomputable section

variable {L : Language.{0, 0}} {T : L.Theory}

namespace TwoCardinal

/-- The canonical well-ordered type of cardinality `ℵ₁`. -/
abbrev AlephOneIndex : Type := (Cardinal.aleph 1).ord.ToType

instance alephOneIndexNonempty : Nonempty AlephOneIndex :=
  Cardinal.nonempty_ord_toType (Cardinal.aleph_pos 1).ne'

theorem alephOneIndex_card : #AlephOneIndex = ℵ₁ :=
  Cardinal.mk_ord_toType (Cardinal.aleph 1)

theorem predecessor_card_lt_alephOne (stage : AlephOneIndex) :
    #(Set.Iio stage) < ℵ₁ := by
  calc
    #(Set.Iio stage) < #AlephOneIndex :=
      Cardinal.mk_Iio_lt stage (by simp [AlephOneIndex])
    _ = ℵ₁ := alephOneIndex_card

theorem predecessor_countable (stage : AlephOneIndex) : Countable (Set.Iio stage) :=
  Cardinal.mk_le_aleph0_iff.mp
    (Cardinal.lt_aleph_one_iff.mp (predecessor_card_lt_alephOne stage))

instance predecessorCountable (stage : AlephOneIndex) : Countable (Set.Iio stage) :=
  predecessor_countable stage

/-- A coherent directed family of elementary embeddings between bundled models. -/
structure ElementarySystem (indexType : Type) [Preorder indexType] where
  model : indexType → Theory.ModelType.{0, 0, 0} T
  transition : ∀ first last, first ≤ last → model first ↪ₑ[L] model last
  map_self : ∀ stage element, transition stage stage le_rfl element = element
  map_map : ∀ {first middle last} (hfirstMiddle : first ≤ middle)
    (hmiddleLast : middle ≤ last) (element : model first),
    transition middle last hmiddleLast (transition first middle hfirstMiddle element) =
      transition first last (hfirstMiddle.trans hmiddleLast) element

namespace ElementarySystem

variable {indexType : Type} [LinearOrder indexType] [Nonempty indexType]
variable (system : ElementarySystem (T := T) indexType)

def systemMap (first last : indexType) (hfirstLast : first ≤ last) :
    system.model first ↪[L] system.model last :=
  (system.transition first last hfirstLast).toEmbedding

def restrictIio (bound : indexType) : ElementarySystem (T := T) (Set.Iio bound) where
  model stage := system.model stage.1
  transition first last hfirstLast :=
    system.transition first.1 last.1 hfirstLast
  map_self stage element := system.map_self stage.1 element
  map_map hfirstMiddle hmiddleLast element :=
    system.map_map hfirstMiddle hmiddleLast element

instance directedSystem : DirectedSystem (fun stage => system.model stage)
    (fun first last hfirstLast => system.systemMap first last hfirstLast) where
  map_self := by
    intro stage element
    exact system.map_self stage element
  map_map := by
    intro first middle last hfirstMiddle hmiddleLast element
    exact system.map_map hfirstMiddle hmiddleLast element

abbrev Limit :=
  L.DirectLimit (fun stage => system.model stage) system.systemMap

instance limitNonempty : Nonempty system.Limit := by
  let stage : indexType := Classical.choice inferInstance
  exact ⟨DirectLimit.of L indexType (fun current => system.model current) system.systemMap
    stage (Classical.choice inferInstance)⟩

noncomputable def limitEmbedding (stage : indexType) :
    system.model stage ↪ₑ[L] system.Limit :=
  Submission.ModelTheory.DefinableChain.directLimitElementaryEmbedding
    system.systemMap system.transition (fun _ _ _ => rfl) stage

theorem limitEmbedding_transition {first last : indexType} (hfirstLast : first ≤ last)
    (element : system.model first) :
    system.limitEmbedding last (system.transition first last hfirstLast element) =
      system.limitEmbedding first element := by
  change DirectLimit.of L indexType (fun stage => system.model stage) system.systemMap last
      (system.systemMap first last hfirstLast element) =
    DirectLimit.of L indexType (fun stage => system.model stage) system.systemMap first element
  exact DirectLimit.of_f

noncomputable def limitModel : Theory.ModelType.{0, 0, 0} T where
  Carrier := system.Limit
  is_model := by
    let stage : indexType := Classical.choice inferInstance
    exact ((system.limitEmbedding stage).theory_model_iff T).mp inferInstance

noncomputable def limitModelEmbedding (stage : indexType) :
    system.model stage ↪ₑ[L] system.limitModel :=
  system.limitEmbedding stage

omit [Nonempty indexType] in
theorem limit_countable [Countable indexType]
    [∀ stage, Countable (system.model stage)] : Countable system.Limit := by
  unfold Limit Language.DirectLimit
  infer_instance

theorem prefixLimit_countable (system : ElementarySystem (T := T) AlephOneIndex)
    [∀ stage, Countable (system.model stage)] (bound : AlephOneIndex)
    [Nonempty (Set.Iio bound)] : Countable (system.restrictIio bound).Limit := by
  letI : ∀ stage : Set.Iio bound,
      Countable ((system.restrictIio bound).model stage) :=
    fun stage => inferInstanceAs (Countable (system.model stage.1))
  exact (system.restrictIio bound).limit_countable

theorem exists_stage_tuple {tupleType : Type} [Finite tupleType]
    (tuple : tupleType → system.limitModel) :
    ∃ (stage : indexType) (stageTuple : tupleType → system.model stage),
      tuple = system.limitModelEmbedding stage ∘ stageTuple := by
  exact DirectLimit.exists_quotient_mk'_sigma_mk'_eq
    (fun stage => system.model stage) system.systemMap tuple

theorem limit_source_extension
    (stageHomogeneous : ∀ stage, IsFinitelyHomogeneous (system.model stage))
    (finiteMap : FinitePartialElementaryMap system.limitModel system.limitModel)
    (sourceElement : system.limitModel) :
    ∃ targetElement : system.limitModel,
      T.typeOf (Fin.snoc finiteMap.source sourceElement) =
        T.typeOf (Fin.snoc finiteMap.target targetElement) := by
  let combinedTuple :
      Fin finiteMap.arity ⊕ (Fin finiteMap.arity ⊕ Fin 1) → system.Limit :=
    Sum.elim finiteMap.source (Sum.elim finiteMap.target (fun _ => sourceElement))
  obtain ⟨stage, stageTuple, hstageTuple⟩ := system.exists_stage_tuple combinedTuple
  let stageSource : Fin finiteMap.arity → system.model stage :=
    fun index => stageTuple (Sum.inl index)
  let stageTarget : Fin finiteMap.arity → system.model stage :=
    fun index => stageTuple (Sum.inr (Sum.inl index))
  let stageElement : system.model stage :=
    stageTuple (Sum.inr (Sum.inr 0))
  have hsource : finiteMap.source = system.limitModelEmbedding stage ∘ stageSource := by
    funext index
    exact congrFun hstageTuple (Sum.inl index)
  have htarget : finiteMap.target = system.limitModelEmbedding stage ∘ stageTarget := by
    funext index
    exact congrFun hstageTuple (Sum.inr (Sum.inl index))
  have helement : sourceElement = system.limitModelEmbedding stage stageElement :=
    congrFun hstageTuple (Sum.inr (Sum.inr 0))
  let stageMap : FinitePartialElementaryMap (system.model stage) (system.model stage) := {
    arity := finiteMap.arity
    source := stageSource
    target := stageTarget
    type_eq := by
      calc
        T.typeOf stageSource =
            T.typeOf (system.limitModelEmbedding stage ∘ stageSource) :=
          (PairExtensionRequest.typeOf_elementaryEmbedding
            (system.limitModelEmbedding stage) stageSource).symm
        _ = T.typeOf finiteMap.source := congrArg T.typeOf hsource.symm
        _ = T.typeOf finiteMap.target := finiteMap.type_eq
        _ = T.typeOf (system.limitModelEmbedding stage ∘ stageTarget) :=
          congrArg T.typeOf htarget
        _ = T.typeOf stageTarget :=
          PairExtensionRequest.typeOf_elementaryEmbedding
            (system.limitModelEmbedding stage) stageTarget
  }
  obtain ⟨stageTargetElement, hstageTargetElement⟩ :=
    (stageHomogeneous stage stageMap).1 stageElement
  refine ⟨system.limitModelEmbedding stage stageTargetElement, ?_⟩
  calc
    T.typeOf (Fin.snoc finiteMap.source sourceElement) =
        T.typeOf (Fin.snoc stageSource stageElement) := by
      simpa only [hsource, helement, ← Fin.comp_snoc] using
        PairExtensionRequest.typeOf_elementaryEmbedding
          (system.limitModelEmbedding stage) (Fin.snoc stageSource stageElement)
    _ = T.typeOf (Fin.snoc stageTarget stageTargetElement) := hstageTargetElement
    _ = T.typeOf
        (Fin.snoc finiteMap.target (system.limitModelEmbedding stage stageTargetElement)) := by
      simpa only [htarget, ← Fin.comp_snoc] using
        (PairExtensionRequest.typeOf_elementaryEmbedding
          (system.limitModelEmbedding stage) (Fin.snoc stageTarget stageTargetElement)).symm

theorem limit_finitelyHomogeneous
    (stageHomogeneous : ∀ stage, IsFinitelyHomogeneous (system.model stage)) :
    IsFinitelyHomogeneous system.limitModel := by
  intro finiteMap
  constructor
  · exact system.limit_source_extension stageHomogeneous finiteMap
  · intro targetElement
    let reverseMap : FinitePartialElementaryMap system.limitModel system.limitModel := {
      arity := finiteMap.arity
      source := finiteMap.target
      target := finiteMap.source
      type_eq := finiteMap.type_eq.symm
    }
    obtain ⟨sourceElement, hsourceElement⟩ :=
      system.limit_source_extension stageHomogeneous reverseMap targetElement
    exact ⟨sourceElement, hsourceElement.symm⟩

theorem limit_realizedTypes_eq (reference : Theory.ModelType.{0, 0, 0} T)
    (stageTypes : ∀ stage arity,
      T.realizedTypes (system.model stage) (Fin arity) =
        T.realizedTypes reference (Fin arity))
    (arity : ℕ) :
    T.realizedTypes system.limitModel (Fin arity) =
      T.realizedTypes reference (Fin arity) := by
  apply Set.Subset.antisymm
  · rintro completeType ⟨tuple, rfl⟩
    obtain ⟨stage, stageTuple, htuple⟩ := system.exists_stage_tuple tuple
    have htype : T.typeOf tuple = T.typeOf stageTuple := by
      rw [htuple]
      exact PairExtensionRequest.typeOf_elementaryEmbedding
        (system.limitModelEmbedding stage) stageTuple
    have hrealized : T.typeOf stageTuple ∈ T.realizedTypes reference (Fin arity) := by
      rw [← stageTypes stage arity]
      exact ⟨stageTuple, rfl⟩
    obtain ⟨referenceTuple, hreferenceTuple⟩ := hrealized
    exact ⟨referenceTuple, hreferenceTuple.trans htype.symm⟩
  · rintro completeType ⟨referenceTuple, rfl⟩
    let stage : indexType := Classical.choice inferInstance
    have hrealized : T.typeOf referenceTuple ∈
        T.realizedTypes (system.model stage) (Fin arity) := by
      rw [stageTypes stage arity]
      exact ⟨referenceTuple, rfl⟩
    obtain ⟨stageTuple, hstageTuple⟩ := hrealized
    refine ⟨system.limitModelEmbedding stage ∘ stageTuple, ?_⟩
    calc
      T.typeOf (system.limitModelEmbedding stage ∘ stageTuple) =
          T.typeOf stageTuple :=
        PairExtensionRequest.typeOf_elementaryEmbedding
          (system.limitModelEmbedding stage) stageTuple
      _ = T.typeOf referenceTuple := hstageTuple

noncomputable def limitEquivReference
    (reference : Theory.ModelType.{0, 0, 0} T) [Countable reference]
    [Countable indexType] [∀ stage, Countable (system.model stage)]
    (referenceHomogeneous : IsFinitelyHomogeneous reference)
    (stageHomogeneous : ∀ stage, IsFinitelyHomogeneous (system.model stage))
    (stageTypes : ∀ stage arity,
      T.realizedTypes (system.model stage) (Fin arity) =
        T.realizedTypes reference (Fin arity)) :
    system.limitModel ≃[L] reference := by
  letI : Countable system.limitModel := by
    change Countable system.Limit
    exact system.limit_countable
  exact Classical.choice
    (PairBackAndForth.nonempty_isomorphism_of_countable_finitelyHomogeneous_realizedTypes_eq
      system.limitModel reference
      (system.limit_finitelyHomogeneous stageHomogeneous)
      referenceHomogeneous
      (system.limit_realizedTypes_eq reference stageTypes))

noncomputable def rebaseAtLimit
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    [Countable indexType] [∀ stage, Countable (system.model stage)]
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stageHomogeneous : ∀ stage, IsFinitelyHomogeneous (system.model stage))
    (stageTypes : ∀ stage arity,
      T.realizedTypes (system.model stage) (Fin arity) =
        T.realizedTypes self.pair.small (Fin arity)) :
    PairBackAndForth.SelfSimilarVaughtianPair T := by
  letI : Countable self.pair.small := self.small_countable
  exact self.rebase
    (system.limitEquivReference self.pair.small referenceHomogeneous
      stageHomogeneous stageTypes).symm

end ElementarySystem

theorem equiv_finitelyHomogeneous
    {first second : Theory.ModelType.{0, 0, 0} T}
    (equiv : first ≃[L] second) (firstHomogeneous : IsFinitelyHomogeneous first) :
    IsFinitelyHomogeneous second := by
  intro finiteMap
  let pulledMap : FinitePartialElementaryMap first first := {
    arity := finiteMap.arity
    source := equiv.symm ∘ finiteMap.source
    target := equiv.symm ∘ finiteMap.target
    type_eq := by
      calc
        T.typeOf (equiv.symm ∘ finiteMap.source) = T.typeOf finiteMap.source :=
          PairExtensionRequest.typeOf_elementaryEmbedding
            equiv.symm.toElementaryEmbedding finiteMap.source
        _ = T.typeOf finiteMap.target := finiteMap.type_eq
        _ = T.typeOf (equiv.symm ∘ finiteMap.target) :=
          (PairExtensionRequest.typeOf_elementaryEmbedding
            equiv.symm.toElementaryEmbedding finiteMap.target).symm
  }
  constructor
  · intro sourceElement
    obtain ⟨targetElement, htargetElement⟩ :=
      (firstHomogeneous pulledMap).1 (equiv.symm sourceElement)
    refine ⟨equiv targetElement, ?_⟩
    have hsourceTuple :
        equiv.symm ∘ Fin.snoc finiteMap.source sourceElement =
          Fin.snoc pulledMap.source (equiv.symm sourceElement) := by
      simpa only [pulledMap] using
        Fin.comp_snoc (equiv.symm : second → first) finiteMap.source sourceElement
    have htargetTuple :
        equiv ∘ Fin.snoc pulledMap.target targetElement =
          Fin.snoc finiteMap.target (equiv targetElement) := by
      rw [Fin.comp_snoc]
      congr 1
      funext index
      simp only [pulledMap, Function.comp_apply, equiv.apply_symm_apply]
    calc
      T.typeOf (Fin.snoc finiteMap.source sourceElement) =
          T.typeOf (equiv.symm ∘ Fin.snoc finiteMap.source sourceElement) :=
        (PairExtensionRequest.typeOf_elementaryEmbedding
          equiv.symm.toElementaryEmbedding
          (Fin.snoc finiteMap.source sourceElement)).symm
      _ = T.typeOf (Fin.snoc pulledMap.source (equiv.symm sourceElement)) :=
        congrArg T.typeOf hsourceTuple
      _ = T.typeOf (Fin.snoc pulledMap.target targetElement) := htargetElement
      _ = T.typeOf (equiv ∘ Fin.snoc pulledMap.target targetElement) :=
        (PairExtensionRequest.typeOf_elementaryEmbedding
          equiv.toElementaryEmbedding
          (Fin.snoc pulledMap.target targetElement)).symm
      _ = T.typeOf (Fin.snoc finiteMap.target (equiv targetElement)) :=
        congrArg T.typeOf htargetTuple
  · intro targetElement
    obtain ⟨sourceElement, hsourceElement⟩ :=
      (firstHomogeneous pulledMap).2 (equiv.symm targetElement)
    refine ⟨equiv sourceElement, ?_⟩
    have hsourceTuple :
        equiv ∘ Fin.snoc pulledMap.source sourceElement =
          Fin.snoc finiteMap.source (equiv sourceElement) := by
      rw [Fin.comp_snoc]
      congr 1
      funext index
      simp only [pulledMap, Function.comp_apply, equiv.apply_symm_apply]
    have htargetTuple :
        equiv.symm ∘ Fin.snoc finiteMap.target targetElement =
          Fin.snoc pulledMap.target (equiv.symm targetElement) := by
      simpa only [pulledMap] using
        Fin.comp_snoc (equiv.symm : second → first) finiteMap.target targetElement
    calc
      T.typeOf (Fin.snoc finiteMap.source (equiv sourceElement)) =
          T.typeOf (equiv ∘ Fin.snoc pulledMap.source sourceElement) :=
        congrArg T.typeOf hsourceTuple.symm
      _ = T.typeOf (Fin.snoc pulledMap.source sourceElement) :=
        PairExtensionRequest.typeOf_elementaryEmbedding
          equiv.toElementaryEmbedding
          (Fin.snoc pulledMap.source sourceElement)
      _ = T.typeOf (Fin.snoc pulledMap.target (equiv.symm targetElement)) :=
        hsourceElement
      _ = T.typeOf (equiv.symm ∘ Fin.snoc finiteMap.target targetElement) :=
        congrArg T.typeOf htargetTuple.symm
      _ = T.typeOf (Fin.snoc finiteMap.target targetElement) :=
        PairExtensionRequest.typeOf_elementaryEmbedding
          equiv.symm.toElementaryEmbedding
          (Fin.snoc finiteMap.target targetElement)

theorem equiv_realizedTypes_eq
    {first second : Theory.ModelType.{0, 0, 0} T}
    (equiv : first ≃[L] second) (arity : ℕ) :
    T.realizedTypes first (Fin arity) = T.realizedTypes second (Fin arity) := by
  apply Set.Subset.antisymm
  · rintro completeType ⟨tuple, rfl⟩
    refine ⟨equiv ∘ tuple, ?_⟩
    exact PairExtensionRequest.typeOf_elementaryEmbedding equiv.toElementaryEmbedding tuple
  · rintro completeType ⟨tuple, rfl⟩
    refine ⟨equiv.symm ∘ tuple, ?_⟩
    exact PairExtensionRequest.typeOf_elementaryEmbedding
      equiv.symm.toElementaryEmbedding tuple

inductive StageKind (stage : AlephOneIndex) where
  | initial (hstage : IsMin stage)
  | successor (predecessor : AlephOneIndex) (hpredecessor : predecessor ⋖ stage)
  | limit (hstage : Order.IsSuccLimit stage)

noncomputable def stageKind (stage : AlephOneIndex) : StageKind stage := by
  by_cases hstage : IsMin stage
  · exact .initial hstage
  by_cases hlimit : Order.IsSuccLimit stage
  · exact .limit hlimit
  have hnotPrelimit : ¬ Order.IsSuccPrelimit stage :=
    ((Order.not_isSuccLimit_iff.mp hlimit).resolve_left hstage)
  exact .successor _ (Order.not_isSuccPrelimit_iff.mp hnotPrelimit).choose_spec

noncomputable instance alephOneOrderBot : OrderBot AlephOneIndex :=
  WellFoundedLT.toOrderBot AlephOneIndex

noncomputable instance alephOneSuccOrder : SuccOrder AlephOneIndex :=
  SuccOrder.ofLinearWellFoundedLT AlephOneIndex

noncomputable instance alephOneNoMaxOrder : NoMaxOrder AlephOneIndex :=
  Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 1)

/-- Bundled models of `T` with elementary embeddings as morphisms. -/
structure ElementaryModel (T : L.Theory) where
  model : Theory.ModelType.{0, 0, 0} T

namespace ElementaryModel

open CategoryTheory

instance category : Category (ElementaryModel T) where
  Hom first second := first.model ↪ₑ[L] second.model
  id model := ElementaryEmbedding.refl L model.model
  comp firstSecond secondThird := secondThird.comp firstSecond
  assoc := by intros; rfl
  id_comp := by
    intro first second embedding
    exact ElementaryEmbedding.ext fun _ => rfl
  comp_id := by
    intro first second embedding
    exact ElementaryEmbedding.ext fun _ => rfl

abbrev toElementaryEmbedding {first second : ElementaryModel T}
    (map : first ⟶ second) : first.model ↪ₑ[L] second.model := map

noncomputable def modelEquivOfIso {first second : ElementaryModel T}
    (iso : first ≅ second) : first.model ≃[L] second.model := by
  let forward := toElementaryEmbedding iso.hom
  let reverse := toElementaryEmbedding iso.inv
  exact {
    toEquiv := {
      toFun := forward
      invFun := reverse
      left_inv := fun element => by
        exact congrArg
          (fun map : first ⟶ first => toElementaryEmbedding map element)
          iso.hom_inv_id
      right_inv := fun element => by
        exact congrArg
          (fun map : second ⟶ second => toElementaryEmbedding map element)
          iso.inv_hom_id
    }
    map_fun' := forward.map_fun
    map_rel' := forward.map_rel
  }

variable {indexType : Type} [LinearOrder indexType] [Nonempty indexType]

noncomputable def diagramSystem (diagram : indexType ⥤ ElementaryModel T) :
    ElementarySystem (T := T) indexType where
  model stage := (diagram.obj stage).model
  transition first last hfirstLast := diagram.map (homOfLE hfirstLast)
  map_self stage element := by
    exact congrArg
      (fun embedding : (diagram.obj stage).model ↪ₑ[L] (diagram.obj stage).model =>
        embedding element)
      (diagram.map_id stage)
  map_map hfirstMiddle hmiddleLast element := by
    have hmap := diagram.map_comp
      (homOfLE hfirstMiddle) (homOfLE hmiddleLast)
    have hpoint := congrArg
      (fun embedding : (diagram.obj _).model ↪ₑ[L] (diagram.obj _).model =>
        embedding element) hmap
    exact hpoint.symm

noncomputable def colimitCocone (diagram : indexType ⥤ ElementaryModel T) :
    Limits.Cocone diagram where
  pt := ⟨(diagramSystem diagram).limitModel⟩
  ι := {
    app := fun stage => (diagramSystem diagram).limitModelEmbedding stage
    naturality := by
      intro first last map
      apply ElementaryEmbedding.ext
      intro element
      change (diagramSystem diagram).limitModelEmbedding last
          ((diagramSystem diagram).transition first last (leOfHom map) element) =
        (diagramSystem diagram).limitModelEmbedding first element
      exact (diagramSystem diagram).limitEmbedding_transition (leOfHom map) element
  }

noncomputable def colimitDesc (diagram : indexType ⥤ ElementaryModel T)
    (cocone : Limits.Cocone diagram) :
    (colimitCocone diagram).pt ⟶ cocone.pt := by
  let system := diagramSystem diagram
  let elementaryComponent : ∀ stage, system.model stage ↪ₑ[L] cocone.pt.model :=
    fun stage => cocone.ι.app stage
  let component : ∀ stage, system.model stage ↪[L] cocone.pt.model :=
    fun stage => (elementaryComponent stage).toEmbedding
  have hcomponent : ∀ first last hfirstLast element,
      component last (system.systemMap first last hfirstLast element) =
        component first element := by
    intro first last hfirstLast element
    have hnaturality := cocone.w (homOfLE hfirstLast)
    exact congrArg
      (fun embedding : (diagram.obj first).model ↪ₑ[L] cocone.pt.model =>
        embedding element) hnaturality
  let underlying : system.Limit ↪[L] cocone.pt.model :=
    FirstOrder.Language.DirectLimit.lift L indexType
      (fun stage => system.model stage) system.systemMap component hcomponent
  let underlyingModel : system.limitModel ↪[L] cocone.pt.model := underlying
  change system.limitModel ↪ₑ[L] cocone.pt.model
  exact {
    toFun := underlyingModel
    map_formula' := by
      intro arity formula tuple
      obtain ⟨stage, stageTuple, htuple⟩ := system.exists_stage_tuple tuple
      have hdescTuple : underlyingModel ∘ system.limitModelEmbedding stage ∘ stageTuple =
          elementaryComponent stage ∘ stageTuple := by
        funext index
        exact FirstOrder.Language.DirectLimit.lift_of
          component hcomponent (stageTuple index)
      rw [htuple, hdescTuple]
      exact (elementaryComponent stage).map_formula formula stageTuple |>.trans
        ((system.limitModelEmbedding stage).map_formula formula stageTuple).symm
  }

theorem colimitDesc_ι (diagram : indexType ⥤ ElementaryModel T)
    (cocone : Limits.Cocone diagram) (stage : indexType)
    (element : (diagram.obj stage).model) :
    toElementaryEmbedding (colimitDesc diagram cocone)
        (toElementaryEmbedding ((colimitCocone diagram).ι.app stage) element) =
      toElementaryEmbedding (cocone.ι.app stage) element := by
  let system := diagramSystem diagram
  let elementaryComponent : ∀ current, system.model current ↪ₑ[L] cocone.pt.model :=
    fun current => cocone.ι.app current
  let component : ∀ current, system.model current ↪[L] cocone.pt.model :=
    fun current => (elementaryComponent current).toEmbedding
  have hcomponent : ∀ first last hfirstLast current,
      component last (system.systemMap first last hfirstLast current) =
        component first current := by
    intro first last hfirstLast current
    have hnaturality := cocone.w (homOfLE hfirstLast)
    exact congrArg
      (fun embedding : (diagram.obj first).model ↪ₑ[L] cocone.pt.model =>
        embedding current) hnaturality
  change (FirstOrder.Language.DirectLimit.lift L indexType
      (fun current => system.model current) system.systemMap component hcomponent)
      (system.limitModelEmbedding stage element) = elementaryComponent stage element
  exact FirstOrder.Language.DirectLimit.lift_of component hcomponent element

noncomputable def colimitIsColimit (diagram : indexType ⥤ ElementaryModel T) :
    Limits.IsColimit (colimitCocone diagram) :=
  Limits.IsColimit.mk
    (colimitDesc diagram)
    (fun cocone stage => by
      change (toElementaryEmbedding (colimitDesc diagram cocone)).comp
          (toElementaryEmbedding ((colimitCocone diagram).ι.app stage)) =
        toElementaryEmbedding (cocone.ι.app stage)
      apply ElementaryEmbedding.ext
      exact fun element => colimitDesc_ι diagram cocone stage element)
    (fun cocone candidate hcandidate => by
      change toElementaryEmbedding candidate =
        toElementaryEmbedding (colimitDesc diagram cocone)
      apply ElementaryEmbedding.ext
      intro element
      change (diagramSystem diagram).Limit at element
      refine FirstOrder.Language.DirectLimit.inductionOn element ?_
      intro stage stageElement
      have hcandidateElement :
          toElementaryEmbedding candidate
              (toElementaryEmbedding ((colimitCocone diagram).ι.app stage) stageElement) =
            toElementaryEmbedding (cocone.ι.app stage) stageElement :=
        congrArg
          (fun embedding : (diagram.obj stage).model ↪ₑ[L] cocone.pt.model =>
            embedding stageElement)
          (hcandidate stage)
      exact hcandidateElement.trans
        (colimitDesc_ι diagram cocone stage stageElement).symm)

noncomputable instance hasColimit (diagram : indexType ⥤ ElementaryModel T) :
    Limits.HasColimit diagram :=
  ⟨⟨⟨colimitCocone diagram, colimitIsColimit diagram⟩⟩⟩

noncomputable instance hasColimitsOfShape :
    Limits.HasColimitsOfShape indexType (ElementaryModel T) where
  has_colimit := hasColimit

noncomputable def successorModel
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (current : ElementaryModel T) : ElementaryModel T := by
  classical
  exact if hisomorphic : Nonempty (self.pair.small ≃[L] current.model) then
      ⟨(self.rebase (Classical.choice hisomorphic)).pair.large⟩
    else
      current

noncomputable def toSuccessor
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (current : ElementaryModel T) : current ⟶ successorModel self current := by
  classical
  rw [successorModel]
  split_ifs with hisomorphic
  · exact (self.rebase (Classical.choice hisomorphic)).pair.embedding
  · exact 𝟙 current

noncomputable def successorStructure
    (self : PairBackAndForth.SelfSimilarVaughtianPair T) :
    CategoryTheory.SmallObject.SuccStruct (ElementaryModel T) where
  X₀ := ⟨self.pair.small⟩
  succ := successorModel self
  toSucc := toSuccessor self

noncomputable instance alephOneHasIteration :
    Limits.HasIterationOfShape AlephOneIndex (ElementaryModel T) where
  hasColimitsOfShape_of_isSuccLimit stage hstage := by
    letI : Nonempty (Set.Iio stage) := hstage.nonempty_Iio.to_subtype
    infer_instance
  hasColimitsOfShape := by infer_instance

noncomputable def chainFunctor
    (self : PairBackAndForth.SelfSimilarVaughtianPair T) :
    AlephOneIndex ⥤ ElementaryModel T :=
  (successorStructure self).iterationFunctor AlephOneIndex

noncomputable def chainSystem
    (self : PairBackAndForth.SelfSimilarVaughtianPair T) :
    ElementarySystem (T := T) AlephOneIndex :=
  diagramSystem (chainFunctor self)

theorem chainStage_isomorphic
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stage : AlephOneIndex) :
    Nonempty (self.pair.small ≃[L] (chainFunctor self).obj stage |>.model) := by
  letI : (chainFunctor self).IsWellOrderContinuous := by
    dsimp only [chainFunctor]
    infer_instance
  induction stage using SuccOrder.limitRecOn with
  | isMin stage hstage =>
      obtain rfl : stage = ⊥ := hstage.eq_bot
      exact ⟨(modelEquivOfIso
        ((successorStructure self).iterationFunctorObjBotIso AlephOneIndex)).symm⟩
  | succ stage hstage ih =>
      let currentIso := Classical.choice ih
      have hisomorphic : Nonempty
          (self.pair.small ≃[L] (chainFunctor self).obj stage |>.model) :=
        ⟨currentIso⟩
      let smallToSuccessor : self.pair.small ≃[L]
          (successorModel self ((chainFunctor self).obj stage)).model := by
        rw [successorModel, dif_pos hisomorphic]
        exact self.largeEquivSmall.symm
      let successorToStage :
          (successorModel self ((chainFunctor self).obj stage)).model ≃[L]
            (chainFunctor self).obj (Order.succ stage) |>.model :=
        modelEquivOfIso
          ((successorStructure self).iterationFunctorObjSuccIso stage hstage).symm
      exact ⟨successorToStage.comp smallToSuccessor⟩
  | isSuccLimit stage hstage ih =>
      letI : Nonempty (Set.Iio stage) := hstage.nonempty_Iio.to_subtype
      let diagram : Set.Iio stage ⥤ ElementaryModel T :=
        (Set.principalSegIio stage).monotone.functor ⋙ chainFunctor self
      let system := diagramSystem diagram
      let stageIso (current : Set.Iio stage) :
          self.pair.small ≃[L] system.model current :=
        Classical.choice (ih current.1 current.2)
      letI : Countable self.pair.small := self.small_countable
      letI : ∀ current : Set.Iio stage, Countable (system.model current) :=
        fun current => Countable.of_equiv self.pair.small (stageIso current).toEquiv
      let rebasedLimit := system.rebaseAtLimit self referenceHomogeneous
        (fun current => equiv_finitelyHomogeneous (stageIso current) referenceHomogeneous)
        (fun current arity => (equiv_realizedTypes_eq (stageIso current) arity).symm)
      let smallToLimit : self.pair.small ≃[L] system.limitModel :=
        rebasedLimit.largeEquivSmall.comp self.largeEquivSmall.symm
      let stageCocone := (Set.principalSegIio stage).cocone (chainFunctor self)
      let directToStage : (colimitCocone diagram).pt ≅ stageCocone.pt :=
        (colimitIsColimit diagram).coconePointUniqueUpToIso
          ((chainFunctor self).isColimitOfIsWellOrderContinuous stage hstage)
      let limitToStage : system.limitModel ≃[L]
          (chainFunctor self).obj stage |>.model :=
        modelEquivOfIso directToStage
      exact ⟨limitToStage.comp smallToLimit⟩

noncomputable def chainStageEquiv
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stage : AlephOneIndex) :
    self.pair.small ≃[L] (chainSystem self).model stage :=
  Classical.choice (chainStage_isomorphic self referenceHomogeneous stage)

theorem chainStage_card
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stage : AlephOneIndex) :
    #((chainSystem self).model stage) = ℵ₀ :=
  (Cardinal.mk_congr (chainStageEquiv self referenceHomogeneous stage).toEquiv).symm.trans
    self.small_card

theorem chainStage_countable
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stage : AlephOneIndex) :
    Countable ((chainSystem self).model stage) :=
  Cardinal.mk_le_aleph0_iff.mp (chainStage_card self referenceHomogeneous stage).le

theorem chainStage_finitelyHomogeneous
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stage : AlephOneIndex) :
    IsFinitelyHomogeneous ((chainSystem self).model stage) :=
  equiv_finitelyHomogeneous (chainStageEquiv self referenceHomogeneous stage)
    referenceHomogeneous

theorem chainStage_realizedTypes_eq
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stage : AlephOneIndex) (arity : ℕ) :
    T.realizedTypes ((chainSystem self).model stage) (Fin arity) =
      T.realizedTypes self.pair.small (Fin arity) :=
  (equiv_realizedTypes_eq (chainStageEquiv self referenceHomogeneous stage) arity).symm

/-- The coherent `ω₁`-iteration together with its fixed-reference invariants. -/
structure SelfSimilarAlephOneChain
    (self : PairBackAndForth.SelfSimilarVaughtianPair T) where
  system : ElementarySystem (T := T) AlephOneIndex
  stageEquiv : ∀ stage, self.pair.small ≃[L] system.model stage
  stage_card : ∀ stage, #(system.model stage) = ℵ₀
  stageHomogeneous : ∀ stage, IsFinitelyHomogeneous (system.model stage)
  stageTypes : ∀ stage arity,
    T.realizedTypes (system.model stage) (Fin arity) =
      T.realizedTypes self.pair.small (Fin arity)

noncomputable def selfSimilarAlephOneChain
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small) :
    SelfSimilarAlephOneChain self where
  system := chainSystem self
  stageEquiv := chainStageEquiv self referenceHomogeneous
  stage_card := chainStage_card self referenceHomogeneous
  stageHomogeneous := chainStage_finitelyHomogeneous self referenceHomogeneous
  stageTypes := chainStage_realizedTypes_eq self referenceHomogeneous

theorem chainSystem_transition_succ
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (stage : AlephOneIndex) (hstage : ¬ IsMax stage) :
    (chainSystem self).transition stage (Order.succ stage) (Order.le_succ stage) =
      (toElementaryEmbedding
        ((successorStructure self).iterationFunctorObjSuccIso stage hstage).inv).comp
        (toElementaryEmbedding (toSuccessor self ((chainFunctor self).obj stage))) := by
  change toElementaryEmbedding
      ((chainFunctor self).map (homOfLE (Order.le_succ stage))) = _
  exact (successorStructure self).iterationFunctor_map_succ stage hstage

end ElementaryModel

/-- A model equipped with a distinguished tuple. -/
structure PointedElementaryModel (T : L.Theory) (parameterType : Type) where
  model : Theory.ModelType.{0, 0, 0} T
  parameters : parameterType → model

/-- An elementary embedding preserving the distinguished tuple. -/
structure PointedElementaryEmbedding {parameterType : Type}
    (first second : PointedElementaryModel T parameterType) where
  embedding : first.model ↪ₑ[L] second.model
  map_parameters : ∀ index, embedding (first.parameters index) = second.parameters index

/-- A model isomorphism preserving the distinguished tuple. -/
structure PointedModelEquiv {parameterType : Type}
    (first second : PointedElementaryModel T parameterType) where
  equiv : first.model ≃[L] second.model
  map_parameters : ∀ index, equiv (first.parameters index) = second.parameters index

namespace PointedElementaryModel

open CategoryTheory

variable {parameterType : Type}

def PointedModelEquiv.symm {first second : PointedElementaryModel T parameterType}
    (equiv : PointedModelEquiv first second) : PointedModelEquiv second first where
  equiv := equiv.equiv.symm
  map_parameters := by
    intro index
    rw [← equiv.map_parameters]
    exact Language.Equiv.symm_apply_apply _ _

def PointedModelEquiv.comp
    {first middle last : PointedElementaryModel T parameterType}
    (middleLast : PointedModelEquiv middle last)
    (firstMiddle : PointedModelEquiv first middle) : PointedModelEquiv first last where
  equiv := middleLast.equiv.comp firstMiddle.equiv
  map_parameters := by
    intro index
    rw [Language.Equiv.comp_apply, firstMiddle.map_parameters, middleLast.map_parameters]

@[ext]
theorem hom_ext {first second : PointedElementaryModel T parameterType}
    {left right : PointedElementaryEmbedding first second}
    (hequal : left.embedding = right.embedding) : left = right := by
  cases left
  cases right
  simp only [PointedElementaryEmbedding.mk.injEq]
  exact hequal

instance category : Category (PointedElementaryModel T parameterType) where
  Hom := PointedElementaryEmbedding
  id model := {
    embedding := ElementaryEmbedding.refl L model.model
    map_parameters := fun _ => rfl
  }
  comp firstSecond secondThird := {
    embedding := secondThird.embedding.comp firstSecond.embedding
    map_parameters := fun index => by
      rw [ElementaryEmbedding.comp_apply, firstSecond.map_parameters,
        secondThird.map_parameters]
  }
  assoc := by intros; apply hom_ext; rfl
  id_comp := by intros; apply hom_ext; exact ElementaryEmbedding.ext fun _ => rfl
  comp_id := by intros; apply hom_ext; exact ElementaryEmbedding.ext fun _ => rfl

abbrev toPointedEmbedding {first second : PointedElementaryModel T parameterType}
    (map : first ⟶ second) : PointedElementaryEmbedding first second := map

@[simp]
theorem cast_pointedEmbedding_apply
    {first second third : PointedElementaryModel T parameterType}
    (hequal : second = third) (map : PointedElementaryEmbedding first second)
    (element : first.model) :
    cast (congrArg (fun pointed => pointed.model.Carrier) hequal).symm
        ((cast (congrArg (PointedElementaryEmbedding first) hequal) map).embedding element) =
      map.embedding element := by
  cases hequal
  rfl

theorem realize_cast_pointed
    {first second : PointedElementaryModel T parameterType}
    (hequal : first = second) (formula : L.Formula (Fin 1 ⊕ parameterType))
    (element : first.model)
    (hrealize : formula.Realize
      (Sum.elim (fun _ : Fin 1 => element) first.parameters)) :
    formula.Realize
      (Sum.elim
        (fun _ : Fin 1 => cast
          (congrArg (fun pointed => pointed.model.Carrier) hequal) element)
        second.parameters) := by
  cases hequal
  exact hrealize

theorem pointedEmbedding_realize_iff
    {first second : PointedElementaryModel T parameterType}
    (map : PointedElementaryEmbedding first second)
    (formula : L.Formula (Fin 1 ⊕ parameterType)) (element : first.model) :
    formula.Realize (Sum.elim (fun _ : Fin 1 => element) first.parameters) ↔
      formula.Realize
        (Sum.elim (fun _ : Fin 1 => map.embedding element) second.parameters) := by
  have htuple : map.embedding ∘
        Sum.elim (fun _ : Fin 1 => element) first.parameters =
      Sum.elim (fun _ : Fin 1 => map.embedding element) second.parameters := by
    funext index
    cases index with
    | inl index => rfl
    | inr index => exact map.map_parameters index
  rw [← htuple]
  exact (map.embedding.map_formula formula _).symm

def PointedModelEquiv.solutionEquiv
    {arity : ℕ} {first second : PointedElementaryModel T (Fin arity)}
    (equiv : PointedModelEquiv first second)
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) :
    FormulaSolution first.model formula first.parameters ≃
      FormulaSolution second.model formula second.parameters := by
  let forward : PointedElementaryEmbedding first second := {
    embedding := equiv.equiv.toElementaryEmbedding
    map_parameters := equiv.map_parameters
  }
  let reverseEquiv := PointedModelEquiv.symm equiv
  let reverse : PointedElementaryEmbedding second first := {
    embedding := reverseEquiv.equiv.toElementaryEmbedding
    map_parameters := reverseEquiv.map_parameters
  }
  exact {
    toFun := fun solution =>
      ⟨forward.embedding solution.1,
        (pointedEmbedding_realize_iff forward formula solution.1).mp solution.2⟩
    invFun := fun solution =>
      ⟨reverse.embedding solution.1,
        (pointedEmbedding_realize_iff reverse formula solution.1).mp solution.2⟩
    left_inv := fun solution => by
      apply Subtype.ext
      exact Language.Equiv.symm_apply_apply _ _
    right_inv := fun solution => by
      apply Subtype.ext
      exact Language.Equiv.apply_symm_apply _ _
  }

noncomputable def pointedEquivOfIso {first second : PointedElementaryModel T parameterType}
    (iso : first ≅ second) : PointedModelEquiv first second := by
  let forward := (toPointedEmbedding iso.hom).embedding
  let reverse := (toPointedEmbedding iso.inv).embedding
  exact {
    equiv := {
      toEquiv := {
        toFun := forward
        invFun := reverse
        left_inv := fun element => by
          exact congrArg
            (fun map : first ⟶ first => (toPointedEmbedding map).embedding element)
            iso.hom_inv_id
        right_inv := fun element => by
          exact congrArg
            (fun map : second ⟶ second => (toPointedEmbedding map).embedding element)
            iso.inv_hom_id
      }
      map_fun' := forward.map_fun
      map_rel' := forward.map_rel
    }
    map_parameters := (toPointedEmbedding iso.hom).map_parameters
  }

def forgetFunctor :
    PointedElementaryModel T parameterType ⥤ ElementaryModel T where
  obj model := ⟨model.model⟩
  map embedding := embedding.embedding
  map_id _ := rfl
  map_comp _ _ := rfl

variable {indexType : Type} [LinearOrder indexType] [Nonempty indexType]

abbrev underlyingDiagram (diagram : indexType ⥤ PointedElementaryModel T parameterType) :
    indexType ⥤ ElementaryModel T :=
  diagram ⋙ forgetFunctor

abbrev diagramSystem (diagram : indexType ⥤ PointedElementaryModel T parameterType) :
    ElementarySystem (T := T) indexType :=
  ElementaryModel.diagramSystem (underlyingDiagram diagram)

noncomputable def colimitParameters
    (diagram : indexType ⥤ PointedElementaryModel T parameterType) :
    parameterType → (diagramSystem diagram).limitModel :=
  let base : indexType := Classical.choice inferInstance
  fun index => (diagramSystem diagram).limitModelEmbedding base
    ((diagram.obj base).parameters index)

noncomputable def colimitPoint
    (diagram : indexType ⥤ PointedElementaryModel T parameterType) :
    PointedElementaryModel T parameterType where
  model := (diagramSystem diagram).limitModel
  parameters := colimitParameters diagram

noncomputable def colimitLeg
    (diagram : indexType ⥤ PointedElementaryModel T parameterType) (stage : indexType) :
    PointedElementaryEmbedding (diagram.obj stage) (colimitPoint diagram) where
  embedding := (diagramSystem diagram).limitModelEmbedding stage
  map_parameters := by
    intro index
    let base : indexType := Classical.choice inferInstance
    change (diagramSystem diagram).limitModelEmbedding stage
        ((diagram.obj stage).parameters index) =
      (diagramSystem diagram).limitModelEmbedding base
        ((diagram.obj base).parameters index)
    rcases le_total base stage with hbaseStage | hstageBase
    · calc
        (diagramSystem diagram).limitModelEmbedding stage
            ((diagram.obj stage).parameters index) =
            (diagramSystem diagram).limitModelEmbedding stage
              ((diagramSystem diagram).transition base stage hbaseStage
                ((diagram.obj base).parameters index)) := by
          congr 1
          exact ((toPointedEmbedding (diagram.map (homOfLE hbaseStage))).map_parameters
            index).symm
        _ = (diagramSystem diagram).limitModelEmbedding base
              ((diagram.obj base).parameters index) :=
          (diagramSystem diagram).limitEmbedding_transition hbaseStage _
    · calc
        (diagramSystem diagram).limitModelEmbedding stage
            ((diagram.obj stage).parameters index) =
            (diagramSystem diagram).limitModelEmbedding base
              ((diagramSystem diagram).transition stage base hstageBase
                ((diagram.obj stage).parameters index)) :=
          ((diagramSystem diagram).limitEmbedding_transition hstageBase _).symm
        _ = (diagramSystem diagram).limitModelEmbedding base
              ((diagram.obj base).parameters index) := by
          congr 1
          exact (toPointedEmbedding (diagram.map (homOfLE hstageBase))).map_parameters index

noncomputable def colimitCocone
    (diagram : indexType ⥤ PointedElementaryModel T parameterType) :
    Limits.Cocone diagram where
  pt := colimitPoint diagram
  ι := {
    app := colimitLeg diagram
    naturality := by
      intro first last map
      apply hom_ext
      apply ElementaryEmbedding.ext
      intro element
      change (diagramSystem diagram).limitModelEmbedding last
          ((diagramSystem diagram).transition first last (leOfHom map) element) =
        (diagramSystem diagram).limitModelEmbedding first element
      exact (diagramSystem diagram).limitEmbedding_transition (leOfHom map) element
  }

def forgetCocone (diagram : indexType ⥤ PointedElementaryModel T parameterType)
    (cocone : Limits.Cocone diagram) : Limits.Cocone (underlyingDiagram diagram) where
  pt := ⟨cocone.pt.model⟩
  ι := {
    app := fun stage => (toPointedEmbedding (cocone.ι.app stage)).embedding
    naturality := by
      intro first last map
      exact congrArg PointedElementaryEmbedding.embedding (cocone.w map)
  }

noncomputable def colimitDesc
    (diagram : indexType ⥤ PointedElementaryModel T parameterType)
    (cocone : Limits.Cocone diagram) :
    (colimitCocone diagram).pt ⟶ cocone.pt where
  embedding := ElementaryModel.colimitDesc (underlyingDiagram diagram)
    (forgetCocone diagram cocone)
  map_parameters := by
    intro index
    let base : indexType := Classical.choice inferInstance
    have hdesc : ElementaryModel.toElementaryEmbedding
          (ElementaryModel.colimitDesc (underlyingDiagram diagram)
            (forgetCocone diagram cocone))
          ((diagramSystem diagram).limitModelEmbedding base
            ((diagram.obj base).parameters index)) =
          (toPointedEmbedding (cocone.ι.app base)).embedding
            ((diagram.obj base).parameters index) :=
      ElementaryModel.colimitDesc_ι (underlyingDiagram diagram)
        (forgetCocone diagram cocone) base ((diagram.obj base).parameters index)
    exact hdesc.trans ((toPointedEmbedding (cocone.ι.app base)).map_parameters index)

noncomputable def colimitIsColimit
    (diagram : indexType ⥤ PointedElementaryModel T parameterType) :
    Limits.IsColimit (colimitCocone diagram) :=
  Limits.IsColimit.mk
    (colimitDesc diagram)
    (fun cocone stage => by
      apply hom_ext
      exact ElementaryEmbedding.ext fun element =>
        ElementaryModel.colimitDesc_ι (underlyingDiagram diagram)
          (forgetCocone diagram cocone) stage element)
    (fun cocone candidate hcandidate => by
      apply hom_ext
      exact (ElementaryModel.colimitIsColimit (underlyingDiagram diagram)).uniq
        (forgetCocone diagram cocone) candidate.embedding
        (fun stage => congrArg PointedElementaryEmbedding.embedding (hcandidate stage)))

noncomputable instance hasColimit
    (diagram : indexType ⥤ PointedElementaryModel T parameterType) :
    Limits.HasColimit diagram :=
  ⟨⟨⟨colimitCocone diagram, colimitIsColimit diagram⟩⟩⟩

noncomputable instance hasColimitsOfShape :
    Limits.HasColimitsOfShape indexType (PointedElementaryModel T parameterType) where
  has_colimit := hasColimit

abbrev SelfParameterType (self : PairBackAndForth.SelfSimilarVaughtianPair T) :=
  Fin self.pair.arity

def referencePoint (self : PairBackAndForth.SelfSimilarVaughtianPair T) :
    PointedElementaryModel T (SelfParameterType self) where
  model := self.pair.small
  parameters := self.pair.parameters

noncomputable def activeSuccessorModel
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (current : PointedElementaryModel T (SelfParameterType self))
    (hisomorphic : Nonempty (PointedModelEquiv (referencePoint self) current)) :
    PointedElementaryModel T (SelfParameterType self) :=
  let rebased := self.rebase (Classical.choice hisomorphic).equiv
  {
    model := rebased.pair.large
    parameters := rebased.pair.embedding ∘ rebased.pair.parameters
  }

set_option backward.isDefEq.respectTransparency false in
noncomputable def toActiveSuccessor
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (current : PointedElementaryModel T (SelfParameterType self))
    (hisomorphic : Nonempty (PointedModelEquiv (referencePoint self) current)) :
    PointedElementaryEmbedding current (activeSuccessorModel self current hisomorphic) := by
  let pointedIso := Classical.choice hisomorphic
  exact {
    embedding := (self.rebase pointedIso.equiv).pair.embedding
    map_parameters := by
      intro index
      change (self.rebase pointedIso.equiv).pair.embedding (current.parameters index) =
        (self.rebase pointedIso.equiv).pair.embedding
          ((self.rebase pointedIso.equiv).pair.parameters index)
      congr 1
      rw [PairBackAndForth.SelfSimilarVaughtianPair.rebase_parameters_apply]
      exact (pointedIso.map_parameters index).symm
  }

noncomputable def successorModel
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (current : PointedElementaryModel T (SelfParameterType self)) :
    PointedElementaryModel T (SelfParameterType self) := by
  classical
  exact if hisomorphic : Nonempty (PointedModelEquiv (referencePoint self) current) then
    activeSuccessorModel self current hisomorphic
  else
    current

noncomputable def toSuccessor
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (current : PointedElementaryModel T (SelfParameterType self)) :
    current ⟶ successorModel self current := by
  classical
  rw [successorModel]
  split_ifs with hisomorphic
  · exact toActiveSuccessor self current hisomorphic
  · exact 𝟙 current

set_option backward.isDefEq.respectTransparency false in
theorem toSuccessor_not_surjective
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (current : PointedElementaryModel T (SelfParameterType self))
    (hisomorphic : Nonempty (PointedModelEquiv (referencePoint self) current)) :
    ¬Function.Surjective
      (toPointedEmbedding (toSuccessor self current)).embedding := by
  classical
  have hmodel : successorModel self current =
      activeSuccessorModel self current hisomorphic := by
    rw [successorModel, dif_pos hisomorphic]
  let hcarrier : (successorModel self current).model.Carrier =
      (activeSuccessorModel self current hisomorphic).model.Carrier :=
    congrArg (fun pointed => pointed.model.Carrier) hmodel
  let htarget : activeSuccessorModel self current hisomorphic =
      successorModel self current := hmodel.symm
  have hmap : toSuccessor self current =
      cast (congrArg (PointedElementaryEmbedding current) htarget)
        (toActiveSuccessor self current hisomorphic) := by
    simp [toSuccessor, dif_pos hisomorphic]
  have hpoint (element : current.model) :
      cast hcarrier ((toPointedEmbedding (toSuccessor self current)).embedding element) =
        (toActiveSuccessor self current hisomorphic).embedding element := by
    rw [hmap]
    simp [htarget]
  intro hsurjective
  apply (self.rebase (Classical.choice hisomorphic).equiv).pair.proper
  intro target
  obtain ⟨source, hsource⟩ := hsurjective (cast hcarrier.symm target)
  refine ⟨source, ?_⟩
  calc
    (self.rebase (Classical.choice hisomorphic).equiv).pair.embedding source =
        (toActiveSuccessor self current hisomorphic).embedding source := rfl
    _ = cast hcarrier
        ((toPointedEmbedding (toSuccessor self current)).embedding source) :=
      (hpoint source).symm
    _ = cast hcarrier (cast hcarrier.symm target) := congrArg (cast hcarrier) hsource
    _ = target := by simp

theorem activeSuccessor_noNewSolutions
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (current : PointedElementaryModel T (SelfParameterType self))
    (hisomorphic : Nonempty (PointedModelEquiv (referencePoint self) current))
    (element : (activeSuccessorModel self current hisomorphic).model)
    (hrealize : self.pair.formula.Realize
      (Sum.elim (fun _ : Fin 1 => element)
        (activeSuccessorModel self current hisomorphic).parameters)) :
    ∃ source : current.model,
      (toActiveSuccessor self current hisomorphic).embedding source = element := by
  exact (self.rebase (Classical.choice hisomorphic).equiv).pair.noNewSolutions element hrealize

theorem toSuccessor_noNewSolutions
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (current : PointedElementaryModel T (SelfParameterType self))
    (hisomorphic : Nonempty (PointedModelEquiv (referencePoint self) current))
    (element : (successorModel self current).model)
    (hrealize : self.pair.formula.Realize
      (Sum.elim (fun _ : Fin 1 => element) (successorModel self current).parameters)) :
    ∃ source : current.model,
      (toPointedEmbedding (toSuccessor self current)).embedding source = element := by
  classical
  have hmodel : successorModel self current =
      activeSuccessorModel self current hisomorphic := by
    rw [successorModel, dif_pos hisomorphic]
  let hcarrier : (successorModel self current).model.Carrier =
      (activeSuccessorModel self current hisomorphic).model.Carrier :=
    congrArg (fun pointed => pointed.model.Carrier) hmodel
  let htarget : activeSuccessorModel self current hisomorphic =
      successorModel self current := hmodel.symm
  have hmap : toSuccessor self current =
      cast (congrArg (PointedElementaryEmbedding current) htarget)
        (toActiveSuccessor self current hisomorphic) := by
    simp [toSuccessor, dif_pos hisomorphic]
  have hpoint (source : current.model) :
      cast hcarrier ((toPointedEmbedding (toSuccessor self current)).embedding source) =
        (toActiveSuccessor self current hisomorphic).embedding source := by
    rw [hmap]
    simp [htarget]
  have hrealizeActive : self.pair.formula.Realize
      (Sum.elim (fun _ : Fin 1 => cast hcarrier element)
        (activeSuccessorModel self current hisomorphic).parameters) :=
    realize_cast_pointed hmodel self.pair.formula element hrealize
  obtain ⟨source, hsource⟩ :=
    activeSuccessor_noNewSolutions self current hisomorphic (cast hcarrier element)
      hrealizeActive
  refine ⟨source, ?_⟩
  have hcast : cast hcarrier
      ((toPointedEmbedding (toSuccessor self current)).embedding source) =
        cast hcarrier element := (hpoint source).trans hsource
  have huncast := congrArg (cast hcarrier.symm) hcast
  simpa using huncast

noncomputable def successorStructure
    (self : PairBackAndForth.SelfSimilarVaughtianPair T) :
    CategoryTheory.SmallObject.SuccStruct
      (PointedElementaryModel T (SelfParameterType self)) where
  X₀ := referencePoint self
  succ := successorModel self
  toSucc := toSuccessor self

set_option backward.isDefEq.respectTransparency false in
noncomputable def referenceEquivSuccessor
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (current : PointedElementaryModel T (SelfParameterType self))
    (hisomorphic : Nonempty (PointedModelEquiv (referencePoint self) current)) :
    PointedModelEquiv (referencePoint self) (successorModel self current) := by
  classical
  let pointedIso := Classical.choice hisomorphic
  rw [successorModel, dif_pos hisomorphic]
  exact {
    equiv := self.largeEquivSmall.symm
    map_parameters := by
      intro index
      change self.largeEquivSmall.symm (self.pair.parameters index) =
        (self.rebase pointedIso.equiv).pair.embedding
          ((self.rebase pointedIso.equiv).pair.parameters index)
      rw [PairBackAndForth.SelfSimilarVaughtianPair.rebase_parameters_apply,
        PairBackAndForth.SelfSimilarVaughtianPair.rebase_embedding_apply,
        Language.Equiv.symm_apply_apply]
      exact self.largeEquivSmall_symm_parameters index
  }

noncomputable instance pointedAlephOneHasIteration
    (self : PairBackAndForth.SelfSimilarVaughtianPair T) :
    Limits.HasIterationOfShape AlephOneIndex
      (PointedElementaryModel T (SelfParameterType self)) where
  hasColimitsOfShape_of_isSuccLimit stage hstage := by
    letI : Nonempty (Set.Iio stage) := hstage.nonempty_Iio.to_subtype
    infer_instance
  hasColimitsOfShape := by infer_instance

noncomputable def chainFunctor
    (self : PairBackAndForth.SelfSimilarVaughtianPair T) :
    AlephOneIndex ⥤ PointedElementaryModel T (SelfParameterType self) :=
  (successorStructure self).iterationFunctor AlephOneIndex

theorem chainStage_pointedIsomorphic
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stage : AlephOneIndex) :
    Nonempty (PointedModelEquiv
      (referencePoint self) ((chainFunctor self).obj stage)) := by
  letI : (chainFunctor self).IsWellOrderContinuous := by
    dsimp only [chainFunctor]
    infer_instance
  induction stage using SuccOrder.limitRecOn with
  | isMin stage hstage =>
      obtain rfl : stage = ⊥ := hstage.eq_bot
      exact ⟨PointedModelEquiv.symm (pointedEquivOfIso
        ((successorStructure self).iterationFunctorObjBotIso AlephOneIndex))⟩
  | succ stage hstage ih =>
      let referenceToSuccessor := referenceEquivSuccessor self
        ((chainFunctor self).obj stage) ih
      let successorToStage := pointedEquivOfIso
        ((successorStructure self).iterationFunctorObjSuccIso stage hstage).symm
      exact ⟨PointedModelEquiv.comp successorToStage referenceToSuccessor⟩
  | isSuccLimit stage hstage ih =>
      letI : Nonempty (Set.Iio stage) := hstage.nonempty_Iio.to_subtype
      let diagram : Set.Iio stage ⥤
          PointedElementaryModel T (SelfParameterType self) :=
        (Set.principalSegIio stage).monotone.functor ⋙ chainFunctor self
      let system := diagramSystem diagram
      let stageIso (current : Set.Iio stage) :
          PointedModelEquiv (referencePoint self) (diagram.obj current) :=
        Classical.choice (ih current.1 current.2)
      letI : Countable self.pair.small := self.small_countable
      letI : ∀ current : Set.Iio stage, Countable (system.model current) :=
        fun current => Countable.of_equiv self.pair.small
          (stageIso current).equiv.toEquiv
      letI : Countable system.limitModel := by
        change Countable system.Limit
        exact system.limit_countable
      let stageHomogeneous (current : Set.Iio stage) :
          IsFinitelyHomogeneous (system.model current) :=
        equiv_finitelyHomogeneous (stageIso current).equiv referenceHomogeneous
      let stageTypes (current : Set.Iio stage) (arity : ℕ) :
          T.realizedTypes (system.model current) (Fin arity) =
            T.realizedTypes self.pair.small (Fin arity) :=
        (equiv_realizedTypes_eq (stageIso current).equiv arity).symm
      let base : Set.Iio stage := Classical.choice inferInstance
      let initialMap : FinitePartialElementaryMap self.pair.small system.limitModel := {
        arity := self.pair.arity
        source := self.pair.parameters
        target := colimitParameters diagram
        type_eq := by
          calc
            T.typeOf self.pair.parameters =
                T.typeOf ((stageIso base).equiv ∘ self.pair.parameters) :=
              (PairExtensionRequest.typeOf_elementaryEmbedding
                (stageIso base).equiv.toElementaryEmbedding self.pair.parameters).symm
            _ = T.typeOf ((diagram.obj base).parameters) := by
              congr 1
              funext index
              exact (stageIso base).map_parameters index
            _ = T.typeOf
                (system.limitModelEmbedding base ∘ (diagram.obj base).parameters) :=
              (PairExtensionRequest.typeOf_elementaryEmbedding
                (system.limitModelEmbedding base) (diagram.obj base).parameters).symm
            _ = T.typeOf (colimitParameters diagram) := by
              congr 1
      }
      obtain ⟨referenceToLimitEquiv, hparameters⟩ :=
        PairBackAndForth.exists_isomorphism_extending_finiteMap
          self.pair.small system.limitModel referenceHomogeneous
          (system.limit_finitelyHomogeneous stageHomogeneous)
          (fun arity =>
            (system.limit_realizedTypes_eq self.pair.small stageTypes arity).symm)
          initialMap
      let referenceToLimit : PointedModelEquiv
          (referencePoint self) (colimitPoint diagram) := {
        equiv := referenceToLimitEquiv
        map_parameters := hparameters
      }
      let stageCocone := (Set.principalSegIio stage).cocone (chainFunctor self)
      let directToStage : (colimitCocone diagram).pt ≅ stageCocone.pt :=
        (colimitIsColimit diagram).coconePointUniqueUpToIso
          ((chainFunctor self).isColimitOfIsWellOrderContinuous stage hstage)
      let limitToStage := pointedEquivOfIso directToStage
      exact ⟨PointedModelEquiv.comp limitToStage referenceToLimit⟩

noncomputable def chainSystem
    (self : PairBackAndForth.SelfSimilarVaughtianPair T) :
    ElementarySystem (T := T) AlephOneIndex :=
  diagramSystem (chainFunctor self)

noncomputable def chainParameters
    (self : PairBackAndForth.SelfSimilarVaughtianPair T) (stage : AlephOneIndex) :
    SelfParameterType self → (chainSystem self).model stage :=
  ((chainFunctor self).obj stage).parameters

theorem chainSystem_transition_parameters
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    {first last : AlephOneIndex} (hfirstLast : first ≤ last)
    (index : SelfParameterType self) :
    (chainSystem self).transition first last hfirstLast
        (chainParameters self first index) =
      chainParameters self last index :=
  (toPointedEmbedding ((chainFunctor self).map (homOfLE hfirstLast))).map_parameters index

theorem chainTransition_realize_iff
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    {first last : AlephOneIndex} (hfirstLast : first ≤ last)
    (element : (chainSystem self).model first) :
    self.pair.formula.Realize
        (Sum.elim (fun _ : Fin 1 => element) (chainParameters self first)) ↔
      self.pair.formula.Realize
        (Sum.elim
          (fun _ : Fin 1 =>
            (chainSystem self).transition first last hfirstLast element)
          (chainParameters self last)) := by
  let embedding := (chainSystem self).transition first last hfirstLast
  have htuple : embedding ∘
        Sum.elim (fun _ : Fin 1 => element) (chainParameters self first) =
      Sum.elim (fun _ : Fin 1 => embedding element) (chainParameters self last) := by
    funext index
    cases index with
    | inl index => rfl
    | inr index => exact chainSystem_transition_parameters self hfirstLast index
  rw [← htuple]
  exact (embedding.map_formula self.pair.formula _).symm

noncomputable def chainStageEquiv
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stage : AlephOneIndex) :
    PointedModelEquiv (referencePoint self) ((chainFunctor self).obj stage) :=
  Classical.choice (chainStage_pointedIsomorphic self referenceHomogeneous stage)

theorem chainStage_card
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stage : AlephOneIndex) :
    #((chainSystem self).model stage) = ℵ₀ :=
  (Cardinal.mk_congr
    (chainStageEquiv self referenceHomogeneous stage).equiv.toEquiv).symm.trans
      self.small_card

theorem chainStage_countable
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stage : AlephOneIndex) :
    Countable ((chainSystem self).model stage) :=
  Cardinal.mk_le_aleph0_iff.mp (chainStage_card self referenceHomogeneous stage).le

theorem chainStage_finitelyHomogeneous
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stage : AlephOneIndex) :
    IsFinitelyHomogeneous ((chainSystem self).model stage) :=
  equiv_finitelyHomogeneous
    (chainStageEquiv self referenceHomogeneous stage).equiv referenceHomogeneous

theorem chainStage_realizedTypes_eq
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stage : AlephOneIndex) (arity : ℕ) :
    T.realizedTypes ((chainSystem self).model stage) (Fin arity) =
      T.realizedTypes self.pair.small (Fin arity) :=
  (equiv_realizedTypes_eq
    (chainStageEquiv self referenceHomogeneous stage).equiv arity).symm

/-- The coherent pointed `ω₁`-iteration with its fixed-reference invariants. -/
structure PointedSelfSimilarAlephOneChain
    (self : PairBackAndForth.SelfSimilarVaughtianPair T) where
  system : ElementarySystem (T := T) AlephOneIndex
  parameters : ∀ stage, SelfParameterType self → system.model stage
  transition_parameters : ∀ {first last} (hfirstLast : first ≤ last) index,
    system.transition first last hfirstLast (parameters first index) =
      parameters last index
  stageEquiv : ∀ stage, PointedModelEquiv (referencePoint self) {
    model := system.model stage
    parameters := parameters stage
  }
  stage_card : ∀ stage, #(system.model stage) = ℵ₀
  stageHomogeneous : ∀ stage, IsFinitelyHomogeneous (system.model stage)
  stageTypes : ∀ stage arity,
    T.realizedTypes (system.model stage) (Fin arity) =
      T.realizedTypes self.pair.small (Fin arity)

noncomputable def pointedSelfSimilarAlephOneChain
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small) :
    PointedSelfSimilarAlephOneChain self where
  system := chainSystem self
  parameters := chainParameters self
  transition_parameters := chainSystem_transition_parameters self
  stageEquiv := chainStageEquiv self referenceHomogeneous
  stage_card := chainStage_card self referenceHomogeneous
  stageHomogeneous := chainStage_finitelyHomogeneous self referenceHomogeneous
  stageTypes := chainStage_realizedTypes_eq self referenceHomogeneous

theorem chainSystem_transition_succ
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (stage : AlephOneIndex) (hstage : ¬ IsMax stage) :
    (chainSystem self).transition stage (Order.succ stage) (Order.le_succ stage) =
      (toPointedEmbedding
        ((successorStructure self).iterationFunctorObjSuccIso stage hstage).inv).embedding.comp
        (toPointedEmbedding (toSuccessor self ((chainFunctor self).obj stage))).embedding := by
  change (toPointedEmbedding
      ((chainFunctor self).map (homOfLE (Order.le_succ stage)))).embedding = _
  exact congrArg PointedElementaryEmbedding.embedding
    ((successorStructure self).iterationFunctor_map_succ stage hstage)

theorem chainSystem_transition_succ_not_surjective
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stage : AlephOneIndex) (hstage : ¬ IsMax stage) :
    ¬Function.Surjective
      ((chainSystem self).transition stage (Order.succ stage) (Order.le_succ stage)) := by
  intro hsurjective
  apply toSuccessor_not_surjective self ((chainFunctor self).obj stage)
    (chainStage_pointedIsomorphic self referenceHomogeneous stage)
  intro target
  let comparison := toPointedEmbedding
    ((successorStructure self).iterationFunctorObjSuccIso stage hstage).inv
  obtain ⟨source, hsource⟩ := hsurjective (comparison.embedding target)
  refine ⟨source, comparison.embedding.injective ?_⟩
  rw [chainSystem_transition_succ self stage hstage] at hsource
  exact hsource

set_option backward.isDefEq.respectTransparency false in
theorem chainSystem_transition_succ_noNewSolutions
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stage : AlephOneIndex) (hstage : ¬ IsMax stage)
    (element : (chainSystem self).model (Order.succ stage))
    (hrealize : self.pair.formula.Realize
      (Sum.elim (fun _ : Fin 1 => element)
        (chainParameters self (Order.succ stage)))) :
    ∃ source : (chainSystem self).model stage,
      (chainSystem self).transition stage (Order.succ stage) (Order.le_succ stage) source =
        element := by
  let comparison := pointedEquivOfIso
    ((successorStructure self).iterationFunctorObjSuccIso stage hstage).symm
  let predecessorElement := comparison.equiv.symm element
  have htuple : comparison.equiv.symm ∘
        Sum.elim (fun _ : Fin 1 => element)
          (chainParameters self (Order.succ stage)) =
      Sum.elim (fun _ : Fin 1 => predecessorElement)
        (successorModel self ((chainFunctor self).obj stage)).parameters := by
    funext index
    cases index with
    | inl index => rfl
    | inr index =>
        change comparison.equiv.symm
            (((chainFunctor self).obj (Order.succ stage)).parameters index) =
          (successorModel self ((chainFunctor self).obj stage)).parameters index
        calc
          comparison.equiv.symm
              (((chainFunctor self).obj (Order.succ stage)).parameters index) =
              comparison.equiv.symm
                (comparison.equiv
                  ((successorModel self ((chainFunctor self).obj stage)).parameters index)) :=
            congrArg comparison.equiv.symm (comparison.map_parameters index).symm
          _ = (successorModel self ((chainFunctor self).obj stage)).parameters index :=
            Language.Equiv.symm_apply_apply _ _
  have hpredecessorRealize : self.pair.formula.Realize
      (Sum.elim (fun _ : Fin 1 => predecessorElement)
        (successorModel self ((chainFunctor self).obj stage)).parameters) := by
    rw [← htuple]
    exact (StrongHomClass.realize_formula comparison.equiv.symm self.pair.formula).mpr
      hrealize
  obtain ⟨source, hsource⟩ := toSuccessor_noNewSolutions self
    ((chainFunctor self).obj stage)
    (chainStage_pointedIsomorphic self referenceHomogeneous stage)
    predecessorElement hpredecessorRealize
  refine ⟨source, ?_⟩
  rw [chainSystem_transition_succ self stage hstage]
  change comparison.equiv
      ((toPointedEmbedding (toSuccessor self ((chainFunctor self).obj stage))).embedding source) =
    element
  rw [hsource]
  exact Language.Equiv.apply_symm_apply _ _

theorem chainStage_exists_predecessor
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (stage : AlephOneIndex) (hstage : Order.IsSuccLimit stage)
    (element : (chainSystem self).model stage) :
    ∃ current : Set.Iio stage,
      ∃ source : (chainSystem self).model current.1,
        (chainSystem self).transition current.1 stage current.2.le source = element := by
  letI : (chainFunctor self).IsWellOrderContinuous := by
    dsimp only [chainFunctor]
    infer_instance
  letI : Nonempty (Set.Iio stage) := hstage.nonempty_Iio.to_subtype
  let diagram : Set.Iio stage ⥤
      PointedElementaryModel T (SelfParameterType self) :=
    (Set.principalSegIio stage).monotone.functor ⋙ chainFunctor self
  let stageCocone := (Set.principalSegIio stage).cocone (chainFunctor self)
  let directToStage : (colimitCocone diagram).pt ≅ stageCocone.pt :=
    (colimitIsColimit diagram).coconePointUniqueUpToIso
      ((chainFunctor self).isColimitOfIsWellOrderContinuous stage hstage)
  let directEquiv := pointedEquivOfIso directToStage
  let limitElement := directEquiv.equiv.symm element
  have helement : directEquiv.equiv limitElement = element :=
    Language.Equiv.apply_symm_apply _ _
  rw [← helement]
  change (diagramSystem diagram).Limit at limitElement
  refine FirstOrder.Language.DirectLimit.inductionOn limitElement ?_
  intro current source
  refine ⟨current, source, ?_⟩
  have hleg := (colimitIsColimit diagram).comp_coconePointUniqueUpToIso_hom
    ((chainFunctor self).isColimitOfIsWellOrderContinuous stage hstage) current
  have hlegApply := congrArg
    (fun map : (diagram.obj current) ⟶ stageCocone.pt =>
      (toPointedEmbedding map).embedding source) hleg
  exact hlegApply.symm

theorem chainStage_noNewSolutions
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stage : AlephOneIndex) (element : (chainSystem self).model stage)
    (hrealize : self.pair.formula.Realize
      (Sum.elim (fun _ : Fin 1 => element) (chainParameters self stage))) :
    ∃ source : (chainSystem self).model (⊥ : AlephOneIndex),
      (chainSystem self).transition ⊥ stage bot_le source = element := by
  induction stage using SuccOrder.limitRecOn with
  | isMin stage hstage =>
      obtain rfl : stage = ⊥ := hstage.eq_bot
      exact ⟨element, (chainSystem self).map_self ⊥ element⟩
  | succ stage hstage ih =>
      obtain ⟨predecessorElement, hpredecessor⟩ :=
        chainSystem_transition_succ_noNewSolutions self referenceHomogeneous stage hstage
          element hrealize
      have hpredecessorRealize : self.pair.formula.Realize
          (Sum.elim (fun _ : Fin 1 => predecessorElement)
            (chainParameters self stage)) :=
        (chainTransition_realize_iff self (Order.le_succ stage) predecessorElement).mpr
          (hpredecessor ▸ hrealize)
      obtain ⟨source, hsource⟩ := ih predecessorElement hpredecessorRealize
      refine ⟨source, ?_⟩
      calc
        (chainSystem self).transition ⊥ (Order.succ stage) bot_le source =
            (chainSystem self).transition stage (Order.succ stage) (Order.le_succ stage)
              ((chainSystem self).transition ⊥ stage bot_le source) := by
          symm
          exact (chainSystem self).map_map bot_le (Order.le_succ stage) source
        _ = (chainSystem self).transition stage (Order.succ stage) (Order.le_succ stage)
              predecessorElement := congrArg _ hsource
        _ = element := hpredecessor
  | isSuccLimit stage hstage ih =>
      obtain ⟨current, predecessorElement, hpredecessor⟩ :=
        chainStage_exists_predecessor self stage hstage element
      have hpredecessorRealize : self.pair.formula.Realize
          (Sum.elim (fun _ : Fin 1 => predecessorElement)
            (chainParameters self current.1)) :=
        (chainTransition_realize_iff self current.2.le predecessorElement).mpr
          (hpredecessor ▸ hrealize)
      obtain ⟨source, hsource⟩ :=
        ih current.1 current.2 predecessorElement hpredecessorRealize
      refine ⟨source, ?_⟩
      calc
        (chainSystem self).transition ⊥ stage bot_le source =
            (chainSystem self).transition current.1 stage current.2.le
              ((chainSystem self).transition ⊥ current.1 bot_le source) := by
          symm
          exact (chainSystem self).map_map bot_le current.2.le source
        _ = (chainSystem self).transition current.1 stage current.2.le
              predecessorElement := congrArg _ hsource
        _ = element := hpredecessor

noncomputable def finalPoint
    (self : PairBackAndForth.SelfSimilarVaughtianPair T) :
    PointedElementaryModel T (SelfParameterType self) :=
  colimitPoint (chainFunctor self)

noncomputable def finalLeg
    (self : PairBackAndForth.SelfSimilarVaughtianPair T) (stage : AlephOneIndex) :
    PointedElementaryEmbedding ((chainFunctor self).obj stage) (finalPoint self) :=
  colimitLeg (chainFunctor self) stage

theorem finalPoint_noNewSolutions
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (element : (finalPoint self).model)
    (hrealize : self.pair.formula.Realize
      (Sum.elim (fun _ : Fin 1 => element) (finalPoint self).parameters)) :
    ∃ source : (chainSystem self).model (⊥ : AlephOneIndex),
      (finalLeg self ⊥).embedding source = element := by
  change (chainSystem self).Limit at element
  revert hrealize
  refine FirstOrder.Language.DirectLimit.inductionOn element ?_
  intro stage stageElement hrealize
  have hstageRealize : self.pair.formula.Realize
      (Sum.elim (fun _ : Fin 1 => stageElement) (chainParameters self stage)) :=
    (pointedEmbedding_realize_iff (finalLeg self stage) self.pair.formula
      stageElement).mpr hrealize
  obtain ⟨source, hsource⟩ :=
    chainStage_noNewSolutions self referenceHomogeneous stage stageElement hstageRealize
  refine ⟨source, ?_⟩
  change (chainSystem self).limitModelEmbedding ⊥ source =
    (chainSystem self).limitModelEmbedding stage stageElement
  calc
    (chainSystem self).limitModelEmbedding ⊥ source =
        (chainSystem self).limitModelEmbedding stage
          ((chainSystem self).transition ⊥ stage bot_le source) :=
      ((chainSystem self).limitEmbedding_transition bot_le source).symm
    _ = (chainSystem self).limitModelEmbedding stage stageElement := congrArg _ hsource

noncomputable def bottomSolutionEquivFinal
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small) :
    FormulaSolution ((chainFunctor self).obj (⊥ : AlephOneIndex)).model self.pair.formula
        ((chainFunctor self).obj (⊥ : AlephOneIndex)).parameters ≃
      FormulaSolution (finalPoint self).model self.pair.formula (finalPoint self).parameters := by
  let forward : FormulaSolution
      ((chainFunctor self).obj (⊥ : AlephOneIndex)).model self.pair.formula
        ((chainFunctor self).obj (⊥ : AlephOneIndex)).parameters →
      FormulaSolution (finalPoint self).model self.pair.formula (finalPoint self).parameters :=
    fun solution =>
      ⟨(finalLeg self ⊥).embedding solution.1,
        (pointedEmbedding_realize_iff (finalLeg self ⊥) self.pair.formula
          solution.1).mp solution.2⟩
  apply Equiv.ofBijective forward
  constructor
  · intro left right hequal
    apply Subtype.ext
    exact (finalLeg self ⊥).embedding.injective (congrArg Subtype.val hequal)
  · intro solution
    obtain ⟨source, hsource⟩ :=
      finalPoint_noNewSolutions self referenceHomogeneous solution.1 solution.2
    have hsourceRealize : self.pair.formula.Realize
        (Sum.elim (fun _ : Fin 1 => source)
          ((chainFunctor self).obj (⊥ : AlephOneIndex)).parameters) :=
      (pointedEmbedding_realize_iff (finalLeg self ⊥) self.pair.formula source).mpr
        (hsource ▸ solution.2)
    refine ⟨⟨source, hsourceRealize⟩, ?_⟩
    exact Subtype.ext hsource

theorem finalSolution_card
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small) :
    #(FormulaSolution (finalPoint self).model self.pair.formula
      (finalPoint self).parameters) = ℵ₀ := by
  letI : Countable self.pair.small := self.small_countable
  letI : Countable (FormulaSolution self.pair.small self.pair.formula
      self.pair.parameters) := by
    unfold FormulaSolution
    infer_instance
  letI : Infinite (FormulaSolution self.pair.small self.pair.formula
      self.pair.parameters) := self.pair.infinite
  let referenceBottom :=
    PointedModelEquiv.solutionEquiv
      (chainStageEquiv self referenceHomogeneous (⊥ : AlephOneIndex)) self.pair.formula
  calc
    #(FormulaSolution (finalPoint self).model self.pair.formula
        (finalPoint self).parameters) =
        #(FormulaSolution ((chainFunctor self).obj (⊥ : AlephOneIndex)).model
          self.pair.formula ((chainFunctor self).obj (⊥ : AlephOneIndex)).parameters) :=
      (Cardinal.mk_congr (bottomSolutionEquivFinal self referenceHomogeneous)).symm
    _ = #(FormulaSolution self.pair.small self.pair.formula self.pair.parameters) :=
      (Cardinal.mk_congr referenceBottom).symm
    _ = ℵ₀ := Cardinal.mk_eq_aleph0 _

theorem finalPoint_card_le
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small) :
    #((finalPoint self).model) ≤ ℵ₁ := by
  calc
    #((finalPoint self).model) ≤
        #(Σ stage : AlephOneIndex, (chainSystem self).model stage) :=
      Cardinal.mk_quotient_le
    _ = Cardinal.sum
        (fun stage : AlephOneIndex => #((chainSystem self).model stage)) :=
      Cardinal.mk_sigma _
    _ = Cardinal.sum (fun _ : AlephOneIndex => ℵ₀) := by
      congr 1
      funext stage
      exact chainStage_card self referenceHomogeneous stage
    _ = #AlephOneIndex * ℵ₀ := Cardinal.sum_const' AlephOneIndex ℵ₀
    _ = ℵ₁ := by rw [alephOneIndex_card, Cardinal.aleph_mul_aleph0]

noncomputable def chainNewElement
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stage : AlephOneIndex) : (chainSystem self).model (Order.succ stage) :=
  Classical.choose (not_forall.mp
    (chainSystem_transition_succ_not_surjective self referenceHomogeneous stage
      (not_isMax stage)))

theorem chainNewElement_not_mem
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stage : AlephOneIndex) :
    chainNewElement self referenceHomogeneous stage ∉
      Set.range ((chainSystem self).transition stage (Order.succ stage)
        (Order.le_succ stage)) :=
  Classical.choose_spec (not_forall.mp
    (chainSystem_transition_succ_not_surjective self referenceHomogeneous stage
      (not_isMax stage)))

noncomputable def finalNewElement
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stage : AlephOneIndex) : (finalPoint self).model :=
  (finalLeg self (Order.succ stage)).embedding
    (chainNewElement self referenceHomogeneous stage)

theorem finalNewElement_ne_of_lt
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    {first second : AlephOneIndex} (hfirstSecond : first < second) :
    finalNewElement self referenceHomogeneous first ≠
      finalNewElement self referenceHomogeneous second := by
  intro hequal
  have hsuccFirstSecond : Order.succ first ≤ second := Order.succ_le_of_lt hfirstSecond
  have hsuccFirstSuccSecond : Order.succ first ≤ Order.succ second :=
    hsuccFirstSecond.trans (Order.le_succ second)
  have hmove : (chainSystem self).transition (Order.succ first) (Order.succ second)
        hsuccFirstSuccSecond (chainNewElement self referenceHomogeneous first) =
      chainNewElement self referenceHomogeneous second := by
    apply (finalLeg self (Order.succ second)).embedding.injective
    calc
      (finalLeg self (Order.succ second)).embedding
          ((chainSystem self).transition (Order.succ first) (Order.succ second)
            hsuccFirstSuccSecond (chainNewElement self referenceHomogeneous first)) =
          (finalLeg self (Order.succ first)).embedding
            (chainNewElement self referenceHomogeneous first) :=
        (chainSystem self).limitEmbedding_transition hsuccFirstSuccSecond _
      _ = (finalLeg self (Order.succ second)).embedding
            (chainNewElement self referenceHomogeneous second) := hequal
  apply chainNewElement_not_mem self referenceHomogeneous second
  refine ⟨(chainSystem self).transition (Order.succ first) second hsuccFirstSecond
    (chainNewElement self referenceHomogeneous first), ?_⟩
  calc
    (chainSystem self).transition second (Order.succ second) (Order.le_succ second)
        ((chainSystem self).transition (Order.succ first) second hsuccFirstSecond
          (chainNewElement self referenceHomogeneous first)) =
        (chainSystem self).transition (Order.succ first) (Order.succ second)
          hsuccFirstSuccSecond (chainNewElement self referenceHomogeneous first) :=
      (chainSystem self).map_map hsuccFirstSecond (Order.le_succ second) _
    _ = chainNewElement self referenceHomogeneous second := hmove

theorem finalNewElement_injective
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small) :
    Function.Injective (finalNewElement self referenceHomogeneous) := by
  intro first second hequal
  by_contra hne
  rcases lt_or_gt_of_ne hne with hfirstSecond | hsecondFirst
  · exact finalNewElement_ne_of_lt self referenceHomogeneous hfirstSecond hequal
  · exact finalNewElement_ne_of_lt self referenceHomogeneous hsecondFirst hequal.symm

theorem finalPoint_card
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small) :
    #((finalPoint self).model) = ℵ₁ := by
  apply le_antisymm
  · exact finalPoint_card_le self referenceHomogeneous
  · rw [← alephOneIndex_card]
    exact Cardinal.mk_le_of_injective
      (finalNewElement_injective self referenceHomogeneous)

theorem vaughtianPair_twoCardinal_alephOne
    (hL : L.card ≤ ℵ₀) (pair : VaughtianPair T) :
    ∃ (model : Theory.ModelType.{0, 0, 0} T) (arity : ℕ)
      (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → model),
      Infinite (FormulaSolution model formula parameters) ∧
        #model = ℵ₁ ∧ #(FormulaSolution model formula parameters) = ℵ₀ := by
  obtain ⟨countablePair, hsmall, hlarge⟩ := exists_countableVaughtianPair hL pair
  letI : Countable countablePair.small := Cardinal.mk_le_aleph0_iff.mp hsmall.le
  letI : Countable countablePair.large := Cardinal.mk_le_aleph0_iff.mp hlarge.le
  let self := PairBackAndForth.selfSimilarLimitPair countablePair hL
  let referenceHomogeneous : IsFinitelyHomogeneous self.pair.small :=
    PairHomogeneity.limitPair_small_finitelyHomogeneous countablePair hL
  have hsolutionCard := finalSolution_card self referenceHomogeneous
  have hsolutionInfinite : Infinite
      (FormulaSolution (finalPoint self).model self.pair.formula
        (finalPoint self).parameters) :=
    Cardinal.aleph0_le_mk_iff.mp (hsolutionCard.ge)
  exact ⟨(finalPoint self).model, self.pair.arity, self.pair.formula,
    (finalPoint self).parameters, hsolutionInfinite,
    finalPoint_card self referenceHomogeneous, hsolutionCard⟩

noncomputable def chainSuccessorPair
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stage : AlephOneIndex) (hstage : ¬ IsMax stage) : VaughtianPair T where
  small := (chainSystem self).model stage
  large := (chainSystem self).model (Order.succ stage)
  embedding := (chainSystem self).transition stage (Order.succ stage) (Order.le_succ stage)
  proper := chainSystem_transition_succ_not_surjective self referenceHomogeneous stage hstage
  arity := self.pair.arity
  formula := self.pair.formula
  parameters := chainParameters self stage
  infinite :=
    (PointedModelEquiv.solutionEquiv
      (chainStageEquiv self referenceHomogeneous stage) self.pair.formula).infinite_iff.mp
        self.pair.infinite
  noNewSolutions := by
    intro element hrealize
    apply chainSystem_transition_succ_noNewSolutions self referenceHomogeneous stage hstage
      element
    have htuple :
        Sum.elim (fun _ : Fin 1 => element)
            ((chainSystem self).transition stage (Order.succ stage) (Order.le_succ stage) ∘
              chainParameters self stage) =
          Sum.elim (fun _ : Fin 1 => element) (chainParameters self (Order.succ stage)) := by
      funext index
      cases index with
      | inl index => rfl
      | inr index => exact chainSystem_transition_parameters self (Order.le_succ stage) index
    rw [← htuple]
    exact hrealize

@[simp]
theorem chainSuccessorPair_parameters
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stage : AlephOneIndex) (hstage : ¬ IsMax stage)
    (index : SelfParameterType self) :
    (chainSuccessorPair self referenceHomogeneous stage hstage).parameters index =
      chainParameters self stage index := by
  rfl

@[simp]
theorem chainSuccessorPair_embedding_apply
    (self : PairBackAndForth.SelfSimilarVaughtianPair T)
    (referenceHomogeneous : IsFinitelyHomogeneous self.pair.small)
    (stage : AlephOneIndex) (hstage : ¬ IsMax stage)
    (element : (chainSystem self).model stage) :
    (chainSuccessorPair self referenceHomogeneous stage hstage).embedding element =
      (chainSystem self).transition stage (Order.succ stage) (Order.le_succ stage) element := by
  rfl

end PointedElementaryModel

end TwoCardinal

end

end Submission.ModelTheory.Vaughtian
