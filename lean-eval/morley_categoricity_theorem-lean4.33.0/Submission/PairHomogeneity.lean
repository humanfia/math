import Submission.PairClosure

namespace Submission.ModelTheory.Vaughtian

open Cardinal FirstOrder FirstOrder.Language

noncomputable section

variable {L : Language.{0, 0}} {T : L.Theory}

/-- The finite one-point extension property used by countable back-and-forth. -/
def IsFinitelyHomogeneous (model : Theory.ModelType.{0, 0, 0} T) : Prop :=
  ∀ finiteMap : FinitePartialElementaryMap model model,
    (∀ sourceElement : model, ∃ targetElement : model,
      T.typeOf (Fin.snoc finiteMap.source sourceElement) =
        T.typeOf (Fin.snoc finiteMap.target targetElement)) ∧
    (∀ targetElement : model, ∃ sourceElement : model,
      T.typeOf (Fin.snoc finiteMap.source sourceElement) =
        T.typeOf (Fin.snoc finiteMap.target targetElement))

namespace PairHomogeneity

theorem exists_small_stage_tuple (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) {indexType : Type}
    [Finite indexType] (tuple : indexType → (PairClosure.limitPair initial hL).small) :
    ∃ (stage : ℕ) (stageTuple : indexType → (PairClosure.stages initial hL stage).pair.small),
      tuple = PairClosure.smallStageEmbedding initial hL stage ∘ stageTuple := by
  exact DirectLimit.exists_quotient_mk'_sigma_mk'_eq
    (fun stage => (PairClosure.stages initial hL stage).pair.small)
    (PairClosure.smallSystemMap initial hL) tuple

theorem exists_large_stage_tuple (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) {indexType : Type}
    [Finite indexType] (tuple : indexType → (PairClosure.limitPair initial hL).large) :
    ∃ (stage : ℕ) (stageTuple : indexType → (PairClosure.stages initial hL stage).pair.large),
      tuple = PairClosure.largeStageEmbedding initial hL stage ∘ stageTuple := by
  exact DirectLimit.exists_quotient_mk'_sigma_mk'_eq
    (fun stage => (PairClosure.stages initial hL stage).pair.large)
    (PairClosure.largeSystemMap initial hL) tuple

theorem small_request_satisfied (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀)
    (finiteMap : FinitePartialElementaryMap
      (PairClosure.limitPair initial hL).small (PairClosure.limitPair initial hL).small)
    (direction : Bool) (element : (PairClosure.limitPair initial hL).small) :
    match direction with
    | false => ∃ targetElement : (PairClosure.limitPair initial hL).small,
        T.typeOf (Fin.snoc finiteMap.source element) =
          T.typeOf (Fin.snoc finiteMap.target targetElement)
    | true => ∃ sourceElement : (PairClosure.limitPair initial hL).small,
        T.typeOf (Fin.snoc finiteMap.source sourceElement) =
          T.typeOf (Fin.snoc finiteMap.target element) := by
  let combinedTuple :
      Fin finiteMap.arity ⊕ (Fin finiteMap.arity ⊕ Fin 1) →
        (PairClosure.limitPair initial hL).small :=
    Sum.elim finiteMap.source (Sum.elim finiteMap.target (fun _ => element))
  obtain ⟨stage, stageTuple, hstageTuple⟩ :=
    exists_small_stage_tuple initial hL combinedTuple
  let stageSource : Fin finiteMap.arity →
      (PairClosure.stages initial hL stage).pair.small :=
    fun index => stageTuple (Sum.inl index)
  let stageTarget : Fin finiteMap.arity →
      (PairClosure.stages initial hL stage).pair.small :=
    fun index => stageTuple (Sum.inr (Sum.inl index))
  let stageElement : (PairClosure.stages initial hL stage).pair.small :=
    stageTuple (Sum.inr (Sum.inr 0))
  have hsource : finiteMap.source =
      (PairClosure.stageToLimitExtension initial hL stage).smallEmbedding ∘ stageSource := by
    funext index
    exact congrFun hstageTuple (Sum.inl index)
  have htarget : finiteMap.target =
      (PairClosure.stageToLimitExtension initial hL stage).smallEmbedding ∘ stageTarget := by
    funext index
    exact congrFun hstageTuple (Sum.inr (Sum.inl index))
  have helement : element =
      (PairClosure.stageToLimitExtension initial hL stage).smallEmbedding stageElement := by
    exact congrFun hstageTuple (Sum.inr (Sum.inr 0))
  let stageMap : FinitePartialElementaryMap
      (PairClosure.stages initial hL stage).pair.small
      (PairClosure.stages initial hL stage).pair.small := {
    arity := finiteMap.arity
    source := stageSource
    target := stageTarget
    type_eq := by
      calc
        T.typeOf stageSource = T.typeOf
            ((PairClosure.stageToLimitExtension initial hL stage).smallEmbedding ∘
              stageSource) :=
          (PairExtensionRequest.typeOf_elementaryEmbedding
            (PairClosure.stageToLimitExtension initial hL stage).smallEmbedding
            stageSource).symm
        _ = T.typeOf finiteMap.source := congrArg T.typeOf hsource.symm
        _ = T.typeOf finiteMap.target := finiteMap.type_eq
        _ = T.typeOf
            ((PairClosure.stageToLimitExtension initial hL stage).smallEmbedding ∘
              stageTarget) :=
          congrArg T.typeOf htarget
        _ = T.typeOf stageTarget :=
          PairExtensionRequest.typeOf_elementaryEmbedding
            (PairClosure.stageToLimitExtension initial hL stage).smallEmbedding stageTarget
    }
  have hsatisfied := PairClosure.stage_request_satisfied initial hL stage
    (PairExtensionRequest.predicatePoint stageMap direction stageElement)
  cases direction <;>
    simpa [PairExtensionRequest.IsSatisfiedBy, hsource, htarget, helement,
      stageSource, stageTarget, stageElement] using hsatisfied

theorem large_request_satisfied (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀)
    (finiteMap : FinitePartialElementaryMap
      (PairClosure.limitPair initial hL).large (PairClosure.limitPair initial hL).large)
    (direction : Bool) (element : (PairClosure.limitPair initial hL).large) :
    match direction with
    | false => ∃ targetElement : (PairClosure.limitPair initial hL).large,
        T.typeOf (Fin.snoc finiteMap.source element) =
          T.typeOf (Fin.snoc finiteMap.target targetElement)
    | true => ∃ sourceElement : (PairClosure.limitPair initial hL).large,
        T.typeOf (Fin.snoc finiteMap.source sourceElement) =
          T.typeOf (Fin.snoc finiteMap.target element) := by
  let combinedTuple :
      Fin finiteMap.arity ⊕ (Fin finiteMap.arity ⊕ Fin 1) →
        (PairClosure.limitPair initial hL).large :=
    Sum.elim finiteMap.source (Sum.elim finiteMap.target (fun _ => element))
  obtain ⟨stage, stageTuple, hstageTuple⟩ :=
    exists_large_stage_tuple initial hL combinedTuple
  let stageSource : Fin finiteMap.arity →
      (PairClosure.stages initial hL stage).pair.large :=
    fun index => stageTuple (Sum.inl index)
  let stageTarget : Fin finiteMap.arity →
      (PairClosure.stages initial hL stage).pair.large :=
    fun index => stageTuple (Sum.inr (Sum.inl index))
  let stageElement : (PairClosure.stages initial hL stage).pair.large :=
    stageTuple (Sum.inr (Sum.inr 0))
  have hsource : finiteMap.source =
      (PairClosure.stageToLimitExtension initial hL stage).largeEmbedding ∘ stageSource := by
    funext index
    exact congrFun hstageTuple (Sum.inl index)
  have htarget : finiteMap.target =
      (PairClosure.stageToLimitExtension initial hL stage).largeEmbedding ∘ stageTarget := by
    funext index
    exact congrFun hstageTuple (Sum.inr (Sum.inl index))
  have helement : element =
      (PairClosure.stageToLimitExtension initial hL stage).largeEmbedding stageElement := by
    exact congrFun hstageTuple (Sum.inr (Sum.inr 0))
  let stageMap : FinitePartialElementaryMap
      (PairClosure.stages initial hL stage).pair.large
      (PairClosure.stages initial hL stage).pair.large := {
    arity := finiteMap.arity
    source := stageSource
    target := stageTarget
    type_eq := by
      calc
        T.typeOf stageSource = T.typeOf
            ((PairClosure.stageToLimitExtension initial hL stage).largeEmbedding ∘
              stageSource) :=
          (PairExtensionRequest.typeOf_elementaryEmbedding
            (PairClosure.stageToLimitExtension initial hL stage).largeEmbedding
            stageSource).symm
        _ = T.typeOf finiteMap.source := congrArg T.typeOf hsource.symm
        _ = T.typeOf finiteMap.target := finiteMap.type_eq
        _ = T.typeOf
            ((PairClosure.stageToLimitExtension initial hL stage).largeEmbedding ∘
              stageTarget) :=
          congrArg T.typeOf htarget
        _ = T.typeOf stageTarget :=
          PairExtensionRequest.typeOf_elementaryEmbedding
            (PairClosure.stageToLimitExtension initial hL stage).largeEmbedding stageTarget
    }
  have hsatisfied := PairClosure.stage_request_satisfied initial hL stage
    (PairExtensionRequest.ambientPoint stageMap direction stageElement)
  cases direction <;>
    simpa [PairExtensionRequest.IsSatisfiedBy, hsource, htarget, helement,
      stageSource, stageTarget, stageElement] using hsatisfied

theorem limitPair_small_finitelyHomogeneous (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀) :
    IsFinitelyHomogeneous (PairClosure.limitPair initial hL).small := by
  intro finiteMap
  exact ⟨small_request_satisfied initial hL finiteMap false,
    small_request_satisfied initial hL finiteMap true⟩

theorem limitPair_large_finitelyHomogeneous (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀) :
    IsFinitelyHomogeneous (PairClosure.limitPair initial hL).large := by
  intro finiteMap
  exact ⟨large_request_satisfied initial hL finiteMap false,
    large_request_satisfied initial hL finiteMap true⟩

theorem limitPair_realizedTypes_eq (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀)
    (arity : ℕ) :
    T.realizedTypes (PairClosure.limitPair initial hL).small (Fin arity) =
      T.realizedTypes (PairClosure.limitPair initial hL).large (Fin arity) := by
  apply Set.Subset.antisymm
  · rintro type ⟨tuple, rfl⟩
    refine ⟨(PairClosure.limitPair initial hL).embedding ∘ tuple, ?_⟩
    exact PairExtensionRequest.typeOf_elementaryEmbedding
      (PairClosure.limitPair initial hL).embedding tuple
  · rintro type ⟨tuple, rfl⟩
    obtain ⟨stage, stageTuple, hstageTuple⟩ :=
      exists_large_stage_tuple initial hL tuple
    have hsatisfied := PairClosure.stage_request_satisfied initial hL stage
      (PairExtensionRequest.copyAmbientType arity stageTuple)
    change ∃ predicateTuple : Fin arity → (PairClosure.limitPair initial hL).small,
      T.typeOf predicateTuple =
        T.typeOf ((PairClosure.stageToLimitExtension initial hL stage).largeEmbedding ∘
          stageTuple) at hsatisfied
    obtain ⟨predicateTuple, hpredicateTuple⟩ := hsatisfied
    refine ⟨predicateTuple, ?_⟩
    calc
      T.typeOf predicateTuple =
          T.typeOf ((PairClosure.stageToLimitExtension initial hL stage).largeEmbedding ∘
            stageTuple) :=
        hpredicateTuple
      _ = T.typeOf tuple := congrArg T.typeOf hstageTuple.symm

theorem limitPair_small_countable (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀) :
    Countable (PairClosure.limitPair initial hL).small :=
  Cardinal.mk_le_aleph0_iff.mp (PairClosure.smallLimit_card_eq initial hL).le

theorem limitPair_large_countable (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀) :
    Countable (PairClosure.limitPair initial hL).large :=
  Cardinal.mk_le_aleph0_iff.mp (PairClosure.largeLimit_card_eq initial hL).le

end PairHomogeneity

end

end Submission.ModelTheory.Vaughtian
