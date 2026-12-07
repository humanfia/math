import Submission.PairHomogeneity

namespace Submission.ModelTheory.Vaughtian

open Cardinal FirstOrder FirstOrder.Language

noncomputable section

variable {L : Language.{0, 0}} {T : L.Theory}

namespace PairBackAndForth

theorem realize_iff_of_typeOf_eq {M N : Theory.ModelType.{0, 0, 0} T}
    {indexType : Type} {source : indexType → M} {target : indexType → N}
    (htype : T.typeOf source = T.typeOf target) (formula : L.Formula indexType) :
    formula.Realize source ↔ formula.Realize target := by
  have hmembership : Formula.equivSentence formula ∈ T.typeOf source ↔
      Formula.equivSentence formula ∈ T.typeOf target := by
    rw [htype]
  simpa only [Theory.CompleteType.formula_mem_typeOf] using hmembership

theorem typeOf_comp_eq {M N : Theory.ModelType.{0, 0, 0} T}
    {sourceType targetType : Type} {source : targetType → M} {target : targetType → N}
    (htype : T.typeOf source = T.typeOf target) (reindex : sourceType → targetType) :
    T.typeOf (source ∘ reindex) = T.typeOf (target ∘ reindex) := by
  apply SetLike.ext
  intro sentence
  rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
  rw [← Formula.realize_relabel, ← Formula.realize_relabel]
  exact realize_iff_of_typeOf_eq htype
    ((Formula.equivSentence.symm sentence).relabel reindex)

theorem tuple_eq_iff_of_typeOf_eq {M N : Theory.ModelType.{0, 0, 0} T}
    {indexType : Type} {source : indexType → M} {target : indexType → N}
    (htype : T.typeOf source = T.typeOf target) (left right : indexType) :
    source left = source right ↔ target left = target right := by
  simpa only [Formula.realize_equal, Term.realize_var] using
    (realize_iff_of_typeOf_eq htype ((Term.var left).equal (Term.var right)))

theorem exists_source_extension {M N : Theory.ModelType.{0, 0, 0} T}
    (targetHomogeneous : IsFinitelyHomogeneous N)
    (realizedTypes_eq : ∀ arity : ℕ,
      T.realizedTypes M (Fin arity) = T.realizedTypes N (Fin arity))
    (finiteMap : FinitePartialElementaryMap M N) (sourceElement : M) :
    ∃ targetElement : N,
      T.typeOf (Fin.snoc finiteMap.source sourceElement) =
        T.typeOf (Fin.snoc finiteMap.target targetElement) := by
  have hrealized : T.typeOf (Fin.snoc finiteMap.source sourceElement) ∈
      T.realizedTypes N (Fin (finiteMap.arity + 1)) := by
    rw [← realizedTypes_eq]
    exact ⟨Fin.snoc finiteMap.source sourceElement, rfl⟩
  obtain ⟨copiedTuple, hcopiedTuple⟩ := hrealized
  let prefixMap : FinitePartialElementaryMap N N := {
    arity := finiteMap.arity
    source := copiedTuple ∘ Fin.castSucc
    target := finiteMap.target
    type_eq := by
      calc
        T.typeOf (copiedTuple ∘ Fin.castSucc) =
            T.typeOf ((Fin.snoc finiteMap.source sourceElement) ∘ Fin.castSucc) :=
          typeOf_comp_eq hcopiedTuple Fin.castSucc
        _ = T.typeOf finiteMap.source := by rw [Fin.snoc_comp_castSucc]
        _ = T.typeOf finiteMap.target := finiteMap.type_eq
  }
  obtain ⟨targetElement, htargetElement⟩ :=
    (targetHomogeneous prefixMap).1 (copiedTuple (Fin.last finiteMap.arity))
  refine ⟨targetElement, ?_⟩
  calc
    T.typeOf (Fin.snoc finiteMap.source sourceElement) = T.typeOf copiedTuple :=
      hcopiedTuple.symm
    _ = T.typeOf
        (Fin.snoc (copiedTuple ∘ Fin.castSucc) (copiedTuple (Fin.last finiteMap.arity))) :=
      congrArg T.typeOf (Fin.snoc_init_self copiedTuple).symm
    _ = T.typeOf (Fin.snoc finiteMap.target targetElement) := htargetElement

theorem exists_target_extension {M N : Theory.ModelType.{0, 0, 0} T}
    (sourceHomogeneous : IsFinitelyHomogeneous M)
    (realizedTypes_eq : ∀ arity : ℕ,
      T.realizedTypes M (Fin arity) = T.realizedTypes N (Fin arity))
    (finiteMap : FinitePartialElementaryMap M N) (targetElement : N) :
    ∃ sourceElement : M,
      T.typeOf (Fin.snoc finiteMap.source sourceElement) =
        T.typeOf (Fin.snoc finiteMap.target targetElement) := by
  let reverseMap : FinitePartialElementaryMap N M := {
    arity := finiteMap.arity
    source := finiteMap.target
    target := finiteMap.source
    type_eq := finiteMap.type_eq.symm
  }
  obtain ⟨sourceElement, hsourceElement⟩ :=
    exists_source_extension sourceHomogeneous (fun arity => (realizedTypes_eq arity).symm)
      reverseMap targetElement
  exact ⟨sourceElement, hsourceElement.symm⟩

noncomputable def extendSource {M N : Theory.ModelType.{0, 0, 0} T}
    (targetHomogeneous : IsFinitelyHomogeneous N)
    (realizedTypes_eq : ∀ arity : ℕ,
      T.realizedTypes M (Fin arity) = T.realizedTypes N (Fin arity))
    (finiteMap : FinitePartialElementaryMap M N) (sourceElement : M) :
    FinitePartialElementaryMap M N where
  arity := finiteMap.arity + 1
  source := Fin.snoc finiteMap.source sourceElement
  target := Fin.snoc finiteMap.target
    (Classical.choose (exists_source_extension targetHomogeneous realizedTypes_eq
      finiteMap sourceElement))
  type_eq := Classical.choose_spec
    (exists_source_extension targetHomogeneous realizedTypes_eq finiteMap sourceElement)

noncomputable def extendTarget {M N : Theory.ModelType.{0, 0, 0} T}
    (sourceHomogeneous : IsFinitelyHomogeneous M)
    (realizedTypes_eq : ∀ arity : ℕ,
      T.realizedTypes M (Fin arity) = T.realizedTypes N (Fin arity))
    (finiteMap : FinitePartialElementaryMap M N) (targetElement : N) :
    FinitePartialElementaryMap M N where
  arity := finiteMap.arity + 1
  source := Fin.snoc finiteMap.source
    (Classical.choose (exists_target_extension sourceHomogeneous realizedTypes_eq
      finiteMap targetElement))
  target := Fin.snoc finiteMap.target targetElement
  type_eq := Classical.choose_spec
    (exists_target_extension sourceHomogeneous realizedTypes_eq finiteMap targetElement)

/-- The enumerations and extension hypotheses used by the alternating construction. -/
structure Data (M N : Theory.ModelType.{0, 0, 0} T) where
  initialMap : FinitePartialElementaryMap M N
  sourceEnumeration : ℕ → M
  targetEnumeration : ℕ → N
  source_surjective : Function.Surjective sourceEnumeration
  target_surjective : Function.Surjective targetEnumeration
  sourceHomogeneous : IsFinitelyHomogeneous M
  targetHomogeneous : IsFinitelyHomogeneous N
  realizedTypes_eq : ∀ arity : ℕ,
    T.realizedTypes M (Fin arity) = T.realizedTypes N (Fin arity)

namespace Data

variable {M N : Theory.ModelType.{0, 0, 0} T} (data : Data M N)

noncomputable def emptyMap : FinitePartialElementaryMap M N where
  arity := 0
  source := Fin.elim0
  target := Fin.elim0
  type_eq := by
    have hrealized : T.typeOf (Fin.elim0 : Fin 0 → M) ∈
        T.realizedTypes N (Fin 0) := by
      rw [← data.realizedTypes_eq]
      exact ⟨Fin.elim0, rfl⟩
    obtain ⟨targetTuple, htargetTuple⟩ := hrealized
    simpa only [Subsingleton.elim targetTuple (Fin.elim0 : Fin 0 → N)] using
      htargetTuple.symm

noncomputable def next (finiteMap : FinitePartialElementaryMap M N) (stage : ℕ) :
    FinitePartialElementaryMap M N :=
  extendTarget data.sourceHomogeneous data.realizedTypes_eq
    (extendSource data.targetHomogeneous data.realizedTypes_eq finiteMap
      (data.sourceEnumeration stage))
    (data.targetEnumeration stage)

noncomputable def stages : ℕ → FinitePartialElementaryMap M N
  | 0 => data.initialMap
  | stage + 1 => data.next (stages stage) stage

def StagePair (stage : ℕ) (sourceElement : M) (targetElement : N) : Prop :=
  ∃ index : Fin (data.stages stage).arity,
    (data.stages stage).source index = sourceElement ∧
      (data.stages stage).target index = targetElement

theorem stagePair_succ {stage : ℕ} {sourceElement : M} {targetElement : N}
    (hpair : data.StagePair stage sourceElement targetElement) :
    data.StagePair (stage + 1) sourceElement targetElement := by
  obtain ⟨index, hsource, htarget⟩ := hpair
  change ∃ nextIndex : Fin (data.next (data.stages stage) stage).arity,
    (data.next (data.stages stage) stage).source nextIndex = sourceElement ∧
      (data.next (data.stages stage) stage).target nextIndex = targetElement
  refine ⟨index.castSucc.castSucc, ?_, ?_⟩
  · simpa [next, extendTarget, extendSource] using hsource
  · simpa [next, extendTarget, extendSource] using htarget

theorem stagePair_mono {first second : ℕ} {sourceElement : M} {targetElement : N}
    (hstages : first ≤ second)
    (hpair : data.StagePair first sourceElement targetElement) :
    data.StagePair second sourceElement targetElement := by
  induction hstages with
  | refl => exact hpair
  | @step second hstages ih => exact data.stagePair_succ ih

theorem sourceEnumeration_covered (stage : ℕ) :
    ∃ targetElement : N,
      data.StagePair (stage + 1) (data.sourceEnumeration stage) targetElement := by
  change ∃ targetElement : N, ∃ index : Fin (data.next (data.stages stage) stage).arity,
    (data.next (data.stages stage) stage).source index = data.sourceEnumeration stage ∧
      (data.next (data.stages stage) stage).target index = targetElement
  let index : Fin (data.next (data.stages stage) stage).arity :=
    (Fin.last (data.stages stage).arity).castSucc
  refine ⟨(data.next (data.stages stage) stage).target index, index, ?_, rfl⟩
  simp [index, next, extendTarget, extendSource]

theorem targetEnumeration_covered (stage : ℕ) :
    ∃ sourceElement : M,
      data.StagePair (stage + 1) sourceElement (data.targetEnumeration stage) := by
  change ∃ sourceElement : M, ∃ index : Fin (data.next (data.stages stage) stage).arity,
    (data.next (data.stages stage) stage).source index = sourceElement ∧
      (data.next (data.stages stage) stage).target index = data.targetEnumeration stage
  let index : Fin (data.next (data.stages stage) stage).arity :=
    Fin.last (extendSource data.targetHomogeneous data.realizedTypes_eq
      (data.stages stage) (data.sourceEnumeration stage)).arity
  refine ⟨(data.next (data.stages stage) stage).source index, index, rfl, ?_⟩
  simp [index, next, extendTarget]

def Related (sourceElement : M) (targetElement : N) : Prop :=
  ∃ stage : ℕ, data.StagePair stage sourceElement targetElement

theorem related_total (sourceElement : M) :
    ∃ targetElement : N, data.Related sourceElement targetElement := by
  obtain ⟨stage, hstage⟩ := data.source_surjective sourceElement
  obtain ⟨targetElement, hpair⟩ := data.sourceEnumeration_covered stage
  exact ⟨targetElement, stage + 1, hstage ▸ hpair⟩

theorem related_cototal (targetElement : N) :
    ∃ sourceElement : M, data.Related sourceElement targetElement := by
  obtain ⟨stage, hstage⟩ := data.target_surjective targetElement
  obtain ⟨sourceElement, hpair⟩ := data.targetEnumeration_covered stage
  exact ⟨sourceElement, stage + 1, hstage ▸ hpair⟩

theorem related_right_unique {sourceElement : M} {firstTarget secondTarget : N}
    (hfirst : data.Related sourceElement firstTarget)
    (hsecond : data.Related sourceElement secondTarget) :
    firstTarget = secondTarget := by
  obtain ⟨firstStage, hfirst⟩ := hfirst
  obtain ⟨secondStage, hsecond⟩ := hsecond
  have hfirstAtMax := data.stagePair_mono (le_max_left firstStage secondStage) hfirst
  have hsecondAtMax := data.stagePair_mono (le_max_right firstStage secondStage) hsecond
  obtain ⟨firstIndex, hfirstSource, hfirstTarget⟩ := hfirstAtMax
  obtain ⟨secondIndex, hsecondSource, hsecondTarget⟩ := hsecondAtMax
  have htargetIndices :
      (data.stages (max firstStage secondStage)).target firstIndex =
        (data.stages (max firstStage secondStage)).target secondIndex :=
    (tuple_eq_iff_of_typeOf_eq
      (data.stages (max firstStage secondStage)).type_eq firstIndex secondIndex).mp
      (hfirstSource.trans hsecondSource.symm)
  exact hfirstTarget.symm.trans (htargetIndices.trans hsecondTarget)

noncomputable def toFun (sourceElement : M) : N :=
  Classical.choose (data.related_total sourceElement)

theorem related_toFun (sourceElement : M) :
    data.Related sourceElement (data.toFun sourceElement) :=
  Classical.choose_spec (data.related_total sourceElement)

theorem toFun_eq_of_related {sourceElement : M} {targetElement : N}
    (hrelated : data.Related sourceElement targetElement) :
    data.toFun sourceElement = targetElement :=
  (data.related_right_unique (data.related_toFun sourceElement) hrelated)

theorem toFun_surjective : Function.Surjective data.toFun := by
  intro targetElement
  obtain ⟨sourceElement, hrelated⟩ := data.related_cototal targetElement
  exact ⟨sourceElement, data.toFun_eq_of_related hrelated⟩

theorem exists_common_stage : ∀ {arity : ℕ} (tuple : Fin arity → M),
    ∃ stage : ℕ, ∀ index : Fin arity,
      data.StagePair stage (tuple index) (data.toFun (tuple index))
  | 0, tuple => ⟨0, fun index => Fin.elim0 index⟩
  | arity + 1, tuple => by
      obtain ⟨initialStage, hinitial⟩ :=
        exists_common_stage (tuple ∘ Fin.castSucc)
      obtain ⟨lastStage, hlast⟩ := data.related_toFun (tuple (Fin.last arity))
      refine ⟨max initialStage lastStage, fun index => ?_⟩
      refine Fin.lastCases ?_ (fun initialIndex => ?_) index
      · exact data.stagePair_mono (le_max_right initialStage lastStage) hlast
      · simpa only [Function.comp_apply] using
          data.stagePair_mono (le_max_left initialStage lastStage) (hinitial initialIndex)

theorem typeOf_toFun {arity : ℕ} (tuple : Fin arity → M) :
    T.typeOf tuple = T.typeOf (data.toFun ∘ tuple) := by
  obtain ⟨stage, hstage⟩ := data.exists_common_stage tuple
  let coordinates : Fin arity → Fin (data.stages stage).arity :=
    fun index => Classical.choose (hstage index)
  have hsource : (data.stages stage).source ∘ coordinates = tuple := by
    funext index
    exact (Classical.choose_spec (hstage index)).1
  have htarget : (data.stages stage).target ∘ coordinates = data.toFun ∘ tuple := by
    funext index
    exact (Classical.choose_spec (hstage index)).2
  calc
    T.typeOf tuple = T.typeOf ((data.stages stage).source ∘ coordinates) :=
      congrArg T.typeOf hsource.symm
    _ = T.typeOf ((data.stages stage).target ∘ coordinates) :=
      typeOf_comp_eq (data.stages stage).type_eq coordinates
    _ = T.typeOf (data.toFun ∘ tuple) := congrArg T.typeOf htarget

noncomputable def elementaryEmbedding : M ↪ₑ[L] N where
  toFun := data.toFun
  map_formula' := by
    intro arity formula tuple
    exact (realize_iff_of_typeOf_eq (data.typeOf_toFun tuple) formula).symm

noncomputable def isomorphism : M ≃[L] N := by
  let embedding := data.elementaryEmbedding
  exact ⟨Equiv.ofBijective embedding ⟨embedding.injective, data.toFun_surjective⟩,
    embedding.map_fun, embedding.map_rel⟩

theorem isomorphism_initialMap (index : Fin data.initialMap.arity) :
    data.isomorphism (data.initialMap.source index) = data.initialMap.target index := by
  apply data.toFun_eq_of_related
  exact ⟨0, index, rfl, rfl⟩

end Data

theorem nonempty_isomorphism_of_countable_finitelyHomogeneous_realizedTypes_eq
    (M N : Theory.ModelType.{0, 0, 0} T) [Countable M] [Countable N]
    (sourceHomogeneous : IsFinitelyHomogeneous M)
    (targetHomogeneous : IsFinitelyHomogeneous N)
    (realizedTypes_eq : ∀ arity : ℕ,
      T.realizedTypes M (Fin arity) = T.realizedTypes N (Fin arity)) :
    Nonempty (M ≃[L] N) := by
  let initialMap : FinitePartialElementaryMap M N := {
    arity := 0
    source := Fin.elim0
    target := Fin.elim0
    type_eq := by
      have hrealized : T.typeOf (Fin.elim0 : Fin 0 → M) ∈
          T.realizedTypes N (Fin 0) := by
        rw [← realizedTypes_eq]
        exact ⟨Fin.elim0, rfl⟩
      obtain ⟨targetTuple, htargetTuple⟩ := hrealized
      simpa only [Subsingleton.elim targetTuple (Fin.elim0 : Fin 0 → N)] using
        htargetTuple.symm
  }
  let sourceEnumeration : ℕ → M := Classical.choose (exists_surjective_nat M)
  let targetEnumeration : ℕ → N := Classical.choose (exists_surjective_nat N)
  let data : Data M N := {
    initialMap := initialMap
    sourceEnumeration := sourceEnumeration
    targetEnumeration := targetEnumeration
    source_surjective := Classical.choose_spec (exists_surjective_nat M)
    target_surjective := Classical.choose_spec (exists_surjective_nat N)
    sourceHomogeneous := sourceHomogeneous
    targetHomogeneous := targetHomogeneous
    realizedTypes_eq := realizedTypes_eq
  }
  exact ⟨data.isomorphism⟩

theorem exists_isomorphism_extending_finiteMap
    (M N : Theory.ModelType.{0, 0, 0} T) [Countable M] [Countable N]
    (sourceHomogeneous : IsFinitelyHomogeneous M)
    (targetHomogeneous : IsFinitelyHomogeneous N)
    (realizedTypes_eq : ∀ arity : ℕ,
      T.realizedTypes M (Fin arity) = T.realizedTypes N (Fin arity))
    (initialMap : FinitePartialElementaryMap M N) :
    ∃ isomorphism : M ≃[L] N, ∀ index,
      isomorphism (initialMap.source index) = initialMap.target index := by
  let sourceEnumeration : ℕ → M := Classical.choose (exists_surjective_nat M)
  let targetEnumeration : ℕ → N := Classical.choose (exists_surjective_nat N)
  let data : Data M N := {
    initialMap := initialMap
    sourceEnumeration := sourceEnumeration
    targetEnumeration := targetEnumeration
    source_surjective := Classical.choose_spec (exists_surjective_nat M)
    target_surjective := Classical.choose_spec (exists_surjective_nat N)
    sourceHomogeneous := sourceHomogeneous
    targetHomogeneous := targetHomogeneous
    realizedTypes_eq := realizedTypes_eq
  }
  exact ⟨data.isomorphism, data.isomorphism_initialMap⟩

theorem limitPair_reducts_isomorphic (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀) :
    Nonempty ((PairClosure.limitPair initial hL).small ≃[L]
      (PairClosure.limitPair initial hL).large) := by
  letI : Countable (PairClosure.limitPair initial hL).small :=
    PairHomogeneity.limitPair_small_countable initial hL
  letI : Countable (PairClosure.limitPair initial hL).large :=
    PairHomogeneity.limitPair_large_countable initial hL
  exact nonempty_isomorphism_of_countable_finitelyHomogeneous_realizedTypes_eq
    (PairClosure.limitPair initial hL).small
    (PairClosure.limitPair initial hL).large
    (PairHomogeneity.limitPair_small_finitelyHomogeneous initial hL)
    (PairHomogeneity.limitPair_large_finitelyHomogeneous initial hL)
    (PairHomogeneity.limitPair_realizedTypes_eq initial hL)

theorem exists_limitPair_isomorphism_fixing_parameters (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀) :
    ∃ isomorphism : (PairClosure.limitPair initial hL).large ≃[L]
        (PairClosure.limitPair initial hL).small,
      ∀ index,
        isomorphism
            ((PairClosure.limitPair initial hL).embedding
              ((PairClosure.limitPair initial hL).parameters index)) =
          (PairClosure.limitPair initial hL).parameters index := by
  let pair := PairClosure.limitPair initial hL
  letI : Countable pair.small := PairHomogeneity.limitPair_small_countable initial hL
  letI : Countable pair.large := PairHomogeneity.limitPair_large_countable initial hL
  let initialMap : FinitePartialElementaryMap pair.large pair.small := {
    arity := pair.arity
    source := pair.embedding ∘ pair.parameters
    target := pair.parameters
    type_eq :=
      PairExtensionRequest.typeOf_elementaryEmbedding pair.embedding pair.parameters
  }
  exact exists_isomorphism_extending_finiteMap pair.large pair.small
    (PairHomogeneity.limitPair_large_finitelyHomogeneous initial hL)
    (PairHomogeneity.limitPair_small_finitelyHomogeneous initial hL)
    (fun arity => (PairHomogeneity.limitPair_realizedTypes_eq initial hL arity).symm)
    initialMap

/-- A countable Vaughtian pair whose large and small models are isomorphic. -/
structure SelfSimilarVaughtianPair (T : L.Theory) where
  pair : VaughtianPair T
  largeEquivSmall : pair.large ≃[L] pair.small
  fixes_parameters : ∀ index,
    largeEquivSmall (pair.embedding (pair.parameters index)) = pair.parameters index
  small_card : #pair.small = ℵ₀
  large_card : #pair.large = ℵ₀

namespace SelfSimilarVaughtianPair

variable (self : SelfSimilarVaughtianPair T)

theorem small_countable : Countable self.pair.small :=
  Cardinal.mk_le_aleph0_iff.mp self.small_card.le

theorem large_countable : Countable self.pair.large :=
  Cardinal.mk_le_aleph0_iff.mp self.large_card.le

theorem largeEquivSmall_symm_parameters (index : Fin self.pair.arity) :
    self.largeEquivSmall.symm (self.pair.parameters index) =
      self.pair.embedding (self.pair.parameters index) := by
  apply self.largeEquivSmall.injective
  rw [Language.Equiv.apply_symm_apply, self.fixes_parameters]

set_option backward.isDefEq.respectTransparency false in
/-- Transport a self-similar pair so that its small model is a chosen isomorphic copy. -/
@[reducible] def rebase {base : Theory.ModelType.{0, 0, 0} T}
    (smallIso : self.pair.small ≃[L] base) : SelfSimilarVaughtianPair T := by
  let pair := transportVaughtianPair self.pair smallIso
    (Language.Equiv.refl L self.pair.large)
  let largeEquivSmall : pair.large ≃[L] pair.small := by
    dsimp only [pair]
    exact smallIso.comp self.largeEquivSmall
  refine {
    pair := pair
    largeEquivSmall := largeEquivSmall
    fixes_parameters := ?_
    small_card := (Cardinal.mk_congr smallIso.toEquiv).symm.trans self.small_card
    large_card := self.large_card
  }
  intro index
  change Fin self.pair.arity at index
  dsimp only [largeEquivSmall]
  rw [transportVaughtianPair_parameters, transportVaughtianPair_embedding_apply,
    Language.Equiv.refl_apply]
  change smallIso
      (self.largeEquivSmall
        (self.pair.embedding (smallIso.symm (smallIso (self.pair.parameters index))))) =
    smallIso (self.pair.parameters index)
  rw [Language.Equiv.symm_apply_apply]
  exact congrArg smallIso (self.fixes_parameters index)

@[simp]
theorem rebase_embedding_apply {base : Theory.ModelType.{0, 0, 0} T}
    (smallIso : self.pair.small ≃[L] base) (element : base) :
    (self.rebase smallIso).pair.embedding element =
      self.pair.embedding (smallIso.symm element) := by
  rfl

@[simp]
theorem rebase_parameters_apply {base : Theory.ModelType.{0, 0, 0} T}
    (smallIso : self.pair.small ≃[L] base) (index : Fin self.pair.arity) :
    (self.rebase smallIso).pair.parameters index = smallIso (self.pair.parameters index) := by
  rfl

@[simp]
theorem rebase_largeEquivSmall_apply {base : Theory.ModelType.{0, 0, 0} T}
    (smallIso : self.pair.small ≃[L] base) (element : self.pair.large) :
    (self.rebase smallIso).largeEquivSmall element =
      smallIso (self.largeEquivSmall element) := by
  rfl

/-- Conjugating the small side onto the large side produces a repeatable self-pair. -/
def repeatingPair : VaughtianPair T :=
  (self.rebase self.largeEquivSmall.symm).pair

end SelfSimilarVaughtianPair

/-- The fair countable pair, equipped with a fixed reverse isomorphism. -/
noncomputable def selfSimilarLimitPair (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀) :
    SelfSimilarVaughtianPair T where
  pair := PairClosure.limitPair initial hL
  largeEquivSmall :=
    Classical.choose (exists_limitPair_isomorphism_fixing_parameters initial hL)
  fixes_parameters :=
    Classical.choose_spec (exists_limitPair_isomorphism_fixing_parameters initial hL)
  small_card := PairClosure.smallLimit_card_eq initial hL
  large_card := PairClosure.largeLimit_card_eq initial hL

end PairBackAndForth

end

end Submission.ModelTheory.Vaughtian
