import Submission.LachlanUpward

namespace Submission.ModelTheory.Lachlan.AlephOneBackAndForth

open Cardinal FirstOrder FirstOrder.Language Vaughtian

noncomputable section

variable {L : Language.{0, 0}} {T : L.Theory}

inductive CountableMapRequest (pair : Vaughtian.VaughtianPair T)
  | extendSource
      (partialMap : CountablePartialElementaryMap pair.small pair.large)
      (sourceElement : pair.small)
  | extendTarget
      (partialMap : CountablePartialElementaryMap pair.small pair.large)
      (targetElement : pair.large)

namespace CountablePartialElementaryMap

def transport {source target : VaughtianPair T}
    (partialMap : CountablePartialElementaryMap source.small source.large)
    (extension : PairExtension source target) :
    CountablePartialElementaryMap target.small target.large where
  index := partialMap.index
  index_countable := partialMap.index_countable
  sourceTuple := extension.smallEmbedding ∘ partialMap.sourceTuple
  targetTuple := extension.largeEmbedding ∘ partialMap.targetTuple
  source_injective := extension.smallEmbedding.injective.comp partialMap.source_injective
  target_injective := extension.largeEmbedding.injective.comp partialMap.target_injective
  type_eq := by
    calc
      T.typeOf (extension.smallEmbedding ∘ partialMap.sourceTuple) =
          T.typeOf partialMap.sourceTuple :=
        typeOf_elementaryEmbedding extension.smallEmbedding partialMap.sourceTuple
      _ = T.typeOf partialMap.targetTuple := partialMap.type_eq
      _ = T.typeOf (extension.largeEmbedding ∘ partialMap.targetTuple) :=
        (typeOf_elementaryEmbedding extension.largeEmbedding partialMap.targetTuple).symm

@[simp]
theorem transport_refl {pair : VaughtianPair T}
    (partialMap : CountablePartialElementaryMap pair.small pair.large) :
    partialMap.transport (PairExtension.refl pair) = partialMap := by
  cases partialMap
  rfl

@[simp]
theorem transport_comp {first second third : VaughtianPair T}
    (partialMap : CountablePartialElementaryMap first.small first.large)
    (earlier : PairExtension first second) (later : PairExtension second third) :
    (partialMap.transport earlier).transport later =
      partialMap.transport (later.comp earlier) := by
  cases partialMap
  rfl

end CountablePartialElementaryMap

abbrev appendedSourceTuple
    {source target : Theory.ModelType.{0, 0, 0} T}
    (partialMap : CountablePartialElementaryMap source target)
    (sourceElement : source) : partialMap.index ⊕ Fin 1 → source :=
  Sum.elim partialMap.sourceTuple (fun _ => sourceElement)

abbrev appendedTargetTuple
    {source target : Theory.ModelType.{0, 0, 0} T}
    (partialMap : CountablePartialElementaryMap source target)
    (targetElement : target) : partialMap.index ⊕ Fin 1 → target :=
  Sum.elim partialMap.targetTuple (fun _ => targetElement)

theorem sumIndex_countable {source target : Theory.ModelType.{0, 0, 0} T}
    (partialMap : CountablePartialElementaryMap source target) :
    #(partialMap.index ⊕ Fin 1) ≤ ℵ₀ := by
  rw [Cardinal.mk_sum]
  simp only [Cardinal.lift_id]
  calc
    #partialMap.index + #(Fin 1) ≤ ℵ₀ + ℵ₀ := add_le_add
      partialMap.index_countable (by
        rw [Cardinal.mk_fin]
        exact Cardinal.natCast_lt_aleph0.le)
    _ = ℵ₀ := Cardinal.aleph0_add_aleph0

theorem sumElim_singleton_injective {index model : Type}
    (tuple : index → model) (element : model)
    (htuple : Function.Injective tuple) (hfresh : element ∉ Set.range tuple) :
    Function.Injective (Sum.elim tuple (fun _ : Fin 1 => element)) := by
  intro left right hequal
  cases left with
  | inl leftIndex =>
      cases right with
      | inl rightIndex =>
          exact congrArg Sum.inl (htuple hequal)
      | inr rightIndex =>
          exact (hfresh ⟨leftIndex, hequal⟩).elim
  | inr leftIndex =>
      cases right with
      | inl rightIndex =>
          exact (hfresh ⟨rightIndex, hequal.symm⟩).elim
      | inr rightIndex =>
          exact congrArg Sum.inr (Subsingleton.elim leftIndex rightIndex)

structure AppendedCountablePartialElementaryMap
    {source target : Theory.ModelType.{0, 0, 0} T}
    (partialMap : CountablePartialElementaryMap source target)
    (sourceElement : source) (targetElement : target) where
  source_injective : Function.Injective
    (appendedSourceTuple partialMap sourceElement)
  target_injective : Function.Injective
    (appendedTargetTuple partialMap targetElement)
  type_eq : T.typeOf (appendedSourceTuple partialMap sourceElement) =
    T.typeOf (appendedTargetTuple partialMap targetElement)

namespace AppendedCountablePartialElementaryMap

theorem ofSourceFresh {source target : Theory.ModelType.{0, 0, 0} T}
    (partialMap : CountablePartialElementaryMap source target)
    (sourceElement : source) (targetElement : target)
    (hsourceFresh : sourceElement ∉ Set.range partialMap.sourceTuple)
    (htype : T.typeOf (appendedSourceTuple partialMap sourceElement) =
      T.typeOf (appendedTargetTuple partialMap targetElement)) :
    AppendedCountablePartialElementaryMap partialMap sourceElement targetElement := by
  have hsourceInjective : Function.Injective
      (appendedSourceTuple partialMap sourceElement) :=
    sumElim_singleton_injective partialMap.sourceTuple sourceElement
      partialMap.source_injective hsourceFresh
  exact {
    source_injective := hsourceInjective
    target_injective := by
      intro left right hequal
      apply hsourceInjective
      exact (Vaughtian.PairBackAndForth.tuple_eq_iff_of_typeOf_eq
        htype left right).mpr hequal
    type_eq := htype
  }

theorem ofTargetFresh {source target : Theory.ModelType.{0, 0, 0} T}
    (partialMap : CountablePartialElementaryMap source target)
    (sourceElement : source) (targetElement : target)
    (htargetFresh : targetElement ∉ Set.range partialMap.targetTuple)
    (htype : T.typeOf (appendedSourceTuple partialMap sourceElement) =
      T.typeOf (appendedTargetTuple partialMap targetElement)) :
    AppendedCountablePartialElementaryMap partialMap sourceElement targetElement := by
  have htargetInjective : Function.Injective
      (appendedTargetTuple partialMap targetElement) :=
    sumElim_singleton_injective partialMap.targetTuple targetElement
      partialMap.target_injective htargetFresh
  exact {
    source_injective := by
      intro left right hequal
      apply htargetInjective
      exact (Vaughtian.PairBackAndForth.tuple_eq_iff_of_typeOf_eq
        htype left right).mp hequal
    target_injective := htargetInjective
    type_eq := htype
  }

def toPartialMap {source target : Theory.ModelType.{0, 0, 0} T}
    {partialMap : CountablePartialElementaryMap source target}
    {sourceElement : source} {targetElement : target}
    (appended : AppendedCountablePartialElementaryMap
      partialMap sourceElement targetElement) :
    CountablePartialElementaryMap source target where
  index := partialMap.index ⊕ Fin 1
  index_countable := sumIndex_countable partialMap
  sourceTuple := appendedSourceTuple partialMap sourceElement
  targetTuple := appendedTargetTuple partialMap targetElement
  source_injective := appended.source_injective
  target_injective := appended.target_injective
  type_eq := appended.type_eq

@[simp]
theorem toPartialMap_source_old {source target : Theory.ModelType.{0, 0, 0} T}
    {partialMap : CountablePartialElementaryMap source target}
    {sourceElement : source} {targetElement : target}
    (appended : AppendedCountablePartialElementaryMap
      partialMap sourceElement targetElement) (index : partialMap.index) :
    appended.toPartialMap.sourceTuple (Sum.inl index) =
      partialMap.sourceTuple index := rfl

@[simp]
theorem toPartialMap_target_old {source target : Theory.ModelType.{0, 0, 0} T}
    {partialMap : CountablePartialElementaryMap source target}
    {sourceElement : source} {targetElement : target}
    (appended : AppendedCountablePartialElementaryMap
      partialMap sourceElement targetElement) (index : partialMap.index) :
    appended.toPartialMap.targetTuple (Sum.inl index) =
      partialMap.targetTuple index := rfl

@[simp]
theorem toPartialMap_source_new {source target : Theory.ModelType.{0, 0, 0} T}
    {partialMap : CountablePartialElementaryMap source target}
    {sourceElement : source} {targetElement : target}
    (appended : AppendedCountablePartialElementaryMap
      partialMap sourceElement targetElement) (index : Fin 1) :
    appended.toPartialMap.sourceTuple (Sum.inr index) = sourceElement := rfl

@[simp]
theorem toPartialMap_target_new {source target : Theory.ModelType.{0, 0, 0} T}
    {partialMap : CountablePartialElementaryMap source target}
    {sourceElement : source} {targetElement : target}
    (appended : AppendedCountablePartialElementaryMap
      partialMap sourceElement targetElement) (index : Fin 1) :
    appended.toPartialMap.targetTuple (Sum.inr index) = targetElement := rfl

theorem source_fresh {source target : Theory.ModelType.{0, 0, 0} T}
    {partialMap : CountablePartialElementaryMap source target}
    {sourceElement : source} {targetElement : target}
    (appended : AppendedCountablePartialElementaryMap
      partialMap sourceElement targetElement) :
    sourceElement ∉ Set.range partialMap.sourceTuple := by
  rintro ⟨index, hindex⟩
  have hequal : appendedSourceTuple partialMap sourceElement (Sum.inl index) =
      appendedSourceTuple partialMap sourceElement (Sum.inr 0) := hindex
  have hindices := appended.source_injective hequal
  cases hindices

theorem target_fresh {source target : Theory.ModelType.{0, 0, 0} T}
    {partialMap : CountablePartialElementaryMap source target}
    {sourceElement : source} {targetElement : target}
    (appended : AppendedCountablePartialElementaryMap
      partialMap sourceElement targetElement) :
    targetElement ∉ Set.range partialMap.targetTuple := by
  rintro ⟨index, hindex⟩
  have hequal : appendedTargetTuple partialMap targetElement (Sum.inl index) =
      appendedTargetTuple partialMap targetElement (Sum.inr 0) := hindex
  have hindices := appended.target_injective hequal
  cases hindices

end AppendedCountablePartialElementaryMap

namespace CountableMapRequest

abbrev WitnessIndex {pair : VaughtianPair T} (_request : CountableMapRequest pair) :=
  Fin 1

abbrev partialMap {pair : Vaughtian.VaughtianPair T} :
    CountableMapRequest pair → CountablePartialElementaryMap pair.small pair.large
  | .extendSource partialMap _ => partialMap
  | .extendTarget partialMap _ => partialMap

abbrev tupleIndex {pair : Vaughtian.VaughtianPair T}
    (request : CountableMapRequest pair) := request.partialMap.index ⊕ Fin 1

def referenceType {pair : Vaughtian.VaughtianPair T} :
    (request : CountableMapRequest pair) → T.CompleteType request.tupleIndex
  | .extendSource partialMap sourceElement =>
      T.typeOf (Sum.elim partialMap.sourceTuple (fun _ : Fin 1 => sourceElement))
  | .extendTarget partialMap targetElement =>
      T.typeOf (Sum.elim partialMap.targetTuple (fun _ : Fin 1 => targetElement))

abbrev targetSymbol {pair : Vaughtian.VaughtianPair T}
    (request : CountableMapRequest pair) :
    request.tupleIndex → pair.large ⊕ request.WitnessIndex :=
  match request with
  | .extendSource partialMap _ =>
      Sum.elim (Sum.inl ∘ partialMap.targetTuple) Sum.inr
  | .extendTarget partialMap _ =>
      Sum.elim (Sum.inl ∘ pair.embedding ∘ partialMap.sourceTuple) Sum.inr

abbrev witnessMustBePredicate {pair : Vaughtian.VaughtianPair T}
    (request : CountableMapRequest pair) : Set request.WitnessIndex :=
  match request with
  | .extendSource _ _ => ∅
  | .extendTarget _ _ => Set.univ

def IsSatisfiedBy {source target : VaughtianPair T}
    (request : CountableMapRequest source)
    (extension : PairExtension source target) : Prop :=
  match request with
  | .extendSource partialMap sourceElement =>
      ∃ targetElement : target.large,
        T.typeOf (Sum.elim (extension.smallEmbedding ∘ partialMap.sourceTuple)
          (fun _ : Fin 1 => extension.smallEmbedding sourceElement)) =
        T.typeOf (Sum.elim (extension.largeEmbedding ∘ partialMap.targetTuple)
          (fun _ : Fin 1 => targetElement))
  | .extendTarget partialMap targetElement =>
      ∃ sourceElement : target.small,
        T.typeOf (Sum.elim (extension.smallEmbedding ∘ partialMap.sourceTuple)
          (fun _ : Fin 1 => sourceElement)) =
        T.typeOf (Sum.elim (extension.largeEmbedding ∘ partialMap.targetTuple)
          (fun _ : Fin 1 => extension.largeEmbedding targetElement))

def requestLanguageMap {pair : Vaughtian.VaughtianPair T}
    (request : CountableMapRequest pair) :
    L →ᴸ (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]] :=
  ((PairLanguage L).lhomWithConstants
    (pair.large ⊕ request.WitnessIndex)).comp LHom.sumInl

def typeSentence {pair : Vaughtian.VaughtianPair T}
    (request : CountableMapRequest pair)
    (sentence : L[[request.tupleIndex]].Sentence) :
    (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Sentence :=
  ((requestLanguageMap request).onBoundedFormula
      (Formula.equivSentence.symm sentence)).subst
    (fun index => ((PairLanguage L).con (request.targetSymbol index)).term)

def predicateSentence {pair : Vaughtian.VaughtianPair T}
    (request : CountableMapRequest pair) (index : request.WitnessIndex) :
    (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Sentence :=
  (((PairLanguage L).lhomWithConstants
      (pair.large ⊕ request.WitnessIndex)).onBoundedFormula
    (predicateFormula (L := L) (.var 0) : (PairLanguage L).Formula (Fin 1))).subst
      (fun _ => ((PairLanguage L).con (Sum.inr index)).term)

def baseDiagramTheory {pair : Vaughtian.VaughtianPair T}
    (request : CountableMapRequest pair) :
    (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Theory :=
  ((PairLanguage L).lhomWithConstantsMap
      (Sum.inl : pair.large → pair.large ⊕ request.WitnessIndex)).onTheory
    (@Language.elementaryDiagram (PairLanguage L) pair.large
      (pairExpansionStructure pair))

def typeRequirementTheory {pair : Vaughtian.VaughtianPair T}
    (request : CountableMapRequest pair) :
    (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Theory :=
  typeSentence request '' (request.referenceType :
    Set L[[request.tupleIndex]].Sentence)

def predicateRequirementTheory {pair : Vaughtian.VaughtianPair T}
    (request : CountableMapRequest pair) :
    (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Theory :=
  predicateSentence request '' request.witnessMustBePredicate

def extensionTheory {pair : Vaughtian.VaughtianPair T}
    (request : CountableMapRequest pair) :
    (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Theory :=
  request.baseDiagramTheory ∪ request.typeRequirementTheory ∪
    request.predicateRequirementTheory

theorem realize_typeSentence_in {pair : Vaughtian.VaughtianPair T}
    (request : CountableMapRequest pair) {model : Type}
    [(PairLanguage L).Structure model]
    (values : pair.large ⊕ request.WitnessIndex → model)
    (sentence : L[[request.tupleIndex]].Sentence) :
    letI : L.Structure model := (LHom.sumInl : L →ᴸ PairLanguage L).reduct model
    letI : (constantsOn (pair.large ⊕ request.WitnessIndex)).Structure model :=
      constantsOn.structure values
    model ⊨ request.typeSentence sentence ↔
      (Formula.equivSentence.symm sentence).Realize
        (values ∘ request.targetSymbol) := by
  letI : L.Structure model := (LHom.sumInl : L →ᴸ PairLanguage L).reduct model
  letI : (constantsOn (pair.large ⊕ request.WitnessIndex)).Structure model :=
    constantsOn.structure values
  letI : (requestLanguageMap request).IsExpansionOn model :=
    Submission.ModelTheory.Transport.isExpansionOn_comp
      (LHom.sumInl : L →ᴸ PairLanguage L)
      ((PairLanguage L).lhomWithConstants (pair.large ⊕ request.WitnessIndex))
      (inferInstance : L.Structure model)
      (inferInstance : (PairLanguage L).Structure model)
      (inferInstance : (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Structure model)
      inferInstance inferInstance
  change Formula.Realize
      (((requestLanguageMap request).onBoundedFormula
        (Formula.equivSentence.symm sentence)).subst
          (fun index => ((PairLanguage L).con (request.targetSymbol index)).term)) default ↔ _
  rw [Formula.Realize, BoundedFormula.realize_subst, LHom.realize_onBoundedFormula]
  have hassignment :
      (fun index => Term.realize (default : Empty → model)
        ((PairLanguage L).con (request.targetSymbol index)).term) =
        values ∘ request.targetSymbol := by
    funext index
    rfl
  rw [hassignment]
  rfl

theorem realize_predicateSentence_in {pair : Vaughtian.VaughtianPair T}
    (request : CountableMapRequest pair) {model : Type}
    [(PairLanguage L).Structure model]
    (values : pair.large ⊕ request.WitnessIndex → model)
    (index : request.WitnessIndex) :
    letI : (constantsOn (pair.large ⊕ request.WitnessIndex)).Structure model :=
      constantsOn.structure values
    model ⊨ request.predicateSentence index ↔
      values (Sum.inr index) ∈ abstractPredicateSet (L := L) model := by
  letI : (constantsOn (pair.large ⊕ request.WitnessIndex)).Structure model :=
    constantsOn.structure values
  letI : ((PairLanguage L).lhomWithConstants
      (pair.large ⊕ request.WitnessIndex)).IsExpansionOn model := inferInstance
  change Formula.Realize
      ((((PairLanguage L).lhomWithConstants
        (pair.large ⊕ request.WitnessIndex)).onBoundedFormula
          (predicateFormula (L := L) (.var 0) :
            (PairLanguage L).Formula (Fin 1))).subst
        (fun _ => ((PairLanguage L).con (Sum.inr index)).term)) default ↔ _
  rw [Formula.Realize, BoundedFormula.realize_subst, LHom.realize_onBoundedFormula]
  change (predicateFormula (L := L) (.var 0) :
      (PairLanguage L).Formula (Fin 1)).Realize
        (fun _ => values (Sum.inr index)) ↔ _
  rw [predicateFormula, Formula.realize_rel]
  simp only [Term.realize_var]
  have htuple : (fun _ : Fin 1 => values (Sum.inr index)) =
      ![values (Sum.inr index)] := by
    funext position
    fin_cases position
    rfl
  rw [htuple]
  rfl

def expansionValue {pair : Vaughtian.VaughtianPair T}
    (request : CountableMapRequest pair)
    {model : Type}
    [(PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Structure model]
    (symbol : pair.large ⊕ request.WitnessIndex) : model :=
  @Structure.funMap (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]] model
    inferInstance 0 ((PairLanguage L).con symbol) default

theorem realize_typeSentence_reduct {pair : Vaughtian.VaughtianPair T}
    (request : CountableMapRequest pair) {model : Type}
    [(PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Structure model]
    (sentence : L[[request.tupleIndex]].Sentence) :
    let pairStructure : (PairLanguage L).Structure model :=
      ((PairLanguage L).lhomWithConstants
        (pair.large ⊕ request.WitnessIndex)).reduct model
    let baseStructure : L.Structure model :=
      @LHom.reduct L (PairLanguage L) LHom.sumInl model pairStructure
    @Sentence.Realize (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]] model
        inferInstance (request.typeSentence sentence) ↔
      @Formula.Realize L model baseStructure request.tupleIndex
        (Formula.equivSentence.symm sentence)
        (request.expansionValue ∘ request.targetSymbol) := by
  let pairStructure : (PairLanguage L).Structure model :=
    ((PairLanguage L).lhomWithConstants
      (pair.large ⊕ request.WitnessIndex)).reduct model
  let baseStructure : L.Structure model :=
    @LHom.reduct L (PairLanguage L) LHom.sumInl model pairStructure
  letI : (PairLanguage L).Structure model := pairStructure
  letI : L.Structure model := baseStructure
  letI : (requestLanguageMap request).IsExpansionOn model :=
    Submission.ModelTheory.Transport.isExpansionOn_comp
      (LHom.sumInl : L →ᴸ PairLanguage L)
      ((PairLanguage L).lhomWithConstants (pair.large ⊕ request.WitnessIndex))
      baseStructure pairStructure
      (inferInstance : (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Structure model)
      inferInstance inferInstance
  rw [typeSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst,
    LHom.realize_onBoundedFormula]
  have hassignment :
      (fun index => Term.realize (default : Empty → model)
        ((PairLanguage L).con (request.targetSymbol index)).term) =
        request.expansionValue ∘ request.targetSymbol := by
    funext index
    change Structure.funMap ((PairLanguage L).con (request.targetSymbol index)) _ =
      Structure.funMap ((PairLanguage L).con (request.targetSymbol index)) default
    congr
    exact Subsingleton.elim _ _
  rw [hassignment]
  rfl

theorem realize_predicateSentence_reduct {pair : Vaughtian.VaughtianPair T}
    (request : CountableMapRequest pair) {model : Type}
    [(PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Structure model]
    (index : request.WitnessIndex) :
    let pairStructure : (PairLanguage L).Structure model :=
      ((PairLanguage L).lhomWithConstants
        (pair.large ⊕ request.WitnessIndex)).reduct model
    @Sentence.Realize (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]] model
        inferInstance (request.predicateSentence index) ↔
      request.expansionValue (model := model) (Sum.inr index) ∈
        @abstractPredicateSet L model pairStructure := by
  let pairStructure : (PairLanguage L).Structure model :=
    ((PairLanguage L).lhomWithConstants
      (pair.large ⊕ request.WitnessIndex)).reduct model
  letI : (PairLanguage L).Structure model := pairStructure
  letI : ((PairLanguage L).lhomWithConstants
      (pair.large ⊕ request.WitnessIndex)).IsExpansionOn model :=
    LHom.isExpansionOn_reduct _ _
  rw [predicateSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_subst, LHom.realize_onBoundedFormula]
  dsimp only
  have hassignment :
      (fun _ : Fin 1 => Term.realize (default : Empty → model)
        ((PairLanguage L).con
          (Sum.inr index : pair.large ⊕ request.WitnessIndex)).term) =
        (fun _ => request.expansionValue (model := model)
          (Sum.inr index : pair.large ⊕ request.WitnessIndex)) := by
    funext _
    change Structure.funMap ((PairLanguage L).con
        (Sum.inr index : pair.large ⊕ request.WitnessIndex)) _ =
      Structure.funMap ((PairLanguage L).con
        (Sum.inr index : pair.large ⊕ request.WitnessIndex)) default
    congr
    exact Subsingleton.elim _ _
  rw [hassignment]
  change (predicateFormula (L := L) (.var 0) :
      (PairLanguage L).Formula (Fin 1)).Realize
        (fun _ => request.expansionValue (model := model) (Sum.inr index)) ↔ _
  rw [predicateFormula, Formula.realize_rel]
  simp only [Term.realize_var]
  have htuple :
      (fun _ : Fin 1 => request.expansionValue (model := model) (Sum.inr index)) =
        ![request.expansionValue (model := model) (Sum.inr index)] := by
    funext position
    fin_cases position
    rfl
  rw [htuple]
  rfl

theorem realize_typeSentence {pair : VaughtianPair T}
    (request : CountableMapRequest pair)
    (witnesses : request.WitnessIndex → pair.large)
    (sentence : L[[request.tupleIndex]].Sentence) :
    letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
    let values : pair.large ⊕ request.WitnessIndex → pair.large :=
      Sum.elim id witnesses
    letI : (constantsOn (pair.large ⊕ request.WitnessIndex)).Structure pair.large :=
      constantsOn.structure values
    pair.large ⊨ request.typeSentence sentence ↔
      (Formula.equivSentence.symm sentence).Realize
        (Sum.elim id witnesses ∘ request.targetSymbol) := by
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  let values : pair.large ⊕ request.WitnessIndex → pair.large :=
    Sum.elim id witnesses
  letI : (constantsOn (pair.large ⊕ request.WitnessIndex)).Structure pair.large :=
    constantsOn.structure values
  exact realize_typeSentence_in request values sentence

theorem realize_predicateSentence {pair : VaughtianPair T}
    (request : CountableMapRequest pair)
    (witnesses : request.WitnessIndex → pair.large)
    (index : request.WitnessIndex) :
    letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
    let values : pair.large ⊕ request.WitnessIndex → pair.large :=
      Sum.elim id witnesses
    letI : (constantsOn (pair.large ⊕ request.WitnessIndex)).Structure pair.large :=
      constantsOn.structure values
    pair.large ⊨ request.predicateSentence index ↔
      witnesses index ∈ pairPredicateSet pair := by
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  let values : pair.large ⊕ request.WitnessIndex → pair.large :=
    Sum.elim id witnesses
  letI : (constantsOn (pair.large ⊕ request.WitnessIndex)).Structure pair.large :=
    constantsOn.structure values
  exact realize_predicateSentence_in request values index

theorem exists_witnesses_realize_finiteFragment
    {pair : VaughtianPair T} (request : CountableMapRequest pair)
    (formulas : Finset L[[request.tupleIndex]].Sentence)
    (hformulas : (formulas : Set L[[request.tupleIndex]].Sentence) ⊆
      request.referenceType) :
    ∃ witnesses : request.WitnessIndex → pair.large,
      (∀ index ∈ request.witnessMustBePredicate,
        witnesses index ∈ pairPredicateSet pair) ∧
      ∀ sentence ∈ formulas,
        (Formula.equivSentence.symm sentence).Realize
          (Sum.elim id witnesses ∘ request.targetSymbol) := by
  classical
  cases request with
  | extendSource partialMap sourceElement =>
      obtain ⟨targetElement, htargetElement⟩ :=
        exists_ambientWitness_finiteFragment pair partialMap sourceElement
          formulas hformulas
      refine ⟨fun _ => targetElement, ?_, ?_⟩
      · intro index hindex
        exact False.elim hindex
      · intro sentence hsentence
        have hvalues :
            Sum.elim id (fun _ : Fin 1 => targetElement) ∘
                Sum.elim (Sum.inl ∘ partialMap.targetTuple) Sum.inr =
              Sum.elim partialMap.targetTuple (fun _ : Fin 1 => targetElement) := by
          funext index
          rcases index with index | index <;> rfl
        rw [hvalues]
        exact htargetElement sentence hsentence
  | extendTarget partialMap targetElement =>
      obtain ⟨sourceElement, hsourceElement⟩ :=
        exists_predicateWitness_finiteFragment pair partialMap targetElement
          formulas hformulas
      refine ⟨fun _ => pair.embedding sourceElement, ?_, ?_⟩
      · intro index _
        exact ⟨sourceElement, rfl⟩
      · intro sentence hsentence
        have hmapped := (pair.embedding.map_formula
          (Formula.equivSentence.symm sentence)
          (Sum.elim partialMap.sourceTuple (fun _ : Fin 1 => sourceElement))).mpr
            (hsourceElement sentence hsentence)
        have hvalues :
            Sum.elim id (fun _ : Fin 1 => pair.embedding sourceElement) ∘
                Sum.elim (Sum.inl ∘ pair.embedding ∘ partialMap.sourceTuple) Sum.inr =
              pair.embedding ∘
                Sum.elim partialMap.sourceTuple (fun _ : Fin 1 => sourceElement) := by
          funext index
          rcases index with index | index <;> rfl
        rw [hvalues]
        exact hmapped

theorem extensionTheory_isSatisfiable {pair : VaughtianPair T}
    (request : CountableMapRequest pair) : request.extensionTheory.IsSatisfiable := by
  classical
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro fragment hfragment
  let typeFragment := fragment.filter fun sentence =>
    sentence ∈ request.typeRequirementTheory
  have htypeFragment (sentence : typeFragment) :
      ∃ sourceSentence : L[[request.tupleIndex]].Sentence,
        sourceSentence ∈ request.referenceType ∧
          request.typeSentence sourceSentence = sentence := by
    have htype : (sentence.1 :
        (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Sentence) ∈
        request.typeRequirementTheory := (Finset.mem_filter.mp sentence.2).2
    exact htype
  choose sourceSentence sourceSentence_mem sourceSentence_map using htypeFragment
  let sourceFormulas : Finset L[[request.tupleIndex]].Sentence :=
    typeFragment.attach.image sourceSentence
  have hsourceFormulas :
      (sourceFormulas : Set L[[request.tupleIndex]].Sentence) ⊆
        request.referenceType := by
    intro sentence hsentence
    rw [Finset.mem_coe, Finset.mem_image] at hsentence
    obtain ⟨targetSentence, _, rfl⟩ := hsentence
    exact sourceSentence_mem targetSentence
  obtain ⟨witnesses, hwitnessPredicate, hwitnessType⟩ :=
    exists_witnesses_realize_finiteFragment request sourceFormulas hsourceFormulas
  let values : pair.large ⊕ request.WitnessIndex → pair.large := Sum.elim id witnesses
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  letI : (constantsOn (pair.large ⊕ request.WitnessIndex)).Structure pair.large :=
    constantsOn.structure values
  have hmodel : pair.large ⊨ (fragment :
      (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Theory) := by
    rw [Theory.model_iff]
    intro sentence hsentence
    have hrequired := hfragment hsentence
    rcases hrequired with hbaseOrType | hpredicate
    · rcases hbaseOrType with hbase | htype
      · rw [baseDiagramTheory, LHom.mem_onTheory] at hbase
        obtain ⟨baseSentence, hbaseSentence, rfl⟩ := hbase
        exact (Submission.ModelTheory.realize_lhomWithConstantsMap
          (Sum.inl : pair.large → pair.large ⊕ request.WitnessIndex)
          values baseSentence).mpr hbaseSentence
      · let targetSentence : typeFragment :=
          ⟨sentence, Finset.mem_filter.mpr ⟨hsentence, htype⟩⟩
        have hsourceMem : sourceSentence targetSentence ∈ sourceFormulas :=
          Finset.mem_image.mpr
            ⟨targetSentence, typeFragment.mem_attach _, rfl⟩
        have hmapped := (realize_typeSentence request witnesses
          (sourceSentence targetSentence)).mpr
            (hwitnessType (sourceSentence targetSentence) hsourceMem)
        rw [sourceSentence_map targetSentence] at hmapped
        exact hmapped
    · obtain ⟨index, hindex, rfl⟩ := hpredicate
      exact (realize_predicateSentence request witnesses index).mpr
        (hwitnessPredicate index hindex)
  letI : pair.large ⊨ (fragment :
      (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Theory) := hmodel
  exact Theory.Model.isSatisfiable pair.large

theorem baseDiagramTheory_subset_extensionTheory {pair : VaughtianPair T}
    (request : CountableMapRequest pair) :
    request.baseDiagramTheory ⊆ request.extensionTheory := by
  intro sentence hsentence
  exact Or.inl (Or.inl hsentence)

theorem typeSentence_mem_extensionTheory {pair : VaughtianPair T}
    (request : CountableMapRequest pair)
    {sentence : L[[request.tupleIndex]].Sentence}
    (hsentence : sentence ∈ request.referenceType) :
    request.typeSentence sentence ∈ request.extensionTheory :=
  Or.inl (Or.inr ⟨sentence, hsentence, rfl⟩)

theorem predicateSentence_mem_extensionTheory {pair : VaughtianPair T}
    (request : CountableMapRequest pair) {index : request.WitnessIndex}
    (hindex : index ∈ request.witnessMustBePredicate) :
    request.predicateSentence index ∈ request.extensionTheory :=
  Or.inr ⟨index, hindex, rfl⟩

abbrev realizedTargetTuple {pair : VaughtianPair T}
    (request : CountableMapRequest pair)
    (extension : PairTheoryElementaryExtension pair)
    (witnesses : request.WitnessIndex → extension.target) :
    request.tupleIndex → pairTheoryAmbientModel extension.target := fun index =>
  Sum.elim (fun element => extension.embedding element)
    (fun witnessIndex => witnesses witnessIndex) (request.targetSymbol index)

structure RequestRealization (pair : VaughtianPair T)
    (request : CountableMapRequest pair) where
  extension : PairTheoryElementaryExtension pair
  witnesses : request.WitnessIndex → extension.target
  witness_predicate : ∀ index ∈ request.witnessMustBePredicate,
    witnesses index ∈ abstractPredicateSet (L := L) extension.target
  type_eq : T.typeOf (M := pairTheoryAmbientModel extension.target)
    (realizedTargetTuple request extension witnesses) = request.referenceType

theorem completeType_eq_of_subset
    {index : Type} (sourceType targetType : T.CompleteType index)
    (hsubset : (sourceType : Set L[[index]].Sentence) ⊆ targetType) :
    sourceType = targetType := by
  apply SetLike.ext
  intro sentence
  constructor
  · intro hsource
    exact hsubset hsource
  · intro htarget
    by_contra hsource
    have hsourceNot : sentence.not ∈ sourceType :=
      sourceType.not_mem_iff sentence |>.mpr hsource
    have htargetNot := hsubset hsourceNot
    exact Theory.CompleteType.false_of_mem_of_not_mem
      targetType.isMaximal.1 htarget htargetNot

theorem exists_requestRealization {pair : VaughtianPair T}
    (request : CountableMapRequest pair) :
    Nonempty (RequestRealization pair request) := by
  classical
  obtain ⟨expandedModel⟩ := extensionTheory_isSatisfiable request
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  let baseImageModel : Theory.ModelType.{0, 0, 0} request.baseDiagramTheory :=
    (expandedModel.is_model.mono
      (baseDiagramTheory_subset_extensionTheory request)).bundled
  let parameterModel : Theory.ModelType.{0, 0, 0}
      (@Language.elementaryDiagram (PairLanguage L) pair.large
        (pairExpansionStructure pair)) :=
    baseImageModel.reduct ((PairLanguage L).lhomWithConstantsMap
      (Sum.inl : pair.large → pair.large ⊕ request.WitnessIndex))
  let pairStructure : (PairLanguage L).Structure parameterModel :=
    ((PairLanguage L).lhomWithConstants pair.large).reduct parameterModel
  letI : (PairLanguage L).Structure parameterModel := pairStructure
  let sourceEmbedding : pair.large ↪ₑ[PairLanguage L] parameterModel :=
    @ElementaryEmbedding.ofModelsElementaryDiagram (PairLanguage L) pair.large
      (pairExpansionStructure pair) parameterModel pairStructure parameterModel.struc
      inferInstance parameterModel.is_model
  let target : Theory.ModelType.{0, 0, 0} (PairTheory T) := {
    Carrier := parameterModel
    struc := pairStructure
    nonempty' := inferInstance
    is_model := (sourceEmbedding.theory_model_iff (PairTheory T)).mp
      (pairExpansion_models_pairTheory pair)
  }
  let extension : PairTheoryElementaryExtension pair := {
    target := target
    embedding := sourceEmbedding
  }
  let witnesses : request.WitnessIndex → extension.target := fun index =>
    request.expansionValue (model := expandedModel)
      (Sum.inr index : pair.large ⊕ request.WitnessIndex)
  have sourceEmbedding_apply (element : pair.large) :
      sourceEmbedding element = request.expansionValue (model := expandedModel)
        (Sum.inl element : pair.large ⊕ request.WitnessIndex) := by
    change @Structure.funMap (PairLanguage L)[[pair.large]] parameterModel
        parameterModel.struc 0 ((PairLanguage L).con element) default =
      @Structure.funMap (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]]
        expandedModel expandedModel.struc 0
          ((PairLanguage L).con
            (Sum.inl element : pair.large ⊕ request.WitnessIndex)) default
    rfl
  have hwitnessPredicate : ∀ index ∈ request.witnessMustBePredicate,
      witnesses index ∈ abstractPredicateSet (L := L) extension.target := by
    intro index hindex
    have hsentence : expandedModel ⊨ request.predicateSentence index :=
      Theory.Model.realize_of_mem (request.predicateSentence index)
        (predicateSentence_mem_extensionTheory request hindex)
    exact (realize_predicateSentence_reduct request
      (model := expandedModel) index).mp hsentence
  have htuple :
      realizedTargetTuple request extension witnesses =
      request.expansionValue (model := expandedModel) ∘ request.targetSymbol := by
    funext index
    cases hsymbol : request.targetSymbol index with
    | inl element =>
        simp only [realizedTargetTuple, Function.comp_apply, hsymbol, Sum.elim_inl]
        change sourceEmbedding element = request.expansionValue (model := expandedModel)
          (Sum.inl element : pair.large ⊕ request.WitnessIndex)
        exact sourceEmbedding_apply element
    | inr witnessIndex =>
        simp only [realizedTargetTuple, Function.comp_apply, hsymbol, Sum.elim_inr]
        change request.expansionValue (model := expandedModel)
            (Sum.inr witnessIndex : pair.large ⊕ request.WitnessIndex) =
          request.expansionValue (model := expandedModel)
            (Sum.inr witnessIndex : pair.large ⊕ request.WitnessIndex)
        rfl
  have htypeSubset :
      (request.referenceType : Set L[[request.tupleIndex]].Sentence) ⊆
      T.typeOf (M := pairTheoryAmbientModel extension.target)
        (realizedTargetTuple request extension witnesses) := by
    intro sentence hsentence
    have hrequirement : expandedModel ⊨ request.typeSentence sentence :=
      Theory.Model.realize_of_mem (request.typeSentence sentence)
        (typeSentence_mem_extensionTheory request hsentence)
    have hrealize := (realize_typeSentence_reduct request
      (model := expandedModel) sentence).mp hrequirement
    apply Theory.CompleteType.mem_typeOf.mpr
    rw [htuple]
    exact hrealize
  have htypeEq :
      T.typeOf (M := pairTheoryAmbientModel extension.target)
          (realizedTargetTuple request extension witnesses) =
        request.referenceType :=
    (completeType_eq_of_subset request.referenceType
      (T.typeOf (M := pairTheoryAmbientModel extension.target)
        (realizedTargetTuple request extension witnesses)) htypeSubset).symm
  exact ⟨⟨extension, witnesses, hwitnessPredicate, htypeEq⟩⟩

def RequestRealization.predicateWitness {pair : VaughtianPair T}
    {request : CountableMapRequest pair}
    (realization : RequestRealization pair request)
    (index : request.WitnessIndex)
    (hindex : index ∈ request.witnessMustBePredicate) :
    pairTheoryPredicateModel realization.extension.target :=
  ⟨realization.witnesses index, realization.witness_predicate index hindex⟩

@[simp]
theorem RequestRealization.predicateWitness_coe {pair : VaughtianPair T}
    {request : CountableMapRequest pair}
    (realization : RequestRealization pair request)
    (index : request.WitnessIndex)
    (hindex : index ∈ request.witnessMustBePredicate) :
    ((realization.predicateWitness index hindex).1 : realization.extension.target) =
      realization.witnesses index := rfl

theorem RequestRealization.isSatisfiedBy {pair : VaughtianPair T}
    {request : CountableMapRequest pair}
    (realization : RequestRealization pair request) :
    request.IsSatisfiedBy (decodedPairExtension pair realization.extension) := by
  classical
  cases request with
  | extendSource partialMap sourceElement =>
      refine ⟨realization.witnesses 0, ?_⟩
      let extension := decodedPairExtension pair realization.extension
      let sourceTuple : partialMap.index ⊕ Fin 1 → pair.small :=
        Sum.elim partialMap.sourceTuple (fun _ => sourceElement)
      let leftTuple : partialMap.index ⊕ Fin 1 →
          (decodedExtensionPair pair realization.extension).small :=
        Sum.elim (extension.smallEmbedding ∘ partialMap.sourceTuple)
          (fun _ => extension.smallEmbedding sourceElement)
      let rightTuple : partialMap.index ⊕ Fin 1 →
          (decodedExtensionPair pair realization.extension).large :=
        Sum.elim (extension.largeEmbedding ∘ partialMap.targetTuple)
          (fun _ => realization.witnesses 0)
      have hleftValues : extension.smallEmbedding ∘ sourceTuple = leftTuple := by
        funext index
        rcases index with index | index <;> rfl
      have hrightValues :
          realizedTargetTuple
              (CountableMapRequest.extendSource partialMap sourceElement)
              realization.extension realization.witnesses = rightTuple := by
        funext index
        rcases index with index | index
        · rfl
        · change realization.witnesses index = realization.witnesses 0
          exact congrArg realization.witnesses (Fin.eq_zero index)
      calc
        T.typeOf leftTuple = T.typeOf sourceTuple := by
          rw [← hleftValues]
          exact typeOf_elementaryEmbedding extension.smallEmbedding sourceTuple
        _ = T.typeOf (realizedTargetTuple
              (CountableMapRequest.extendSource partialMap sourceElement)
              realization.extension realization.witnesses) := realization.type_eq.symm
        _ = T.typeOf rightTuple := congrArg T.typeOf hrightValues
  | extendTarget partialMap targetElement =>
      let witness := realization.predicateWitness 0 (by simp [witnessMustBePredicate])
      refine ⟨witness, ?_⟩
      let extension := decodedPairExtension pair realization.extension
      let leftTuple : partialMap.index ⊕ Fin 1 →
          (decodedExtensionPair pair realization.extension).small :=
        Sum.elim (extension.smallEmbedding ∘ partialMap.sourceTuple)
          (fun _ => witness)
      let ambientLeftTuple : partialMap.index ⊕ Fin 1 →
          (decodedExtensionPair pair realization.extension).large :=
        (decodedExtensionPair pair realization.extension).embedding ∘ leftTuple
      let targetTuple : partialMap.index ⊕ Fin 1 → pair.large :=
        Sum.elim partialMap.targetTuple (fun _ => targetElement)
      let rightTuple : partialMap.index ⊕ Fin 1 →
          (decodedExtensionPair pair realization.extension).large :=
        Sum.elim (extension.largeEmbedding ∘ partialMap.targetTuple)
          (fun _ => extension.largeEmbedding targetElement)
      have hambientLeftValues :
          ambientLeftTuple = realizedTargetTuple
            (CountableMapRequest.extendTarget partialMap targetElement)
            realization.extension realization.witnesses := by
        funext index
        rcases index with index | index
        · exact extension.commutes (partialMap.sourceTuple index)
        · change realization.witnesses 0 = realization.witnesses index
          exact congrArg realization.witnesses (Fin.eq_zero index).symm
      have hrightValues : extension.largeEmbedding ∘ targetTuple = rightTuple := by
        funext index
        rcases index with index | index <;> rfl
      calc
        T.typeOf leftTuple = T.typeOf ambientLeftTuple :=
          (typeOf_elementaryEmbedding
            (decodedExtensionPair pair realization.extension).embedding leftTuple).symm
        _ = T.typeOf (realizedTargetTuple
              (CountableMapRequest.extendTarget partialMap targetElement)
              realization.extension realization.witnesses) :=
          congrArg T.typeOf hambientLeftValues
        _ = T.typeOf targetTuple := realization.type_eq
        _ = T.typeOf rightTuple := by
          rw [← hrightValues]
          exact (typeOf_elementaryEmbedding extension.largeEmbedding targetTuple).symm

def realizationSeed {pair : VaughtianPair T}
    {request : CountableMapRequest pair}
    (realization : RequestRealization pair request) : Set realization.extension.target :=
  Set.range realization.extension.embedding ∪ Set.range realization.witnesses

theorem realizationSeed_card_le {pair : VaughtianPair T}
    {request : CountableMapRequest pair}
    (realization : RequestRealization pair request)
    (hlarge : #pair.large = ℵ₁) : #(realizationSeed realization) ≤ ℵ₁ := by
  calc
    #(realizationSeed realization) ≤
        #(Set.range realization.extension.embedding) +
          #(Set.range realization.witnesses) :=
      Cardinal.mk_union_le _ _
    _ ≤ ℵ₁ + ℵ₁ := add_le_add
      (Cardinal.mk_range_le.trans_eq hlarge)
      (Cardinal.mk_range_le.trans (by
        rw [Cardinal.mk_fin]
        exact Cardinal.natCast_lt_aleph0.le.trans
          Cardinal.aleph0_lt_aleph_one.le))
    _ = ℵ₁ := Cardinal.add_eq_self Cardinal.aleph0_lt_aleph_one.le

structure AlephOneRequestRealization (pair : VaughtianPair T)
    (request : CountableMapRequest pair) extends RequestRealization pair request where
  target_card : #toRequestRealization.extension.target = ℵ₁

theorem exists_alephOneRequestRealization
    (pair : VaughtianPair T) (hL : L.card ≤ ℵ₀)
    (hlarge : #pair.large = ℵ₁)
    (request : CountableMapRequest pair) :
    Nonempty (AlephOneRequestRealization pair request) := by
  classical
  obtain ⟨realization⟩ := exists_requestRealization request
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  have htargetLower : ℵ₁ ≤ #realization.extension.target := by
    calc
      ℵ₁ = #pair.large := hlarge.symm
      _ ≤ #realization.extension.target :=
        Cardinal.mk_le_of_injective realization.extension.embedding.injective
  obtain ⟨submodel, hseed, hcard⟩ := exists_elementarySubstructure_card_eq
    (L := PairLanguage L) (realizationSeed realization) (ℵ₁ : Cardinal.{0})
      Cardinal.aleph0_lt_aleph_one.le
      (by simpa only [Cardinal.lift_id] using realizationSeed_card_le realization hlarge)
      (by simpa only [Cardinal.lift_id] using
        (pairLanguage_card_le_aleph0 hL).trans Cardinal.aleph0_lt_aleph_one.le)
      (by simpa only [Cardinal.lift_id] using htargetLower)
  let target : Theory.ModelType.{0, 0, 0} (PairTheory T) :=
    submodel.toModel (PairTheory T)
  let pairEmbedding : pair.large ↪ₑ[PairLanguage L] target := {
    toFun := fun element =>
      ⟨realization.extension.embedding element,
        hseed (Or.inl ⟨element, rfl⟩)⟩
    map_formula' := by
      intro arity formula tuple
      let targetTuple : Fin arity → submodel := fun index =>
        ⟨realization.extension.embedding (tuple index),
          hseed (Or.inl ⟨tuple index, rfl⟩)⟩
      have hsubmodel := submodel.subtype.map_formula formula targetTuple
      have htuple : submodel.subtype ∘ targetTuple =
          realization.extension.embedding ∘ tuple := by
        funext index
        rfl
      rw [htuple] at hsubmodel
      exact hsubmodel.symm.trans
        (realization.extension.embedding.map_formula formula tuple)
  }
  let extension : PairTheoryElementaryExtension pair := {
    target := target
    embedding := pairEmbedding
  }
  let witnesses : request.WitnessIndex → extension.target := fun index =>
    ⟨realization.witnesses index, hseed (Or.inr ⟨index, rfl⟩)⟩
  have hwitnessPredicate : ∀ index ∈ request.witnessMustBePredicate,
      witnesses index ∈ abstractPredicateSet (L := L) extension.target := by
    intro index hindex
    have hparent := realization.witness_predicate index hindex
    change Structure.RelMap (predicateRelation (L := L)) ![witnesses index]
    change Structure.RelMap (predicateRelation (L := L))
      ![realization.witnesses index] at hparent
    apply (submodel.subtype.map_rel (predicateRelation (L := L))
      ![witnesses index]).mp
    have htuple : submodel.subtype ∘ ![witnesses index] =
        ![realization.witnesses index] := by
      funext position
      fin_cases position
      rfl
    rw [htuple]
    exact hparent
  let ambientSubtype : pairTheoryAmbientModel extension.target ↪ₑ[L]
      pairTheoryAmbientModel realization.extension.target := by
    change extension.target ↪ₑ[L] realization.extension.target
    exact reductElementaryEmbedding submodel.subtype
  have htuple : ambientSubtype ∘ realizedTargetTuple request extension witnesses =
      realizedTargetTuple request realization.extension realization.witnesses := by
    funext index
    cases hsymbol : request.targetSymbol index with
    | inl element =>
        simp only [realizedTargetTuple, Function.comp_apply, hsymbol, Sum.elim_inl]
        change submodel.subtype (pairEmbedding element) =
          realization.extension.embedding element
        rfl
    | inr witnessIndex =>
        simp only [realizedTargetTuple, Function.comp_apply, hsymbol, Sum.elim_inr]
        change submodel.subtype (witnesses witnessIndex) =
          realization.witnesses witnessIndex
        rfl
  have htypeEq :
      T.typeOf (M := pairTheoryAmbientModel extension.target)
          (realizedTargetTuple request extension witnesses) = request.referenceType := by
    calc
      T.typeOf (realizedTargetTuple request extension witnesses) =
          T.typeOf (ambientSubtype ∘ realizedTargetTuple request extension witnesses) :=
        (typeOf_elementaryEmbedding ambientSubtype
          (realizedTargetTuple request extension witnesses)).symm
      _ = T.typeOf (realizedTargetTuple request realization.extension
          realization.witnesses) := congrArg T.typeOf htuple
      _ = request.referenceType := realization.type_eq
  have htargetCard : #extension.target = ℵ₁ := by
    have hcard' : #submodel = ℵ₁ := by
      simpa only [Cardinal.lift_id] using hcard
    simpa [extension, target, ElementarySubstructure.toModel,
      ElementarilyEquivalent.toModel] using hcard'
  exact ⟨{
    toRequestRealization := ⟨extension, witnesses, hwitnessPredicate, htypeEq⟩
    target_card := htargetCard
  }⟩

theorem AlephOneRequestRealization.decoded_large_card
    {pair : VaughtianPair T} {request : CountableMapRequest pair}
    (realization : AlephOneRequestRealization pair request) :
    #(decodedExtensionPair pair realization.extension).large = ℵ₁ := by
  simpa [decodedExtensionPair, pairTheoryAmbientModel] using realization.target_card

theorem AlephOneRequestRealization.decoded_small_card
    {pair : VaughtianPair T} {request : CountableMapRequest pair}
    (realization : AlephOneRequestRealization pair request)
    (hsmall : #pair.small = ℵ₁) :
    #(decodedExtensionPair pair realization.extension).small = ℵ₁ := by
  apply le_antisymm
  · exact (Cardinal.mk_subtype_le _).trans_eq realization.target_card
  · rw [← hsmall]
    exact Cardinal.mk_le_of_injective
      (decodedPairExtension pair realization.extension).smallEmbedding.injective

theorem exists_alephOnePairExtension_satisfying
    (pair : VaughtianPair T) (hL : L.card ≤ ℵ₀)
    (hsmall : #pair.small = ℵ₁) (hlarge : #pair.large = ℵ₁)
    (request : CountableMapRequest pair) :
    ∃ target : VaughtianPair T, ∃ extension : PairExtension pair target,
      #target.small = ℵ₁ ∧ #target.large = ℵ₁ ∧ request.IsSatisfiedBy extension := by
  obtain ⟨realization⟩ :=
    exists_alephOneRequestRealization pair hL hlarge request
  exact ⟨decodedExtensionPair pair realization.extension,
    decodedPairExtension pair realization.extension,
    realization.decoded_small_card hsmall, realization.decoded_large_card,
    realization.toRequestRealization.isSatisfiedBy⟩

structure SourceExtensionResult (pair : VaughtianPair T)
    (partialMap : CountablePartialElementaryMap pair.small pair.large)
    (sourceElement : pair.small) where
  target : VaughtianPair T
  extension : PairExtension pair target
  reflects : extension.ReflectsPredicate
  target_small_card : #target.small = ℵ₁
  target_large_card : #target.large = ℵ₁
  arity_eq : target.arity = pair.arity
  formula_heq : HEq target.formula pair.formula
  parameters_heq : HEq target.parameters
    (extension.smallEmbedding ∘ pair.parameters)
  targetElement : target.large
  appended : AppendedCountablePartialElementaryMap
    (partialMap.transport extension)
    (extension.smallEmbedding sourceElement) targetElement

namespace SourceExtensionResult

abbrev extendedMap {pair : VaughtianPair T}
    {partialMap : CountablePartialElementaryMap pair.small pair.large}
    {sourceElement : pair.small}
    (result : SourceExtensionResult pair partialMap sourceElement) :
    CountablePartialElementaryMap result.target.small result.target.large :=
  result.appended.toPartialMap

@[simp]
theorem extendedMap_source_old {pair : VaughtianPair T}
    {partialMap : CountablePartialElementaryMap pair.small pair.large}
    {sourceElement : pair.small}
    (result : SourceExtensionResult pair partialMap sourceElement)
    (index : partialMap.index) :
    result.extendedMap.sourceTuple (Sum.inl index) =
      result.extension.smallEmbedding (partialMap.sourceTuple index) := rfl

@[simp]
theorem extendedMap_target_old {pair : VaughtianPair T}
    {partialMap : CountablePartialElementaryMap pair.small pair.large}
    {sourceElement : pair.small}
    (result : SourceExtensionResult pair partialMap sourceElement)
    (index : partialMap.index) :
    result.extendedMap.targetTuple (Sum.inl index) =
      result.extension.largeEmbedding (partialMap.targetTuple index) := rfl

@[simp]
theorem extendedMap_source_new {pair : VaughtianPair T}
    {partialMap : CountablePartialElementaryMap pair.small pair.large}
    {sourceElement : pair.small}
    (result : SourceExtensionResult pair partialMap sourceElement)
    (index : Fin 1) :
    result.extendedMap.sourceTuple (Sum.inr index) =
      result.extension.smallEmbedding sourceElement := rfl

@[simp]
theorem extendedMap_target_new {pair : VaughtianPair T}
    {partialMap : CountablePartialElementaryMap pair.small pair.large}
    {sourceElement : pair.small}
    (result : SourceExtensionResult pair partialMap sourceElement)
    (index : Fin 1) :
    result.extendedMap.targetTuple (Sum.inr index) = result.targetElement := rfl

theorem sourceElement_fresh {pair : VaughtianPair T}
    {partialMap : CountablePartialElementaryMap pair.small pair.large}
    {sourceElement : pair.small}
    (result : SourceExtensionResult pair partialMap sourceElement) :
    sourceElement ∉ Set.range partialMap.sourceTuple := by
  intro hsource
  apply result.appended.source_fresh
  obtain ⟨index, hindex⟩ := hsource
  exact ⟨index, congrArg result.extension.smallEmbedding hindex⟩

theorem targetElement_fresh {pair : VaughtianPair T}
    {partialMap : CountablePartialElementaryMap pair.small pair.large}
    {sourceElement : pair.small}
    (result : SourceExtensionResult pair partialMap sourceElement) :
    result.targetElement ∉
      Set.range (result.extension.largeEmbedding ∘ partialMap.targetTuple) :=
  result.appended.target_fresh

end SourceExtensionResult

structure TargetExtensionResult (pair : VaughtianPair T)
    (partialMap : CountablePartialElementaryMap pair.small pair.large)
    (targetElement : pair.large) where
  target : VaughtianPair T
  extension : PairExtension pair target
  reflects : extension.ReflectsPredicate
  target_small_card : #target.small = ℵ₁
  target_large_card : #target.large = ℵ₁
  arity_eq : target.arity = pair.arity
  formula_heq : HEq target.formula pair.formula
  parameters_heq : HEq target.parameters
    (extension.smallEmbedding ∘ pair.parameters)
  sourceElement : target.small
  appended : AppendedCountablePartialElementaryMap
    (partialMap.transport extension) sourceElement
    (extension.largeEmbedding targetElement)

namespace TargetExtensionResult

abbrev extendedMap {pair : VaughtianPair T}
    {partialMap : CountablePartialElementaryMap pair.small pair.large}
    {targetElement : pair.large}
    (result : TargetExtensionResult pair partialMap targetElement) :
    CountablePartialElementaryMap result.target.small result.target.large :=
  result.appended.toPartialMap

@[simp]
theorem extendedMap_source_old {pair : VaughtianPair T}
    {partialMap : CountablePartialElementaryMap pair.small pair.large}
    {targetElement : pair.large}
    (result : TargetExtensionResult pair partialMap targetElement)
    (index : partialMap.index) :
    result.extendedMap.sourceTuple (Sum.inl index) =
      result.extension.smallEmbedding (partialMap.sourceTuple index) := rfl

@[simp]
theorem extendedMap_target_old {pair : VaughtianPair T}
    {partialMap : CountablePartialElementaryMap pair.small pair.large}
    {targetElement : pair.large}
    (result : TargetExtensionResult pair partialMap targetElement)
    (index : partialMap.index) :
    result.extendedMap.targetTuple (Sum.inl index) =
      result.extension.largeEmbedding (partialMap.targetTuple index) := rfl

@[simp]
theorem extendedMap_source_new {pair : VaughtianPair T}
    {partialMap : CountablePartialElementaryMap pair.small pair.large}
    {targetElement : pair.large}
    (result : TargetExtensionResult pair partialMap targetElement)
    (index : Fin 1) :
    result.extendedMap.sourceTuple (Sum.inr index) = result.sourceElement := rfl

@[simp]
theorem extendedMap_target_new {pair : VaughtianPair T}
    {partialMap : CountablePartialElementaryMap pair.small pair.large}
    {targetElement : pair.large}
    (result : TargetExtensionResult pair partialMap targetElement)
    (index : Fin 1) :
    result.extendedMap.targetTuple (Sum.inr index) =
      result.extension.largeEmbedding targetElement := rfl

theorem sourceElement_fresh {pair : VaughtianPair T}
    {partialMap : CountablePartialElementaryMap pair.small pair.large}
    {targetElement : pair.large}
    (result : TargetExtensionResult pair partialMap targetElement) :
    result.sourceElement ∉
      Set.range (result.extension.smallEmbedding ∘ partialMap.sourceTuple) :=
  result.appended.source_fresh

theorem targetElement_fresh {pair : VaughtianPair T}
    {partialMap : CountablePartialElementaryMap pair.small pair.large}
    {targetElement : pair.large}
    (result : TargetExtensionResult pair partialMap targetElement) :
    targetElement ∉ Set.range partialMap.targetTuple := by
  intro htarget
  apply result.appended.target_fresh
  obtain ⟨index, hindex⟩ := htarget
  exact ⟨index, congrArg result.extension.largeEmbedding hindex⟩

end TargetExtensionResult

structure MapSuccessorResult (pair : VaughtianPair T)
    (partialMap : CountablePartialElementaryMap pair.small pair.large) where
  target : VaughtianPair T
  extension : PairExtension pair target
  reflects : extension.ReflectsPredicate
  target_small_card : #target.small = ℵ₁
  target_large_card : #target.large = ℵ₁
  arity_eq : target.arity = pair.arity
  formula_heq : HEq target.formula pair.formula
  parameters_heq : HEq target.parameters
    (extension.smallEmbedding ∘ pair.parameters)
  extendedMap : CountablePartialElementaryMap target.small target.large
  oldIndex : partialMap.index → extendedMap.index
  source_old : ∀ index,
    extendedMap.sourceTuple (oldIndex index) =
      extension.smallEmbedding (partialMap.sourceTuple index)
  target_old : ∀ index,
    extendedMap.targetTuple (oldIndex index) =
      extension.largeEmbedding (partialMap.targetTuple index)

namespace MapSuccessorResult

def refl (pair : VaughtianPair T)
    (hsmall : #pair.small = ℵ₁) (hlarge : #pair.large = ℵ₁)
    (partialMap : CountablePartialElementaryMap pair.small pair.large) :
    MapSuccessorResult pair partialMap where
  target := pair
  extension := PairExtension.refl pair
  reflects := PairExtension.reflectsPredicate_refl pair
  target_small_card := hsmall
  target_large_card := hlarge
  arity_eq := rfl
  formula_heq := HEq.rfl
  parameters_heq := HEq.rfl
  extendedMap := partialMap
  oldIndex := id
  source_old := by intro index; rfl
  target_old := by intro index; rfl

@[simp]
theorem refl_oldIndex (pair : VaughtianPair T)
    (hsmall : #pair.small = ℵ₁) (hlarge : #pair.large = ℵ₁)
    (partialMap : CountablePartialElementaryMap pair.small pair.large)
    (index : partialMap.index) :
    (refl pair hsmall hlarge partialMap).oldIndex index = index := rfl

end MapSuccessorResult

def SourceExtensionResult.toSuccessorResult {pair : VaughtianPair T}
    {partialMap : CountablePartialElementaryMap pair.small pair.large}
    {sourceElement : pair.small}
    (result : SourceExtensionResult pair partialMap sourceElement) :
    MapSuccessorResult pair partialMap where
  target := result.target
  extension := result.extension
  reflects := result.reflects
  target_small_card := result.target_small_card
  target_large_card := result.target_large_card
  arity_eq := result.arity_eq
  formula_heq := result.formula_heq
  parameters_heq := result.parameters_heq
  extendedMap := result.extendedMap
  oldIndex := Sum.inl
  source_old := result.extendedMap_source_old
  target_old := result.extendedMap_target_old

def TargetExtensionResult.toSuccessorResult {pair : VaughtianPair T}
    {partialMap : CountablePartialElementaryMap pair.small pair.large}
    {targetElement : pair.large}
    (result : TargetExtensionResult pair partialMap targetElement) :
    MapSuccessorResult pair partialMap where
  target := result.target
  extension := result.extension
  reflects := result.reflects
  target_small_card := result.target_small_card
  target_large_card := result.target_large_card
  arity_eq := result.arity_eq
  formula_heq := result.formula_heq
  parameters_heq := result.parameters_heq
  extendedMap := result.extendedMap
  oldIndex := Sum.inl
  source_old := result.extendedMap_source_old
  target_old := result.extendedMap_target_old

theorem exists_sourceExtension_of_fresh
    (pair : VaughtianPair T) (hL : L.card ≤ ℵ₀)
    (hsmall : #pair.small = ℵ₁) (hlarge : #pair.large = ℵ₁)
    (partialMap : CountablePartialElementaryMap pair.small pair.large)
    (sourceElement : pair.small)
    (hsourceFresh : sourceElement ∉ Set.range partialMap.sourceTuple) :
    Nonempty (SourceExtensionResult pair partialMap sourceElement) := by
  obtain ⟨realization⟩ := exists_alephOneRequestRealization pair hL hlarge
    (.extendSource partialMap sourceElement)
  let target := decodedExtensionPair pair realization.extension
  let extension := decodedPairExtension pair realization.extension
  have hrequest : (CountableMapRequest.extendSource partialMap sourceElement).IsSatisfiedBy
      extension := realization.toRequestRealization.isSatisfiedBy
  obtain ⟨targetElement, htype⟩ := hrequest
  have htransportedFresh : extension.smallEmbedding sourceElement ∉
      Set.range (partialMap.transport extension).sourceTuple := by
    rintro ⟨index, hindex⟩
    apply hsourceFresh
    refine ⟨index, extension.smallEmbedding.injective ?_⟩
    exact hindex
  exact ⟨{
    target := target
    extension := extension
    reflects := realization.extension.decoded_reflectsPredicate
    target_small_card := realization.decoded_small_card hsmall
    target_large_card := realization.decoded_large_card
    arity_eq := rfl
    formula_heq := HEq.rfl
    parameters_heq := HEq.rfl
    targetElement := targetElement
    appended := AppendedCountablePartialElementaryMap.ofSourceFresh
      (partialMap.transport extension) (extension.smallEmbedding sourceElement)
      targetElement htransportedFresh htype
  }⟩

theorem exists_targetExtension_of_fresh
    (pair : VaughtianPair T) (hL : L.card ≤ ℵ₀)
    (hsmall : #pair.small = ℵ₁) (hlarge : #pair.large = ℵ₁)
    (partialMap : CountablePartialElementaryMap pair.small pair.large)
    (targetElement : pair.large)
    (htargetFresh : targetElement ∉ Set.range partialMap.targetTuple) :
    Nonempty (TargetExtensionResult pair partialMap targetElement) := by
  obtain ⟨realization⟩ := exists_alephOneRequestRealization pair hL hlarge
    (.extendTarget partialMap targetElement)
  let target := decodedExtensionPair pair realization.extension
  let extension := decodedPairExtension pair realization.extension
  have hrequest : (CountableMapRequest.extendTarget partialMap targetElement).IsSatisfiedBy
      extension := realization.toRequestRealization.isSatisfiedBy
  obtain ⟨sourceElement, htype⟩ := hrequest
  have htransportedFresh : extension.largeEmbedding targetElement ∉
      Set.range (partialMap.transport extension).targetTuple := by
    rintro ⟨index, hindex⟩
    apply htargetFresh
    refine ⟨index, extension.largeEmbedding.injective ?_⟩
    exact hindex
  exact ⟨{
    target := target
    extension := extension
    reflects := realization.extension.decoded_reflectsPredicate
    target_small_card := realization.decoded_small_card hsmall
    target_large_card := realization.decoded_large_card
    arity_eq := rfl
    formula_heq := HEq.rfl
    parameters_heq := HEq.rfl
    sourceElement := sourceElement
    appended := AppendedCountablePartialElementaryMap.ofTargetFresh
      (partialMap.transport extension) sourceElement
      (extension.largeEmbedding targetElement) htransportedFresh htype
  }⟩

theorem sourceExtension_or_alreadyMapped
    (pair : VaughtianPair T) (hL : L.card ≤ ℵ₀)
    (hsmall : #pair.small = ℵ₁) (hlarge : #pair.large = ℵ₁)
    (partialMap : CountablePartialElementaryMap pair.small pair.large)
    (sourceElement : pair.small) :
    (∃ index, partialMap.sourceTuple index = sourceElement) ∨
      Nonempty (SourceExtensionResult pair partialMap sourceElement) := by
  classical
  by_cases hmapped : sourceElement ∈ Set.range partialMap.sourceTuple
  · left
    exact hmapped
  · right
    exact exists_sourceExtension_of_fresh pair hL hsmall hlarge partialMap
      sourceElement hmapped

theorem targetExtension_or_alreadyMapped
    (pair : VaughtianPair T) (hL : L.card ≤ ℵ₀)
    (hsmall : #pair.small = ℵ₁) (hlarge : #pair.large = ℵ₁)
    (partialMap : CountablePartialElementaryMap pair.small pair.large)
    (targetElement : pair.large) :
    (∃ index, partialMap.targetTuple index = targetElement) ∨
      Nonempty (TargetExtensionResult pair partialMap targetElement) := by
  classical
  by_cases hmapped : targetElement ∈ Set.range partialMap.targetTuple
  · left
    exact hmapped
  · right
    exact exists_targetExtension_of_fresh pair hL hsmall hlarge partialMap
      targetElement hmapped

theorem exists_sourceSuccessor
    (pair : VaughtianPair T) (hL : L.card ≤ ℵ₀)
    (hsmall : #pair.small = ℵ₁) (hlarge : #pair.large = ℵ₁)
    (partialMap : CountablePartialElementaryMap pair.small pair.large)
    (sourceElement : pair.small) :
    ∃ result : MapSuccessorResult pair partialMap,
      ∃ index : result.extendedMap.index,
        result.extendedMap.sourceTuple index =
          result.extension.smallEmbedding sourceElement := by
  classical
  by_cases hmapped : sourceElement ∈ Set.range partialMap.sourceTuple
  · obtain ⟨index, hindex⟩ := hmapped
    let result := MapSuccessorResult.refl pair hsmall hlarge partialMap
    exact ⟨result, index, hindex⟩
  · obtain ⟨fresh⟩ := exists_sourceExtension_of_fresh pair hL hsmall hlarge
      partialMap sourceElement hmapped
    let result := fresh.toSuccessorResult
    exact ⟨result, Sum.inr 0, rfl⟩

theorem exists_targetSuccessor
    (pair : VaughtianPair T) (hL : L.card ≤ ℵ₀)
    (hsmall : #pair.small = ℵ₁) (hlarge : #pair.large = ℵ₁)
    (partialMap : CountablePartialElementaryMap pair.small pair.large)
    (targetElement : pair.large) :
    ∃ result : MapSuccessorResult pair partialMap,
      ∃ index : result.extendedMap.index,
        result.extendedMap.targetTuple index =
          result.extension.largeEmbedding targetElement := by
  classical
  by_cases hmapped : targetElement ∈ Set.range partialMap.targetTuple
  · obtain ⟨index, hindex⟩ := hmapped
    let result := MapSuccessorResult.refl pair hsmall hlarge partialMap
    exact ⟨result, index, hindex⟩
  · obtain ⟨fresh⟩ := exists_targetExtension_of_fresh pair hL hsmall hlarge
      partialMap targetElement hmapped
    let result := fresh.toSuccessorResult
    exact ⟨result, Sum.inr 0, rfl⟩

end CountableMapRequest

end

end Submission.ModelTheory.Lachlan.AlephOneBackAndForth
