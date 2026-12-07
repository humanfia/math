import Submission.PairExtensions

namespace Submission.ModelTheory.Vaughtian

open Cardinal FirstOrder FirstOrder.Language

noncomputable section

variable {L : Language.{0, 0}} {T : L.Theory}

namespace PairExtensionRequest

abbrev tupleArity {pair : VaughtianPair T} : PairExtensionRequest pair → ℕ
  | .predicatePoint finiteMap _ _ => finiteMap.arity + 1
  | .ambientPoint finiteMap _ _ => finiteMap.arity + 1
  | .copyAmbientType arity _ => arity

abbrev witnessCount {pair : VaughtianPair T} : PairExtensionRequest pair → ℕ
  | .predicatePoint _ _ _ => 1
  | .ambientPoint _ _ _ => 1
  | .copyAmbientType arity _ => arity

abbrev WitnessIndex {pair : VaughtianPair T} (request : PairExtensionRequest pair) :=
  Fin request.witnessCount

abbrev referenceTuple {pair : VaughtianPair T} (request : PairExtensionRequest pair) :
    Fin request.tupleArity → pair.large :=
  match request with
  | .predicatePoint finiteMap false element =>
      pair.embedding ∘ Fin.snoc finiteMap.source element
  | .predicatePoint finiteMap true element =>
      pair.embedding ∘ Fin.snoc finiteMap.target element
  | .ambientPoint finiteMap false element => Fin.snoc finiteMap.source element
  | .ambientPoint finiteMap true element => Fin.snoc finiteMap.target element
  | .copyAmbientType _ tuple => tuple

abbrev targetSymbol {pair : VaughtianPair T} (request : PairExtensionRequest pair) :
    Fin request.tupleArity → pair.large ⊕ request.WitnessIndex :=
  match request with
  | .predicatePoint finiteMap false _ =>
      Fin.snoc (Sum.inl ∘ pair.embedding ∘ finiteMap.target) (Sum.inr (Fin.last 0))
  | .predicatePoint finiteMap true _ =>
      Fin.snoc (Sum.inl ∘ pair.embedding ∘ finiteMap.source) (Sum.inr (Fin.last 0))
  | .ambientPoint finiteMap false _ =>
      Fin.snoc (Sum.inl ∘ finiteMap.target) (Sum.inr (Fin.last 0))
  | .ambientPoint finiteMap true _ =>
      Fin.snoc (Sum.inl ∘ finiteMap.source) (Sum.inr (Fin.last 0))
  | .copyAmbientType _ _ => Sum.inr

abbrev witnessMustBePredicate {pair : VaughtianPair T}
    (request : PairExtensionRequest pair) : Set request.WitnessIndex :=
  match request with
  | .predicatePoint _ _ _ => Set.univ
  | .ambientPoint _ _ _ => ∅
  | .copyAmbientType _ _ => Set.univ

def requestLanguageMap {pair : VaughtianPair T} (request : PairExtensionRequest pair) :
    L →ᴸ (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]] :=
  ((PairLanguage L).lhomWithConstants (pair.large ⊕ request.WitnessIndex)).comp LHom.sumInl

def typeSentence {pair : VaughtianPair T} (request : PairExtensionRequest pair)
    (sentence : L[[Fin request.tupleArity]].Sentence) :
    (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Sentence :=
  ((requestLanguageMap request).onBoundedFormula
      (Formula.equivSentence.symm sentence)).subst
    (fun index => ((PairLanguage L).con (request.targetSymbol index)).term)

def predicateSentence {pair : VaughtianPair T} (request : PairExtensionRequest pair)
    (index : request.WitnessIndex) :
    (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Sentence :=
  (((PairLanguage L).lhomWithConstants
      (pair.large ⊕ request.WitnessIndex)).onBoundedFormula
    (predicateFormula (L := L) (.var 0) : (PairLanguage L).Formula (Fin 1))).subst
      (fun _ => ((PairLanguage L).con (Sum.inr index)).term)

def baseDiagramTheory {pair : VaughtianPair T} (request : PairExtensionRequest pair) :
    (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Theory :=
  ((PairLanguage L).lhomWithConstantsMap
      (Sum.inl : pair.large → pair.large ⊕ request.WitnessIndex)).onTheory
    (@Language.elementaryDiagram (PairLanguage L) pair.large (pairExpansionStructure pair))

def typeRequirementTheory {pair : VaughtianPair T}
    (request : PairExtensionRequest pair) :
    (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Theory :=
  typeSentence request '' (T.typeOf request.referenceTuple :
    Set L[[Fin request.tupleArity]].Sentence)

def predicateRequirementTheory {pair : VaughtianPair T}
    (request : PairExtensionRequest pair) :
    (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Theory :=
  predicateSentence request '' request.witnessMustBePredicate

def extensionTheory {pair : VaughtianPair T} (request : PairExtensionRequest pair) :
    (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Theory :=
  request.baseDiagramTheory ∪ request.typeRequirementTheory ∪
    request.predicateRequirementTheory

theorem realize_typeSentence_in {pair : VaughtianPair T}
    (request : PairExtensionRequest pair) {P : Type}
    [(PairLanguage L).Structure P]
    (values : pair.large ⊕ request.WitnessIndex → P)
    (sentence : L[[Fin request.tupleArity]].Sentence) :
    letI : L.Structure P := (LHom.sumInl : L →ᴸ PairLanguage L).reduct P
    letI : (constantsOn (pair.large ⊕ request.WitnessIndex)).Structure P :=
      constantsOn.structure values
    P ⊨ request.typeSentence sentence ↔
      (Formula.equivSentence.symm sentence).Realize
        (values ∘ request.targetSymbol) := by
  letI : L.Structure P := (LHom.sumInl : L →ᴸ PairLanguage L).reduct P
  letI : (constantsOn (pair.large ⊕ request.WitnessIndex)).Structure P :=
    constantsOn.structure values
  letI : (requestLanguageMap request).IsExpansionOn P :=
    Submission.ModelTheory.Transport.isExpansionOn_comp
      (LHom.sumInl : L →ᴸ PairLanguage L)
      ((PairLanguage L).lhomWithConstants (pair.large ⊕ request.WitnessIndex))
      (inferInstance : L.Structure P)
      (inferInstance : (PairLanguage L).Structure P)
      (inferInstance : (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Structure P)
      inferInstance inferInstance
  change Formula.Realize
      (((requestLanguageMap request).onBoundedFormula
        (Formula.equivSentence.symm sentence)).subst
          (fun index => ((PairLanguage L).con (request.targetSymbol index)).term)) default ↔ _
  rw [Formula.Realize, BoundedFormula.realize_subst, LHom.realize_onBoundedFormula]
  have hassignment :
      (fun index => Term.realize (default : Empty → P)
        ((PairLanguage L).con (request.targetSymbol index)).term) =
        values ∘ request.targetSymbol := by
    funext index
    rfl
  rw [hassignment]
  rfl

theorem realize_predicateSentence_in {pair : VaughtianPair T}
    (request : PairExtensionRequest pair) {P : Type}
    [(PairLanguage L).Structure P]
    (values : pair.large ⊕ request.WitnessIndex → P)
    (index : request.WitnessIndex) :
    letI : (constantsOn (pair.large ⊕ request.WitnessIndex)).Structure P :=
      constantsOn.structure values
    P ⊨ request.predicateSentence index ↔
      values (Sum.inr index) ∈ abstractPredicateSet (L := L) P := by
  letI : (constantsOn (pair.large ⊕ request.WitnessIndex)).Structure P :=
    constantsOn.structure values
  letI : ((PairLanguage L).lhomWithConstants
      (pair.large ⊕ request.WitnessIndex)).IsExpansionOn P := inferInstance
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

def expansionValue {pair : VaughtianPair T} (request : PairExtensionRequest pair)
    {P : Type} [(PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Structure P]
    (index : pair.large ⊕ request.WitnessIndex) : P :=
  @Structure.funMap (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]] P inferInstance 0
    ((PairLanguage L).con index) default

theorem realize_typeSentence_reduct {pair : VaughtianPair T}
    (request : PairExtensionRequest pair) {P : Type}
    [(PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Structure P]
    (sentence : L[[Fin request.tupleArity]].Sentence) :
    let pairStructure : (PairLanguage L).Structure P :=
      ((PairLanguage L).lhomWithConstants
        (pair.large ⊕ request.WitnessIndex)).reduct P
    let baseStructure : L.Structure P :=
      @LHom.reduct L (PairLanguage L) LHom.sumInl P pairStructure
    @Sentence.Realize (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]] P inferInstance
        (request.typeSentence sentence) ↔
      @Formula.Realize L P baseStructure (Fin request.tupleArity)
        (Formula.equivSentence.symm sentence)
        (request.expansionValue ∘ request.targetSymbol) := by
  let pairStructure : (PairLanguage L).Structure P :=
    ((PairLanguage L).lhomWithConstants
      (pair.large ⊕ request.WitnessIndex)).reduct P
  let baseStructure : L.Structure P :=
    @LHom.reduct L (PairLanguage L) LHom.sumInl P pairStructure
  letI : (PairLanguage L).Structure P := pairStructure
  letI : L.Structure P := baseStructure
  letI : (requestLanguageMap request).IsExpansionOn P :=
    Submission.ModelTheory.Transport.isExpansionOn_comp
      (LHom.sumInl : L →ᴸ PairLanguage L)
      ((PairLanguage L).lhomWithConstants (pair.large ⊕ request.WitnessIndex))
      baseStructure pairStructure
      (inferInstance : (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Structure P)
      inferInstance inferInstance
  rw [typeSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst,
    LHom.realize_onBoundedFormula]
  have hassignment :
      (fun index => Term.realize (default : Empty → P)
        ((PairLanguage L).con (request.targetSymbol index)).term) =
        request.expansionValue ∘ request.targetSymbol := by
    funext index
    change Structure.funMap ((PairLanguage L).con (request.targetSymbol index)) _ =
      Structure.funMap ((PairLanguage L).con (request.targetSymbol index)) default
    congr
    exact Subsingleton.elim _ _
  rw [hassignment]
  rfl

theorem realize_predicateSentence_reduct {pair : VaughtianPair T}
    (request : PairExtensionRequest pair) {P : Type}
    [(PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Structure P]
    (index : request.WitnessIndex) :
    let pairStructure : (PairLanguage L).Structure P :=
      ((PairLanguage L).lhomWithConstants
      (pair.large ⊕ request.WitnessIndex)).reduct P
    @Sentence.Realize (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]] P inferInstance
        (request.predicateSentence index) ↔
      request.expansionValue (P := P) (Sum.inr index) ∈
        @abstractPredicateSet L P pairStructure := by
  let pairStructure : (PairLanguage L).Structure P :=
    ((PairLanguage L).lhomWithConstants
      (pair.large ⊕ request.WitnessIndex)).reduct P
  letI : (PairLanguage L).Structure P := pairStructure
  letI : ((PairLanguage L).lhomWithConstants
      (pair.large ⊕ request.WitnessIndex)).IsExpansionOn P :=
    LHom.isExpansionOn_reduct _ _
  rw [predicateSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_subst, LHom.realize_onBoundedFormula]
  dsimp only
  have hassignment :
      (fun _ : Fin 1 => Term.realize (default : Empty → P)
        ((PairLanguage L).con
          (Sum.inr index : pair.large ⊕ request.WitnessIndex)).term) =
        (fun _ => request.expansionValue (P := P)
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
        (fun _ => request.expansionValue (P := P) (Sum.inr index)) ↔ _
  rw [predicateFormula, Formula.realize_rel]
  simp only [Term.realize_var]
  have htuple : (fun _ : Fin 1 => request.expansionValue (P := P) (Sum.inr index)) =
      ![request.expansionValue (P := P) (Sum.inr index)] := by
    funext position
    fin_cases position
    rfl
  rw [htuple]
  rfl

theorem realize_typeSentence {pair : VaughtianPair T}
    (request : PairExtensionRequest pair) (witnesses : request.WitnessIndex → pair.large)
    (sentence : L[[Fin request.tupleArity]].Sentence) :
    letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
    let values : pair.large ⊕ request.WitnessIndex → pair.large := Sum.elim id witnesses
    letI : (constantsOn (pair.large ⊕ request.WitnessIndex)).Structure pair.large :=
      constantsOn.structure values
    pair.large ⊨ request.typeSentence sentence ↔
      (Formula.equivSentence.symm sentence).Realize (values ∘ request.targetSymbol) := by
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  let values : pair.large ⊕ request.WitnessIndex → pair.large := Sum.elim id witnesses
  letI : (constantsOn (pair.large ⊕ request.WitnessIndex)).Structure pair.large :=
    constantsOn.structure values
  exact realize_typeSentence_in request values sentence

theorem realize_predicateSentence {pair : VaughtianPair T}
    (request : PairExtensionRequest pair) (witnesses : request.WitnessIndex → pair.large)
    (index : request.WitnessIndex) :
    letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
    let values : pair.large ⊕ request.WitnessIndex → pair.large := Sum.elim id witnesses
    letI : (constantsOn (pair.large ⊕ request.WitnessIndex)).Structure pair.large :=
      constantsOn.structure values
    pair.large ⊨ request.predicateSentence index ↔
      witnesses index ∈ pairPredicateSet pair := by
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  let values : pair.large ⊕ request.WitnessIndex → pair.large := Sum.elim id witnesses
  letI : (constantsOn (pair.large ⊕ request.WitnessIndex)).Structure pair.large :=
    constantsOn.structure values
  exact realize_predicateSentence_in request values index

theorem completeType_eq_of_subset {M N : Theory.ModelType.{0, 0, 0} T}
    {arity : ℕ} (source : Fin arity → M) (target : Fin arity → N)
    (hsubset : (T.typeOf source : Set L[[Fin arity]].Sentence) ⊆ T.typeOf target) :
    T.typeOf source = T.typeOf target := by
  apply SetLike.ext
  intro sentence
  constructor
  · intro hsource
    exact hsubset hsource
  · intro htarget
    by_contra hsource
    have hsourceNot : sentence.not ∈ T.typeOf source :=
      (T.typeOf source).not_mem_iff sentence |>.mpr hsource
    have htargetNot := hsubset hsourceNot
    exact Theory.CompleteType.false_of_mem_of_not_mem
      (T.typeOf target).isMaximal.1 htarget htargetNot

theorem typeOf_elementaryEmbedding {M N : Theory.ModelType.{0, 0, 0} T}
    (embedding : M ↪ₑ[L] N) {arity : ℕ} (tuple : Fin arity → M) :
    T.typeOf (embedding ∘ tuple) = T.typeOf tuple := by
  apply SetLike.ext
  intro sentence
  rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
  exact embedding.map_formula (Formula.equivSentence.symm sentence) tuple

theorem sumElim_finSumFinEquiv_symm {M : Type} {arity : ℕ}
    (tuple : Fin arity → M) (lastTuple : Fin 1 → M) :
    Sum.elim tuple lastTuple ∘ finSumFinEquiv.symm =
      Fin.snoc tuple (lastTuple 0) := by
  funext index
  refine Fin.lastCases ?_ (fun position => ?_) index
  · simp
  · simp only [Function.comp_apply, finSumFinEquiv_symm_apply_castSucc,
      Sum.elim_inl, Fin.snoc_castSucc]

theorem exists_realize_finite_type_extension {M : Theory.ModelType.{0, 0, 0} T}
    {arity : ℕ} (source target : Fin arity → M) (element : M)
    (hbase : T.typeOf source = T.typeOf target)
    (formulas : Finset L[[Fin (arity + 1)]].Sentence)
    (hformulas : (formulas : Set L[[Fin (arity + 1)]].Sentence) ⊆
      T.typeOf (Fin.snoc source element)) :
    ∃ witness : M, ∀ sentence ∈ formulas,
      (Formula.equivSentence.symm sentence).Realize (Fin.snoc target witness) := by
  classical
  letI : M ⊨ T := M.is_model
  let conjunction := formulas.toList.foldr (· ⊓ ·) ⊤
  have hconjunctionMem : conjunction ∈ T.typeOf (Fin.snoc source element) :=
    Theory.CompleteType.toList_foldr_inf_mem.mpr hformulas
  have hsourceConjunction :
      (Formula.equivSentence.symm conjunction).Realize (Fin.snoc source element) :=
    Theory.CompleteType.mem_typeOf.mp hconjunctionMem
  let splitFormula : L.Formula (Fin arity ⊕ Fin 1) :=
    (Formula.equivSentence.symm conjunction).relabel finSumFinEquiv.symm
  let existentialFormula : L.Formula (Fin arity) := splitFormula.iExs (Fin 1)
  have hsourceExists : existentialFormula.Realize source := by
    simp only [existentialFormula, Formula.realize_iExs]
    refine ⟨fun _ => element, ?_⟩
    simp only [splitFormula, Formula.realize_relabel]
    rw [sumElim_finSumFinEquiv_symm source (fun _ => element)]
    exact hsourceConjunction
  have htargetExists : existentialFormula.Realize target := by
    have hsourceMem : Formula.equivSentence existentialFormula ∈ T.typeOf source :=
      Theory.CompleteType.formula_mem_typeOf.mpr hsourceExists
    have htargetMem : Formula.equivSentence existentialFormula ∈ T.typeOf target := by
      rw [← hbase]
      exact hsourceMem
    exact Theory.CompleteType.formula_mem_typeOf.mp htargetMem
  simp only [existentialFormula, Formula.realize_iExs] at htargetExists
  obtain ⟨witnessTuple, hwitnessTuple⟩ := htargetExists
  refine ⟨witnessTuple 0, ?_⟩
  have htargetConjunction :
      (Formula.equivSentence.symm conjunction).Realize
        (Fin.snoc target (witnessTuple 0)) := by
    simp only [splitFormula, Formula.realize_relabel] at hwitnessTuple
    rw [sumElim_finSumFinEquiv_symm target witnessTuple] at hwitnessTuple
    exact hwitnessTuple
  letI : (constantsOn (Fin (arity + 1))).Structure M :=
    constantsOn.structure (Fin.snoc target (witnessTuple 0))
  have htargetSentence : M ⊨ conjunction :=
    (Formula.realize_equivSentence_symm M conjunction
      (Fin.snoc target (witnessTuple 0))).mp htargetConjunction
  have hsentences : ∀ sentence ∈ formulas, M ⊨ sentence := by
    simpa [conjunction, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_foldr_inf] using htargetSentence
  intro sentence hsentence
  exact (Formula.realize_equivSentence_symm M sentence
    (Fin.snoc target (witnessTuple 0))).mpr (hsentences sentence hsentence)

theorem exists_predicate_tuple_realize_finite_fragment (pair : VaughtianPair T)
    {arity : ℕ} (tuple : Fin arity → pair.large)
    (formulas : Finset L[[Fin arity]].Sentence)
    (hformulas : (formulas : Set L[[Fin arity]].Sentence) ⊆ T.typeOf tuple) :
    ∃ predicateTuple : Fin arity → pair.small, ∀ sentence ∈ formulas,
      (Formula.equivSentence.symm sentence).Realize predicateTuple := by
  classical
  let conjunction := formulas.toList.foldr (· ⊓ ·) ⊤
  have hconjunctionMem : conjunction ∈ T.typeOf tuple :=
    Theory.CompleteType.toList_foldr_inf_mem.mpr hformulas
  have hlargeConjunction :
      (Formula.equivSentence.symm conjunction).Realize tuple :=
    Theory.CompleteType.mem_typeOf.mp hconjunctionMem
  have hlargeExists : pair.large ⊨ (Formula.equivSentence.symm conjunction).exClosure := by
    rw [← Formula.exists_realize_equivSentence_iff_realize_exClosure]
    refine ⟨tuple, ?_⟩
    simpa using (Formula.realize_equivSentence_symm pair.large conjunction tuple).mp
      hlargeConjunction
  have hsmallExists : pair.small ⊨ (Formula.equivSentence.symm conjunction).exClosure :=
    (pair.embedding.map_sentence _).mpr hlargeExists
  rw [← Formula.exists_realize_equivSentence_iff_realize_exClosure] at hsmallExists
  obtain ⟨predicateTuple, hpredicateTuple⟩ := hsmallExists
  refine ⟨predicateTuple, ?_⟩
  have hsentences : ∀ sentence ∈ formulas,
      letI : (constantsOn (Fin arity)).Structure pair.small :=
        constantsOn.structure predicateTuple
      pair.small ⊨ sentence := by
    simpa [conjunction, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_foldr_inf] using hpredicateTuple
  intro sentence hsentence
  exact (Formula.realize_equivSentence_symm pair.small sentence predicateTuple).mpr
    (hsentences sentence hsentence)

theorem exists_witnesses_realize_finite_fragment {pair : VaughtianPair T}
    (request : PairExtensionRequest pair)
    (formulas : Finset L[[Fin request.tupleArity]].Sentence)
    (hformulas : (formulas : Set L[[Fin request.tupleArity]].Sentence) ⊆
      T.typeOf request.referenceTuple) :
    ∃ witnesses : request.WitnessIndex → pair.large,
      (∀ index ∈ request.witnessMustBePredicate,
        witnesses index ∈ pairPredicateSet pair) ∧
      ∀ sentence ∈ formulas,
        (Formula.equivSentence.symm sentence).Realize
          (Sum.elim id witnesses ∘ request.targetSymbol) := by
  classical
  cases request with
  | predicatePoint finiteMap extendTarget element =>
    cases extendTarget with
    | false =>
      change Finset L[[Fin (finiteMap.arity + 1)]].Sentence at formulas
      change (formulas : Set L[[Fin (finiteMap.arity + 1)]].Sentence) ⊆
        T.typeOf (pair.embedding ∘ Fin.snoc finiteMap.source element) at hformulas
      have hfragment : (formulas : Set L[[Fin (finiteMap.arity + 1)]].Sentence) ⊆
          T.typeOf (Fin.snoc finiteMap.source element) := by
        intro sentence hsentence
        have hmapped := hformulas hsentence
        have hlarge := Theory.CompleteType.mem_typeOf.mp hmapped
        have hsmall := (pair.embedding.map_formula (Formula.equivSentence.symm sentence)
          (Fin.snoc finiteMap.source element)).mp (by
            simpa only [Fin.comp_snoc] using hlarge)
        exact Theory.CompleteType.mem_typeOf.mpr hsmall
      obtain ⟨witness, hwitness⟩ := exists_realize_finite_type_extension
        finiteMap.source finiteMap.target element finiteMap.type_eq formulas hfragment
      refine ⟨fun _ => pair.embedding witness, ?_, ?_⟩
      · intro index _
        exact ⟨witness, rfl⟩
      · intro sentence hsentence
        have hmapped := (pair.embedding.map_formula
          (Formula.equivSentence.symm sentence)
          (Fin.snoc finiteMap.target witness)).mpr (hwitness sentence hsentence)
        have htuple :
            Sum.elim id (fun _ : Fin 1 => pair.embedding witness) ∘
                (PairExtensionRequest.predicatePoint finiteMap false element).targetSymbol =
              pair.embedding ∘ Fin.snoc finiteMap.target witness := by
          funext index
          refine Fin.lastCases ?_ (fun position => ?_) index <;>
            simp [targetSymbol, Function.comp_def]
        rw [htuple]
        exact hmapped
    | true =>
      change Finset L[[Fin (finiteMap.arity + 1)]].Sentence at formulas
      change (formulas : Set L[[Fin (finiteMap.arity + 1)]].Sentence) ⊆
        T.typeOf (pair.embedding ∘ Fin.snoc finiteMap.target element) at hformulas
      have hfragment : (formulas : Set L[[Fin (finiteMap.arity + 1)]].Sentence) ⊆
          T.typeOf (Fin.snoc finiteMap.target element) := by
        intro sentence hsentence
        have hmapped := hformulas hsentence
        have hlarge := Theory.CompleteType.mem_typeOf.mp hmapped
        have hsmall := (pair.embedding.map_formula (Formula.equivSentence.symm sentence)
          (Fin.snoc finiteMap.target element)).mp (by
            simpa only [Fin.comp_snoc] using hlarge)
        exact Theory.CompleteType.mem_typeOf.mpr hsmall
      obtain ⟨witness, hwitness⟩ := exists_realize_finite_type_extension
        finiteMap.target finiteMap.source element finiteMap.type_eq.symm formulas hfragment
      refine ⟨fun _ => pair.embedding witness, ?_, ?_⟩
      · intro index _
        exact ⟨witness, rfl⟩
      · intro sentence hsentence
        have hmapped := (pair.embedding.map_formula
          (Formula.equivSentence.symm sentence)
          (Fin.snoc finiteMap.source witness)).mpr (hwitness sentence hsentence)
        have htuple :
            Sum.elim id (fun _ : Fin 1 => pair.embedding witness) ∘
                (PairExtensionRequest.predicatePoint finiteMap true element).targetSymbol =
              pair.embedding ∘ Fin.snoc finiteMap.source witness := by
          funext index
          refine Fin.lastCases ?_ (fun position => ?_) index <;>
            simp [targetSymbol, Function.comp_def]
        rw [htuple]
        exact hmapped
  | ambientPoint finiteMap extendTarget element =>
    cases extendTarget with
    | false =>
      change Finset L[[Fin (finiteMap.arity + 1)]].Sentence at formulas
      change (formulas : Set L[[Fin (finiteMap.arity + 1)]].Sentence) ⊆
        T.typeOf (Fin.snoc finiteMap.source element) at hformulas
      have hfragment : (formulas : Set L[[Fin (finiteMap.arity + 1)]].Sentence) ⊆
          T.typeOf (Fin.snoc finiteMap.source element) := by
        exact hformulas
      obtain ⟨witness, hwitness⟩ := exists_realize_finite_type_extension
        finiteMap.source finiteMap.target element finiteMap.type_eq formulas hfragment
      refine ⟨fun _ => witness, ?_, ?_⟩
      · simp [witnessMustBePredicate]
      · intro sentence hsentence
        have htuple :
            Sum.elim id (fun _ : Fin 1 => witness) ∘
                (PairExtensionRequest.ambientPoint finiteMap false element).targetSymbol =
              Fin.snoc finiteMap.target witness := by
          funext index
          refine Fin.lastCases ?_ (fun position => ?_) index <;>
            simp [targetSymbol, Function.comp_def]
        rw [htuple]
        exact hwitness sentence hsentence
    | true =>
      change Finset L[[Fin (finiteMap.arity + 1)]].Sentence at formulas
      change (formulas : Set L[[Fin (finiteMap.arity + 1)]].Sentence) ⊆
        T.typeOf (Fin.snoc finiteMap.target element) at hformulas
      have hfragment : (formulas : Set L[[Fin (finiteMap.arity + 1)]].Sentence) ⊆
          T.typeOf (Fin.snoc finiteMap.target element) := by
        exact hformulas
      obtain ⟨witness, hwitness⟩ := exists_realize_finite_type_extension
        finiteMap.target finiteMap.source element finiteMap.type_eq.symm formulas hfragment
      refine ⟨fun _ => witness, ?_, ?_⟩
      · simp [witnessMustBePredicate]
      · intro sentence hsentence
        have htuple :
            Sum.elim id (fun _ : Fin 1 => witness) ∘
                (PairExtensionRequest.ambientPoint finiteMap true element).targetSymbol =
              Fin.snoc finiteMap.source witness := by
          funext index
          refine Fin.lastCases ?_ (fun position => ?_) index <;>
            simp [targetSymbol, Function.comp_def]
        rw [htuple]
        exact hwitness sentence hsentence
  | copyAmbientType arity tuple =>
      obtain ⟨predicateTuple, hpredicateTuple⟩ :=
        exists_predicate_tuple_realize_finite_fragment pair tuple formulas hformulas
      refine ⟨pair.embedding ∘ predicateTuple, ?_, ?_⟩
      · intro index _
        exact ⟨predicateTuple index, rfl⟩
      · intro sentence hsentence
        have hmapped := (pair.embedding.map_formula
          (Formula.equivSentence.symm sentence) predicateTuple).mpr
            (hpredicateTuple sentence hsentence)
        convert hmapped using 1
        rfl

theorem extensionTheory_isSatisfiable {pair : VaughtianPair T}
    (request : PairExtensionRequest pair) : request.extensionTheory.IsSatisfiable := by
  classical
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro fragment hfragment
  let typeFragment := fragment.filter fun sentence =>
    sentence ∈ request.typeRequirementTheory
  have htypeFragment (sentence : typeFragment) :
      ∃ sourceSentence : L[[Fin request.tupleArity]].Sentence,
        sourceSentence ∈ T.typeOf request.referenceTuple ∧
          request.typeSentence sourceSentence = sentence := by
    have htype : (sentence.1 :
        (PairLanguage L)[[pair.large ⊕ request.WitnessIndex]].Sentence) ∈
        request.typeRequirementTheory := (Finset.mem_filter.mp sentence.2).2
    exact htype
  choose sourceSentence sourceSentence_mem sourceSentence_map using htypeFragment
  let sourceFormulas : Finset L[[Fin request.tupleArity]].Sentence :=
    typeFragment.attach.image sourceSentence
  have hsourceFormulas :
      (sourceFormulas : Set L[[Fin request.tupleArity]].Sentence) ⊆
        T.typeOf request.referenceTuple := by
    intro sentence hsentence
    rw [Finset.mem_coe, Finset.mem_image] at hsentence
    obtain ⟨targetSentence, _, rfl⟩ := hsentence
    exact sourceSentence_mem targetSentence
  obtain ⟨witnesses, hwitnessPredicate, hwitnessType⟩ :=
    exists_witnesses_realize_finite_fragment request sourceFormulas hsourceFormulas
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
        have hsourceMem : sourceSentence targetSentence ∈ sourceFormulas := by
          exact Finset.mem_image.mpr ⟨targetSentence, typeFragment.mem_attach _, rfl⟩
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
    (request : PairExtensionRequest pair) :
    request.baseDiagramTheory ⊆ request.extensionTheory := by
  intro sentence hsentence
  exact Or.inl (Or.inl hsentence)

theorem typeSentence_mem_extensionTheory {pair : VaughtianPair T}
    (request : PairExtensionRequest pair)
    {sentence : L[[Fin request.tupleArity]].Sentence}
    (hsentence : sentence ∈ T.typeOf request.referenceTuple) :
    request.typeSentence sentence ∈ request.extensionTheory :=
  Or.inl (Or.inr ⟨sentence, hsentence, rfl⟩)

theorem predicateSentence_mem_extensionTheory {pair : VaughtianPair T}
    (request : PairExtensionRequest pair) {index : request.WitnessIndex}
    (hindex : index ∈ request.witnessMustBePredicate) :
    request.predicateSentence index ∈ request.extensionTheory :=
  Or.inr ⟨index, hindex, rfl⟩

abbrev realizedTargetTuple {pair : VaughtianPair T}
    (request : PairExtensionRequest pair)
    (extension : PairTheoryElementaryExtension pair)
    (witnesses : request.WitnessIndex → extension.target) :
    Fin request.tupleArity → pairTheoryAmbientModel extension.target := fun index =>
  Sum.elim (fun element => extension.embedding element)
    (fun witnessIndex => witnesses witnessIndex) (request.targetSymbol index)

structure RequestRealization (pair : VaughtianPair T)
    (request : PairExtensionRequest pair) where
  extension : PairTheoryElementaryExtension pair
  witnesses : request.WitnessIndex → extension.target
  witness_predicate : ∀ index ∈ request.witnessMustBePredicate,
    witnesses index ∈ abstractPredicateSet (L := L) extension.target
  type_eq :
    T.typeOf (M := pairTheoryAmbientModel extension.target)
      (realizedTargetTuple request extension witnesses) =
    T.typeOf request.referenceTuple

theorem exists_requestRealization (pair : VaughtianPair T)
    (request : PairExtensionRequest pair) : Nonempty (RequestRealization pair request) := by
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
    request.expansionValue (P := expandedModel)
      (Sum.inr index : pair.large ⊕ request.WitnessIndex)
  have sourceEmbedding_apply (element : pair.large) :
      sourceEmbedding element = request.expansionValue (P := expandedModel)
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
    exact (realize_predicateSentence_reduct request (P := expandedModel) index).mp hsentence
  have htuple :
      realizedTargetTuple request extension witnesses =
      request.expansionValue (P := expandedModel) ∘ request.targetSymbol := by
    funext index
    cases hsymbol : request.targetSymbol index with
    | inl element =>
        simp only [realizedTargetTuple, Function.comp_apply, hsymbol, Sum.elim_inl]
        change sourceEmbedding element = request.expansionValue (P := expandedModel)
          (Sum.inl element : pair.large ⊕ request.WitnessIndex)
        exact sourceEmbedding_apply element
    | inr witnessIndex =>
        simp only [realizedTargetTuple, Function.comp_apply, hsymbol, Sum.elim_inr]
        change request.expansionValue (P := expandedModel)
            (Sum.inr witnessIndex : pair.large ⊕ request.WitnessIndex) =
          request.expansionValue (P := expandedModel)
            (Sum.inr witnessIndex : pair.large ⊕ request.WitnessIndex)
        rfl
  have htypeSubset :
      (T.typeOf request.referenceTuple :
        Set L[[Fin request.tupleArity]].Sentence) ⊆
      T.typeOf (M := pairTheoryAmbientModel extension.target)
        (realizedTargetTuple request extension witnesses) := by
    intro sentence hsentence
    have hrequirement : expandedModel ⊨ request.typeSentence sentence :=
      Theory.Model.realize_of_mem (request.typeSentence sentence)
        (typeSentence_mem_extensionTheory request hsentence)
    have hrealize := (realize_typeSentence_reduct request
      (P := expandedModel) sentence).mp hrequirement
    apply Theory.CompleteType.mem_typeOf.mpr
    rw [htuple]
    exact hrealize
  have htypeEq :
      T.typeOf (M := pairTheoryAmbientModel extension.target)
          (realizedTargetTuple request extension witnesses) =
        T.typeOf request.referenceTuple :=
    (completeType_eq_of_subset request.referenceTuple
      (realizedTargetTuple request extension witnesses)
      htypeSubset).symm
  exact ⟨⟨extension, witnesses, hwitnessPredicate, htypeEq⟩⟩

def realizationSeed {pair : VaughtianPair T} {request : PairExtensionRequest pair}
    (realization : RequestRealization pair request) : Set realization.extension.target :=
  Set.range realization.extension.embedding ∪ Set.range realization.witnesses

theorem realizationSeed_countable {pair : VaughtianPair T}
    [Countable pair.large] {request : PairExtensionRequest pair}
    (realization : RequestRealization pair request) :
    (realizationSeed realization).Countable :=
  (Set.countable_range realization.extension.embedding).union
    (Set.countable_range realization.witnesses)

structure CountableRequestRealization (pair : VaughtianPair T)
    (request : PairExtensionRequest pair) extends RequestRealization pair request where
  target_card : #toRequestRealization.extension.target = ℵ₀

theorem exists_countableRequestRealization (pair : VaughtianPair T)
    [Countable pair.large] (hL : L.card ≤ ℵ₀)
    (request : PairExtensionRequest pair) :
    Nonempty (CountableRequestRealization pair request) := by
  classical
  obtain ⟨realization⟩ := exists_requestRealization pair request
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  letI : Infinite pair.large := by
    letI := pair.infinite
    exact Infinite.of_injective
      (fun solution : FormulaSolution pair.small pair.formula pair.parameters =>
        pair.embedding solution.1)
      (pair.embedding.injective.comp Subtype.val_injective)
  letI : Infinite realization.extension.target :=
    Infinite.of_injective realization.extension.embedding
      realization.extension.embedding.injective
  obtain ⟨submodel, hseed, hcard⟩ := exists_elementarySubstructure_card_eq
    (L := PairLanguage L) (realizationSeed realization) (ℵ₀ : Cardinal.{0}) le_rfl
      (by simpa using (realizationSeed_countable realization).le_aleph0)
      (by simpa using pairLanguage_card_le_aleph0 hL)
      (by simp)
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
          (realizedTargetTuple request extension witnesses) =
        T.typeOf request.referenceTuple := by
    calc
      T.typeOf (realizedTargetTuple request extension witnesses) =
          T.typeOf (ambientSubtype ∘ realizedTargetTuple request extension witnesses) :=
        (typeOf_elementaryEmbedding ambientSubtype
          (realizedTargetTuple request extension witnesses)).symm
      _ = T.typeOf (realizedTargetTuple request realization.extension
          realization.witnesses) := congrArg T.typeOf htuple
      _ = T.typeOf request.referenceTuple := realization.type_eq
  have htargetCard : #extension.target = ℵ₀ := by
    have hcard' : #submodel = ℵ₀ := by
      simpa only [Cardinal.lift_id] using hcard
    simpa [extension, target, ElementarySubstructure.toModel,
      ElementarilyEquivalent.toModel] using hcard'
  exact ⟨{
    toRequestRealization := ⟨extension, witnesses, hwitnessPredicate, htypeEq⟩
    target_card := htargetCard
    }⟩

def RequestRealization.predicateWitness {pair : VaughtianPair T}
    {request : PairExtensionRequest pair}
    (realization : RequestRealization pair request)
    (index : request.WitnessIndex)
    (hindex : index ∈ request.witnessMustBePredicate) :
    pairTheoryPredicateModel realization.extension.target :=
  ⟨realization.witnesses index, realization.witness_predicate index hindex⟩

@[simp] theorem RequestRealization.predicateWitness_coe
    {pair : VaughtianPair T} {request : PairExtensionRequest pair}
    (realization : RequestRealization pair request)
    (index : request.WitnessIndex)
    (hindex : index ∈ request.witnessMustBePredicate) :
    ((realization.predicateWitness index hindex).1 : realization.extension.target) =
      realization.witnesses index := rfl

theorem CountableRequestRealization.decoded_large_card
    {pair : VaughtianPair T} {request : PairExtensionRequest pair}
    (realization : CountableRequestRealization pair request) :
    #(decodedExtensionPair pair realization.extension).large = ℵ₀ := by
  simpa [decodedExtensionPair, pairTheoryAmbientModel] using realization.target_card

theorem CountableRequestRealization.decoded_small_card
    {pair : VaughtianPair T} {request : PairExtensionRequest pair}
    (realization : CountableRequestRealization pair request) :
    #(decodedExtensionPair pair realization.extension).small = ℵ₀ := by
  apply le_antisymm
  · exact (Cardinal.mk_subtype_le _).trans_eq realization.target_card
  · letI := (decodedExtensionPair pair realization.extension).infinite
    letI : Infinite (decodedExtensionPair pair realization.extension).small :=
      Infinite.of_injective
        (fun solution : FormulaSolution
          (decodedExtensionPair pair realization.extension).small
          (decodedExtensionPair pair realization.extension).formula
          (decodedExtensionPair pair realization.extension).parameters => solution.1)
        Subtype.val_injective
    exact aleph0_le_mk _

set_option backward.isDefEq.respectTransparency false in
theorem RequestRealization.isSatisfiedBy {pair : VaughtianPair T}
    {request : PairExtensionRequest pair}
    (realization : RequestRealization pair request) :
    request.IsSatisfiedBy (decodedPairExtension pair realization.extension) := by
  classical
  cases request with
  | predicatePoint finiteMap extendTarget element =>
    cases extendTarget with
    | false =>
      let witness := realization.predicateWitness (Fin.last 0)
        (by simp [witnessMustBePredicate])
      refine ⟨witness, ?_⟩
      let extension := decodedPairExtension pair realization.extension
      let leftTuple : Fin (finiteMap.arity + 1) →
          (decodedExtensionPair pair realization.extension).small :=
        Fin.snoc (extension.smallEmbedding ∘ finiteMap.source)
        (extension.smallEmbedding element)
      let rightTuple : Fin (finiteMap.arity + 1) →
          (decodedExtensionPair pair realization.extension).small :=
        Fin.snoc (extension.smallEmbedding ∘ finiteMap.target) witness
      have hleft : T.typeOf leftTuple =
          T.typeOf (Fin.snoc finiteMap.source element) := by
        simpa [leftTuple, extension, Fin.comp_snoc] using
          typeOf_elementaryEmbedding extension.smallEmbedding
            (Fin.snoc finiteMap.source element)
      have hreference :
          T.typeOf (pair.embedding ∘ Fin.snoc finiteMap.source element) =
            T.typeOf (Fin.snoc finiteMap.source element) :=
        typeOf_elementaryEmbedding pair.embedding
          (Fin.snoc finiteMap.source element)
      have htargetTuple :
          (decodedPairEmbedding realization.extension.target) ∘ rightTuple =
            realizedTargetTuple
              (PairExtensionRequest.predicatePoint finiteMap false element)
              realization.extension realization.witnesses := by
        funext index
        refine Fin.lastCases ?_ (fun position => ?_) index
        · dsimp [rightTuple, witness, extension, realizedTargetTuple, targetSymbol,
            decodedPairExtension, extensionSmallEmbedding, extensionPredicatePoint,
            decodedPairEmbedding, RequestRealization.predicateWitness]
          simp
          exact realization.predicateWitness_coe (Fin.last 0)
            (by simp [witnessMustBePredicate])
        · dsimp [rightTuple, extension, realizedTargetTuple, targetSymbol,
            decodedPairExtension, extensionSmallEmbedding, extensionPredicatePoint,
            decodedPairEmbedding, RequestRealization.predicateWitness]
          simp
          exact extensionPredicatePoint_coe pair realization.extension
            (finiteMap.target position)
      have hright :
          T.typeOf (realizedTargetTuple
              (PairExtensionRequest.predicatePoint finiteMap false element)
              realization.extension realization.witnesses) =
            T.typeOf rightTuple := by
        have hmapped := typeOf_elementaryEmbedding
          (decodedPairEmbedding realization.extension.target) rightTuple
        rw [htargetTuple] at hmapped
        exact hmapped
      calc
        T.typeOf leftTuple = T.typeOf (Fin.snoc finiteMap.source element) := hleft
        _ = T.typeOf (pair.embedding ∘ Fin.snoc finiteMap.source element) :=
          hreference.symm
        _ = T.typeOf (realizedTargetTuple
            (PairExtensionRequest.predicatePoint finiteMap false element)
            realization.extension realization.witnesses) := realization.type_eq.symm
        _ = T.typeOf rightTuple := hright
    | true =>
      let witness := realization.predicateWitness (Fin.last 0)
        (by simp [witnessMustBePredicate])
      refine ⟨witness, ?_⟩
      let extension := decodedPairExtension pair realization.extension
      let leftTuple : Fin (finiteMap.arity + 1) →
          (decodedExtensionPair pair realization.extension).small :=
        Fin.snoc (extension.smallEmbedding ∘ finiteMap.source) witness
      let rightTuple : Fin (finiteMap.arity + 1) →
          (decodedExtensionPair pair realization.extension).small :=
        Fin.snoc (extension.smallEmbedding ∘ finiteMap.target)
        (extension.smallEmbedding element)
      have hright : T.typeOf rightTuple =
          T.typeOf (Fin.snoc finiteMap.target element) := by
        simpa [rightTuple, extension, Fin.comp_snoc] using
          typeOf_elementaryEmbedding extension.smallEmbedding
            (Fin.snoc finiteMap.target element)
      have hreference :
          T.typeOf (pair.embedding ∘ Fin.snoc finiteMap.target element) =
            T.typeOf (Fin.snoc finiteMap.target element) :=
        typeOf_elementaryEmbedding pair.embedding
          (Fin.snoc finiteMap.target element)
      have htargetTuple :
          (decodedPairEmbedding realization.extension.target) ∘ leftTuple =
            realizedTargetTuple
              (PairExtensionRequest.predicatePoint finiteMap true element)
              realization.extension realization.witnesses := by
        funext index
        refine Fin.lastCases ?_ (fun position => ?_) index
        · dsimp [leftTuple, witness, extension, realizedTargetTuple, targetSymbol,
            decodedPairExtension, extensionSmallEmbedding, extensionPredicatePoint,
            decodedPairEmbedding, RequestRealization.predicateWitness]
          simp
          exact realization.predicateWitness_coe (Fin.last 0)
            (by simp [witnessMustBePredicate])
        · dsimp [leftTuple, extension, realizedTargetTuple, targetSymbol,
            decodedPairExtension, extensionSmallEmbedding, extensionPredicatePoint,
            decodedPairEmbedding, RequestRealization.predicateWitness]
          simp
          exact extensionPredicatePoint_coe pair realization.extension
            (finiteMap.source position)
      have hleft : T.typeOf leftTuple =
          T.typeOf (realizedTargetTuple
            (PairExtensionRequest.predicatePoint finiteMap true element)
            realization.extension realization.witnesses) := by
        have hmapped := typeOf_elementaryEmbedding
          (decodedPairEmbedding realization.extension.target) leftTuple
        rw [htargetTuple] at hmapped
        exact hmapped.symm
      calc
        T.typeOf leftTuple = T.typeOf (realizedTargetTuple
            (PairExtensionRequest.predicatePoint finiteMap true element)
            realization.extension realization.witnesses) := hleft
        _ = T.typeOf (pair.embedding ∘ Fin.snoc finiteMap.target element) :=
          realization.type_eq
        _ = T.typeOf (Fin.snoc finiteMap.target element) := hreference
        _ = T.typeOf rightTuple := hright.symm
  | ambientPoint finiteMap extendTarget element =>
    cases extendTarget with
    | false =>
      refine ⟨realization.witnesses (Fin.last 0), ?_⟩
      let extension := decodedPairExtension pair realization.extension
      let leftTuple : Fin (finiteMap.arity + 1) →
          (decodedExtensionPair pair realization.extension).large :=
        Fin.snoc (extension.largeEmbedding ∘ finiteMap.source)
        (extension.largeEmbedding element)
      let rightTuple : Fin (finiteMap.arity + 1) →
          (decodedExtensionPair pair realization.extension).large :=
        Fin.snoc (extension.largeEmbedding ∘ finiteMap.target)
        (realization.witnesses (Fin.last 0))
      have hleft : T.typeOf leftTuple =
          T.typeOf (Fin.snoc finiteMap.source element) := by
        simpa [leftTuple, extension, Fin.comp_snoc] using
          typeOf_elementaryEmbedding extension.largeEmbedding
            (Fin.snoc finiteMap.source element)
      have htargetTuple : rightTuple =
          realizedTargetTuple
            (PairExtensionRequest.ambientPoint finiteMap false element)
            realization.extension realization.witnesses := by
        funext index
        refine Fin.lastCases ?_ (fun position => ?_) index
        · dsimp [rightTuple, extension, realizedTargetTuple, targetSymbol,
            decodedPairExtension, reductElementaryEmbedding]
          simp
        · dsimp [rightTuple, extension, realizedTargetTuple, targetSymbol,
            decodedPairExtension, reductElementaryEmbedding]
          simp
          change realization.extension.embedding (finiteMap.target position) =
            realization.extension.embedding (finiteMap.target position)
          rfl
      calc
        T.typeOf leftTuple = T.typeOf (Fin.snoc finiteMap.source element) := hleft
        _ = T.typeOf (realizedTargetTuple
            (PairExtensionRequest.ambientPoint finiteMap false element)
            realization.extension realization.witnesses) := realization.type_eq.symm
        _ = T.typeOf rightTuple := congrArg T.typeOf htargetTuple.symm
    | true =>
      refine ⟨realization.witnesses (Fin.last 0), ?_⟩
      let extension := decodedPairExtension pair realization.extension
      let leftTuple : Fin (finiteMap.arity + 1) →
          (decodedExtensionPair pair realization.extension).large :=
        Fin.snoc (extension.largeEmbedding ∘ finiteMap.source)
        (realization.witnesses (Fin.last 0))
      let rightTuple : Fin (finiteMap.arity + 1) →
          (decodedExtensionPair pair realization.extension).large :=
        Fin.snoc (extension.largeEmbedding ∘ finiteMap.target)
        (extension.largeEmbedding element)
      have hright : T.typeOf rightTuple =
          T.typeOf (Fin.snoc finiteMap.target element) := by
        simpa [rightTuple, extension, Fin.comp_snoc] using
          typeOf_elementaryEmbedding extension.largeEmbedding
            (Fin.snoc finiteMap.target element)
      have htargetTuple : leftTuple =
          realizedTargetTuple
            (PairExtensionRequest.ambientPoint finiteMap true element)
            realization.extension realization.witnesses := by
        funext index
        refine Fin.lastCases ?_ (fun position => ?_) index
        · dsimp [leftTuple, extension, realizedTargetTuple, targetSymbol,
            decodedPairExtension, reductElementaryEmbedding]
          simp
        · dsimp [leftTuple, extension, realizedTargetTuple, targetSymbol,
            decodedPairExtension, reductElementaryEmbedding]
          simp
          change realization.extension.embedding (finiteMap.source position) =
            realization.extension.embedding (finiteMap.source position)
          rfl
      calc
        T.typeOf leftTuple = T.typeOf (realizedTargetTuple
            (PairExtensionRequest.ambientPoint finiteMap true element)
            realization.extension realization.witnesses) := congrArg T.typeOf htargetTuple
        _ = T.typeOf (Fin.snoc finiteMap.target element) := realization.type_eq
        _ = T.typeOf rightTuple := hright.symm
  | copyAmbientType arity tuple =>
      let predicateTuple : Fin arity →
          pairTheoryPredicateModel realization.extension.target := fun index =>
        realization.predicateWitness index (by simp [witnessMustBePredicate])
      refine ⟨predicateTuple, ?_⟩
      let extension := decodedPairExtension pair realization.extension
      have hpredicateTuple :
          (decodedPairEmbedding realization.extension.target) ∘ predicateTuple =
            realizedTargetTuple
              (PairExtensionRequest.copyAmbientType arity tuple)
              realization.extension realization.witnesses := by
        funext index
        rfl
      have hpredicateType : T.typeOf predicateTuple =
          T.typeOf (realizedTargetTuple
            (PairExtensionRequest.copyAmbientType arity tuple)
            realization.extension realization.witnesses) := by
        have hmapped := typeOf_elementaryEmbedding
          (decodedPairEmbedding realization.extension.target) predicateTuple
        rw [hpredicateTuple] at hmapped
        exact hmapped.symm
      have hambientType :
          T.typeOf (extension.largeEmbedding ∘ tuple) = T.typeOf tuple :=
        typeOf_elementaryEmbedding extension.largeEmbedding tuple
      calc
        T.typeOf predicateTuple = T.typeOf (realizedTargetTuple
            (PairExtensionRequest.copyAmbientType arity tuple)
            realization.extension realization.witnesses) := hpredicateType
        _ = T.typeOf tuple := realization.type_eq
        _ = T.typeOf (extension.largeEmbedding ∘ tuple) := hambientType.symm

/-- Every individual request is realized in an exact-countable elementary Vaughtian-pair
extension. -/
theorem exists_countablePairExtension_satisfying (pair : VaughtianPair T)
    [Countable pair.large] (hL : L.card ≤ ℵ₀)
    (request : PairExtensionRequest pair) :
    ∃ target : VaughtianPair T, ∃ extension : PairExtension pair target,
      #target.small = ℵ₀ ∧ #target.large = ℵ₀ ∧ request.IsSatisfiedBy extension := by
  obtain ⟨realization⟩ := exists_countableRequestRealization pair hL request
  exact ⟨decodedExtensionPair pair realization.extension,
    decodedPairExtension pair realization.extension,
    realization.decoded_small_card, realization.decoded_large_card,
    realization.toRequestRealization.isSatisfiedBy⟩

end PairExtensionRequest

end

end Submission.ModelTheory.Vaughtian
