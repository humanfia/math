import Submission.TwoCardinal

namespace Submission.ModelTheory.Vaughtian

open Cardinal FirstOrder FirstOrder.Language

noncomputable section

variable {L : Language.{0, 0}} {T : L.Theory}

/-- A model with an infinite unary definable set of a separately specified cardinality. -/
structure TwoCardinalModel (T : L.Theory) (κ smallCard : Cardinal.{0}) where
  model : Theory.ModelType.{0, 0, 0} T
  arity : ℕ
  formula : L.Formula (Fin 1 ⊕ Fin arity)
  parameters : Fin arity → model
  infinite : Infinite (FormulaSolution model formula parameters)
  model_card : #model = κ
  solution_card : #(FormulaSolution model formula parameters) = smallCard

/-- The form of a two-cardinal witness needed to contradict maximal definable-set size. -/
structure SmallDefinableModel (T : L.Theory) (κ : Cardinal.{0}) where
  model : Theory.ModelType.{0, 0, 0} T
  arity : ℕ
  formula : L.Formula (Fin 1 ⊕ Fin arity)
  parameters : Fin arity → model
  infinite : Infinite (FormulaSolution model formula parameters)
  model_card : #model = κ
  solution_card_lt : #(FormulaSolution model formula parameters) < κ

namespace TwoCardinalModel

def toSmallDefinable {κ smallCard : Cardinal.{0}}
    (witness : TwoCardinalModel T κ smallCard)
    (hsmall : smallCard < κ) : SmallDefinableModel T κ where
  model := witness.model
  arity := witness.arity
  formula := witness.formula
  parameters := witness.parameters
  infinite := witness.infinite
  model_card := witness.model_card
  solution_card_lt := witness.solution_card.trans_lt hsmall

def vaughtianSeed (witness : TwoCardinalModel T ℵ₁ ℵ₀) : Set witness.model :=
  Set.range witness.parameters ∪
    Set.range (fun solution : FormulaSolution witness.model witness.formula
      witness.parameters => solution.1)

theorem vaughtianSeed_countable (witness : TwoCardinalModel T ℵ₁ ℵ₀) :
    witness.vaughtianSeed.Countable := by
  letI : Countable (FormulaSolution witness.model witness.formula witness.parameters) :=
    Cardinal.mk_le_aleph0_iff.mp witness.solution_card.le
  exact (Set.countable_range witness.parameters).union (Set.countable_range _)

structure AlephOneCountableVaughtianSeed (T : L.Theory) where
  pair : VaughtianPair T
  small_card : #pair.small = ℵ₀
  large_card : #pair.large = ℵ₁

/-- An `(ℵ₁, ℵ₀)` witness contains a countable elementary submodel carrying every distinguished
solution, hence determines a genuine Vaughtian pair. -/
theorem exists_vaughtianSeed (witness : TwoCardinalModel T ℵ₁ ℵ₀)
    (hL : L.card ≤ ℵ₀) : Nonempty (AlephOneCountableVaughtianSeed T) := by
  let seed := witness.vaughtianSeed
  obtain ⟨submodel, hseed, hsubmodelCard⟩ := exists_elementarySubstructure_card_eq
    (L := L) seed (ℵ₀ : Cardinal.{0}) le_rfl
    (by simpa only [Cardinal.lift_id] using witness.vaughtianSeed_countable.le_aleph0)
    (by simpa only [Cardinal.lift_id] using hL)
    (by simpa only [Cardinal.lift_id, witness.model_card] using
      Cardinal.aleph0_lt_aleph_one.le)
  let small : Theory.ModelType.{0, 0, 0} T := submodel.toModel T
  let embedding : small ↪ₑ[L] witness.model := submodel.subtype
  let parameters : Fin witness.arity → small := fun index =>
    ⟨witness.parameters index,
      hseed (Set.mem_union_left _ (Set.mem_range_self index))⟩
  have hparameters : embedding ∘ parameters = witness.parameters := by
    rfl
  let liftSolution : FormulaSolution witness.model witness.formula witness.parameters →
      FormulaSolution small witness.formula parameters := fun solution =>
    ⟨⟨solution.1, hseed (Set.mem_union_right _ ⟨solution, rfl⟩)⟩, by
      apply (embedding.map_boundedFormula witness.formula
        (Sum.elim (fun _ : Fin 1 =>
          (⟨solution.1, hseed (Set.mem_union_right _ ⟨solution, rfl⟩)⟩ : small))
          parameters) (fun index : Fin 0 => isEmptyElim index)).mp
      have hfree : embedding ∘
          Sum.elim (fun _ : Fin 1 =>
            (⟨solution.1, hseed (Set.mem_union_right _ ⟨solution, rfl⟩)⟩ : small))
            parameters =
          Sum.elim (fun _ : Fin 1 => solution.1) witness.parameters := by
        funext index
        cases index <;> rfl
      have hbound : embedding ∘ (fun index : Fin 0 => isEmptyElim index) =
          (fun index : Fin 0 => isEmptyElim index) := by
        funext index
        exact isEmptyElim index
      rw [hfree, hbound]
      exact solution.2⟩
  letI : Infinite (FormulaSolution witness.model witness.formula witness.parameters) :=
    witness.infinite
  letI : Infinite (FormulaSolution small witness.formula parameters) :=
    Infinite.of_injective liftSolution fun left right hequal => by
      apply Subtype.ext
      exact congrArg
        (fun solution : FormulaSolution small witness.formula parameters => solution.1.1)
        hequal
  have hsmallCard : #small = ℵ₀ := by
    change #submodel = ℵ₀
    simpa only [Cardinal.lift_id] using hsubmodelCard
  refine ⟨{
    pair := {
      small := small
      large := witness.model
      embedding := embedding
      proper := ?_
      arity := witness.arity
      formula := witness.formula
      parameters := parameters
      infinite := inferInstance
      noNewSolutions := ?_
    }
    small_card := hsmallCard
    large_card := witness.model_card
  }⟩
  · intro hsurjective
    have hcard := Cardinal.mk_congr
      (Equiv.ofBijective embedding ⟨embedding.injective, hsurjective⟩)
    rw [hsmallCard, witness.model_card] at hcard
    exact Cardinal.aleph0_lt_aleph_one.ne hcard
  · intro element hrealize
    let solution : FormulaSolution witness.model witness.formula witness.parameters :=
      ⟨element, by simpa only [hparameters] using hrealize⟩
    exact ⟨⟨element, hseed (Set.mem_union_right _ ⟨solution, rfl⟩)⟩, rfl⟩

theorem exists_vaughtianPair (witness : TwoCardinalModel T ℵ₁ ℵ₀)
    (hL : L.card ≤ ℵ₀) : Nonempty (VaughtianPair T) := by
  obtain ⟨seed⟩ := witness.exists_vaughtianSeed hL
  exact ⟨seed.pair⟩

end TwoCardinalModel

abbrev VaughtianPair.Outside (pair : VaughtianPair T) :=
  {element : pair.large // element ∉ pairPredicateSet pair}

theorem TwoCardinalModel.AlephOneCountableVaughtianSeed.outside_card
    (seed : TwoCardinalModel.AlephOneCountableVaughtianSeed T) :
    #seed.pair.Outside = ℵ₁ := by
  letI : Infinite seed.pair.large := by
    letI := seed.pair.infinite
    exact Infinite.of_injective
      (fun solution : FormulaSolution seed.pair.small seed.pair.formula
        seed.pair.parameters => seed.pair.embedding solution.1)
      (seed.pair.embedding.injective.comp Subtype.val_injective)
  have hrange : #(pairPredicateSet seed.pair) = ℵ₀ := by
    have hequivalent := Cardinal.mk_congr
      (Equiv.ofInjective seed.pair.embedding seed.pair.embedding.injective)
    rw [seed.small_card] at hequivalent
    exact hequivalent.symm
  have hrangeLt : #(pairPredicateSet seed.pair) < #seed.pair.large := by
    rw [hrange, seed.large_card]
    exact Cardinal.aleph0_lt_aleph_one
  change #(↥((pairPredicateSet seed.pair)ᶜ)) = ℵ₁
  rw [Cardinal.mk_compl_of_infinite (pairPredicateSet seed.pair) hrangeLt,
    seed.large_card]

theorem TwoCardinalModel.AlephOneCountableVaughtianSeed.outside_infinite
    (seed : TwoCardinalModel.AlephOneCountableVaughtianSeed T) :
    Infinite seed.pair.Outside :=
  Cardinal.infinite_iff.mpr (by
    rw [seed.outside_card]
    exact Cardinal.aleph0_lt_aleph_one.le)

/-- The pair expansion, bundled as a model of the elementary-predicate pair theory. -/
def pairTheoryModel (pair : VaughtianPair T) :
    Theory.ModelType.{0, 0, 0} (PairTheory T) where
  Carrier := pair.large
  struc := pairExpansionStructure pair
  is_model := pairExpansion_models_pairTheory pair
  nonempty' := pair.large.nonempty'

def pairDistinguishedFormula (pair : VaughtianPair T) :
    (PairLanguage L).Formula (Fin 1 ⊕ Fin pair.arity) :=
  (LHom.sumInl : L →ᴸ PairLanguage L).onFormula pair.formula

def pairDistinguishedParameters (pair : VaughtianPair T) :
    Fin pair.arity → pairTheoryModel pair :=
  pair.embedding ∘ pair.parameters

def pairDistinguishedSolutionEmbedding (pair : VaughtianPair T) :
    FormulaSolution pair.small pair.formula pair.parameters ↪
      FormulaSolution (pairTheoryModel pair) (pairDistinguishedFormula pair)
        (pairDistinguishedParameters pair) where
  toFun solution := ⟨pair.embedding solution.1, by
    rw [pairDistinguishedFormula, LHom.realize_onFormula]
    convert (pair.embedding.map_formula pair.formula
      (Sum.elim (fun _ : Fin 1 => solution.1) pair.parameters)).mpr solution.2 using 1
    · rfl
    · rfl
    · apply heq_of_eq
      funext index
      cases index <;> rfl
    ⟩
  inj' := fun left right hequal => by
    apply Subtype.ext
    apply pair.embedding.injective
    exact congrArg Subtype.val hequal

theorem pairDistinguishedSolutions_infinite (pair : VaughtianPair T) :
    Infinite (FormulaSolution (pairTheoryModel pair) (pairDistinguishedFormula pair)
      (pairDistinguishedParameters pair)) := by
  letI : Infinite (FormulaSolution pair.small pair.formula pair.parameters) :=
    pair.infinite
  exact Infinite.of_injective (pairDistinguishedSolutionEmbedding pair)
    (pairDistinguishedSolutionEmbedding pair).injective

theorem pairTheoryModel_infinite (pair : VaughtianPair T) :
    Infinite (pairTheoryModel pair) := by
  letI := pairDistinguishedSolutions_infinite pair
  exact Infinite.of_injective
    (fun solution : FormulaSolution (pairTheoryModel pair)
      (pairDistinguishedFormula pair) (pairDistinguishedParameters pair) => solution.1)
    Subtype.val_injective

theorem extensionDistinguishedSolution_realize (pair : VaughtianPair T)
    (extension : PairTheoryElementaryExtension pair)
    (solution : FormulaSolution extension.target (pairDistinguishedFormula pair)
      (extension.embedding ∘ pairDistinguishedParameters pair)) :
    pair.formula.Realize
      (Sum.elim (fun _ : Fin 1 =>
          (solution.1 : pairTheoryAmbientModel extension.target))
        ((abstractPredicateElementarySubstructure (T := T) extension.target).subtype ∘
          extensionParameter pair extension)) := by
  have hlifted := solution.2
  change ((LHom.sumInl : L →ᴸ PairLanguage L).onFormula pair.formula).Realize
    (Sum.elim (fun _ : Fin 1 => solution.1)
      (extension.embedding ∘ pairDistinguishedParameters pair)) at hlifted
  rw [LHom.realize_onFormula] at hlifted
  convert hlifted using 1
  all_goals first
    | rfl
    | (funext index
       cases index with
       | inl index => rfl
       | inr index =>
           exact extensionPredicatePoint_coe pair extension (pair.parameters index))

noncomputable def extensionDistinguishedSolutionSource (pair : VaughtianPair T)
    (extension : PairTheoryElementaryExtension pair)
    (solution : FormulaSolution extension.target (pairDistinguishedFormula pair)
      (extension.embedding ∘ pairDistinguishedParameters pair)) :
    pairTheoryPredicateModel extension.target :=
  Classical.choose (extension_noNewSolutions pair extension solution.1
    (extensionDistinguishedSolution_realize pair extension solution))

theorem extensionDistinguishedSolutionSource_coe (pair : VaughtianPair T)
    (extension : PairTheoryElementaryExtension pair)
    (solution : FormulaSolution extension.target (pairDistinguishedFormula pair)
      (extension.embedding ∘ pairDistinguishedParameters pair)) :
    (abstractPredicateElementarySubstructure (T := T) extension.target).subtype
        (extensionDistinguishedSolutionSource pair extension solution) =
      solution.1 :=
  Classical.choose_spec (extension_noNewSolutions pair extension solution.1
    (extensionDistinguishedSolution_realize pair extension solution))

def extensionDistinguishedSolutionEmbedding (pair : VaughtianPair T)
    (extension : PairTheoryElementaryExtension pair) :
    FormulaSolution extension.target (pairDistinguishedFormula pair)
        (extension.embedding ∘ pairDistinguishedParameters pair) ↪
      FormulaSolution (decodedExtensionPair pair extension).small pair.formula
        (decodedExtensionPair pair extension).parameters where
  toFun solution := by
    let source := extensionDistinguishedSolutionSource pair extension solution
    refine ⟨source, ?_⟩
    apply ((decodedPairEmbedding extension.target).map_formula pair.formula
      (Sum.elim (fun _ : Fin 1 => source) (extensionParameter pair extension))).mp
    convert extensionDistinguishedSolution_realize pair extension solution using 1
    · rfl
    · rfl
    · apply heq_of_eq
      funext index
      cases index with
      | inl index =>
          exact extensionDistinguishedSolutionSource_coe pair extension solution
      | inr index => rfl
  inj' := fun left right hequal => by
    apply Subtype.ext
    have hvalues := congrArg
      (fun solution : FormulaSolution (decodedExtensionPair pair extension).small
          pair.formula (decodedExtensionPair pair extension).parameters =>
        ((solution.1.1 : extension.target))) hequal
    change (abstractPredicateElementarySubstructure (T := T) extension.target).subtype
        (extensionDistinguishedSolutionSource pair extension left) =
      (abstractPredicateElementarySubstructure (T := T) extension.target).subtype
        (extensionDistinguishedSolutionSource pair extension right) at hvalues
    rw [extensionDistinguishedSolutionSource_coe pair extension left,
      extensionDistinguishedSolutionSource_coe pair extension right] at hvalues
    exact hvalues

def extensionOutsideEmbedding (pair : VaughtianPair T)
    (extension : PairTheoryElementaryExtension pair) :
    pair.Outside ↪ (decodedExtensionPair pair extension).Outside where
  toFun source := ⟨extension.embedding source.1, by
    rintro ⟨predicateSource, hsource⟩
    have htargetPredicate : (predicateSource.1 : extension.target) ∈
        abstractPredicateSet (L := L) extension.target := predicateSource.2
    have hmappedPredicate : extension.embedding source.1 ∈
        abstractPredicateSet (L := L) extension.target := by
      rw [← hsource]
      exact htargetPredicate
    letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
    have htargetRel : @Structure.RelMap (PairLanguage L) extension.target
        extension.target.struc 1 (predicateRelation (L := L))
        ![extension.embedding source.1] := hmappedPredicate
    have hsourceRel := (extension.embedding.map_rel (predicateRelation (L := L))
      ![source.1]).mp (by
        have htuple : extension.embedding ∘ ![source.1] =
            ![extension.embedding source.1] := by
          funext index
          rw [show index = 0 from Subsingleton.elim _ _]
          rfl
        rw [htuple]
        exact htargetRel)
    exact source.2 hsourceRel⟩
  inj' := fun left right hequal => by
    letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
    apply Subtype.ext
    apply extension.embedding.injective
    exact congrArg Subtype.val hequal

/-- An `ℵ₁`-sized Vaughtian cell whose predicate and distinguished solution set both have size
`ℵ₁`. -/
structure AlephOneVaughtianCell (T : L.Theory) where
  pair : VaughtianPair T
  small_card : #pair.small = ℵ₁
  large_card : #pair.large = ℵ₁
  solution_card : #(FormulaSolution pair.small pair.formula pair.parameters) = ℵ₁
  outside_infinite : Infinite pair.Outside

theorem exists_alephOneVaughtianCell (pair : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (hlarge : #pair.large ≤ ℵ₁)
    (houtside : Infinite pair.Outside) :
    Nonempty (AlephOneVaughtianCell T) := by
  letI : Infinite (pairTheoryModel pair) := pairTheoryModel_infinite pair
  obtain ⟨enlargement⟩ :=
    DefinableEnlargement.exists_oneSetElementaryExtension
      (pairTheoryModel pair) (pairLanguage_card_le_aleph0 hL)
      (pairDistinguishedFormula pair) (pairDistinguishedParameters pair)
      (pairDistinguishedSolutions_infinite pair)
      Cardinal.aleph0_lt_aleph_one.le (by simpa only [pairTheoryModel] using hlarge)
  let extension : PairTheoryElementaryExtension pair := {
    target := enlargement.target
    embedding := enlargement.embedding
  }
  let cellPair := decodedExtensionPair pair extension
  have hlargeCard : #cellPair.large = ℵ₁ := by
    exact enlargement.card_eq
  have hsmallLe : #cellPair.small ≤ ℵ₁ := by
    exact (Cardinal.mk_subtype_le _).trans_eq enlargement.card_eq
  have hsolutionLower : ℵ₁ ≤
      #(FormulaSolution cellPair.small cellPair.formula cellPair.parameters) := by
    exact enlargement.solution_large.trans
      (Cardinal.mk_le_of_injective
        (extensionDistinguishedSolutionEmbedding pair extension).injective)
  have hsolutionUpper :
      #(FormulaSolution cellPair.small cellPair.formula cellPair.parameters) ≤ ℵ₁ :=
    (Cardinal.mk_subtype_le _).trans hsmallLe
  have hsolutionCard :
      #(FormulaSolution cellPair.small cellPair.formula cellPair.parameters) = ℵ₁ :=
    le_antisymm hsolutionUpper hsolutionLower
  have hsmallCard : #cellPair.small = ℵ₁ := by
    apply le_antisymm hsmallLe
    rw [← hsolutionCard]
    exact Cardinal.mk_subtype_le _
  exact ⟨{
    pair := cellPair
    small_card := hsmallCard
    large_card := hlargeCard
    solution_card := hsolutionCard
    outside_infinite := Infinite.of_injective (extensionOutsideEmbedding pair extension)
      (extensionOutsideEmbedding pair extension).injective
  }⟩

theorem VaughtianPair.exists_alephOneCell (pair : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) (houtside : Infinite pair.Outside)
    (hlarge : #pair.large ≤ ℵ₁) : Nonempty (AlephOneVaughtianCell T) :=
  exists_alephOneVaughtianCell pair hL hlarge houtside

theorem TwoCardinalModel.AlephOneCountableVaughtianSeed.exists_alephOneCell
    (seed : TwoCardinalModel.AlephOneCountableVaughtianSeed T)
    (hL : L.card ≤ ℵ₀) : Nonempty (AlephOneVaughtianCell T) :=
  exists_alephOneVaughtianCell seed.pair hL seed.large_card.le seed.outside_infinite

theorem vaughtianPair_twoCardinalModel_alephOne
    (hL : L.card ≤ ℵ₀) (pair : VaughtianPair T) :
    Nonempty (TwoCardinalModel T ℵ₁ ℵ₀) := by
  obtain ⟨model, arity, formula, parameters, hinfinite, hmodel, hsolutions⟩ :=
    TwoCardinal.PointedElementaryModel.vaughtianPair_twoCardinal_alephOne hL pair
  exact ⟨{
    model := model
    arity := arity
    formula := formula
    parameters := parameters
    infinite := hinfinite
    model_card := hmodel
    solution_card := hsolutions
  }⟩

theorem vaughtianPair_smallDefinable_alephOne
    (hL : L.card ≤ ℵ₀) (pair : VaughtianPair T) :
    Nonempty (SmallDefinableModel T ℵ₁) := by
  obtain ⟨witness⟩ := vaughtianPair_twoCardinalModel_alephOne hL pair
  exact ⟨witness.toSmallDefinable Cardinal.aleph0_lt_aleph_one⟩

theorem SmallDefinableModel.not_categorical
    {κ : Cardinal.{0}} (witness : SmallDefinableModel T κ)
    (hL : L.card ≤ ℵ₀) (hSat : T.IsSatisfiable)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    (hκ : ℵ₀ ≤ κ) (hcategorical : κ.Categorical T) : False := by
  obtain ⟨maximalModel, hmaximalCard, hmaximal⟩ :=
    DefinableChain.exists_maximalDefinableModel hL hSat hInf hκ
  let isomorphism := Classical.choice
    (hcategorical witness.model maximalModel witness.model_card hmaximalCard)
  have htransportedInfinite : Infinite
      (FormulaSolution maximalModel witness.formula (isomorphism ∘ witness.parameters)) :=
    (formulaSolutionEquiv isomorphism witness.formula
      witness.parameters).infinite_iff.mp witness.infinite
  have htransportedFull :
      #(FormulaSolution maximalModel witness.formula
          (isomorphism ∘ witness.parameters)) = #maximalModel :=
    hmaximal witness.arity witness.formula (isomorphism ∘ witness.parameters)
      htransportedInfinite
  have htransportedCard :
      #(FormulaSolution witness.model witness.formula witness.parameters) =
        #(FormulaSolution maximalModel witness.formula
          (isomorphism ∘ witness.parameters)) := by
    simpa using definableSolutionCard_isomorphism isomorphism witness.formula
      witness.parameters
  have hsourceFull :
      #(FormulaSolution witness.model witness.formula witness.parameters) = κ := by
    calc
      #(FormulaSolution witness.model witness.formula witness.parameters) =
          #(FormulaSolution maximalModel witness.formula
            (isomorphism ∘ witness.parameters)) := htransportedCard
      _ = #maximalModel := htransportedFull
      _ = κ := hmaximalCard
  have hcontradiction := witness.solution_card_lt
  rw [hsourceFull] at hcontradiction
  exact (lt_irrefl κ) hcontradiction

theorem categorical_noVaughtianPair_alephOne
    (hL : L.card ≤ ℵ₀) (hSat : T.IsSatisfiable)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    (hcategorical : (ℵ₁ : Cardinal.{0}).Categorical T) : HasNoVaughtianPair T := by
  rintro ⟨pair⟩
  obtain ⟨witness⟩ := vaughtianPair_smallDefinable_alephOne hL pair
  exact witness.not_categorical hL hSat hInf Cardinal.aleph0_lt_aleph_one.le
    hcategorical

end

end Submission.ModelTheory.Vaughtian
