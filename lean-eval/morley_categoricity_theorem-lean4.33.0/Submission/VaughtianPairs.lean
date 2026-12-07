import Submission.DefinableChain

open Cardinal

namespace Submission.ModelTheory

open FirstOrder FirstOrder.Language

namespace Vaughtian

variable {L : Language.{0, 0}}

noncomputable section

/-- A proper elementary extension that adds no point to one infinite definable set. -/
structure VaughtianPair (T : L.Theory) where
  small : Theory.ModelType.{0, 0, 0} T
  large : Theory.ModelType.{0, 0, 0} T
  embedding : small ↪ₑ[L] large
  proper : ¬Function.Surjective embedding
  arity : ℕ
  formula : L.Formula (Fin 1 ⊕ Fin arity)
  parameters : Fin arity → small
  infinite : Infinite (FormulaSolution small formula parameters)
  noNewSolutions : ∀ element : large,
    formula.Realize
      (Sum.elim (fun _ : Fin 1 => element) (embedding ∘ parameters)) →
      ∃ source : small, embedding source = element

def HasNoVaughtianPair (T : L.Theory) : Prop :=
  ¬Nonempty (VaughtianPair T)

/-- Transport a Vaughtian pair across isomorphisms of its two models. -/
def transportVaughtianPair {T : L.Theory} (pair : VaughtianPair T)
    {smallModel largeModel : Theory.ModelType.{0, 0, 0} T}
    (smallIso : pair.small ≃[L] smallModel)
    (largeIso : pair.large ≃[L] largeModel) : VaughtianPair T where
  small := smallModel
  large := largeModel
  embedding := largeIso.toElementaryEmbedding.comp
    (pair.embedding.comp smallIso.symm.toElementaryEmbedding)
  proper := by
    intro hsurjective
    apply pair.proper
    intro oldTarget
    obtain ⟨newSource, hnewSource⟩ := hsurjective (largeIso oldTarget)
    refine ⟨smallIso.symm newSource, ?_⟩
    apply largeIso.injective
    exact hnewSource
  arity := pair.arity
  formula := pair.formula
  parameters := smallIso ∘ pair.parameters
  infinite := (formulaSolutionEquiv smallIso pair.formula pair.parameters).infinite_iff.mp
    pair.infinite
  noNewSolutions := by
    intro newElement hnewElement
    have holdRealize :=
      (StrongHomClass.realize_formula largeIso.symm pair.formula).mpr hnewElement
    have htuple :
        largeIso.symm ∘
            Sum.elim (fun _ : Fin 1 => newElement)
              ((largeIso.toElementaryEmbedding.comp
                  (pair.embedding.comp smallIso.symm.toElementaryEmbedding)) ∘
                (smallIso ∘ pair.parameters)) =
          Sum.elim (fun _ : Fin 1 => largeIso.symm newElement)
            (pair.embedding ∘ pair.parameters) := by
      funext tupleIndex
      cases tupleIndex <;> simp
    rw [htuple] at holdRealize
    obtain ⟨oldSource, holdSource⟩ := pair.noNewSolutions (largeIso.symm newElement)
      holdRealize
    refine ⟨smallIso oldSource, ?_⟩
    have hmapped := congrArg largeIso holdSource
    simpa using hmapped

@[simp]
theorem transportVaughtianPair_parameters {T : L.Theory} (pair : VaughtianPair T)
    {smallModel largeModel : Theory.ModelType.{0, 0, 0} T}
    (smallIso : pair.small ≃[L] smallModel) (largeIso : pair.large ≃[L] largeModel)
    (index : Fin pair.arity) :
    (transportVaughtianPair pair smallIso largeIso).parameters index =
      smallIso (pair.parameters index) := by
  rfl

@[simp]
theorem transportVaughtianPair_embedding_apply {T : L.Theory} (pair : VaughtianPair T)
    {smallModel largeModel : Theory.ModelType.{0, 0, 0} T}
    (smallIso : pair.small ≃[L] smallModel) (largeIso : pair.large ≃[L] largeModel)
    (element : smallModel) :
    (transportVaughtianPair pair smallIso largeIso).embedding element =
      largeIso (pair.embedding (smallIso.symm element)) := by
  rfl

/-- The relation symbols for a language with one unary predicate. -/
inductive UnaryPredicateRelation : ℕ → Type
  | predicate : UnaryPredicateRelation 1

/-- The relational language containing one unary predicate and no functions. -/
def unaryPredicateLanguage : Language.{0, 0} :=
  ⟨fun _ => Empty, UnaryPredicateRelation⟩

instance unaryPredicateFunctionsCountable :
    Countable (Σ n, unaryPredicateLanguage.Functions n) := by
  constructor
  refine ⟨fun symbol => ?_, ?_⟩
  · exact nomatch symbol.2
  · intro symbol
    exact nomatch symbol.2

instance unaryPredicateRelationsCountable :
    Countable (Σ n, unaryPredicateLanguage.Relations n) := by
  constructor
  refine ⟨fun symbol => symbol.1, ?_⟩
  intro left right _
  rcases left with ⟨_, relation⟩
  cases relation
  rcases right with ⟨_, relation⟩
  cases relation
  rfl

abbrev PairLanguage (L : Language.{0, 0}) := L.sum unaryPredicateLanguage

theorem pairLanguage_card_le_aleph0 (hL : L.card ≤ ℵ₀) :
    (PairLanguage L).card ≤ ℵ₀ := by
  rw [Language.card_sum]
  simpa only [Cardinal.lift_id] using
    add_le_aleph0.2 ⟨hL,
      (show unaryPredicateLanguage.card ≤ ℵ₀ from Cardinal.mk_le_aleph0)⟩

/-- Forgetting the named predicate preserves elementary embeddings. -/
def reductElementaryEmbedding {M N : Type}
    [(PairLanguage L).Structure M] [(PairLanguage L).Structure N]
    (embedding : M ↪ₑ[PairLanguage L] N) :
    letI : L.Structure M := (LHom.sumInl : L →ᴸ PairLanguage L).reduct M
    letI : L.Structure N := (LHom.sumInl : L →ᴸ PairLanguage L).reduct N
    M ↪ₑ[L] N := by
  letI : L.Structure M := (LHom.sumInl : L →ᴸ PairLanguage L).reduct M
  letI : L.Structure N := (LHom.sumInl : L →ᴸ PairLanguage L).reduct N
  exact
    { toFun := embedding
      map_formula' := by
        intro arity formula tuple
        rw [← (LHom.sumInl : L →ᴸ PairLanguage L).realize_onFormula formula,
          ← (LHom.sumInl : L →ᴸ PairLanguage L).realize_onFormula formula]
        exact embedding.map_formula _ _ }

def predicateRelation : (PairLanguage L).Relations 1 :=
  Sum.inr UnaryPredicateRelation.predicate

def predicateFormula {freeVariables : Type} (term : (PairLanguage L).Term freeVariables) :
    (PairLanguage L).Formula freeVariables :=
  (predicateRelation (L := L)).formula (fun _ => term)

@[implicit_reducible]
def unaryPredicateStructure (M : Type) (predicate : Set M) :
    unaryPredicateLanguage.Structure M where
  funMap := fun function => nomatch function
  RelMap := fun relation tuple => by
    cases relation with
    | predicate => exact tuple 0 ∈ predicate

@[implicit_reducible]
def pairStructure (M : Type) [L.Structure M] (predicate : Set M) :
    (PairLanguage L).Structure M :=
  letI : unaryPredicateLanguage.Structure M := unaryPredicateStructure M predicate
  Language.sumStructure L unaryPredicateLanguage M

def pairPredicateSet {T : L.Theory} (pair : VaughtianPair T) : Set pair.large :=
  Set.range pair.embedding

def outsidePoint {T : L.Theory} (pair : VaughtianPair T) : pair.large :=
  Classical.choose (not_forall.mp pair.proper)

theorem outsidePoint_not_mem {T : L.Theory} (pair : VaughtianPair T) :
    outsidePoint pair ∉ pairPredicateSet pair := by
  rintro ⟨source, hsource⟩
  exact (Classical.choose_spec (not_forall.mp pair.proper)) ⟨source, hsource⟩

def solutionEmbedding {T : L.Theory} (pair : VaughtianPair T) :
    ℕ ↪ FormulaSolution pair.small pair.formula pair.parameters := by
  letI := pair.infinite
  exact Infinite.natEmbedding _

def solutionPoint {T : L.Theory} (pair : VaughtianPair T) (index : ℕ) : pair.large :=
  pair.embedding ((solutionEmbedding pair index).1)

def pairSeed {T : L.Theory} (pair : VaughtianPair T) : Set pair.large :=
  Set.range (pair.embedding ∘ pair.parameters) ∪
    Set.range (solutionPoint pair) ∪ {outsidePoint pair}

theorem pairSeed_countable {T : L.Theory} (pair : VaughtianPair T) :
    (pairSeed pair).Countable := by
  exact ((Set.countable_range _).union (Set.countable_range _)).union
    (Set.countable_singleton _)

@[implicit_reducible]
def pairExpansionStructure {T : L.Theory} (pair : VaughtianPair T) :
    (PairLanguage L).Structure pair.large :=
  pairStructure pair.large (pairPredicateSet pair)

theorem exists_countable_pairSubmodel {T : L.Theory} (pair : VaughtianPair T)
    (hL : L.card ≤ ℵ₀) :
    letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
    ∃ submodel : (PairLanguage L).ElementarySubstructure pair.large,
      pairSeed pair ⊆ submodel ∧ #submodel = ℵ₀ := by
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  letI : Infinite pair.large := by
    letI := pair.infinite
    exact Infinite.of_injective
      (fun solution : FormulaSolution pair.small pair.formula pair.parameters =>
        pair.embedding solution.1)
      (pair.embedding.injective.comp Subtype.val_injective)
  obtain ⟨submodel, hseed, hcard⟩ := exists_elementarySubstructure_card_eq
    (L := PairLanguage L) (pairSeed pair) (ℵ₀ : Cardinal.{0}) le_rfl
    (by simpa using (pairSeed_countable pair).le_aleph0)
    (by simpa using pairLanguage_card_le_aleph0 hL)
    (by simp)
  exact ⟨submodel, hseed, by simp at hcard ⊢; exact hcard⟩

abbrev PairElementarySubmodel {T : L.Theory} (pair : VaughtianPair T) :=
  @Language.ElementarySubstructure (PairLanguage L) pair.large
    (pairExpansionStructure pair)

def pairSubmodelReductEmbedding {T : L.Theory} (pair : VaughtianPair T)
    (submodel : PairElementarySubmodel pair) :
    letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
    letI : (PairLanguage L).Structure submodel :=
      Language.ElementarySubstructure.inducedStructure submodel
    letI : L.Structure submodel :=
      (LHom.sumInl : L →ᴸ PairLanguage L).reduct submodel
    submodel ↪ₑ[L] pair.large := by
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  letI : (PairLanguage L).Structure submodel :=
    Language.ElementarySubstructure.inducedStructure submodel
  letI : L.Structure submodel :=
    (LHom.sumInl : L →ᴸ PairLanguage L).reduct submodel
  exact reductElementaryEmbedding submodel.subtype

def pairSubmodelModel {T : L.Theory} (pair : VaughtianPair T)
    (submodel : PairElementarySubmodel pair) : Theory.ModelType T where
  Carrier := submodel
  struc := (LHom.sumInl : L →ᴸ PairLanguage L).reduct submodel
  is_model := by
    letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
    letI : (PairLanguage L).Structure submodel :=
      Language.ElementarySubstructure.inducedStructure submodel
    letI : L.Structure submodel :=
      (LHom.sumInl : L →ᴸ PairLanguage L).reduct submodel
    exact (pairSubmodelReductEmbedding pair submodel).theory_model_iff T |>.mpr
      pair.large.is_model
  nonempty' := inferInstance

def pairPredicateSubstructure {T : L.Theory} (pair : VaughtianPair T)
    (submodel : PairElementarySubmodel pair) :
    L.Substructure (pairSubmodelModel pair submodel) := by
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  letI : (PairLanguage L).Structure submodel :=
    Language.ElementarySubstructure.inducedStructure submodel
  letI : L.Structure submodel :=
    (LHom.sumInl : L →ᴸ PairLanguage L).reduct submodel
  exact (pair.embedding.toHom.range).comap
    (pairSubmodelReductEmbedding pair submodel).toHom

@[simp]
theorem mem_pairPredicateSubstructure {T : L.Theory} (pair : VaughtianPair T)
    (submodel : PairElementarySubmodel pair) (element : pairSubmodelModel pair submodel) :
    element ∈ pairPredicateSubstructure pair submodel ↔
      (element.1 : pair.large) ∈ pairPredicateSet pair :=
  Iff.rfl

def pairWitnessBody (arity : ℕ) (formula : L.BoundedFormula Empty (arity + 1)) :
    (PairLanguage L).BoundedFormula Empty (arity + 1) :=
  (LHom.sumInl.onBoundedFormula formula) ⊓
    (predicateRelation (L := L)).boundedFormula₁
      (.var (Sum.inr (Fin.last arity)))

def pairWitnessExists (arity : ℕ) (formula : L.BoundedFormula Empty (arity + 1)) :
    (PairLanguage L).BoundedFormula Empty arity :=
  (pairWitnessBody arity formula).ex

theorem realize_pairWitnessBody {M : Type} [L.Structure M]
    (predicate : Set M) (arity : ℕ)
    (formula : L.BoundedFormula Empty (arity + 1))
    (parameters : Fin arity → M) (witness : M) :
    letI : (PairLanguage L).Structure M := pairStructure M predicate
    (pairWitnessBody arity formula).Realize default (Fin.snoc parameters witness) ↔
      formula.Realize default (Fin.snoc parameters witness) ∧ witness ∈ predicate := by
  letI : (PairLanguage L).Structure M := pairStructure M predicate
  rw [pairWitnessBody, BoundedFormula.realize_inf,
    LHom.realize_onBoundedFormula]
  apply and_congr_right
  intro _
  rw [BoundedFormula.realize_rel₁]
  simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  rfl

theorem realize_pairWitnessExists {M : Type} [L.Structure M]
    (predicate : Set M) (arity : ℕ)
    (formula : L.BoundedFormula Empty (arity + 1))
    (parameters : Fin arity → M) :
    letI : (PairLanguage L).Structure M := pairStructure M predicate
    (pairWitnessExists arity formula).Realize default parameters ↔
      ∃ witness : M,
        formula.Realize default (Fin.snoc parameters witness) ∧ witness ∈ predicate := by
  letI : (PairLanguage L).Structure M := pairStructure M predicate
  rw [pairWitnessExists, BoundedFormula.realize_ex]
  exact exists_congr fun witness => realize_pairWitnessBody predicate arity formula parameters witness

/-- The range predicate of a Vaughtian pair satisfies the semantic Tarski--Vaught witness test. -/
theorem exists_pairPredicate_witness {T : L.Theory} (pair : VaughtianPair T)
    (arity : ℕ) (formula : L.BoundedFormula Empty (arity + 1))
    (parameters : Fin arity → pair.large) (witness : pair.large)
    (hparameters : ∀ index, parameters index ∈ pairPredicateSet pair)
    (hrealize : formula.Realize default (Fin.snoc parameters witness)) :
    ∃ predicateWitness : pair.large,
      formula.Realize default (Fin.snoc parameters predicateWitness) ∧
        predicateWitness ∈ pairPredicateSet pair := by
  let sourceParameters : Fin arity → pair.small := fun index =>
    Classical.choose (hparameters index)
  have hsourceParameters : pair.embedding ∘ sourceParameters = parameters := by
    funext index
    exact Classical.choose_spec (hparameters index)
  have hambientExists :
      (BoundedFormula.ex formula).Realize default (pair.embedding ∘ sourceParameters) := by
    rw [BoundedFormula.realize_ex, hsourceParameters]
    exact ⟨witness, hrealize⟩
  have hsmallExists :
      (BoundedFormula.ex formula).Realize default sourceParameters := by
    apply (pair.embedding.map_boundedFormula (BoundedFormula.ex formula)
      default sourceParameters).mp
    rw [Unique.eq_default (pair.embedding ∘ default)]
    exact hambientExists
  rw [BoundedFormula.realize_ex] at hsmallExists
  obtain ⟨sourceWitness, hsourceWitness⟩ := hsmallExists
  refine ⟨pair.embedding sourceWitness, ?_, ⟨sourceWitness, rfl⟩⟩
  have hmapped := (pair.embedding.map_boundedFormula formula default
    (Fin.snoc sourceParameters sourceWitness)).mpr hsourceWitness
  rw [Fin.comp_snoc, hsourceParameters] at hmapped
  rw [Unique.eq_default (pair.embedding ∘ default)] at hmapped
  exact hmapped

set_option backward.isDefEq.respectTransparency false in
theorem pairPredicateSubstructure_isElementary {T : L.Theory} (pair : VaughtianPair T)
    (submodel : PairElementarySubmodel pair) :
    (pairPredicateSubstructure pair submodel).IsElementary := by
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  letI : (PairLanguage L).Structure submodel :=
    Language.ElementarySubstructure.inducedStructure submodel
  letI : L.Structure submodel :=
    (LHom.sumInl : L →ᴸ PairLanguage L).reduct submodel
  apply (pairPredicateSubstructure pair submodel).isElementary_of_exists
  intro arity formula parameters witness hrealize
  let submodelParameters : Fin arity → submodel := fun index => (parameters index).1
  let ambientParameters : Fin arity → pair.large :=
    submodel.subtype ∘ submodelParameters
  have hambientRealize :
      formula.Realize default (Fin.snoc ambientParameters witness.1) := by
    have hmapped := ((pairSubmodelReductEmbedding pair submodel).map_boundedFormula formula
      default (Fin.snoc submodelParameters witness)).mpr hrealize
    rw [Fin.comp_snoc] at hmapped
    rw [Unique.eq_default ((pairSubmodelReductEmbedding pair submodel) ∘ default)] at hmapped
    exact hmapped
  have hambientParameters :
      ∀ index, ambientParameters index ∈ pairPredicateSet pair := by
    intro index
    exact (mem_pairPredicateSubstructure pair submodel (parameters index).1).mp
      (parameters index).2
  obtain ⟨predicateWitness, hpredicateWitness, hpredicate⟩ :=
    exists_pairPredicate_witness pair arity formula ambientParameters witness.1
      hambientParameters hambientRealize
  have hambientExists :
      (pairWitnessExists arity formula).Realize default ambientParameters := by
    rw [realize_pairWitnessExists]
    exact ⟨predicateWitness, hpredicateWitness, hpredicate⟩
  have hsubmodelExists :
      (pairWitnessExists arity formula).Realize default submodelParameters := by
    apply (submodel.subtype.map_boundedFormula (pairWitnessExists arity formula)
      default submodelParameters).mp
    rw [Unique.eq_default (submodel.subtype ∘ default)]
    simpa only [ambientParameters] using hambientExists
  rw [pairWitnessExists, BoundedFormula.realize_ex] at hsubmodelExists
  obtain ⟨submodelWitness, hsubmodelWitness⟩ := hsubmodelExists
  rw [pairWitnessBody, BoundedFormula.realize_inf] at hsubmodelWitness
  have hwitnessFormula :
      formula.Realize default (Fin.snoc submodelParameters submodelWitness) := by
    exact (LHom.realize_onBoundedFormula
      (LHom.sumInl : L →ᴸ PairLanguage L) formula).mp hsubmodelWitness.1
  have hwitnessPredicate := hsubmodelWitness.2
  rw [BoundedFormula.realize_rel₁] at hwitnessPredicate
  simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_last] at hwitnessPredicate
  have hwitnessPredicateAmbient :=
    (submodel.subtype.map_rel (predicateRelation (L := L)) ![submodelWitness]).mpr
      hwitnessPredicate
  have hwitnessMem : (submodelWitness.1 : pair.large) ∈ pairPredicateSet pair := by
    exact hwitnessPredicateAmbient
  refine ⟨⟨submodelWitness, hwitnessMem⟩, ?_⟩
  exact hwitnessFormula

def pairPredicateElementarySubstructure {T : L.Theory} (pair : VaughtianPair T)
    (submodel : PairElementarySubmodel pair) :
    L.ElementarySubstructure (pairSubmodelModel pair submodel) :=
  ⟨pairPredicateSubstructure pair submodel,
    pairPredicateSubstructure_isElementary pair submodel⟩

def pairPredicateModel {T : L.Theory} (pair : VaughtianPair T)
    (submodel : PairElementarySubmodel pair) : Theory.ModelType T :=
  Theory.ModelType.of T (pairPredicateElementarySubstructure pair submodel)

def predicatePointOfSeed {T : L.Theory} (pair : VaughtianPair T)
    (submodel : PairElementarySubmodel pair) (hseed : pairSeed pair ⊆ submodel)
    (source : pair.small) (hsource : pair.embedding source ∈ pairSeed pair) :
    pairPredicateModel pair submodel :=
  ⟨⟨pair.embedding source, hseed hsource⟩, ⟨source, rfl⟩⟩

@[simp]
theorem predicatePointOfSeed_coe {T : L.Theory} (pair : VaughtianPair T)
    (submodel : PairElementarySubmodel pair) (hseed : pairSeed pair ⊆ submodel)
    (source : pair.small) (hsource : pair.embedding source ∈ pairSeed pair) :
    ((predicatePointOfSeed pair submodel hseed source hsource).1.1 : pair.large) =
      pair.embedding source :=
  rfl

def reducedParameter {T : L.Theory} (pair : VaughtianPair T)
    (submodel : PairElementarySubmodel pair) (hseed : pairSeed pair ⊆ submodel)
    (index : Fin pair.arity) : pairPredicateModel pair submodel :=
  predicatePointOfSeed pair submodel hseed (pair.parameters index) (by
    simp [pairSeed])

def reducedSolutionPoint {T : L.Theory} (pair : VaughtianPair T)
    (submodel : PairElementarySubmodel pair) (hseed : pairSeed pair ⊆ submodel)
    (index : ℕ) : pairPredicateModel pair submodel :=
  predicatePointOfSeed pair submodel hseed (solutionEmbedding pair index).1 (by
    simp [pairSeed, solutionPoint])

theorem reducedSolutionPoint_realize {T : L.Theory} (pair : VaughtianPair T)
    (submodel : PairElementarySubmodel pair) (hseed : pairSeed pair ⊆ submodel)
    (index : ℕ) :
    pair.formula.Realize
      (Sum.elim (fun _ : Fin 1 => reducedSolutionPoint pair submodel hseed index)
        (reducedParameter pair submodel hseed)) := by
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  letI : (PairLanguage L).Structure submodel :=
    Language.ElementarySubstructure.inducedStructure submodel
  letI : L.Structure submodel :=
    (LHom.sumInl : L →ᴸ PairLanguage L).reduct submodel
  let sourceSolution := (solutionEmbedding pair index).1
  have hsource : pair.formula.Realize
      (Sum.elim (fun _ : Fin 1 => sourceSolution) pair.parameters) :=
    (solutionEmbedding pair index).2
  have hambient := (pair.embedding.map_formula pair.formula
    (Sum.elim (fun _ : Fin 1 => sourceSolution) pair.parameters)).mpr hsource
  let submodelTuple : Fin 1 ⊕ Fin pair.arity → pairSubmodelModel pair submodel :=
    Sum.elim
      (fun _ => (reducedSolutionPoint pair submodel hseed index).1)
      (fun parameterIndex => (reducedParameter pair submodel hseed parameterIndex).1)
  have htupleAmbient :
      (pairSubmodelReductEmbedding pair submodel) ∘ submodelTuple =
        pair.embedding ∘
          Sum.elim (fun _ : Fin 1 => sourceSolution) pair.parameters := by
    funext tupleIndex
    cases tupleIndex <;> rfl
  have hsubmodel : pair.formula.Realize submodelTuple := by
    apply (pairSubmodelReductEmbedding pair submodel).map_formula pair.formula
      submodelTuple |>.mp
    rw [htupleAmbient]
    exact hambient
  let predicateTuple : Fin 1 ⊕ Fin pair.arity → pairPredicateModel pair submodel :=
    Sum.elim (fun _ => reducedSolutionPoint pair submodel hseed index)
      (reducedParameter pair submodel hseed)
  have htupleSubmodel :
      (pairPredicateElementarySubstructure pair submodel).subtype ∘ predicateTuple =
        submodelTuple := by
    funext tupleIndex
    cases tupleIndex <;> rfl
  apply (pairPredicateElementarySubstructure pair submodel).subtype.map_formula
    pair.formula predicateTuple |>.mp
  rw [htupleSubmodel]
  exact hsubmodel

def reducedSolutionEmbedding {T : L.Theory} (pair : VaughtianPair T)
    (submodel : PairElementarySubmodel pair) (hseed : pairSeed pair ⊆ submodel) :
    ℕ ↪ FormulaSolution (pairPredicateModel pair submodel) pair.formula
      (reducedParameter pair submodel hseed) where
  toFun index :=
    ⟨reducedSolutionPoint pair submodel hseed index,
      reducedSolutionPoint_realize pair submodel hseed index⟩
  inj' := by
    intro left right hequal
    apply (solutionEmbedding pair).injective
    apply Subtype.ext
    apply pair.embedding.injective
    exact congrArg (fun solution => ((solution.1.1.1 : pair.large))) hequal

def reducedOutsidePoint {T : L.Theory} (pair : VaughtianPair T)
    (submodel : PairElementarySubmodel pair) (hseed : pairSeed pair ⊆ submodel) :
    pairSubmodelModel pair submodel :=
  ⟨outsidePoint pair, hseed (by simp [pairSeed])⟩

theorem reducedEmbedding_not_surjective {T : L.Theory} (pair : VaughtianPair T)
    (submodel : PairElementarySubmodel pair) (hseed : pairSeed pair ⊆ submodel) :
    ¬Function.Surjective (pairPredicateElementarySubstructure pair submodel).subtype := by
  intro hsurjective
  obtain ⟨source, hsource⟩ := hsurjective (reducedOutsidePoint pair submodel hseed)
  have hmem : (source.1.1 : pair.large) ∈ pairPredicateSet pair :=
    (mem_pairPredicateSubstructure pair submodel source.1).mp source.2
  have hequal : (source.1.1 : pair.large) = outsidePoint pair := by
    exact congrArg
      (fun element : pairSubmodelModel pair submodel => (element.1 : pair.large)) hsource
  exact outsidePoint_not_mem pair (hequal ▸ hmem)

theorem reduced_noNewSolutions {T : L.Theory} (pair : VaughtianPair T)
    (submodel : PairElementarySubmodel pair) (hseed : pairSeed pair ⊆ submodel)
    (element : pairSubmodelModel pair submodel)
    (hrealize : pair.formula.Realize
      (Sum.elim (fun _ : Fin 1 => element)
        ((pairPredicateElementarySubstructure pair submodel).subtype ∘
          reducedParameter pair submodel hseed))) :
    ∃ source : pairPredicateModel pair submodel,
      (pairPredicateElementarySubstructure pair submodel).subtype source = element := by
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  letI : (PairLanguage L).Structure submodel :=
    Language.ElementarySubstructure.inducedStructure submodel
  letI : L.Structure submodel :=
    (LHom.sumInl : L →ᴸ PairLanguage L).reduct submodel
  let submodelTuple : Fin 1 ⊕ Fin pair.arity → pairSubmodelModel pair submodel :=
    Sum.elim (fun _ => element)
      ((pairPredicateElementarySubstructure pair submodel).subtype ∘
        reducedParameter pair submodel hseed)
  have hambient := (pairSubmodelReductEmbedding pair submodel).map_formula
    pair.formula submodelTuple |>.mpr hrealize
  have htupleAmbient :
      (pairSubmodelReductEmbedding pair submodel) ∘ submodelTuple =
        Sum.elim (fun _ : Fin 1 => (element.1 : pair.large))
          (pair.embedding ∘ pair.parameters) := by
    funext tupleIndex
    cases tupleIndex <;> rfl
  rw [htupleAmbient] at hambient
  obtain ⟨oldSource, holdSource⟩ := pair.noNewSolutions element.1 hambient
  have hmem : (element.1 : pair.large) ∈ pairPredicateSet pair :=
    ⟨oldSource, holdSource⟩
  exact ⟨⟨element, hmem⟩, rfl⟩

def countableReductionAt {T : L.Theory} (pair : VaughtianPair T)
    (submodel : PairElementarySubmodel pair) (hseed : pairSeed pair ⊆ submodel) :
    VaughtianPair T where
  small := pairPredicateModel pair submodel
  large := pairSubmodelModel pair submodel
  embedding := (pairPredicateElementarySubstructure pair submodel).subtype
  proper := reducedEmbedding_not_surjective pair submodel hseed
  arity := pair.arity
  formula := pair.formula
  parameters := reducedParameter pair submodel hseed
  infinite := Infinite.of_injective (reducedSolutionEmbedding pair submodel hseed)
    (reducedSolutionEmbedding pair submodel hseed).injective
  noNewSolutions := reduced_noNewSolutions pair submodel hseed

theorem countableReductionAt_small_card {T : L.Theory} (pair : VaughtianPair T)
    (submodel : PairElementarySubmodel pair) (hseed : pairSeed pair ⊆ submodel)
    (hcard : #submodel = ℵ₀) :
    #(countableReductionAt pair submodel hseed).small = ℵ₀ := by
  change #(pairPredicateModel pair submodel) = ℵ₀
  apply le_antisymm
  · exact (Cardinal.mk_subtype_le _).trans_eq hcard
  · letI : Infinite (pairPredicateModel pair submodel) :=
      Infinite.of_injective
        (fun index : ℕ => (reducedSolutionEmbedding pair submodel hseed index).1)
        (Subtype.val_injective.comp (reducedSolutionEmbedding pair submodel hseed).injective)
    exact aleph0_le_mk _

theorem countableReductionAt_large_card {T : L.Theory} (pair : VaughtianPair T)
    (submodel : PairElementarySubmodel pair) (hseed : pairSeed pair ⊆ submodel)
    (hcard : #submodel = ℵ₀) :
    #(countableReductionAt pair submodel hseed).large = ℵ₀ :=
  hcard

/-- Every Vaughtian pair in a countable language has an exact-countable Vaughtian subpair. -/
theorem exists_countableVaughtianPair {T : L.Theory} (hL : L.card ≤ ℵ₀)
    (pair : VaughtianPair T) :
    ∃ countablePair : VaughtianPair T,
      #countablePair.small = ℵ₀ ∧ #countablePair.large = ℵ₀ := by
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  obtain ⟨submodel, hseed, hcard⟩ := exists_countable_pairSubmodel pair hL
  exact ⟨countableReductionAt pair submodel hseed,
    countableReductionAt_small_card pair submodel hseed hcard,
    countableReductionAt_large_card pair submodel hseed hcard⟩

end

end Vaughtian

end Submission.ModelTheory
