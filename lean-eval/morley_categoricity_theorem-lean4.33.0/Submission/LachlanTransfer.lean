import Submission.TwoCardinalTransfer

namespace Submission.ModelTheory

open Cardinal FirstOrder FirstOrder.Language

noncomputable section

variable {L : Language.{0, 0}} {M : Type} [L.Structure M]

abbrev IsolatedType (A : Set M) (β : Type) :=
  isolatedTypes (L := L) A β

noncomputable def IsolatedType.isolator {A : Set M} {β : Type}
    (isolated : IsolatedType (L := L) A β) : L[[A]][[β]].Sentence :=
  Classical.choose (mem_isolatedTypes.mp isolated.property)

theorem IsolatedType.isolator_mem {A : Set M} {β : Type}
    (isolated : IsolatedType (L := L) A β) :
    IsolatedType.isolator isolated ∈ isolated.1 :=
  (Classical.choose_spec (mem_isolatedTypes.mp isolated.property)).1

theorem IsolatedType.isolator_unique {A : Set M} {β : Type}
    (isolated : IsolatedType (L := L) A β)
    (other : TypeOver (L := L) A β)
    (hother : IsolatedType.isolator isolated ∈ other) :
    other = isolated.1 :=
  (Classical.choose_spec (mem_isolatedTypes.mp isolated.property)).2 other hother

theorem IsolatedType.isolator_injective {A : Set M} {β : Type} :
    Function.Injective
      (IsolatedType.isolator : IsolatedType (L := L) A β → L[[A]][[β]].Sentence) := by
  intro first second hequal
  apply Subtype.ext
  exact (IsolatedType.isolator_unique first second.1 (by
    rw [hequal]
    exact IsolatedType.isolator_mem second)).symm

omit [L.Structure M] in
theorem typeOverSentence_card_le_alephOne
    (A : Set M) (β : Type) (hL : L.card ≤ ℵ₀)
    (hA : #A ≤ ℵ₁) (hβ : #β ≤ ℵ₀) :
    #(L[[A]][[β]].Sentence) ≤ ℵ₁ := by
  have haleph : ℵ₀ ≤ ℵ₁ := Cardinal.aleph0_lt_aleph_one.le
  have hlanguage : L[[A]][[β]].card ≤ ℵ₁ := by
    calc
      L[[A]][[β]].card = (L.card + #A) + #β := by
        simp only [Language.card_withConstants, Cardinal.lift_id]
      _ ≤ (ℵ₁ + ℵ₁) + ℵ₁ :=
        add_le_add (add_le_add (hL.trans haleph) hA) (hβ.trans haleph)
      _ = ℵ₁ := by rw [Cardinal.add_eq_self haleph, Cardinal.add_eq_self haleph]
  calc
    #(L[[A]][[β]].Sentence) ≤
        #(Σ n, L[[A]][[β]].BoundedFormula Empty n) :=
      Cardinal.mk_le_of_injective (f := fun sentence => ⟨0, sentence⟩)
        (fun _ _ hequal => by cases hequal; rfl)
    _ ≤ max ℵ₀ (Cardinal.lift.{0} #Empty + Cardinal.lift.{0} L[[A]][[β]].card) :=
      BoundedFormula.card_le
    _ ≤ ℵ₁ := by
      simpa only [Cardinal.lift_id, Cardinal.mk_empty, zero_add, max_le_iff] using
        (And.intro haleph hlanguage)

theorem isolatedType_card_le_alephOne
    (A : Set M) (β : Type) (hL : L.card ≤ ℵ₀)
    (hA : #A ≤ ℵ₁) (hβ : #β ≤ ℵ₀) :
    #(IsolatedType (L := L) A β) ≤ ℵ₁ :=
  (Cardinal.mk_le_of_injective IsolatedType.isolator_injective).trans
    (typeOverSentence_card_le_alephOne A β hL hA hβ)

abbrev FiniteTypeRequest {L : Language.{0, 0}} {T : L.Theory}
    (model : Theory.ModelType.{0, 0, 0} T) :=
  Σ arity : ℕ, Σ parameters : Fin arity → model,
    TypeOver (L := L) (Set.range parameters) (Fin 1)

namespace FiniteTypeRequest

def castFormula {L : Language.{0, 0}} {T : L.Theory}
    {model : Theory.ModelType.{0, 0, 0} T}
    {first second : FiniteTypeRequest model} (heq : first = second)
    (formula : L[[Set.range first.2.1]][[Fin 1]].Sentence) :
    L[[Set.range second.2.1]][[Fin 1]].Sentence :=
  heq ▸ formula

theorem castFormula_mem {L : Language.{0, 0}} {T : L.Theory}
    {model : Theory.ModelType.{0, 0, 0} T}
    {first second : FiniteTypeRequest model} (heq : first = second)
    {formula : L[[Set.range first.2.1]][[Fin 1]].Sentence}
    (hformula : formula ∈ first.2.2) : castFormula heq formula ∈ second.2.2 := by
  subst second
  exact hformula

end FiniteTypeRequest

theorem finiteParameterTuple_card_le_alephOne
    {L : Language.{0, 0}} {T : L.Theory}
    (model : Theory.ModelType.{0, 0, 0} T) (arity : ℕ)
    (hmodel : #model ≤ ℵ₁) : #(Fin arity → model) ≤ ℵ₁ := by
  calc
    #(Fin arity → model) ≤ #(List model) :=
      Cardinal.mk_le_of_injective List.ofFn_injective
    _ ≤ max ℵ₀ #model := Cardinal.mk_list_le_max model
    _ ≤ ℵ₁ := max_le Cardinal.aleph0_lt_aleph_one.le hmodel

theorem finiteParameterTypeRequest_card_le_alephOne
    {L : Language.{0, 0}} {T : L.Theory} (hω : OmegaStable T)
    (model : Theory.ModelType.{0, 0, 0} T) (arity : ℕ)
    (hmodel : #model ≤ ℵ₁) :
    #(Σ parameters : Fin arity → model,
        TypeOver (L := L) (Set.range parameters) (Fin 1)) ≤ ℵ₁ := by
  rw [Cardinal.mk_sigma]
  calc
    Cardinal.sum (fun parameters : Fin arity → model =>
        #(TypeOver (L := L) (Set.range parameters) (Fin 1))) ≤
        Cardinal.sum (fun _ : Fin arity → model => ℵ₀) :=
      Cardinal.sum_le_sum _ _ fun parameters =>
        hω model (Set.range parameters)
          (Cardinal.mk_range_le.trans Cardinal.mk_le_aleph0)
    _ = #(Fin arity → model) * ℵ₀ := Cardinal.sum_const' (Fin arity → model) ℵ₀
    _ ≤ ℵ₁ * ℵ₁ := mul_le_mul'
      (finiteParameterTuple_card_le_alephOne model arity hmodel)
      Cardinal.aleph0_lt_aleph_one.le
    _ = ℵ₁ := by
      rw [Cardinal.aleph_mul_aleph]
      simp

theorem finiteTypeRequest_card_le_alephOne
    {L : Language.{0, 0}} {T : L.Theory} (hω : OmegaStable T)
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : #model ≤ ℵ₁) :
    #(FiniteTypeRequest model) ≤ ℵ₁ := by
  rw [Cardinal.mk_sigma]
  calc
    Cardinal.sum (fun arity : ℕ =>
        #(Σ parameters : Fin arity → model,
          TypeOver (L := L) (Set.range parameters) (Fin 1))) ≤
        Cardinal.sum (fun _ : ℕ => ℵ₁) :=
      Cardinal.sum_le_sum _ _ fun arity =>
        finiteParameterTypeRequest_card_le_alephOne hω model arity hmodel
    _ = #ℕ * ℵ₁ := Cardinal.sum_const' ℕ ℵ₁
    _ = ℵ₁ := by rw [Cardinal.mk_nat, Cardinal.aleph0_mul_aleph]

namespace Lachlan

variable {L : Language.{0, 0}} {T : L.Theory}
variable {source : Theory.ModelType.{0, 0, 0} T} (A : Set source)
variable {indexType : Type}

def typeWitnessMap (index : indexType) :
    L[[A]][[Fin 1]] →ᴸ L[[A]][[indexType]] :=
  L[[A]].lhomWithConstantsMap fun _ => index

def typeWitnessTheory (types : indexType → TypeOver (L := L) A (Fin 1)) :
    L[[A]][[indexType]].Theory :=
  ⋃ index, (typeWitnessMap A index).onTheory
    (types index : L[[A]][[Fin 1]].Theory)

theorem typeWitnessTheory_isSatisfiable
    (types : indexType → TypeOver (L := L) A (Fin 1)) :
    (typeWitnessTheory A types).IsSatisfiable := by
  classical
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro fragment hfragment
  have hwitness (sentence : fragment) :
      ∃ (index : indexType) (formula : L[[A]][[Fin 1]].Sentence),
        formula ∈ types index ∧
          (typeWitnessMap A index).onSentence formula = sentence := by
    obtain ⟨index, hindex⟩ := Set.mem_iUnion.mp (hfragment sentence.property)
    rw [LHom.mem_onTheory] at hindex
    obtain ⟨formula, hformula, hmap⟩ := hindex
    exact ⟨index, formula, hformula, hmap⟩
  choose witnessIndex witnessFormula witnessFormula_mem witnessFormula_map using hwitness
  let sourceFormulas (index : indexType) : Finset L[[A]][[Fin 1]].Sentence :=
    (Finset.univ.filter fun sentence : fragment => witnessIndex sentence = index).image
      witnessFormula
  have hsourceFormulas (index : indexType) :
      (sourceFormulas index : Set L[[A]][[Fin 1]].Sentence) ⊆ types index := by
    intro formula hformula
    rw [Finset.mem_coe, Finset.mem_image] at hformula
    obtain ⟨sentence, hsentence, rfl⟩ := hformula
    rw [Finset.mem_filter] at hsentence
    simpa [hsentence.2] using witnessFormula_mem sentence
  have hexists (index : indexType) :
      ∃ tuple : Fin 1 → source,
        letI : (constantsOn (Fin 1)).Structure source := constantsOn.structure tuple
        ∀ formula ∈ sourceFormulas index, source ⊨ formula :=
    Rich.exists_realize_finite_type_fragment A (types index) (sourceFormulas index)
      (hsourceFormulas index)
  choose realization realization_models using hexists
  let values : indexType → source := fun index => realization index 0
  letI : (constantsOn indexType).Structure source := constantsOn.structure values
  have hmodel : source ⊨ (fragment : L[[A]][[indexType]].Theory) := by
    rw [Theory.model_iff]
    intro sentence hsentence
    let element : fragment := ⟨sentence, hsentence⟩
    let index := witnessIndex element
    let formula := witnessFormula element
    have hformulaMem : formula ∈ sourceFormulas index := by
      apply Finset.mem_image.mpr
      refine ⟨element, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hformulaRealize :
        letI : (constantsOn (Fin 1)).Structure source :=
          constantsOn.structure (realization index)
        source ⊨ formula := realization_models index formula hformulaMem
    have hvalues : values ∘ (fun _ : Fin 1 => index) = realization index := by
      funext coordinate
      fin_cases coordinate
      rfl
    have hsourceRealize :
        letI : (constantsOn (Fin 1)).Structure source :=
          constantsOn.structure (values ∘ fun _ : Fin 1 => index)
        source ⊨ formula := by
      rw [hvalues]
      exact hformulaRealize
    change source ⊨ (element : L[[A]][[indexType]].Sentence)
    rw [← witnessFormula_map element]
    exact (realize_lhomWithConstantsMap
      (fun _ : Fin 1 => index) values formula).2 hsourceRealize
  haveI : source ⊨ (fragment : L[[A]][[indexType]].Theory) := hmodel
  exact Theory.Model.isSatisfiable source

def finiteRequestMap (request : FiniteTypeRequest source) :
    L[[Set.range request.2.1]][[Fin 1]] →ᴸ
      L[[(Set.univ : Set source)]][[FiniteTypeRequest source]] :=
  (L[[(Set.univ : Set source)]].lhomWithConstantsMap fun _ => request).comp
    (parameterInclusionVariablesLHom (L := L) (Set.subset_univ _) (Fin 1))

def finiteRequestTheory :
    L[[(Set.univ : Set source)]][[FiniteTypeRequest source]].Theory :=
  ((L[[(Set.univ : Set source)]].lhomWithConstants (FiniteTypeRequest source)).onTheory
      (TheoryOver (L := L) (Set.univ : Set source))) ∪
    ⋃ request : FiniteTypeRequest source,
      (finiteRequestMap request).onTheory request.2.2

theorem finiteRequestTheory_isSatisfiable :
    (finiteRequestTheory (L := L) (T := T) (source := source)).IsSatisfiable := by
  classical
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro fragment hfragment
  let requestPart : Set L[[(Set.univ : Set source)]][[FiniteTypeRequest source]].Sentence :=
    ⋃ request : FiniteTypeRequest source,
      (finiteRequestMap request).onTheory request.2.2
  have hwitness (sentence : fragment) (hsentence : (sentence :
      L[[(Set.univ : Set source)]][[FiniteTypeRequest source]].Sentence) ∈ requestPart) :
      ∃ (request : FiniteTypeRequest source)
        (formula : L[[Set.range request.2.1]][[Fin 1]].Sentence),
        formula ∈ request.2.2 ∧
          (finiteRequestMap request).onSentence formula = sentence := by
    obtain ⟨request, hrequest⟩ := Set.mem_iUnion.mp hsentence
    rw [LHom.mem_onTheory] at hrequest
    obtain ⟨formula, hformula, hmap⟩ := hrequest
    exact ⟨request, formula, hformula, hmap⟩
  let requestSentences : Finset fragment :=
    Finset.univ.filter fun sentence =>
      (sentence : L[[(Set.univ : Set source)]][[FiniteTypeRequest source]].Sentence) ∈
        requestPart
  have hwitnessRequest (sentence : requestSentences) :
      ∃ (request : FiniteTypeRequest source)
        (formula : L[[Set.range request.2.1]][[Fin 1]].Sentence),
        formula ∈ request.2.2 ∧
          (finiteRequestMap request).onSentence formula = sentence.1 :=
    hwitness sentence.1 (Finset.mem_filter.mp sentence.2).2
  choose witnessRequest witnessFormula witnessFormula_mem witnessFormula_map using
    hwitnessRequest
  let sourceFormulas (request : FiniteTypeRequest source) :
      Finset L[[Set.range request.2.1]][[Fin 1]].Sentence :=
    let matching := requestSentences.attach.filter fun sentence =>
      witnessRequest sentence = request
    matching.attach.image fun sentence => by
      have heq : witnessRequest sentence.1 = request :=
        (Finset.mem_filter.mp sentence.2).2
      exact FiniteTypeRequest.castFormula heq (witnessFormula sentence.1)
  have hsourceFormulas (request : FiniteTypeRequest source) :
      (sourceFormulas request : Set L[[Set.range request.2.1]][[Fin 1]].Sentence) ⊆
        request.2.2 := by
    intro formula hformula
    rw [Finset.mem_coe, Finset.mem_image] at hformula
    obtain ⟨sentence, hsentence, rfl⟩ := hformula
    have heq : witnessRequest sentence.1 = request :=
      (Finset.mem_filter.mp sentence.2).2
    exact FiniteTypeRequest.castFormula_mem heq (witnessFormula_mem sentence.1)
  have hexists (request : FiniteTypeRequest source) :
      ∃ tuple : Fin 1 → source,
        letI : (constantsOn (Set.range request.2.1)).Structure source :=
          constantsOn.structure ((↑) : Set.range request.2.1 → source)
        letI : (constantsOn (Fin 1)).Structure source := constantsOn.structure tuple
        letI : L[[Set.range request.2.1]][[Fin 1]].Structure source := inferInstance
        ∀ formula ∈ sourceFormulas request, source ⊨ formula :=
    Rich.exists_realize_finite_type_fragment (Set.range request.2.1) request.2.2
      (sourceFormulas request) (hsourceFormulas request)
  choose realization realization_models using hexists
  let requestValues : FiniteTypeRequest source → source := fun request => realization request 0
  letI : (constantsOn (Set.univ : Set source)).Structure source :=
    constantsOn.structure ((↑) : Set.univ → source)
  letI : (constantsOn (FiniteTypeRequest source)).Structure source :=
    constantsOn.structure requestValues
  letI : L[[(Set.univ : Set source)]].Structure source := inferInstance
  letI : L[[(Set.univ : Set source)]][[FiniteTypeRequest source]].Structure source :=
    inferInstance
  have hmodel : source ⊨
      (fragment : L[[(Set.univ : Set source)]][[FiniteTypeRequest source]].Theory) := by
    rw [Theory.model_iff]
    intro sentence hsentence
    let element : fragment := ⟨sentence, hsentence⟩
    by_cases hrequest : element ∈ requestSentences
    · let request := witnessRequest ⟨element, hrequest⟩
      let formula := witnessFormula ⟨element, hrequest⟩
      have hformulaMem : formula ∈ sourceFormulas request := by
        let requestSentence : requestSentences := ⟨element, hrequest⟩
        let matching := requestSentences.attach.filter fun sentence =>
          witnessRequest sentence = request
        have hmatching : requestSentence ∈ matching :=
          Finset.mem_filter.mpr ⟨Finset.mem_attach requestSentences requestSentence, rfl⟩
        let matchingSentence : matching := ⟨requestSentence, hmatching⟩
        change formula ∈ matching.attach.image _
        apply Finset.mem_image.mpr
        exact ⟨matchingSentence, Finset.mem_attach matching matchingSentence, rfl⟩
      have hformulaRealize :
          letI : (constantsOn (Set.range request.2.1)).Structure source :=
            constantsOn.structure ((↑) : Set.range request.2.1 → source)
          letI : (constantsOn (Fin 1)).Structure source :=
            constantsOn.structure (realization request)
          letI : L[[Set.range request.2.1]][[Fin 1]].Structure source := inferInstance
          source ⊨ formula := realization_models request formula hformulaMem
      have hrequestValue : requestValues request = realization request 0 := rfl
      change source ⊨ (element :
        L[[(Set.univ : Set source)]][[FiniteTypeRequest source]].Sentence)
      rw [← witnessFormula_map ⟨element, hrequest⟩]
      have hinclusion :
          letI : (constantsOn (Fin 1)).Structure source :=
            constantsOn.structure (realization request)
          source ⊨ (parameterInclusionVariablesLHom (L := L)
            (Set.subset_univ _) (Fin 1)).onSentence formula :=
        (realize_parameterInclusionVariables_base (L := L) (Set.subset_univ _)
          (realization request) formula).2 hformulaRealize
      have hvalues : requestValues ∘ (fun _ : Fin 1 => request) = realization request := by
        funext coordinate
        fin_cases coordinate
        exact hrequestValue
      have hsourceRealize :
          letI : (constantsOn (Fin 1)).Structure source :=
            constantsOn.structure (requestValues ∘ fun _ : Fin 1 => request)
          source ⊨ (parameterInclusionVariablesLHom (L := L)
            (Set.subset_univ _) (Fin 1)).onSentence formula := by
        rw [hvalues]
        exact hinclusion
      change source ⊨ (finiteRequestMap request).onSentence formula
      rw [finiteRequestMap, Transport.comp_onSentence]
      exact (realize_lhomWithConstantsMap
        (fun _ : Fin 1 => request) requestValues
        ((parameterInclusionVariablesLHom (L := L) (Set.subset_univ _)
          (Fin 1)).onSentence formula)).2 hsourceRealize
    · have hbase : element.1 ∈
          (L[[(Set.univ : Set source)]].lhomWithConstants
            (FiniteTypeRequest source)).onTheory
              (TheoryOver (L := L) (Set.univ : Set source)) := by
        have hfull := hfragment element.2
        rw [finiteRequestTheory, Set.mem_union] at hfull
        exact hfull.resolve_right (by
          simpa only [requestPart, requestSentences, Finset.mem_filter,
            Finset.mem_univ, true_and] using hrequest)
      rw [LHom.mem_onTheory] at hbase
      obtain ⟨baseSentence, hbaseSentence, rfl⟩ := hbase
      exact (Transport.realize_onSentence
        (L[[(Set.univ : Set source)]].lhomWithConstants
          (FiniteTypeRequest source)) baseSentence).mpr
        ((Theory.model_iff _).mp
          (inferInstance : source ⊨ TheoryOver (L := L) (Set.univ : Set source))
            baseSentence hbaseSentence)
  letI : source ⊨
      (fragment : L[[(Set.univ : Set source)]][[FiniteTypeRequest source]].Theory) :=
    hmodel
  exact Theory.Model.isSatisfiable source

theorem namedBaseTheory_subset_finiteRequestTheory :
    (L[[(Set.univ : Set source)]].lhomWithConstants
      (FiniteTypeRequest source)).onTheory
        (TheoryOver (L := L) (Set.univ : Set source)) ⊆
      finiteRequestTheory (L := L) (T := T) (source := source) :=
  Set.subset_union_left

noncomputable def finiteRequestParameterModel
    (model : Theory.ModelType.{0, 0, 0}
      (finiteRequestTheory (L := L) (T := T) (source := source))) :
    Theory.ModelType.{0, 0, 0} (TheoryOver (L := L) (Set.univ : Set source)) :=
  let namedBaseModel : Theory.ModelType.{0, 0, 0}
      ((L[[(Set.univ : Set source)]].lhomWithConstants
        (FiniteTypeRequest source)).onTheory
          (TheoryOver (L := L) (Set.univ : Set source))) :=
    (model.is_model.mono namedBaseTheory_subset_finiteRequestTheory).bundled
  namedBaseModel.reduct
    (L[[(Set.univ : Set source)]].lhomWithConstants (FiniteTypeRequest source))

noncomputable def finiteRequestRangeModel
    (model : Theory.ModelType.{0, 0, 0}
      (finiteRequestTheory (L := L) (T := T) (source := source)))
    (request : FiniteTypeRequest source) :
    Theory.ModelType.{0, 0, 0} (TheoryOver (L := L) (Set.range request.2.1)) :=
  restrictModel (Set.subset_univ _) (finiteRequestParameterModel model)

theorem finiteRequest_realized
    (model : Theory.ModelType.{0, 0, 0}
      (finiteRequestTheory (L := L) (T := T) (source := source)))
    (request : FiniteTypeRequest source) :
    request.2.2 ∈ (TheoryOver (L := L) (Set.range request.2.1)).realizedTypes
      (finiteRequestRangeModel model request) (Fin 1) := by
  classical
  let parameterModel := finiteRequestParameterModel model
  let rangeModel := finiteRequestRangeModel model request
  let original : L[[(Set.univ : Set source)]][[FiniteTypeRequest source]].Structure model :=
    model.struc
  let base : L[[(Set.univ : Set source)]].Structure model :=
    @LHom.reduct L[[(Set.univ : Set source)]]
      L[[(Set.univ : Set source)]][[FiniteTypeRequest source]]
      (L[[(Set.univ : Set source)]].lhomWithConstants (FiniteTypeRequest source))
      model original
  let targetValues : FiniteTypeRequest source → model := fun current =>
    @Structure.funMap L[[(Set.univ : Set source)]][[FiniteTypeRequest source]]
      model original 0 (Sum.inr current) default
  let targetConstants : (constantsOn (FiniteTypeRequest source)).Structure model :=
    constantsOn.structure targetValues
  let tuple : Fin 1 → model := fun _ =>
    @Structure.funMap L[[(Set.univ : Set source)]][[FiniteTypeRequest source]]
      model original 0 (Sum.inr request) default
  let sourceConstants : (constantsOn (Fin 1)).Structure model :=
    constantsOn.structure tuple
  let sourceStructure : L[[(Set.univ : Set source)]][[Fin 1]].Structure model :=
    @sumStructure L[[(Set.univ : Set source)]] (constantsOn (Fin 1)) model
      base sourceConstants
  let generatedTarget :
      L[[(Set.univ : Set source)]][[FiniteTypeRequest source]].Structure model :=
    @sumStructure L[[(Set.univ : Set source)]]
      (constantsOn (FiniteTypeRequest source)) model base targetConstants
  have hgenerated : generatedTarget = original := by
    apply Structure.ext
    · funext n function
      rcases function with function | current
      · rfl
      · cases n with
        | zero =>
            funext arguments
            change targetValues current =
              @Structure.funMap
                L[[(Set.univ : Set source)]][[FiniteTypeRequest source]]
                model original 0 (Sum.inr current) arguments
            rw [Unique.eq_default arguments]
        | succ n => exact isEmptyElim current
    · funext n relation
      rcases relation with relation | current
      · rfl
      · exact isEmptyElim current
  have hsubset : (request.2.2 : Set L[[Set.range request.2.1]][[Fin 1]].Sentence) ⊆
      (TheoryOver (L := L) (Set.range request.2.1)).typeOf
        (show Fin 1 → rangeModel from tuple) := by
    intro formula hformula
    have hmapped : (finiteRequestMap request).onSentence formula ∈
        finiteRequestTheory (L := L) (T := T) (source := source) := by
      apply Set.mem_union_right
      apply Set.mem_iUnion.mpr
      exact ⟨request, ⟨formula, hformula, rfl⟩⟩
    have htargetOriginal :
        @Sentence.Realize
          L[[(Set.univ : Set source)]][[FiniteTypeRequest source]] model original
          ((finiteRequestMap request).onSentence formula) :=
      model.is_model.realize_of_mem _ hmapped
    have htargetGenerated :
        @Sentence.Realize
          L[[(Set.univ : Set source)]][[FiniteTypeRequest source]] model
          generatedTarget ((finiteRequestMap request).onSentence formula) := by
      rw [hgenerated]
      exact htargetOriginal
    let hRange : Set.range request.2.1 ⊆ (Set.univ : Set source) := Set.subset_univ _
    let rangeStructure : L[[Set.range request.2.1]].Structure model :=
      (parameterInclusionLHom (L := L) hRange).reduct model
    let rangeSourceStructure : L[[Set.range request.2.1]][[Fin 1]].Structure model :=
      @sumStructure L[[Set.range request.2.1]] (constantsOn (Fin 1)) model
        rangeStructure sourceConstants
    letI : L[[(Set.univ : Set source)]].Structure model := base
    letI : (constantsOn (Fin 1)).Structure model := sourceConstants
    letI : (constantsOn (FiniteTypeRequest source)).Structure model := targetConstants
    letI : L[[(Set.univ : Set source)]][[Fin 1]].Structure model := sourceStructure
    letI : L[[(Set.univ : Set source)]][[FiniteTypeRequest source]].Structure model :=
      generatedTarget
    letI : L[[Set.range request.2.1]].Structure model := rangeStructure
    letI : L[[Set.range request.2.1]][[Fin 1]].Structure model := rangeSourceStructure
    letI : (LHom.constantsOnMap fun _ : Fin 1 => request).IsExpansionOn model :=
      constantsOnMap_isExpansionOn (by
        funext coordinate
        fin_cases coordinate
        rfl)
    letI : (L[[(Set.univ : Set source)]].lhomWithConstantsMap
        fun _ : Fin 1 => request).IsExpansionOn model :=
      LHom.sumMap_isExpansionOn _ _ model
    letI : (parameterInclusionLHom (L := L) hRange).IsExpansionOn
        model := LHom.isExpansionOn_reduct
          (parameterInclusionLHom (L := L) hRange) model
    letI : (parameterInclusionVariablesLHom (L := L) hRange
        (Fin 1)).IsExpansionOn model := by
      exact LHom.sumMap_isExpansionOn _ _ model
    have hfull : model ⊨
        (parameterInclusionVariablesLHom (L := L) hRange
          (Fin 1)).onSentence formula := by
      apply (Transport.realize_onSentence
        (L[[(Set.univ : Set source)]].lhomWithConstantsMap
          fun _ : Fin 1 => request) _).mp
      simpa only [finiteRequestMap, Transport.comp_onSentence] using htargetGenerated
    have hrange : model ⊨ formula :=
      (Transport.realize_onSentence
        (parameterInclusionVariablesLHom (L := L) hRange (Fin 1))
        formula).mp hfull
    apply (mem_typeOf_iff_realize_sentence
      (T := TheoryOver (L := L) (Set.range request.2.1))
      (show Fin 1 → rangeModel from tuple) formula).mpr
    exact hrange
  refine ⟨(show Fin 1 → rangeModel from tuple), ?_⟩
  apply SetLike.ext
  intro formula
  constructor
  · intro hformula
    by_contra hnot
    have hnegated : ∼formula ∈ request.2.2 :=
      request.2.2.not_mem_iff formula |>.mpr hnot
    exact Theory.CompleteType.false_of_mem_of_not_mem
      ((TheoryOver (L := L) (Set.range request.2.1)).typeOf
        (show Fin 1 → rangeModel from tuple)).isMaximal.1
      hformula (hsubset hnegated)
  · exact fun hformula => hsubset hformula

noncomputable def finiteRequestModelReduct
    (model : Theory.ModelType.{0, 0, 0}
      (finiteRequestTheory (L := L) (T := T) (source := source))) :
    Theory.ModelType.{0, 0, 0} T :=
  let parameterModel := finiteRequestParameterModel model
  let theoryImageModel : Theory.ModelType.{0, 0, 0}
      ((L.lhomWithConstants (Set.univ : Set source)).onTheory T) :=
    (parameterModel.is_model.mono
      (Rich.theory_image_subset_theoryOver (Set.univ : Set source))).bundled
  theoryImageModel.reduct (L.lhomWithConstants (Set.univ : Set source))

theorem finiteRequestLanguage_card_le
    (hL : L.card ≤ ℵ₀) (hsource : #source ≤ ℵ₁) (hω : OmegaStable T) :
    L[[(Set.univ : Set source)]][[FiniteTypeRequest source]].card ≤ ℵ₁ := by
  have hrequests := finiteTypeRequest_card_le_alephOne hω source hsource
  calc
    L[[(Set.univ : Set source)]][[FiniteTypeRequest source]].card =
        (L.card + #(Set.univ : Set source)) + #(FiniteTypeRequest source) := by
      simp only [Language.card_withConstants, Cardinal.lift_id]
    _ ≤ (ℵ₁ + ℵ₁) + ℵ₁ := add_le_add
      (add_le_add (hL.trans Cardinal.aleph0_lt_aleph_one.le)
        ((Cardinal.mk_subtype_le _).trans hsource)) hrequests
    _ = ℵ₁ := by
      rw [Cardinal.add_eq_self Cardinal.aleph0_lt_aleph_one.le,
        Cardinal.add_eq_self Cardinal.aleph0_lt_aleph_one.le]

theorem exists_alephOne_finiteRequestModel
    (hL : L.card ≤ ℵ₀) (hsource : #source ≤ ℵ₁) (hω : OmegaStable T)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model) :
    ∃ model : Theory.ModelType.{0, 0, 0}
        (finiteRequestTheory (L := L) (T := T) (source := source)),
      #model = ℵ₁ := by
  obtain ⟨model⟩ := finiteRequestTheory_isSatisfiable (L := L) (T := T)
    (source := source)
  let reduct := finiteRequestModelReduct model
  letI : Infinite model := by
    change Infinite reduct
    exact hInf reduct
  exact Theory.exists_model_card_eq ⟨model, inferInstance⟩ ℵ₁
    Cardinal.aleph0_lt_aleph_one.le
    (by simpa only [Cardinal.lift_id] using
      finiteRequestLanguage_card_le hL hsource hω)

/-- An exact `ℵ₁` elementary extension generated from the simultaneous finite-type request
theory of a source of size at most `ℵ₁`. -/
structure AlephOneTypeExtension (source : Theory.ModelType.{0, 0, 0} T) where
  expandedModel : Theory.ModelType.{0, 0, 0}
    (finiteRequestTheory (L := L) (T := T) (source := source))
  expandedModel_card : #expandedModel = ℵ₁

namespace AlephOneTypeExtension

set_option backward.isDefEq.respectTransparency false in
theorem parameterEquiv_mapModel_struc_eq {base : Theory.ModelType.{0, 0, 0} T}
    {parameters : Set base}
    (model : Theory.ModelType.{0, 0, 0} (TheoryOver (L := L) parameters)) :
    let parameterEquiv := ModelType.parameterEquiv model
    let targetParameters :=
      Set.range (parameterValue (L := L) : parameters → model)
    (parameterEquiv.mapModel model).struc =
      @Language.withConstantsStructure L model
        ((L.lhomWithConstants parameters).reduct model) targetParameters
        (constantsOn.structure ((↑) : targetParameters → model)) := by
  classical
  letI : Inhabited model := Classical.inhabited_of_nonempty'
  let parameterEquiv := ModelType.parameterEquiv model
  let targetParameters :=
    Set.range (parameterValue (L := L) : parameters → model)
  let source : L[[parameters]].Structure model := model.struc
  let mapped : L[[targetParameters]].Structure model :=
    (parameterEquiv.mapModel model).struc
  let baseStructure : L.Structure model :=
    (L.lhomWithConstants parameters).reduct model
  let targetConstants : (constantsOn targetParameters).Structure model :=
    constantsOn.structure ((↑) : targetParameters → model)
  let canonical : L[[targetParameters]].Structure model :=
    @Language.withConstantsStructure L model baseStructure targetParameters targetConstants
  have hmapped : @LHom.IsExpansionOn L[[parameters]] L[[targetParameters]]
      parameterEquiv.languageEquiv.toLHom model source mapped :=
    @LHom.Injective.isExpansionOn_default L[[parameters]] L[[targetParameters]]
      parameterEquiv.languageEquiv.toLHom _ _
      (Transport.toLHom_injective parameterEquiv.languageEquiv) model _ source
  have hcanonical : @LHom.IsExpansionOn L[[parameters]] L[[targetParameters]]
      parameterEquiv.languageEquiv.toLHom model source canonical := by
    constructor
    · intro arity function tuple
      rcases function with function | parameter
      · rfl
      · cases arity with
        | zero =>
            rw [funMap_eq_coe_constants, funMap_eq_coe_constants]
            change ((parameterEquiv.toEquiv parameter : targetParameters) : model) =
              parameterValue (L := L) (P := model) parameter
            rw [ModelType.parameterEquiv_apply]
        | succ arity => exact isEmptyElim parameter
    · intro arity relation tuple
      rcases relation with relation | parameter
      · rfl
      · exact isEmptyElim parameter
  exact Transport.structure_eq_of_equiv_expansions parameterEquiv.languageEquiv
    source mapped canonical hmapped hcanonical

set_option backward.isDefEq.respectTransparency false in
theorem parameterEquiv_typeOf_eq_typeOverOf {base : Theory.ModelType.{0, 0, 0} T}
    {parameters : Set base}
    (model : Theory.ModelType.{0, 0, 0} (TheoryOver (L := L) parameters))
    {tupleIndex : Type} (tuple : tupleIndex → model) :
    let parameterEquiv := ModelType.parameterEquiv model
    parameterEquiv.typeEquiv tupleIndex
        ((TheoryOver (L := L) parameters).typeOf tuple) =
      typeOverOf (L := L)
        (Set.range (parameterValue (L := L) : parameters → model)) tuple := by
  dsimp only
  let parameterEquiv := ModelType.parameterEquiv model
  let targetParameters :=
    Set.range (parameterValue (L := L) : parameters → model)
  calc
    parameterEquiv.typeEquiv tupleIndex
        ((TheoryOver (L := L) parameters).typeOf tuple) =
        (TheoryOver (L := L) targetParameters).typeOf
          (show tupleIndex → parameterEquiv.mapModel model from tuple) :=
      parameterEquiv.typeEquiv_typeOf model tuple
    _ = typeOverOf (L := L) targetParameters tuple := by
      apply typeOf_eq_of_structure_eq
      exact parameterEquiv_mapModel_struc_eq model

noncomputable def parameterModel {source : Theory.ModelType.{0, 0, 0} T}
    (extension : AlephOneTypeExtension source) :
    Theory.ModelType.{0, 0, 0} (TheoryOver (L := L) (Set.univ : Set source)) :=
  finiteRequestParameterModel extension.expandedModel

noncomputable def model {source : Theory.ModelType.{0, 0, 0} T}
    (extension : AlephOneTypeExtension source) : Theory.ModelType.{0, 0, 0} T :=
  finiteRequestModelReduct extension.expandedModel

theorem model_card {source : Theory.ModelType.{0, 0, 0} T}
    (extension : AlephOneTypeExtension source) : #extension.model = ℵ₁ :=
  extension.expandedModel_card

theorem realizes {source : Theory.ModelType.{0, 0, 0} T}
    (extension : AlephOneTypeExtension source) (request : FiniteTypeRequest source) :
    request.2.2 ∈ (TheoryOver (L := L) (Set.range request.2.1)).realizedTypes
      (finiteRequestRangeModel extension.expandedModel request) (Fin 1) :=
  finiteRequest_realized extension.expandedModel request

set_option backward.isDefEq.respectTransparency false in
noncomputable def embedding {source : Theory.ModelType.{0, 0, 0} T}
    (extension : AlephOneTypeExtension source) : source ↪ₑ[L] extension.model :=
  (ModelType.parameterEquiv extension.parameterModel).elementaryEmbeddingOfSourceUniv

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem embedding_apply {source : Theory.ModelType.{0, 0, 0} T}
    (extension : AlephOneTypeExtension source) (element : source) :
    extension.embedding element =
      parameterValue (L := L) (P := extension.parameterModel)
        ⟨element, Set.mem_univ element⟩ := by
  rfl

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem rangeModel_parameterValue {source : Theory.ModelType.{0, 0, 0} T}
    (extension : AlephOneTypeExtension source) (request : FiniteTypeRequest source)
    (parameter : Set.range request.2.1) :
    parameterValue (L := L)
        (P := finiteRequestRangeModel extension.expandedModel request) parameter =
      extension.embedding parameter.1 := by
  rfl

theorem rangeModel_reduct_struc {source : Theory.ModelType.{0, 0, 0} T}
    (extension : AlephOneTypeExtension source) (request : FiniteTypeRequest source) :
    @LHom.reduct L L[[Set.range request.2.1]]
        (L.lhomWithConstants (Set.range request.2.1))
        (finiteRequestRangeModel extension.expandedModel request)
        (finiteRequestRangeModel extension.expandedModel request).struc =
      extension.model.struc := by
  rfl

def rangeModelElement {source : Theory.ModelType.{0, 0, 0} T}
    (extension : AlephOneTypeExtension source) (request : FiniteTypeRequest source)
    (element : finiteRequestRangeModel extension.expandedModel request) :
    extension.model :=
  element

end AlephOneTypeExtension

noncomputable def alephOneTypeExtension
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    (source : Theory.ModelType.{0, 0, 0} T) (hsource : #source ≤ ℵ₁) :
    AlephOneTypeExtension source := by
  let existence := exists_alephOne_finiteRequestModel hL hsource hω hInf
  exact {
    expandedModel := Classical.choose existence
    expandedModel_card := Classical.choose_spec existence
  }

namespace FiniteMapRange

variable {M N : Theory.ModelType.{0, 0, 0} T}

noncomputable def sourceIndex (finiteMap : Vaughtian.FinitePartialElementaryMap M N)
    (element : Set.range finiteMap.source) : Fin finiteMap.arity :=
  Classical.choose element.2

theorem sourceIndex_spec (finiteMap : Vaughtian.FinitePartialElementaryMap M N)
    (element : Set.range finiteMap.source) :
    finiteMap.source (sourceIndex finiteMap element) = element.1 :=
  Classical.choose_spec element.2

noncomputable def rangeMap (finiteMap : Vaughtian.FinitePartialElementaryMap M N) :
    Set.range finiteMap.source → Set.range finiteMap.target := fun element =>
  ⟨finiteMap.target (sourceIndex finiteMap element), Set.mem_range_self _⟩

theorem rangeMap_injective (finiteMap : Vaughtian.FinitePartialElementaryMap M N) :
    Function.Injective (rangeMap finiteMap) := by
  intro left right hequal
  apply Subtype.ext
  have htarget : finiteMap.target (sourceIndex finiteMap left) =
      finiteMap.target (sourceIndex finiteMap right) := congrArg Subtype.val hequal
  have hsource : finiteMap.source (sourceIndex finiteMap left) =
      finiteMap.source (sourceIndex finiteMap right) :=
    (Vaughtian.PairBackAndForth.tuple_eq_iff_of_typeOf_eq finiteMap.type_eq _ _).mpr
      htarget
  calc
    left.1 = finiteMap.source (sourceIndex finiteMap left) :=
      (sourceIndex_spec finiteMap left).symm
    _ = finiteMap.source (sourceIndex finiteMap right) := hsource
    _ = right.1 := sourceIndex_spec finiteMap right

theorem rangeMap_surjective (finiteMap : Vaughtian.FinitePartialElementaryMap M N) :
    Function.Surjective (rangeMap finiteMap) := by
  intro targetElement
  obtain ⟨index, hindex⟩ := targetElement.2
  let sourceElement : Set.range finiteMap.source :=
    ⟨finiteMap.source index, Set.mem_range_self index⟩
  refine ⟨sourceElement, Subtype.ext ?_⟩
  have hsource : finiteMap.source (sourceIndex finiteMap sourceElement) =
      finiteMap.source index := sourceIndex_spec finiteMap sourceElement
  have htarget : finiteMap.target (sourceIndex finiteMap sourceElement) =
      finiteMap.target index :=
    (Vaughtian.PairBackAndForth.tuple_eq_iff_of_typeOf_eq finiteMap.type_eq _ _).mp
      hsource
  exact htarget.trans hindex

noncomputable def rangeEquiv (finiteMap : Vaughtian.FinitePartialElementaryMap M N) :
    Set.range finiteMap.source ≃ Set.range finiteMap.target :=
  Equiv.ofBijective (rangeMap finiteMap)
    ⟨rangeMap_injective finiteMap, rangeMap_surjective finiteMap⟩

@[simp]
theorem rangeEquiv_apply (finiteMap : Vaughtian.FinitePartialElementaryMap M N)
    (element : Set.range finiteMap.source) :
    rangeEquiv finiteMap element = rangeMap finiteMap element :=
  rfl

@[simp]
theorem rangeEquiv_source_apply
    (finiteMap : Vaughtian.FinitePartialElementaryMap M N)
    (index : Fin finiteMap.arity) :
    ((rangeEquiv finiteMap
        ⟨finiteMap.source index, Set.mem_range_self index⟩ :
          Set.range finiteMap.target) : N) = finiteMap.target index := by
  change finiteMap.target
      (sourceIndex finiteMap ⟨finiteMap.source index, Set.mem_range_self index⟩) =
    finiteMap.target index
  exact (Vaughtian.PairBackAndForth.tuple_eq_iff_of_typeOf_eq
    finiteMap.type_eq _ _).mp (sourceIndex_spec finiteMap _)

noncomputable def targetIndex (finiteMap : Vaughtian.FinitePartialElementaryMap M N)
    (element : Set.range finiteMap.target) : Fin finiteMap.arity :=
  sourceIndex finiteMap ((rangeEquiv finiteMap).symm element)

theorem targetIndex_spec (finiteMap : Vaughtian.FinitePartialElementaryMap M N)
    (element : Set.range finiteMap.target) :
    finiteMap.target (targetIndex finiteMap element) = element.1 := by
  let sourceElement := (rangeEquiv finiteMap).symm element
  have happly : rangeEquiv finiteMap sourceElement = element :=
    (rangeEquiv finiteMap).apply_symm_apply element
  have hvalue := congrArg Subtype.val happly
  exact hvalue

theorem targetIndex_rangeEquiv
    (finiteMap : Vaughtian.FinitePartialElementaryMap M N)
    (element : Set.range finiteMap.source) :
    targetIndex finiteMap (rangeEquiv finiteMap element) = sourceIndex finiteMap element := by
  unfold targetIndex
  rw [(rangeEquiv finiteMap).symm_apply_apply]

theorem indexMap_comp_rangeEquiv
    (finiteMap : Vaughtian.FinitePartialElementaryMap M N) :
    (L.lhomWithConstantsMap (targetIndex finiteMap)).comp
        (Transport.constantsEquiv L (rangeEquiv finiteMap)).toLHom =
      L.lhomWithConstantsMap (sourceIndex finiteMap) := by
  apply LHom.funext
  · funext arity function
    rcases function with function | parameter
    · rfl
    · cases arity with
      | zero =>
          exact congrArg Sum.inr (targetIndex_rangeEquiv finiteMap parameter)
      | succ arity => exact isEmptyElim parameter
  · funext arity relation
    rcases relation with relation | parameter
    · rfl
    · exact isEmptyElim parameter

theorem realize_rangeEquiv
    (finiteMap : Vaughtian.FinitePartialElementaryMap M N)
    (formula : L[[Set.range finiteMap.source]].Sentence) :
    letI : (constantsOn (Set.range finiteMap.source)).Structure M :=
      constantsOn.structure ((↑) : Set.range finiteMap.source → M)
    letI : (constantsOn (Set.range finiteMap.target)).Structure N :=
      constantsOn.structure ((↑) : Set.range finiteMap.target → N)
    M ⊨ formula ↔
      N ⊨ (Transport.constantsEquiv L (rangeEquiv finiteMap)).toLHom.onSentence
        formula := by
  let sourceValues : Set.range finiteMap.source → M := (↑)
  let targetValues : Set.range finiteMap.target → N := (↑)
  letI : (constantsOn (Set.range finiteMap.source)).Structure M :=
    constantsOn.structure sourceValues
  letI : (constantsOn (Set.range finiteMap.target)).Structure N :=
    constantsOn.structure targetValues
  letI : (constantsOn (Fin finiteMap.arity)).Structure M :=
    constantsOn.structure finiteMap.source
  letI : (constantsOn (Fin finiteMap.arity)).Structure N :=
    constantsOn.structure finiteMap.target
  have hsourceValues : finiteMap.source ∘ sourceIndex finiteMap = sourceValues := by
    funext element
    exact sourceIndex_spec finiteMap element
  have htargetValues : finiteMap.target ∘ targetIndex finiteMap = targetValues := by
    funext element
    exact targetIndex_spec finiteMap element
  have hsourceTransport := realize_lhomWithConstantsMap
    (sourceIndex finiteMap) finiteMap.source formula
  rw [hsourceValues] at hsourceTransport
  let targetFormula :=
    (Transport.constantsEquiv L (rangeEquiv finiteMap)).toLHom.onSentence formula
  have htargetTransport := realize_lhomWithConstantsMap
    (targetIndex finiteMap) finiteMap.target targetFormula
  rw [htargetValues] at htargetTransport
  have hformulaMap :
      (L.lhomWithConstantsMap (targetIndex finiteMap)).onSentence targetFormula =
        (L.lhomWithConstantsMap (sourceIndex finiteMap)).onSentence formula := by
    dsimp only [targetFormula]
    rw [← Transport.comp_onSentence, indexMap_comp_rangeEquiv finiteMap]
  calc
    M ⊨ formula ↔
        M ⊨ (L.lhomWithConstantsMap (sourceIndex finiteMap)).onSentence formula :=
      hsourceTransport.symm
    _ ↔ (L.lhomWithConstantsMap (sourceIndex finiteMap)).onSentence formula ∈
        T.typeOf finiteMap.source :=
      (mem_typeOf_iff_realize_sentence' finiteMap.source _).symm
    _ ↔ (L.lhomWithConstantsMap (sourceIndex finiteMap)).onSentence formula ∈
        T.typeOf finiteMap.target := by rw [finiteMap.type_eq]
    _ ↔ N ⊨ (L.lhomWithConstantsMap (sourceIndex finiteMap)).onSentence formula :=
      mem_typeOf_iff_realize_sentence' finiteMap.target _
    _ ↔ N ⊨ (L.lhomWithConstantsMap (targetIndex finiteMap)).onSentence
        targetFormula := by rw [hformulaMap]
    _ ↔ N ⊨ targetFormula := htargetTransport

noncomputable def parameterEquiv
    (finiteMap : Vaughtian.FinitePartialElementaryMap M N) :
    ParameterEquiv (L := L) (Set.range finiteMap.source) (Set.range finiteMap.target) where
  toEquiv := rangeEquiv finiteMap
  elementary := by
    apply Set.Subset.antisymm
    · rintro targetSentence ⟨sourceSentence, hsourceSentence, rfl⟩
      rw [mem_completeTheory] at hsourceSentence ⊢
      exact (realize_rangeEquiv finiteMap sourceSentence).mp hsourceSentence
    · intro targetSentence htargetSentence
      rw [mem_completeTheory] at htargetSentence
      let languageEquiv := Transport.constantsEquiv L (rangeEquiv finiteMap)
      let sourceSentence := languageEquiv.onSentence.symm targetSentence
      have hsourceSentence : M ⊨ sourceSentence := by
        apply (realize_rangeEquiv finiteMap sourceSentence).mpr
        change N ⊨ languageEquiv.onSentence sourceSentence
        dsimp only [sourceSentence]
        rw [languageEquiv.onSentence.apply_symm_apply]
        exact htargetSentence
      refine ⟨sourceSentence, ?_, ?_⟩
      · exact mem_completeTheory.mpr hsourceSentence
      · exact languageEquiv.onSentence.apply_symm_apply targetSentence

theorem parameterEquiv_realize_iff {A : Set M} {B : Set N}
    (equiv : ParameterEquiv (L := L) A B) (formula : L[[A]].Sentence) :
    letI : (constantsOn A).Structure M := constantsOn.structure ((↑) : A → M)
    letI : (constantsOn B).Structure N := constantsOn.structure ((↑) : B → N)
    M ⊨ formula ↔ N ⊨ equiv.languageEquiv.toLHom.onSentence formula := by
  letI : (constantsOn A).Structure M := constantsOn.structure ((↑) : A → M)
  letI : (constantsOn B).Structure N := constantsOn.structure ((↑) : B → N)
  constructor
  · intro hformula
    have hsource : formula ∈ TheoryOver (L := L) A := mem_completeTheory.mpr hformula
    have himage : equiv.languageEquiv.toLHom.onSentence formula ∈
        equiv.languageEquiv.toLHom.onTheory (TheoryOver (L := L) A) :=
      ⟨formula, hsource, rfl⟩
    rw [equiv.elementary] at himage
    exact mem_completeTheory.mp himage
  · intro hformula
    have htarget : equiv.languageEquiv.toLHom.onSentence formula ∈
        TheoryOver (L := L) B := mem_completeTheory.mpr hformula
    rw [← equiv.elementary, LHom.mem_onTheory] at htarget
    obtain ⟨sourceFormula, hsourceFormula, hmap⟩ := htarget
    have hequal : sourceFormula = formula :=
      equiv.languageEquiv.onSentence.injective hmap
    rw [hequal] at hsourceFormula
    exact mem_completeTheory.mp hsourceFormula

theorem parameterEquiv_typeOf_tuple {A : Set M} {B : Set N}
    (equiv : ParameterEquiv (L := L) A B) {indexType : Type}
    (tuple : indexType → A) :
    T.typeOf (fun index => (tuple index : M)) =
      T.typeOf (fun index => (equiv.toEquiv (tuple index) : N)) := by
  let sourceTuple : indexType → M := fun index => tuple index
  let targetTuple : indexType → N := fun index => equiv.toEquiv (tuple index)
  letI : (constantsOn A).Structure M := constantsOn.structure ((↑) : A → M)
  letI : (constantsOn B).Structure N := constantsOn.structure ((↑) : B → N)
  letI : (constantsOn indexType).Structure M := constantsOn.structure sourceTuple
  letI : (constantsOn indexType).Structure N := constantsOn.structure targetTuple
  have hmap :
      equiv.languageEquiv.toLHom.comp (L.lhomWithConstantsMap tuple) =
        L.lhomWithConstantsMap (fun index => equiv.toEquiv (tuple index)) := by
    apply LHom.funext
    · funext arity function
      rcases function with function | parameter
      · rfl
      · cases arity with
        | zero => rfl
        | succ arity => exact isEmptyElim parameter
    · funext arity relation
      rcases relation with relation | parameter
      · rfl
      · exact isEmptyElim parameter
  apply SetLike.ext
  intro formula
  rw [mem_typeOf_iff_realize_sentence', mem_typeOf_iff_realize_sentence']
  have hsource := realize_lhomWithConstantsMap tuple ((↑) : A → M) formula
  have htarget := realize_lhomWithConstantsMap
    (fun index => equiv.toEquiv (tuple index)) ((↑) : B → N) formula
  calc
    M ⊨ formula ↔ M ⊨ (L.lhomWithConstantsMap tuple).onSentence formula :=
      hsource.symm
    _ ↔ N ⊨ equiv.languageEquiv.toLHom.onSentence
        ((L.lhomWithConstantsMap tuple).onSentence formula) :=
      parameterEquiv_realize_iff equiv _
    _ ↔ N ⊨ (L.lhomWithConstantsMap
        (fun index => equiv.toEquiv (tuple index))).onSentence formula := by
      rw [← Transport.comp_onSentence, hmap]
    _ ↔ N ⊨ formula := htarget

end FiniteMapRange

set_option backward.isDefEq.respectTransparency false in
theorem AlephOneTypeExtension.exists_source_extension
    (extension : AlephOneTypeExtension source)
    (finiteMap : Vaughtian.FinitePartialElementaryMap source source)
    (sourceElement : source) :
    ∃ targetElement : extension.model,
      T.typeOf (Fin.snoc (extension.embedding ∘ finiteMap.source)
        (extension.embedding sourceElement)) =
      T.typeOf (Fin.snoc (extension.embedding ∘ finiteMap.target)
        targetElement) := by
  classical
  let sourceTuple : Fin 1 → source := fun _ => sourceElement
  let sourceType :=
    typeOverOf (L := L) (Set.range finiteMap.source) sourceTuple
  let baseEquiv := FiniteMapRange.parameterEquiv finiteMap
  let request : FiniteTypeRequest source :=
    ⟨finiteMap.arity, finiteMap.target,
      baseEquiv.typeEquiv (Fin 1) sourceType⟩
  let rangeModel := finiteRequestRangeModel extension.expandedModel request
  let targetEquiv := ModelType.parameterEquiv rangeModel
  let combinedEquiv := baseEquiv.trans targetEquiv
  obtain ⟨candidate, hcandidate⟩ := extension.realizes request
  have hcandidateType :
      (TheoryOver (L := L) (Set.range finiteMap.target)).typeOf candidate =
        baseEquiv.typeEquiv (Fin 1) sourceType := by
    exact hcandidate
  have htransportedType :
      typeOverOf (L := L)
          (Set.range (parameterValue (L := L) :
            Set.range finiteMap.target → rangeModel)) candidate =
        combinedEquiv.typeEquiv (Fin 1) sourceType := by
    rw [ParameterEquiv.trans_typeEquiv_apply, ← hcandidateType]
    exact AlephOneTypeExtension.parameterEquiv_typeOf_eq_typeOverOf
      rangeModel candidate |>.symm
  obtain ⟨targetSet, extendedEquiv, hbase, hentry⟩ :=
    combinedEquiv.exists_adjoinTuple sourceTuple candidate htransportedType
  let liftedBase : Fin finiteMap.arity →
      adjoinTuple (Set.range finiteMap.source) sourceTuple := fun index =>
    adjoinTupleBase (Set.range finiteMap.source) sourceTuple
      ⟨finiteMap.source index, Set.mem_range_self index⟩
  let liftedTuple : Fin (finiteMap.arity + 1) →
      adjoinTuple (Set.range finiteMap.source) sourceTuple :=
    Fin.snoc liftedBase
      (adjoinTupleEntry (Set.range finiteMap.source) sourceTuple 0)
  have hcombined (index : Fin finiteMap.arity) :
      AlephOneTypeExtension.rangeModelElement extension request
        ((combinedEquiv.toEquiv
          ⟨finiteMap.source index, Set.mem_range_self index⟩ :
            Set.range (parameterValue (L := L) :
              Set.range finiteMap.target → rangeModel)) : rangeModel) =
        extension.embedding (finiteMap.target index) := by
    calc
      AlephOneTypeExtension.rangeModelElement extension request
          ((combinedEquiv.toEquiv
            ⟨finiteMap.source index, Set.mem_range_self index⟩ :
              Set.range (parameterValue (L := L) :
                Set.range finiteMap.target → rangeModel)) : rangeModel) =
          extension.embedding
            ((baseEquiv.toEquiv
              ⟨finiteMap.source index, Set.mem_range_self index⟩ :
                Set.range finiteMap.target) : source) := by
        exact AlephOneTypeExtension.rangeModel_parameterValue extension request
          (baseEquiv.toEquiv
            ⟨finiteMap.source index, Set.mem_range_self index⟩)
      _ = extension.embedding (finiteMap.target index) := by
        congr 1
        exact FiniteMapRange.rangeEquiv_source_apply finiteMap index
  have hliftedSource :
      (fun index => (liftedTuple index : source)) =
        Fin.snoc finiteMap.source sourceElement := by
    funext index
    refine Fin.lastCases ?_ (fun baseIndex => ?_) index
    · dsimp only [liftedTuple]
      simp only [Fin.snoc_last]
      change sourceTuple 0 = sourceElement
      rfl
    · dsimp only [liftedTuple]
      simp only [Fin.snoc_castSucc]
      dsimp only [liftedBase]
      rfl
  let targetSet' : Set extension.model := targetSet
  have htargetStructure :
      (inferInstance : L.Structure rangeModel) = extension.model.struc :=
    AlephOneTypeExtension.rangeModel_reduct_struc extension request
  let extendedEquiv' : ParameterEquiv (L := L)
      (adjoinTuple (Set.range finiteMap.source) sourceTuple) targetSet' :=
    ParameterEquiv.changeTargetStructure htargetStructure extendedEquiv
  have hliftedTarget :
      (fun index => (extendedEquiv'.toEquiv (liftedTuple index) :
        extension.model)) =
        Fin.snoc (extension.embedding ∘ finiteMap.target)
          (AlephOneTypeExtension.rangeModelElement extension request (candidate 0)) := by
    funext index
    refine Fin.lastCases ?_ (fun baseIndex => ?_) index
    · dsimp only [liftedTuple]
      simp only [Fin.snoc_last]
      calc
        (extendedEquiv'.toEquiv
            (adjoinTupleEntry (Set.range finiteMap.source) sourceTuple 0) :
          extension.model) =
            AlephOneTypeExtension.rangeModelElement extension request
              (extendedEquiv.toEquiv
                (adjoinTupleEntry (Set.range finiteMap.source) sourceTuple 0)) :=
          ParameterEquiv.changeTargetStructure_toEquiv
            htargetStructure extendedEquiv _
        _ = AlephOneTypeExtension.rangeModelElement extension request
            (candidate 0) := congrArg
          (AlephOneTypeExtension.rangeModelElement extension request) (hentry 0)
    · dsimp only [liftedTuple]
      simp only [Fin.snoc_castSucc, Function.comp_apply]
      calc
        (extendedEquiv'.toEquiv
            (liftedBase baseIndex) : extension.model) =
            AlephOneTypeExtension.rangeModelElement extension request
              (extendedEquiv.toEquiv (liftedBase baseIndex)) :=
          ParameterEquiv.changeTargetStructure_toEquiv
            htargetStructure extendedEquiv _
        _ = AlephOneTypeExtension.rangeModelElement extension request
            (combinedEquiv.toEquiv
              ⟨finiteMap.source baseIndex, Set.mem_range_self baseIndex⟩) :=
          congrArg (AlephOneTypeExtension.rangeModelElement extension request)
            (hbase ⟨finiteMap.source baseIndex, Set.mem_range_self baseIndex⟩)
        _ = extension.embedding (finiteMap.target baseIndex) := hcombined baseIndex
  refine ⟨AlephOneTypeExtension.rangeModelElement extension request (candidate 0), ?_⟩
  have htupleType :=
    FiniteMapRange.parameterEquiv_typeOf_tuple extendedEquiv' liftedTuple
  rw [hliftedSource, hliftedTarget] at htupleType
  simpa only [Function.comp_apply, ← Fin.comp_snoc] using
    (Vaughtian.PairExtensionRequest.typeOf_elementaryEmbedding extension.embedding
      (Fin.snoc finiteMap.source sourceElement)).trans htupleType

theorem namedBaseTheory_subset_typeWitnessTheory [Nonempty indexType]
    (types : indexType → TypeOver (L := L) A (Fin 1)) :
    (L[[A]].lhomWithConstants indexType).onTheory (TheoryOver (L := L) A) ⊆
      typeWitnessTheory A types := by
  classical
  intro sentence hsentence
  rw [LHom.mem_onTheory] at hsentence
  obtain ⟨formula, hformula, rfl⟩ := hsentence
  let index : indexType := Classical.choice inferInstance
  apply Set.mem_iUnion.mpr
  refine ⟨index, ?_⟩
  rw [LHom.mem_onTheory]
  refine ⟨(L[[A]].lhomWithConstants (Fin 1)).onSentence formula, ?_, ?_⟩
  · exact (types index).subset ⟨formula, hformula, rfl⟩
  · rw [← Transport.comp_onSentence]
    change ((L[[A]].lhomWithConstantsMap fun _ : Fin 1 => index).comp
        LHom.sumInl).onSentence formula =
      (L[[A]].lhomWithConstants indexType).onSentence formula
    rw [LHom.map_constants_comp_sumInl]

noncomputable def typeWitnessParameterModel [Nonempty indexType]
    (types : indexType → TypeOver (L := L) A (Fin 1))
    (model : Theory.ModelType.{0, 0, 0} (typeWitnessTheory A types)) :
    Theory.ModelType.{0, 0, 0} (TheoryOver (L := L) A) :=
  let namedBaseModel : Theory.ModelType.{0, 0, 0}
      ((L[[A]].lhomWithConstants indexType).onTheory (TheoryOver (L := L) A)) :=
    (model.is_model.mono (namedBaseTheory_subset_typeWitnessTheory A types)).bundled
  namedBaseModel.reduct (L[[A]].lhomWithConstants indexType)

theorem typeWitness_realized [Nonempty indexType]
    (types : indexType → TypeOver (L := L) A (Fin 1))
    (model : Theory.ModelType.{0, 0, 0} (typeWitnessTheory A types))
    (index : indexType) :
    types index ∈ (TheoryOver (L := L) A).realizedTypes
      (typeWitnessParameterModel A types model) (Fin 1) := by
  classical
  let parameterModel := typeWitnessParameterModel A types model
  let original : L[[A]][[indexType]].Structure model := model.struc
  let base : L[[A]].Structure model :=
    @LHom.reduct L[[A]] L[[A]][[indexType]]
      (L[[A]].lhomWithConstants indexType) model original
  let targetValues : indexType → model := fun current =>
    @Structure.funMap L[[A]][[indexType]] model original 0 (Sum.inr current) default
  let targetConstants : (constantsOn indexType).Structure model :=
    constantsOn.structure targetValues
  let tuple : Fin 1 → model := fun _ =>
    @Structure.funMap L[[A]][[indexType]] model original 0 (Sum.inr index) default
  let sourceConstants : (constantsOn (Fin 1)).Structure model :=
    constantsOn.structure tuple
  let sourceStructure : L[[A]][[Fin 1]].Structure model :=
    @sumStructure L[[A]] (constantsOn (Fin 1)) model base sourceConstants
  let generatedTarget : L[[A]][[indexType]].Structure model :=
    @sumStructure L[[A]] (constantsOn indexType) model base targetConstants
  have hgenerated : generatedTarget = original := by
    apply Structure.ext
    · funext n function
      rcases function with function | current
      · rfl
      · cases n with
        | zero =>
            funext arguments
            change targetValues current =
              @Structure.funMap L[[A]][[indexType]] model original 0
                (Sum.inr current) arguments
            rw [Unique.eq_default arguments]
        | succ n => exact isEmptyElim current
    · funext n relation
      rcases relation with relation | current
      · rfl
      · exact isEmptyElim current
  have hsubset : (types index : Set L[[A]][[Fin 1]].Sentence) ⊆
      (TheoryOver (L := L) A).typeOf
        (show Fin 1 → parameterModel from tuple) := by
    intro formula hformula
    have hmapped : (typeWitnessMap A index).onSentence formula ∈
        typeWitnessTheory A types := by
      apply Set.mem_iUnion.mpr
      exact ⟨index, ⟨formula, hformula, rfl⟩⟩
    have htargetOriginal :
        @Sentence.Realize L[[A]][[indexType]] model original
          ((typeWitnessMap A index).onSentence formula) :=
      model.is_model.realize_of_mem _ hmapped
    have htargetGenerated :
        @Sentence.Realize L[[A]][[indexType]] model generatedTarget
          ((typeWitnessMap A index).onSentence formula) := by
      rw [hgenerated]
      exact htargetOriginal
    letI : L[[A]].Structure model := base
    letI : (constantsOn (Fin 1)).Structure model := sourceConstants
    letI : (constantsOn indexType).Structure model := targetConstants
    letI : L[[A]][[Fin 1]].Structure model := sourceStructure
    letI : L[[A]][[indexType]].Structure model := generatedTarget
    letI : (LHom.constantsOnMap fun _ : Fin 1 => index).IsExpansionOn model :=
      constantsOnMap_isExpansionOn (by
        funext coordinate
        fin_cases coordinate
        rfl)
    letI : (typeWitnessMap A index).IsExpansionOn model :=
      LHom.sumMap_isExpansionOn _ _ model
    have hsource : model ⊨ formula :=
      (Transport.realize_onSentence (typeWitnessMap A index) formula).mp
        htargetGenerated
    apply (mem_typeOf_iff_realize_sentence
      (T := TheoryOver (L := L) A)
      (show Fin 1 → parameterModel from tuple) formula).mpr
    exact hsource
  refine ⟨(show Fin 1 → parameterModel from tuple), ?_⟩
  apply SetLike.ext
  intro formula
  constructor
  · intro hformula
    by_contra hnot
    have hnegated : ∼formula ∈ types index :=
      (types index).not_mem_iff formula |>.mpr hnot
    exact Theory.CompleteType.false_of_mem_of_not_mem
      ((TheoryOver (L := L) A).typeOf
        (show Fin 1 → parameterModel from tuple)).isMaximal.1
      hformula (hsubset hnegated)
  · exact fun hformula => hsubset hformula

noncomputable def typeWitnessModelReduct [Nonempty indexType]
    (types : indexType → TypeOver (L := L) A (Fin 1))
    (model : Theory.ModelType.{0, 0, 0} (typeWitnessTheory A types)) :
    Theory.ModelType.{0, 0, 0} T :=
  let parameterModel := typeWitnessParameterModel A types model
  let theoryImageModel : Theory.ModelType.{0, 0, 0}
      ((L.lhomWithConstants A).onTheory T) :=
    (parameterModel.is_model.mono (Rich.theory_image_subset_theoryOver A)).bundled
  theoryImageModel.reduct (L.lhomWithConstants A)

theorem typeWitnessLanguage_card_le
    (hL : L.card ≤ ℵ₀) (hA : #A ≤ ℵ₀) (hindex : #indexType ≤ ℵ₀) :
    L[[A]][[indexType]].card ≤ ℵ₀ := by
  calc
    L[[A]][[indexType]].card = (L.card + #A) + #indexType := by
      simp only [Language.card_withConstants, Cardinal.lift_id]
    _ ≤ (ℵ₀ + ℵ₀) + ℵ₀ := add_le_add (add_le_add hL hA) hindex
    _ = ℵ₀ := by rw [Cardinal.aleph0_add_aleph0, Cardinal.aleph0_add_aleph0]

theorem exists_countable_typeWitnessModel [Nonempty indexType]
    (hL : L.card ≤ ℵ₀) (hA : #A ≤ ℵ₀) (hindex : #indexType ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    (types : indexType → TypeOver (L := L) A (Fin 1)) :
    ∃ model : Theory.ModelType.{0, 0, 0} (typeWitnessTheory A types),
      #model = ℵ₀ := by
  obtain ⟨model⟩ := typeWitnessTheory_isSatisfiable A types
  let reduct := typeWitnessModelReduct A types model
  letI : Infinite model := by
    change Infinite reduct
    exact hInf reduct
  exact Theory.exists_model_card_eq ⟨model, inferInstance⟩ ℵ₀ le_rfl
    (by simpa only [Cardinal.lift_id] using
      typeWitnessLanguage_card_le A hL hA hindex)

/-- A countable elementary extension, presented with names for every element of the source,
that realizes every complete one-type over the source. -/
structure CountableTypeExtension (source : Theory.ModelType.{0, 0, 0} T) where
  parameterModel : Theory.ModelType.{0, 0, 0}
    (TheoryOver (L := L) (Set.univ : Set source))
  parameterModel_card : #parameterModel = ℵ₀
  realizes : ∀ type : TypeOver (L := L) (Set.univ : Set source) (Fin 1),
    type ∈ (TheoryOver (L := L) (Set.univ : Set source)).realizedTypes
      parameterModel (Fin 1)

namespace CountableTypeExtension

noncomputable def model {source : Theory.ModelType.{0, 0, 0} T}
    (extension : CountableTypeExtension source) : Theory.ModelType.{0, 0, 0} T :=
  let theoryImageModel : Theory.ModelType.{0, 0, 0}
      ((L.lhomWithConstants (Set.univ : Set source)).onTheory T) :=
    (extension.parameterModel.is_model.mono
      (Rich.theory_image_subset_theoryOver (Set.univ : Set source))).bundled
  theoryImageModel.reduct (L.lhomWithConstants (Set.univ : Set source))

theorem model_card {source : Theory.ModelType.{0, 0, 0} T}
    (extension : CountableTypeExtension source) : #extension.model = ℵ₀ :=
  extension.parameterModel_card

set_option backward.isDefEq.respectTransparency false in
noncomputable def embedding {source : Theory.ModelType.{0, 0, 0} T}
    (extension : CountableTypeExtension source) : source ↪ₑ[L] extension.model := by
  exact (ModelType.parameterEquiv extension.parameterModel).elementaryEmbeddingOfSourceUniv

end CountableTypeExtension

noncomputable def countableTypeExtension
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    (source : Theory.ModelType.{0, 0, 0} T) [Countable source] :
    CountableTypeExtension source := by
  let A : Set source := Set.univ
  let indexType := TypeOver (L := L) A (Fin 1)
  let types : indexType → TypeOver (L := L) A (Fin 1) := id
  letI : Nonempty indexType :=
    ⟨typeOverOf (L := L) A (fun _ : Fin 1 => Classical.choice inferInstance)⟩
  have hA : #A ≤ ℵ₀ :=
    (Cardinal.mk_subtype_le _).trans (Cardinal.mk_le_aleph0_iff.mpr inferInstance)
  have hindex : #indexType ≤ ℵ₀ := hω source A hA
  let existence := exists_countable_typeWitnessModel A hL hA hindex hInf types
  let expandedModel := Classical.choose existence
  have expandedModel_card : #expandedModel = ℵ₀ := Classical.choose_spec existence
  exact {
    parameterModel := typeWitnessParameterModel A types expandedModel
    parameterModel_card := expandedModel_card
    realizes := fun type => typeWitness_realized A types expandedModel type
  }

/-- A countable model equipped with an elementary embedding of a fixed initial model. -/
structure CountableStageOver (initial : Theory.ModelType.{0, 0, 0} T) where
  model : Theory.ModelType.{0, 0, 0} T
  initialEmbedding : initial ↪ₑ[L] model
  model_card : #model ≤ ℵ₀

namespace CountableStageOver

theorem countable {initial : Theory.ModelType.{0, 0, 0} T}
    (stage : CountableStageOver initial) : Countable stage.model :=
  Cardinal.mk_le_aleph0_iff.mp stage.model_card

noncomputable def advance
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    {initial : Theory.ModelType.{0, 0, 0} T}
    (stage : CountableStageOver initial) : CountableStageOver initial := by
  letI : Countable stage.model := stage.countable
  let extension := countableTypeExtension hω hL hInf stage.model
  exact {
    model := extension.model
    initialEmbedding := extension.embedding.comp stage.initialEmbedding
    model_card := extension.model_card.le
  }

end CountableStageOver

namespace TypeRealizationClosure

variable (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
variable (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
variable (initial : Theory.ModelType.{0, 0, 0} T) [Countable initial]

noncomputable def stages : ℕ → CountableStageOver initial
  | 0 => {
      model := initial
      initialEmbedding := ElementaryEmbedding.refl L initial
      model_card := Cardinal.mk_le_aleph0_iff.mpr inferInstance
    }
  | stage + 1 => (stages stage).advance hω hL hInf

theorem stageCountable (stage : ℕ) : Countable (stages hω hL hInf initial stage).model :=
  (stages hω hL hInf initial stage).countable

noncomputable def stepExtension (stage : ℕ) :
    (stages hω hL hInf initial stage).model ↪ₑ[L]
      (stages hω hL hInf initial (stage + 1)).model := by
  letI : Countable (stages hω hL hInf initial stage).model :=
    stageCountable hω hL hInf initial stage
  exact (countableTypeExtension hω hL hInf
    (stages hω hL hInf initial stage).model).embedding

noncomputable def transition (first last : ℕ) (hfirstLast : first ≤ last) :
    (stages hω hL hInf initial first).model ↪ₑ[L]
      (stages hω hL hInf initial last).model :=
  Nat.leRecOn hfirstLast
    (@fun stage embedding => (stepExtension hω hL hInf initial stage).comp embedding)
    (ElementaryEmbedding.refl L _)

@[simp]
theorem coe_transition (first last : ℕ) (hfirstLast : first ≤ last) :
    (transition hω hL hInf initial first last hfirstLast :
      (stages hω hL hInf initial first).model →
        (stages hω hL hInf initial last).model) =
      Nat.leRecOn hfirstLast
        (@fun stage => (stepExtension hω hL hInf initial stage)) := by
  obtain ⟨offset, rfl⟩ := Nat.exists_eq_add_of_le hfirstLast
  ext element
  induction offset with
  | zero => simp [transition, Nat.leRecOn_self]
  | succ offset ih =>
      rw [Nat.leRecOn_succ le_self_add, transition,
        Nat.leRecOn_succ le_self_add, ← transition,
        ElementaryEmbedding.comp_apply, ih]

abbrev systemMap := DirectedSystem.natLERec
  (fun stage => (stepExtension hω hL hInf initial stage).toEmbedding)

theorem transition_toEmbedding_eq_systemMap
    (first last : ℕ) (hfirstLast : first ≤ last) :
    (transition hω hL hInf initial first last hfirstLast).toEmbedding =
      systemMap hω hL hInf initial first last hfirstLast := by
  ext element
  rw [show (transition hω hL hInf initial first last hfirstLast).toEmbedding element =
      transition hω hL hInf initial first last hfirstLast element from rfl,
    congrFun (coe_transition hω hL hInf initial first last hfirstLast) element,
    DirectedSystem.coe_natLERec]
  rfl

noncomputable def system : Vaughtian.TwoCardinal.ElementarySystem (T := T) ℕ where
  model := fun stage => (stages hω hL hInf initial stage).model
  transition := transition hω hL hInf initial
  map_self := by
    intro stage element
    have htransition := congrArg (fun embedding => embedding element)
      (transition_toEmbedding_eq_systemMap hω hL hInf initial stage stage le_rfl)
    exact htransition.trans
      (DirectedSystem.map_self' (systemMap hω hL hInf initial) element)
  map_map := by
    intro first middle last hfirstMiddle hmiddleLast element
    have hfirst := congrArg (fun embedding => embedding element)
      (transition_toEmbedding_eq_systemMap hω hL hInf initial first middle
        hfirstMiddle)
    have hmiddle := congrArg (fun embedding => embedding
        (transition hω hL hInf initial first middle hfirstMiddle element))
      (transition_toEmbedding_eq_systemMap hω hL hInf initial middle last
        hmiddleLast)
    have hlast := congrArg (fun embedding => embedding element)
      (transition_toEmbedding_eq_systemMap hω hL hInf initial first last
        (hfirstMiddle.trans hmiddleLast))
    calc
      transition hω hL hInf initial middle last hmiddleLast
          (transition hω hL hInf initial first middle hfirstMiddle element) =
          systemMap hω hL hInf initial middle last hmiddleLast
            (transition hω hL hInf initial first middle hfirstMiddle element) := hmiddle
      _ = systemMap hω hL hInf initial middle last hmiddleLast
            (systemMap hω hL hInf initial first middle hfirstMiddle element) :=
        congrArg _ hfirst
      _ = systemMap hω hL hInf initial first last
            (hfirstMiddle.trans hmiddleLast) element :=
        DirectedSystem.map_map' (systemMap hω hL hInf initial)
          hfirstMiddle hmiddleLast element
      _ = transition hω hL hInf initial first last
            (hfirstMiddle.trans hmiddleLast) element := hlast.symm

abbrev Limit := L.DirectLimit
  (fun stage => (stages hω hL hInf initial stage).model)
  (systemMap hω hL hInf initial)

instance limitNonempty : Nonempty (Limit hω hL hInf initial) :=
  ⟨DirectLimit.of L ℕ
    (fun stage => (stages hω hL hInf initial stage).model)
    (systemMap hω hL hInf initial) 0 (Classical.choice inferInstance)⟩

noncomputable def stageEmbedding (stage : ℕ) :
    (stages hω hL hInf initial stage).model ↪ₑ[L]
      Limit hω hL hInf initial :=
  DefinableChain.directLimitElementaryEmbedding
    (systemMap hω hL hInf initial) (transition hω hL hInf initial)
    (transition_toEmbedding_eq_systemMap hω hL hInf initial) stage

noncomputable def model : Theory.ModelType.{0, 0, 0} T where
  Carrier := Limit hω hL hInf initial
  is_model := ((stageEmbedding hω hL hInf initial 0).theory_model_iff T).mp inferInstance

noncomputable def modelEmbedding (stage : ℕ) :
    (stages hω hL hInf initial stage).model ↪ₑ[L] model hω hL hInf initial :=
  stageEmbedding hω hL hInf initial stage

theorem model_countable : Countable (model hω hL hInf initial) := by
  change Countable (Limit hω hL hInf initial)
  letI : ∀ stage, Countable (stages hω hL hInf initial stage).model :=
    fun stage => stageCountable hω hL hInf initial stage
  unfold Limit Language.DirectLimit
  infer_instance

noncomputable def systemLimitModel : Theory.ModelType.{0, 0, 0} T :=
  (system hω hL hInf initial).limitModel

theorem systemLimitModel_countable : Countable (systemLimitModel hω hL hInf initial) := by
  change Countable (system hω hL hInf initial).Limit
  letI : ∀ stage : ℕ, Countable ((system hω hL hInf initial).model stage) :=
    fun stage => stageCountable hω hL hInf initial stage
  exact (system hω hL hInf initial).limit_countable

end TypeRealizationClosure

/-- A model of size at most `ℵ₁` equipped with an elementary embedding of a fixed initial model. -/
structure AlephOneStageOver (initial : Theory.ModelType.{0, 0, 0} T) where
  model : Theory.ModelType.{0, 0, 0} T
  initialEmbedding : initial ↪ₑ[L] model
  model_card : #model ≤ ℵ₁

namespace AlephOneStageOver

noncomputable def advance
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    {initial : Theory.ModelType.{0, 0, 0} T}
    (stage : AlephOneStageOver initial) : AlephOneStageOver initial := by
  let extension := alephOneTypeExtension hω hL hInf stage.model stage.model_card
  exact {
    model := extension.model
    initialEmbedding := extension.embedding.comp stage.initialEmbedding
    model_card := extension.model_card.le
  }

end AlephOneStageOver

namespace AlephOneHomogeneousClosure

variable (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
variable (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
variable (initial : Theory.ModelType.{0, 0, 0} T) (hinitial : #initial ≤ ℵ₁)

noncomputable def stages : ℕ → AlephOneStageOver initial
  | 0 => {
      model := initial
      initialEmbedding := ElementaryEmbedding.refl L initial
      model_card := hinitial
    }
  | stage + 1 => (stages stage).advance hω hL hInf

noncomputable def stepExtension (stage : ℕ) :
    (stages hω hL hInf initial hinitial stage).model ↪ₑ[L]
      (stages hω hL hInf initial hinitial (stage + 1)).model :=
  (alephOneTypeExtension hω hL hInf
    (stages hω hL hInf initial hinitial stage).model
    (stages hω hL hInf initial hinitial stage).model_card).embedding

noncomputable def transition (first last : ℕ) (hfirstLast : first ≤ last) :
    (stages hω hL hInf initial hinitial first).model ↪ₑ[L]
      (stages hω hL hInf initial hinitial last).model :=
  Nat.leRecOn hfirstLast
    (@fun stage embedding => (stepExtension hω hL hInf initial hinitial stage).comp embedding)
    (ElementaryEmbedding.refl L _)

@[simp]
theorem coe_transition (first last : ℕ) (hfirstLast : first ≤ last) :
    (transition hω hL hInf initial hinitial first last hfirstLast :
      (stages hω hL hInf initial hinitial first).model →
        (stages hω hL hInf initial hinitial last).model) =
      Nat.leRecOn hfirstLast
        (@fun stage => (stepExtension hω hL hInf initial hinitial stage)) := by
  obtain ⟨offset, rfl⟩ := Nat.exists_eq_add_of_le hfirstLast
  ext element
  induction offset with
  | zero => simp [transition, Nat.leRecOn_self]
  | succ offset ih =>
      rw [Nat.leRecOn_succ le_self_add, transition,
        Nat.leRecOn_succ le_self_add, ← transition,
        ElementaryEmbedding.comp_apply, ih]

abbrev systemMap := DirectedSystem.natLERec
  (fun stage => (stepExtension hω hL hInf initial hinitial stage).toEmbedding)

theorem transition_toEmbedding_eq_systemMap
    (first last : ℕ) (hfirstLast : first ≤ last) :
    (transition hω hL hInf initial hinitial first last hfirstLast).toEmbedding =
      systemMap hω hL hInf initial hinitial first last hfirstLast := by
  ext element
  rw [show (transition hω hL hInf initial hinitial first last hfirstLast).toEmbedding
        element = transition hω hL hInf initial hinitial first last hfirstLast element from rfl,
    congrFun (coe_transition hω hL hInf initial hinitial first last hfirstLast) element,
    DirectedSystem.coe_natLERec]
  rfl

noncomputable def system : Vaughtian.TwoCardinal.ElementarySystem (T := T) ℕ where
  model := fun stage => (stages hω hL hInf initial hinitial stage).model
  transition := transition hω hL hInf initial hinitial
  map_self := by
    intro stage element
    have htransition := congrArg (fun embedding => embedding element)
      (transition_toEmbedding_eq_systemMap hω hL hInf initial hinitial
        stage stage le_rfl)
    exact htransition.trans
      (DirectedSystem.map_self' (systemMap hω hL hInf initial hinitial) element)
  map_map := by
    intro first middle last hfirstMiddle hmiddleLast element
    have hfirst := congrArg (fun embedding => embedding element)
      (transition_toEmbedding_eq_systemMap hω hL hInf initial hinitial
        first middle hfirstMiddle)
    have hmiddle := congrArg (fun embedding => embedding
        (transition hω hL hInf initial hinitial first middle hfirstMiddle element))
      (transition_toEmbedding_eq_systemMap hω hL hInf initial hinitial
        middle last hmiddleLast)
    have hlast := congrArg (fun embedding => embedding element)
      (transition_toEmbedding_eq_systemMap hω hL hInf initial hinitial
        first last (hfirstMiddle.trans hmiddleLast))
    calc
      transition hω hL hInf initial hinitial middle last hmiddleLast
          (transition hω hL hInf initial hinitial first middle hfirstMiddle element) =
          systemMap hω hL hInf initial hinitial middle last hmiddleLast
            (transition hω hL hInf initial hinitial first middle hfirstMiddle element) := hmiddle
      _ = systemMap hω hL hInf initial hinitial middle last hmiddleLast
            (systemMap hω hL hInf initial hinitial first middle hfirstMiddle element) :=
        congrArg _ hfirst
      _ = systemMap hω hL hInf initial hinitial first last
            (hfirstMiddle.trans hmiddleLast) element :=
        DirectedSystem.map_map' (systemMap hω hL hInf initial hinitial)
          hfirstMiddle hmiddleLast element
      _ = transition hω hL hInf initial hinitial first last
            (hfirstMiddle.trans hmiddleLast) element := hlast.symm

theorem transition_succ (stage : ℕ)
    (element : (stages hω hL hInf initial hinitial stage).model) :
    transition hω hL hInf initial hinitial stage (stage + 1) (Nat.le_succ stage) element =
      stepExtension hω hL hInf initial hinitial stage element := by
  rw [congrFun (coe_transition hω hL hInf initial hinitial
    stage (stage + 1) (Nat.le_succ stage)) element]
  rw [Nat.leRecOn_succ le_rfl, Nat.leRecOn_self]

theorem stage_succ_card (stage : ℕ) :
    #((stages hω hL hInf initial hinitial (stage + 1)).model) = ℵ₁ := by
  exact (alephOneTypeExtension hω hL hInf
    (stages hω hL hInf initial hinitial stage).model
    (stages hω hL hInf initial hinitial stage).model_card).model_card

theorem limit_card_le :
    #((system hω hL hInf initial hinitial).limitModel) ≤ ℵ₁ := by
  change #((system hω hL hInf initial hinitial).Limit) ≤ ℵ₁
  calc
    #((system hω hL hInf initial hinitial).Limit) ≤
        #(Σ stage, (stages hω hL hInf initial hinitial stage).model) :=
      Cardinal.mk_quotient_le
    _ = Cardinal.sum (fun stage =>
        #((stages hω hL hInf initial hinitial stage).model)) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : ℕ => ℵ₁) :=
      Cardinal.sum_le_sum _ _ fun stage =>
        (stages hω hL hInf initial hinitial stage).model_card
    _ = #ℕ * ℵ₁ := Cardinal.sum_const' ℕ ℵ₁
    _ = ℵ₁ := by rw [Cardinal.mk_nat, Cardinal.aleph0_mul_aleph]

theorem limit_card :
    #((system hω hL hInf initial hinitial).limitModel) = ℵ₁ := by
  apply le_antisymm (limit_card_le hω hL hInf initial hinitial)
  calc
    ℵ₁ = #((stages hω hL hInf initial hinitial (0 + 1)).model) :=
      (stage_succ_card hω hL hInf initial hinitial 0).symm
    _ ≤ #((system hω hL hInf initial hinitial).limitModel) :=
      Cardinal.mk_le_of_injective
        ((system hω hL hInf initial hinitial).limitModelEmbedding (0 + 1)).injective

noncomputable def initialEmbedding :
    initial ↪ₑ[L] (system hω hL hInf initial hinitial).limitModel :=
  (system hω hL hInf initial hinitial).limitModelEmbedding 0

theorem successor_source_extension (stage : ℕ)
    (finiteMap : Vaughtian.FinitePartialElementaryMap
      (stages hω hL hInf initial hinitial stage).model
      (stages hω hL hInf initial hinitial stage).model)
    (sourceElement : (stages hω hL hInf initial hinitial stage).model) :
    ∃ targetElement : (stages hω hL hInf initial hinitial (stage + 1)).model,
      T.typeOf (Fin.snoc
        (stepExtension hω hL hInf initial hinitial stage ∘ finiteMap.source)
        (stepExtension hω hL hInf initial hinitial stage sourceElement)) =
      T.typeOf (Fin.snoc
        (stepExtension hω hL hInf initial hinitial stage ∘ finiteMap.target)
        targetElement) :=
  (alephOneTypeExtension hω hL hInf
    (stages hω hL hInf initial hinitial stage).model
    (stages hω hL hInf initial hinitial stage).model_card).exists_source_extension
      finiteMap sourceElement

set_option backward.isDefEq.respectTransparency false in
theorem limit_source_extension
    (finiteMap : Vaughtian.FinitePartialElementaryMap
      (system hω hL hInf initial hinitial).limitModel
      (system hω hL hInf initial hinitial).limitModel)
    (sourceElement : (system hω hL hInf initial hinitial).limitModel) :
    ∃ targetElement : (system hω hL hInf initial hinitial).limitModel,
      T.typeOf (Fin.snoc finiteMap.source sourceElement) =
        T.typeOf (Fin.snoc finiteMap.target targetElement) := by
  let closureSystem := system hω hL hInf initial hinitial
  let combinedTuple :
      Fin finiteMap.arity ⊕ (Fin finiteMap.arity ⊕ Fin 1) → closureSystem.limitModel :=
    Sum.elim finiteMap.source (Sum.elim finiteMap.target (fun _ => sourceElement))
  obtain ⟨stage, stageTuple, hstageTuple⟩ := closureSystem.exists_stage_tuple combinedTuple
  let stageSource : Fin finiteMap.arity → closureSystem.model stage :=
    fun index => stageTuple (Sum.inl index)
  let stageTarget : Fin finiteMap.arity → closureSystem.model stage :=
    fun index => stageTuple (Sum.inr (Sum.inl index))
  let stageElement : closureSystem.model stage := stageTuple (Sum.inr (Sum.inr 0))
  have hsource : finiteMap.source = closureSystem.limitModelEmbedding stage ∘ stageSource := by
    funext index
    exact congrFun hstageTuple (Sum.inl index)
  have htarget : finiteMap.target = closureSystem.limitModelEmbedding stage ∘ stageTarget := by
    funext index
    exact congrFun hstageTuple (Sum.inr (Sum.inl index))
  have helement : sourceElement = closureSystem.limitModelEmbedding stage stageElement :=
    congrFun hstageTuple (Sum.inr (Sum.inr 0))
  let stageMap : Vaughtian.FinitePartialElementaryMap
      (closureSystem.model stage) (closureSystem.model stage) := {
    arity := finiteMap.arity
    source := stageSource
    target := stageTarget
    type_eq := by
      calc
        T.typeOf stageSource =
            T.typeOf (closureSystem.limitModelEmbedding stage ∘ stageSource) :=
          (Vaughtian.PairExtensionRequest.typeOf_elementaryEmbedding
            (closureSystem.limitModelEmbedding stage) stageSource).symm
        _ = T.typeOf finiteMap.source := congrArg T.typeOf hsource.symm
        _ = T.typeOf finiteMap.target := finiteMap.type_eq
        _ = T.typeOf (closureSystem.limitModelEmbedding stage ∘ stageTarget) :=
          congrArg T.typeOf htarget
        _ = T.typeOf stageTarget :=
          Vaughtian.PairExtensionRequest.typeOf_elementaryEmbedding
            (closureSystem.limitModelEmbedding stage) stageTarget
  }
  obtain ⟨stageTargetElement, hstageTargetElement⟩ :=
    successor_source_extension hω hL hInf initial hinitial stage stageMap stageElement
  refine ⟨closureSystem.limitModelEmbedding (stage + 1) stageTargetElement, ?_⟩
  have hsourceCoherence :
      closureSystem.limitModelEmbedding (stage + 1) ∘
          stepExtension hω hL hInf initial hinitial stage ∘ stageSource =
        closureSystem.limitModelEmbedding stage ∘ stageSource := by
    funext index
    dsimp only [Function.comp_apply, closureSystem]
    rw [← transition_succ hω hL hInf initial hinitial stage (stageSource index)]
    exact (system hω hL hInf initial hinitial).limitEmbedding_transition
      (Nat.le_succ stage) (stageSource index)
  have htargetCoherence :
      closureSystem.limitModelEmbedding (stage + 1) ∘
          stepExtension hω hL hInf initial hinitial stage ∘ stageTarget =
        closureSystem.limitModelEmbedding stage ∘ stageTarget := by
    funext index
    dsimp only [Function.comp_apply, closureSystem]
    rw [← transition_succ hω hL hInf initial hinitial stage (stageTarget index)]
    exact (system hω hL hInf initial hinitial).limitEmbedding_transition
      (Nat.le_succ stage) (stageTarget index)
  have helementCoherence :
      closureSystem.limitModelEmbedding (stage + 1)
          (stepExtension hω hL hInf initial hinitial stage stageElement) =
        closureSystem.limitModelEmbedding stage stageElement :=
    by
      rw [← transition_succ hω hL hInf initial hinitial stage stageElement]
      exact closureSystem.limitEmbedding_transition (Nat.le_succ stage) stageElement
  calc
    T.typeOf (Fin.snoc finiteMap.source sourceElement) =
        T.typeOf (Fin.snoc
          (stepExtension hω hL hInf initial hinitial stage ∘ stageSource)
          (stepExtension hω hL hInf initial hinitial stage stageElement)) := by
      rw [hsource, helement]
      rw [← hsourceCoherence, ← helementCoherence, ← Fin.comp_snoc]
      exact Vaughtian.PairExtensionRequest.typeOf_elementaryEmbedding
        (closureSystem.limitModelEmbedding (stage + 1))
        (Fin.snoc
          (stepExtension hω hL hInf initial hinitial stage ∘ stageSource)
          (stepExtension hω hL hInf initial hinitial stage stageElement))
    _ = T.typeOf (Fin.snoc
          (stepExtension hω hL hInf initial hinitial stage ∘ stageTarget)
          stageTargetElement) := hstageTargetElement
    _ = T.typeOf (Fin.snoc finiteMap.target
          (closureSystem.limitModelEmbedding (stage + 1) stageTargetElement)) := by
      rw [htarget]
      rw [← htargetCoherence, ← Fin.comp_snoc]
      exact (Vaughtian.PairExtensionRequest.typeOf_elementaryEmbedding
        (closureSystem.limitModelEmbedding (stage + 1))
        (Fin.snoc
          (stepExtension hω hL hInf initial hinitial stage ∘ stageTarget)
          stageTargetElement)).symm

theorem limit_finitelyHomogeneous :
    Vaughtian.IsFinitelyHomogeneous
      (system hω hL hInf initial hinitial).limitModel := by
  intro finiteMap
  constructor
  · exact limit_source_extension hω hL hInf initial hinitial finiteMap
  · intro targetElement
    let reverseMap : Vaughtian.FinitePartialElementaryMap
        (system hω hL hInf initial hinitial).limitModel
        (system hω hL hInf initial hinitial).limitModel := {
      arity := finiteMap.arity
      source := finiteMap.target
      target := finiteMap.source
      type_eq := finiteMap.type_eq.symm
    }
    obtain ⟨sourceElement, hsourceElement⟩ :=
      limit_source_extension hω hL hInf initial hinitial reverseMap targetElement
    exact ⟨sourceElement, hsourceElement.symm⟩

end AlephOneHomogeneousClosure

end Lachlan

end

end Submission.ModelTheory
