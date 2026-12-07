import Submission.TypeTransport

open Cardinal Set

namespace Submission.ModelTheory

open FirstOrder FirstOrder.Language

universe u v w w' z

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

noncomputable def functionParameterSupport {A : Set M} {β : Type w'} {n : ℕ}
    (f : L[[A]][[β]].Functions n) : List A :=
  match n, f with
  | 0, Sum.inl (Sum.inr a) => [a]
  | 0, _ => []
  | _ + 1, _ => []

noncomputable def termParameterSupport {A : Set M} {β : Type w'} {γ : Type z} :
    L[[A]][[β]].Term γ → List A
  | .var _ => []
  | @Term.func _ _ n f ts =>
      (List.ofFn fun i : Fin n => termParameterSupport (ts i)).flatten ++
        functionParameterSupport f

noncomputable def formulaParameterSupport {A : Set M} {β : Type w'} {γ : Type z} :
    {n : ℕ} → L[[A]][[β]].BoundedFormula γ n → List A
  | _, .falsum => []
  | _, .equal t₁ t₂ => termParameterSupport t₁ ++ termParameterSupport t₂
  | _, @BoundedFormula.rel _ _ _ _ _ ts =>
      (List.ofFn fun i => termParameterSupport (ts i)).flatten
  | _, .imp φ ψ => formulaParameterSupport φ ++ formulaParameterSupport ψ
  | _, .all φ => formulaParameterSupport φ

def parameterSupportLHom (A : Set M) (β : Type w') (support : List A) :
    L[[{a // a ∈ support}]][[β]] →ᴸ L[[A]][[β]] :=
  (L.lhomWithConstantsMap ((↑) : {a // a ∈ support} → A)).addConstants β

noncomputable def shrinkFunction {A : Set M} {β : Type w'} (support : List A)
    {n : ℕ} (f : L[[A]][[β]].Functions n)
    (hf : ∀ ⦃a⦄, a ∈ functionParameterSupport f → a ∈ support) :
    L[[{a // a ∈ support}]][[β]].Functions n :=
  match n, f with
  | 0, Sum.inl (Sum.inl g) => Sum.inl (Sum.inl g)
  | 0, Sum.inl (Sum.inr a) =>
      Sum.inl (Sum.inr ⟨a, hf (by
        change a ∈ [a]
        exact List.mem_cons_self)⟩)
  | 0, Sum.inr b => Sum.inr b
  | _ + 1, Sum.inl (Sum.inl g) => Sum.inl (Sum.inl g)
  | _ + 1, Sum.inl (Sum.inr a) => isEmptyElim a
  | _ + 1, Sum.inr b => isEmptyElim b

omit [L.Structure M] in
theorem parameterSupportLHom_shrinkFunction {A : Set M} {β : Type w'}
    (support : List A) {n : ℕ} (f : L[[A]][[β]].Functions n)
    (hf : ∀ ⦃a⦄, a ∈ functionParameterSupport f → a ∈ support) :
    (parameterSupportLHom (L := L) A β support).onFunction
        (shrinkFunction support f hf) = f := by
  cases n with
  | zero =>
      rcases f with (g | a) | b <;> rfl
  | succ n =>
      rcases f with (g | a) | b
      · rfl
      · exact isEmptyElim a
      · exact isEmptyElim b

noncomputable def shrinkTerm {A : Set M} {β : Type w'} (support : List A)
    {γ : Type z} (t : L[[A]][[β]].Term γ)
    (ht : ∀ ⦃a⦄, a ∈ termParameterSupport t → a ∈ support) :
    L[[{a // a ∈ support}]][[β]].Term γ :=
  match t with
  | .var x => .var x
  | @Term.func _ _ n f ts =>
      .func
        (shrinkFunction support f fun a ha => ht (by
          simp only [termParameterSupport, List.mem_append]
          exact Or.inr ha))
        fun i => shrinkTerm support (ts i) fun a ha => ht (by
          simp only [termParameterSupport, List.mem_append]
          apply Or.inl
          simp only [List.mem_flatten, List.mem_ofFn]
          exact ⟨termParameterSupport (ts i), ⟨i, rfl⟩, ha⟩)

omit [L.Structure M] in
theorem parameterSupportLHom_shrinkTerm {A : Set M} {β : Type w'}
    (support : List A) {γ : Type z} (t : L[[A]][[β]].Term γ)
    (ht : ∀ ⦃a⦄, a ∈ termParameterSupport t → a ∈ support) :
    (parameterSupportLHom (L := L) A β support).onTerm (shrinkTerm support t ht) = t := by
  induction t with
  | var x => rfl
  | @func n f ts ih =>
      simp only [shrinkTerm, LHom.onTerm]
      rw [parameterSupportLHom_shrinkFunction]
      congr
      funext i
      exact ih i _

def shrinkRelation {A : Set M} {β : Type w'} (support : List A) {n : ℕ}
    (r : L[[A]][[β]].Relations n) : L[[{a // a ∈ support}]][[β]].Relations n :=
  match r with
  | Sum.inl (Sum.inl relation) => Sum.inl (Sum.inl relation)
  | Sum.inl (Sum.inr relation) => isEmptyElim relation
  | Sum.inr relation => isEmptyElim relation

omit [L.Structure M] in
theorem parameterSupportLHom_shrinkRelation {A : Set M} {β : Type w'}
    (support : List A) {n : ℕ} (r : L[[A]][[β]].Relations n) :
    (parameterSupportLHom (L := L) A β support).onRelation
        (shrinkRelation support r) = r := by
  rcases r with (relation | parameter) | extraSymbol
  · rfl
  · exact isEmptyElim parameter
  · exact isEmptyElim extraSymbol

noncomputable def shrinkFormula {A : Set M} {β : Type w'} (support : List A)
    {γ : Type z} {n : ℕ} (φ : L[[A]][[β]].BoundedFormula γ n)
    (hφ : ∀ ⦃a⦄, a ∈ formulaParameterSupport φ → a ∈ support) :
    L[[{a // a ∈ support}]][[β]].BoundedFormula γ n :=
  match φ with
  | .falsum => .falsum
  | .equal t₁ t₂ =>
      .equal
        (shrinkTerm support t₁ fun a ha => hφ (by
          simp only [formulaParameterSupport, List.mem_append]
          exact Or.inl ha))
        (shrinkTerm support t₂ fun a ha => hφ (by
          simp only [formulaParameterSupport, List.mem_append]
          exact Or.inr ha))
  | @BoundedFormula.rel _ _ _ _ relation ts =>
      .rel (shrinkRelation support relation)
        fun i => shrinkTerm support (ts i) fun a ha => hφ (by
          simp only [formulaParameterSupport, List.mem_flatten, List.mem_ofFn]
          exact ⟨termParameterSupport (ts i), ⟨i, rfl⟩, ha⟩)
  | .imp ψ θ =>
      .imp
        (shrinkFormula support ψ fun a ha => hφ (by
          simp only [formulaParameterSupport, List.mem_append]
          exact Or.inl ha))
        (shrinkFormula support θ fun a ha => hφ (by
          simp only [formulaParameterSupport, List.mem_append]
          exact Or.inr ha))
  | .all ψ => .all (shrinkFormula support ψ fun a ha => hφ (by
      simpa only [formulaParameterSupport] using ha))

omit [L.Structure M] in
set_option backward.isDefEq.respectTransparency false in
theorem parameterSupportLHom_shrinkFormula {A : Set M} {β : Type w'}
    (support : List A) {γ : Type z} {n : ℕ}
    (φ : L[[A]][[β]].BoundedFormula γ n)
    (hφ : ∀ ⦃a⦄, a ∈ formulaParameterSupport φ → a ∈ support) :
    (parameterSupportLHom (L := L) A β support).onBoundedFormula
        (shrinkFormula support φ hφ) = φ := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
      simp only [shrinkFormula, LHom.onBoundedFormula, Term.bdEqual]
      rw [parameterSupportLHom_shrinkTerm, parameterSupportLHom_shrinkTerm]
  | @rel n arity relation ts =>
      change BoundedFormula.rel
          ((parameterSupportLHom (L := L) A β support).onRelation
            (shrinkRelation support relation))
          (fun i => (parameterSupportLHom (L := L) A β support).onTerm
            (shrinkTerm support (ts i) _)) = BoundedFormula.rel relation ts
      rw [parameterSupportLHom_shrinkRelation]
      congr
      funext i
      exact parameterSupportLHom_shrinkTerm support (ts i) _
  | imp ψ θ ihψ ihθ =>
      change BoundedFormula.imp
          ((parameterSupportLHom (L := L) A β support).onBoundedFormula
            (shrinkFormula support ψ _))
          ((parameterSupportLHom (L := L) A β support).onBoundedFormula
            (shrinkFormula support θ _)) = BoundedFormula.imp ψ θ
      rw [ihψ _, ihθ _]
  | all ψ ih =>
      change BoundedFormula.all
          ((parameterSupportLHom (L := L) A β support).onBoundedFormula
            (shrinkFormula support ψ _)) = BoundedFormula.all ψ
      rw [ih _]

structure SentencePresentation {A : Set M} {β : Type w'}
    (φ : L[[A]][[β]].Sentence) where
  support : List A
  sentence : L[[{a // a ∈ support}]][[β]].Sentence
  map_sentence : (parameterSupportLHom (L := L) A β support).onSentence sentence = φ

noncomputable def sentencePresentation {A : Set M} {β : Type w'}
    (φ : L[[A]][[β]].Sentence) : SentencePresentation φ where
  support := formulaParameterSupport φ
  sentence := shrinkFormula (formulaParameterSupport φ) φ fun _ ha => ha
  map_sentence := parameterSupportLHom_shrinkFormula (formulaParameterSupport φ) φ _

omit [L.Structure M] in
theorem sentencePresentation_support_finite {A : Set M} {β : Type w'}
    (φ : L[[A]][[β]].Sentence) :
    Set.Finite {a : A | a ∈ (sentencePresentation φ).support} :=
  (sentencePresentation φ).support.finite_toSet

omit [L.Structure M] in
theorem sentencePresentation_support_countable {A : Set M} {β : Type w'}
    (φ : L[[A]][[β]].Sentence) :
    Countable {a : A // a ∈ (sentencePresentation φ).support} := by
  exact (sentencePresentation_support_finite φ).to_countable

def sentencePresentationParameterSet {A : Set M} {β : Type w'}
    (φ : L[[A]][[β]].Sentence) : Set M :=
  ((↑) : A → M) '' {a : A | a ∈ (sentencePresentation φ).support}

omit [L.Structure M] in
theorem sentencePresentationParameterSet_subset {A : Set M} {β : Type w'}
    (φ : L[[A]][[β]].Sentence) :
    sentencePresentationParameterSet φ ⊆ A := by
  rintro _ ⟨a, _, rfl⟩
  exact a.2

omit [L.Structure M] in
theorem sentencePresentationParameterSet_finite {A : Set M} {β : Type w'}
    (φ : L[[A]][[β]].Sentence) :
    Set.Finite (sentencePresentationParameterSet φ) :=
  (sentencePresentation_support_finite φ).image ((↑) : A → M)

omit [L.Structure M] in
theorem sentencePresentationParameterSet_countable {A : Set M} {β : Type w'}
    (φ : L[[A]][[β]].Sentence) :
    Countable (sentencePresentationParameterSet φ) :=
  (sentencePresentationParameterSet_finite φ).to_countable

noncomputable def sentencePresentationSupportEquiv {A : Set M} {β : Type w'}
    (φ : L[[A]][[β]].Sentence) :
    {a : A // a ∈ (sentencePresentation φ).support} ≃
      sentencePresentationParameterSet φ :=
  Equiv.Set.image ((↑) : A → M)
    {a : A | a ∈ (sentencePresentation φ).support} Subtype.val_injective

noncomputable def sentencePresentationImageSentence {A : Set M} {β : Type w'}
    (φ : L[[A]][[β]].Sentence) :
    L[[sentencePresentationParameterSet φ]][[β]].Sentence :=
  (Transport.addConstants
    (Transport.constantsEquiv L (sentencePresentationSupportEquiv φ)) β).onSentence
      (sentencePresentation φ).sentence

def parameterInclusionLHom {B A : Set M} (h : B ⊆ A) : L[[B]] →ᴸ L[[A]] :=
  L.lhomWithConstantsMap (Set.inclusion h)

def parameterInclusionVariablesLHom {B A : Set M} (h : B ⊆ A) (β : Type w') :
    L[[B]][[β]] →ᴸ L[[A]][[β]] :=
  (parameterInclusionLHom (L := L) h).addConstants β

omit [L.Structure M] in
theorem parameterInclusionVariablesLHom_comp {C B A : Set M}
    (hCB : C ⊆ B) (hBA : B ⊆ A) (β : Type w') :
    (parameterInclusionVariablesLHom (L := L) hBA β).comp
        (parameterInclusionVariablesLHom (L := L) hCB β) =
      parameterInclusionVariablesLHom (L := L) (hCB.trans hBA) β := by
  apply LHom.funext
  · funext n f
    rcases f with (f | parameter) | extra
    · rfl
    · cases n with
      | zero => apply congrArg Sum.inl; apply congrArg Sum.inr; apply Subtype.ext; rfl
      | succ n => exact isEmptyElim parameter
    · cases n with
      | zero => rfl
      | succ n => exact isEmptyElim extra
  · funext n r
    rcases r with (r | parameter) | extra
    · rfl
    · exact isEmptyElim parameter
    · exact isEmptyElim extra

omit [L.Structure M] in
theorem parameterInclusionVariables_onSentence_comp {C B A : Set M}
    (hCB : C ⊆ B) (hBA : B ⊆ A) (β : Type w')
    (φ : L[[C]][[β]].Sentence) :
    (parameterInclusionVariablesLHom (L := L) hBA β).onSentence
        ((parameterInclusionVariablesLHom (L := L) hCB β).onSentence φ) =
      (parameterInclusionVariablesLHom (L := L) (hCB.trans hBA) β).onSentence φ := by
  change (parameterInclusionVariablesLHom (L := L) hBA β).onBoundedFormula
      ((parameterInclusionVariablesLHom (L := L) hCB β).onBoundedFormula φ) =
    (parameterInclusionVariablesLHom (L := L) (hCB.trans hBA) β).onBoundedFormula φ
  calc
    _ = ((parameterInclusionVariablesLHom (L := L) hBA β).comp
        (parameterInclusionVariablesLHom (L := L) hCB β)).onBoundedFormula φ := by
      rw [LHom.comp_onBoundedFormula]
      rfl
    _ = _ := by rw [parameterInclusionVariablesLHom_comp]

omit [L.Structure M] in
theorem sentencePresentationImageSentence_map {A : Set M} {β : Type w'}
    (φ : L[[A]][[β]].Sentence) :
    (parameterInclusionVariablesLHom
      (sentencePresentationParameterSet_subset φ) β).onSentence
        (sentencePresentationImageSentence φ) = φ := by
  calc
    _ = (parameterSupportLHom A β (sentencePresentation φ).support).onSentence
        (sentencePresentation φ).sentence := by
      let inclusion := parameterInclusionVariablesLHom
        (L := L) (sentencePresentationParameterSet_subset φ) β
      let rename := (Transport.addConstants
        (Transport.constantsEquiv L (sentencePresentationSupportEquiv φ)) β).toLHom
      have hhom : inclusion.comp rename =
          parameterSupportLHom A β (sentencePresentation φ).support := by
        apply LHom.funext
        · funext n f
          rcases f with (f | parameter) | extra
          · rfl
          · cases n with
            | zero => apply congrArg Sum.inl; apply congrArg Sum.inr; apply Subtype.ext; rfl
            | succ n => exact isEmptyElim parameter
          · cases n with
            | zero => rfl
            | succ n => exact isEmptyElim extra
        · funext n r
          rcases r with (r | parameter) | extra
          · rfl
          · exact isEmptyElim parameter
          · exact isEmptyElim extra
      change inclusion.onBoundedFormula (rename.onBoundedFormula
          (sentencePresentation φ).sentence) =
        (parameterSupportLHom A β (sentencePresentation φ).support).onBoundedFormula
          (sentencePresentation φ).sentence
      calc
        _ = (inclusion.comp rename).onBoundedFormula
            (sentencePresentation φ).sentence := by
          rw [LHom.comp_onBoundedFormula]
          rfl
        _ = _ := by rw [hhom]
    _ = φ := (sentencePresentation φ).map_sentence

noncomputable def sentencePresentationImageSentenceTo {B A : Set M} {β : Type w'}
    (φ : L[[A]][[β]].Sentence)
    (h : sentencePresentationParameterSet φ ⊆ B) : L[[B]][[β]].Sentence :=
  (parameterInclusionVariablesLHom (L := L) h β).onSentence
    (sentencePresentationImageSentence φ)

omit [L.Structure M] in
theorem sentencePresentationImageSentenceTo_map {B A : Set M} {β : Type w'}
    (φ : L[[A]][[β]].Sentence)
    (h : sentencePresentationParameterSet φ ⊆ B) (hBA : B ⊆ A) :
    (parameterInclusionVariablesLHom (L := L) hBA β).onSentence
        (sentencePresentationImageSentenceTo φ h) = φ := by
  rw [sentencePresentationImageSentenceTo,
    parameterInclusionVariables_onSentence_comp]
  simpa using sentencePresentationImageSentence_map φ

theorem parameterInclusion_onTheory_subset {B A : Set M} (h : B ⊆ A) :
    (parameterInclusionLHom (L := L) h).onTheory (TheoryOver (L := L) B) ⊆
      TheoryOver (L := L) A := by
  rintro _ ⟨φ, hφ, rfl⟩
  rw [mem_completeTheory] at hφ ⊢
  letI : (parameterInclusionLHom (L := L) h).IsExpansionOn M :=
    L.map_constants_inclusion_isExpansionOn h
  exact (Transport.realize_onSentence (parameterInclusionLHom h) φ).2 hφ

noncomputable def restrictModel {B A : Set M} (h : B ⊆ A)
    (P : Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) A)) :
    Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) B) where
  Carrier := P
  struc := (parameterInclusionLHom (L := L) h).reduct P
  nonempty' := P.nonempty'
  is_model := by
    letI : L[[B]].Structure P := (parameterInclusionLHom (L := L) h).reduct P
    refine ⟨fun φ hφ => ?_⟩
    apply (Transport.realize_onSentence (parameterInclusionLHom h) φ).1
    exact P.is_model.realize_of_mem _ (parameterInclusion_onTheory_subset h
      ⟨φ, hφ, rfl⟩)

@[simp]
theorem restrictModel_carrier {B A : Set M} (h : B ⊆ A)
    (P : Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) A)) :
    (restrictModel h P : Type z) = P :=
  rfl

omit [L.Structure M] in
theorem mem_typeOf_iff_realize_sentence' {T : L.Theory} {P : Type z}
    [L.Structure P] [Nonempty P] [P ⊨ T] {β : Type w'} (tuple : β → P)
    (φ : L[[β]].Sentence) :
    φ ∈ T.typeOf tuple ↔
      @Sentence.Realize L[[β]] P
        (@Language.withConstantsStructure L P _ β (constantsOn.structure tuple)) φ :=
  Theory.CompleteType.mem_typeOf.trans
    (Formula.realize_equivSentence_symm P φ tuple)

omit [L.Structure M] in
theorem realize_parameterInclusionVariables {B A : Set M} (h : B ⊆ A)
    {P : Type z} [L[[A]].Structure P] {β : Type w'} (tuple : β → P)
    (φ : L[[B]][[β]].Sentence) :
    letI : L[[B]].Structure P := (parameterInclusionLHom (L := L) h).reduct P
    letI : (constantsOn β).Structure P := constantsOn.structure tuple
    P ⊨ (parameterInclusionVariablesLHom (L := L) h β).onSentence φ ↔ P ⊨ φ := by
  letI : L[[B]].Structure P := (parameterInclusionLHom (L := L) h).reduct P
  letI : (constantsOn β).Structure P := constantsOn.structure tuple
  letI : (parameterInclusionLHom (L := L) h).IsExpansionOn P := by
    infer_instance
  letI : (parameterInclusionVariablesLHom (L := L) h β).IsExpansionOn P := by
    change ((parameterInclusionLHom (L := L) h).addConstants β).IsExpansionOn P
    infer_instance
  exact Transport.realize_onSentence (parameterInclusionVariablesLHom h β) φ

theorem realize_parameterInclusionVariables_base {B A : Set M} (h : B ⊆ A)
    {β : Type w'} (tuple : β → M) (φ : L[[B]][[β]].Sentence) :
    letI : (constantsOn β).Structure M := constantsOn.structure tuple
    M ⊨ (parameterInclusionVariablesLHom (L := L) h β).onSentence φ ↔ M ⊨ φ := by
  letI : (constantsOn β).Structure M := constantsOn.structure tuple
  letI : (parameterInclusionLHom (L := L) h).IsExpansionOn M :=
    L.map_constants_inclusion_isExpansionOn h
  letI : (parameterInclusionVariablesLHom (L := L) h β).IsExpansionOn M := by
    change ((parameterInclusionLHom (L := L) h).addConstants β).IsExpansionOn M
    infer_instance
  exact Transport.realize_onSentence (parameterInclusionVariablesLHom h β) φ

noncomputable def realizingModel {A : Set M} {β : Type w'}
    (p : TypeOver (L := L) A β) :
    Theory.ModelType.{max u w, v, max (max u w) v w'} (TheoryOver (L := L) A) :=
  Classical.choose (exists_model_realizing p)

noncomputable def realizingTuple {A : Set M} {β : Type w'}
    (p : TypeOver (L := L) A β) : β → realizingModel p :=
  Classical.choose (Classical.choose_spec (exists_model_realizing p))

theorem typeOf_realizingTuple {A : Set M} {β : Type w'}
    (p : TypeOver (L := L) A β) :
    (TheoryOver (L := L) A).typeOf (realizingTuple p) = p :=
  Classical.choose_spec (Classical.choose_spec (exists_model_realizing p))

noncomputable def restrictType {B A : Set M} (h : B ⊆ A) {β : Type w'}
    (p : TypeOver (L := L) A β) : TypeOver (L := L) B β :=
  (TheoryOver (L := L) B).typeOf
    (show β → restrictModel h (realizingModel p) from realizingTuple p)

theorem mem_restrictType_iff {B A : Set M} (h : B ⊆ A) {β : Type w'}
    (p : TypeOver (L := L) A β) (φ : L[[B]][[β]].Sentence) :
    φ ∈ restrictType h p ↔
      (parameterInclusionVariablesLHom (L := L) h β).onSentence φ ∈ p := by
  calc
    φ ∈ restrictType h p ↔
        @Sentence.Realize L[[B]][[β]] (realizingModel p)
          (@Language.withConstantsStructure L[[B]] (realizingModel p)
            (restrictModel h (realizingModel p)).struc β
            (constantsOn.structure (realizingTuple p))) φ := by
      unfold restrictType
      exact mem_typeOf_iff_realize_sentence' _ φ
    _ ↔ @Sentence.Realize L[[A]][[β]] (realizingModel p)
          (@Language.withConstantsStructure L[[A]] (realizingModel p)
            (realizingModel p).struc β (constantsOn.structure (realizingTuple p)))
          ((parameterInclusionVariablesLHom (L := L) h β).onSentence φ) :=
      (realize_parameterInclusionVariables h (realizingTuple p) φ).symm
    _ ↔ (parameterInclusionVariablesLHom (L := L) h β).onSentence φ ∈
        (TheoryOver (L := L) A).typeOf (realizingTuple p) :=
      (mem_typeOf_iff_realize_sentence' (realizingTuple p) _).symm
    _ ↔ (parameterInclusionVariablesLHom (L := L) h β).onSentence φ ∈ p := by
      rw [typeOf_realizingTuple]

theorem sentencePresentationImageSentence_mem_restrictType_iff {A : Set M}
    {β : Type w'} (p : TypeOver (L := L) A β) (φ : L[[A]][[β]].Sentence) :
    sentencePresentationImageSentence φ ∈
        restrictType (sentencePresentationParameterSet_subset φ) p ↔ φ ∈ p := by
  rw [mem_restrictType_iff, sentencePresentationImageSentence_map]

theorem sentencePresentationImageSentenceTo_mem_restrictType_iff {B A : Set M}
    {β : Type w'} (p : TypeOver (L := L) A β) (φ : L[[A]][[β]].Sentence)
    (h : sentencePresentationParameterSet φ ⊆ B) (hBA : B ⊆ A) :
    sentencePresentationImageSentenceTo φ h ∈ restrictType hBA p ↔ φ ∈ p := by
  rw [mem_restrictType_iff, sentencePresentationImageSentenceTo_map]

theorem restrictType_typeOverOf [Nonempty M] {B A : Set M} (h : B ⊆ A)
    {β : Type w'} (tuple : β → M) :
    restrictType h (typeOverOf (L := L) A tuple) = typeOverOf (L := L) B tuple := by
  apply SetLike.ext
  intro φ
  rw [mem_restrictType_iff]
  unfold typeOverOf
  rw [mem_typeOf_iff_realize_sentence', mem_typeOf_iff_realize_sentence']
  exact realize_parameterInclusionVariables_base h tuple φ

end Submission.ModelTheory
