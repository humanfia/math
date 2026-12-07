import Mathlib.ModelTheory.DirectLimit
import Mathlib.ModelTheory.Skolem
import Submission.Indiscernibles

open Cardinal

namespace Submission.ModelTheory

open FirstOrder FirstOrder.Language

universe u v w w'

variable {L : Language.{u, v}}

/-- The elements satisfying a unary formula with a fixed finite parameter tuple. -/
def FormulaSolution (M : Type w) [L.Structure M] {arity : ℕ}
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → M) :=
  {element : M // formula.Realize (Sum.elim (fun _ => element) parameters)}

/-- The cardinality of a parameter-definable unary set. -/
abbrev DefinableSolutionCard (M : Type w) [L.Structure M] {arity : ℕ}
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → M) : Cardinal.{w} :=
  #(FormulaSolution M formula parameters)

/-- Every infinite unary set definable with finitely many parameters has full carrier size. -/
def HasMaximalInfiniteDefinableSets (M : Type w) [L.Structure M] : Prop :=
  ∀ (arity : ℕ) (formula : L.Formula (Fin 1 ⊕ Fin arity))
    (parameters : Fin arity → M),
    Infinite (FormulaSolution M formula parameters) →
      DefinableSolutionCard M formula parameters = #M

/-- A structure isomorphism restricts to an equivalence of corresponding definable sets. -/
def formulaSolutionEquiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (isomorphism : M ≃[L] N) {arity : ℕ}
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → M) :
    FormulaSolution M formula parameters ≃
      FormulaSolution N formula (isomorphism ∘ parameters) where
  toFun element :=
    ⟨isomorphism element.1, by
      rw [show Sum.elim (fun _ : Fin 1 => isomorphism element.1)
          (isomorphism ∘ parameters) =
          isomorphism ∘ Sum.elim (fun _ : Fin 1 => element.1) parameters by
        funext index
        cases index <;> rfl]
      exact (StrongHomClass.realize_formula isomorphism formula).mpr element.2⟩
  invFun element :=
    ⟨isomorphism.symm element.1, by
      have hrealize :=
        (StrongHomClass.realize_formula isomorphism.symm formula).mpr element.2
      rw [show Sum.elim (fun _ : Fin 1 => isomorphism.symm element.1) parameters =
          isomorphism.symm ∘
            Sum.elim (fun _ : Fin 1 => element.1) (isomorphism ∘ parameters) by
        funext index
        cases index <;> simp]
      exact hrealize⟩
  left_inv element := by
    apply Subtype.ext
    simp
  right_inv element := by
    apply Subtype.ext
    simp

/-- Definable solution cardinality is invariant under structure isomorphism. -/
theorem definableSolutionCard_isomorphism {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (isomorphism : M ≃[L] N) {arity : ℕ}
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → M) :
    Cardinal.lift.{w'} (DefinableSolutionCard M formula parameters) =
      Cardinal.lift.{w} (DefinableSolutionCard N formula (isomorphism ∘ parameters)) :=
  Cardinal.lift_mk_eq'.mpr ⟨formulaSolutionEquiv isomorphism formula parameters⟩

namespace DefinableEnlargement

variable {L : Language.{0, 0}} {M : Type} [L.Structure M]

/-- Interpret the original language inside the language with named parameters and witnesses. -/
def baseToWitnessLanguage (indexType : Type) : L →ᴸ L[[M]][[indexType]] :=
  (L[[M]].lhomWithConstants indexType).comp (L.lhomWithConstants M)

/-- The sentence saying that a witness constant satisfies a parameter-definable formula. -/
def solutionSentence {indexType : Type} {arity : ℕ}
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → M)
    (index : indexType) : L[[M]][[indexType]].Sentence :=
  ((baseToWitnessLanguage (L := L) (M := M) indexType).onBoundedFormula formula).subst
    (Sum.elim (fun _ : Fin 1 => (L[[M]].con index).term)
      (fun parameter =>
        (L[[M]].lhomWithConstants indexType).onTerm (L.con (parameters parameter)).term))

omit [L.Structure M] in
theorem realize_solutionSentence {P : Type} [L.Structure P]
    {indexType : Type} {arity : ℕ}
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → M)
    (base : M → P) (witnesses : indexType → P) (index : indexType) :
    letI : (constantsOn M).Structure P := constantsOn.structure base
    letI : L[[M]].Structure P := inferInstance
    letI : (constantsOn indexType).Structure P := constantsOn.structure witnesses
    letI : L[[M]][[indexType]].Structure P := inferInstance
    P ⊨ solutionSentence formula parameters index ↔
      formula.Realize (Sum.elim (fun _ : Fin 1 => witnesses index) (base ∘ parameters)) := by
  letI : (constantsOn M).Structure P := constantsOn.structure base
  letI : L[[M]].Structure P := inferInstance
  letI : (constantsOn indexType).Structure P := constantsOn.structure witnesses
  letI : L[[M]][[indexType]].Structure P := inferInstance
  letI : (baseToWitnessLanguage (L := L) (M := M) indexType).IsExpansionOn P :=
    Transport.isExpansionOn_comp (P := P) (L.lhomWithConstants M)
      (L[[M]].lhomWithConstants indexType) (inferInstance : L.Structure P)
      (inferInstance : L[[M]].Structure P) (inferInstance : L[[M]][[indexType]].Structure P)
      inferInstance inferInstance
  rw [solutionSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst,
    LHom.realize_onBoundedFormula]
  have hassignment :
      (fun freeVariable =>
        Term.realize (default : Empty → P)
          (Sum.elim (fun _ : Fin 1 => (L[[M]].con index).term)
            (fun parameter =>
              (L[[M]].lhomWithConstants indexType).onTerm
                (L.con (parameters parameter)).term) freeVariable)) =
        Sum.elim (fun _ : Fin 1 => witnesses index) (base ∘ parameters) := by
    funext freeVariable
    cases freeVariable with
    | inl _ => rfl
    | inr _ => rfl
  rw [hassignment]
  rfl

/-- The solution requirements for a selected set of witness constants. -/
def solutionTheory {indexType : Type} {arity : ℕ}
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → M)
    (indices : Set indexType) : L[[M]][[indexType]].Theory :=
  solutionSentence formula parameters '' indices

/-- A finite stage of the compactness theory enlarging one definable set. -/
def oneSetStageTheory {arity : ℕ} (formula : L.Formula (Fin 1 ⊕ Fin arity))
    (parameters : Fin arity → M) (κ : Cardinal.{0}) (indices : Finset κ.out) :
    L[[M]][[κ.out]].Theory :=
  (L[[M]].lhomWithConstants κ.out).onTheory (L.elementaryDiagram M) ∪
    solutionTheory formula parameters indices ∪
      L[[M]].distinctConstantsTheory indices

/-- The elementary-diagram theory forcing `κ` distinct solutions of one definable set. -/
def oneSetEnlargementTheory {arity : ℕ} (formula : L.Formula (Fin 1 ⊕ Fin arity))
    (parameters : Fin arity → M) (κ : Cardinal.{0}) : L[[M]][[κ.out]].Theory :=
  ⋃ indices : Finset κ.out, oneSetStageTheory formula parameters κ indices

theorem oneSetStageTheory_mono {arity : ℕ}
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → M)
    (κ : Cardinal.{0}) :
    Monotone (oneSetStageTheory formula parameters κ) := by
  intro source target hsubset
  exact Set.union_subset_union (Set.union_subset_union Set.Subset.rfl
    (Set.image_mono (Finset.coe_subset.mpr hsubset)))
    (L[[M]].distinctConstantsTheory_mono (Finset.coe_subset.mpr hsubset))

theorem oneSetStageTheory_isSatisfiable {arity : ℕ}
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → M)
    (κ : Cardinal.{0}) (indices : Finset κ.out)
    (hInfinite : Infinite (FormulaSolution M formula parameters)) :
    (oneSetStageTheory formula parameters κ indices).IsSatisfiable := by
  classical
  letI : Infinite (FormulaSolution M formula parameters) := hInfinite
  let indexToSolution : indices ↪ FormulaSolution M formula parameters :=
    ((Fintype.equivFin indices).toEmbedding.trans Fin.valEmbedding).trans
      (Infinite.natEmbedding (FormulaSolution M formula parameters))
  let fallback : M :=
    (Infinite.natEmbedding (FormulaSolution M formula parameters) 0).1
  letI : Nonempty M := ⟨fallback⟩
  let witnesses : κ.out → M := fun index =>
    if hindex : index ∈ indices then (indexToSolution ⟨index, hindex⟩).1 else fallback
  have witnesses_of_mem (index : κ.out) (hindex : index ∈ indices) :
      witnesses index = (indexToSolution ⟨index, hindex⟩).1 := by
    simp only [witnesses, dif_pos hindex]
  letI : (constantsOn M).Structure M := constantsOn.structure id
  letI : L[[M]].Structure M := inferInstance
  letI : (constantsOn κ.out).Structure M := constantsOn.structure witnesses
  letI : L[[M]][[κ.out]].Structure M := inferInstance
  have hbase :
      M ⊨ (L[[M]].lhomWithConstants κ.out).onTheory (L.elementaryDiagram M) :=
    (LHom.onTheory_model (L[[M]].lhomWithConstants κ.out)
      (L.elementaryDiagram M)).mpr inferInstance
  have hsolutions : M ⊨ solutionTheory formula parameters (indices : Set κ.out) := by
    rw [Theory.model_iff]
    intro sentence hsentence
    obtain ⟨index, hindex, rfl⟩ := hsentence
    apply (realize_solutionSentence formula parameters id witnesses index).mpr
    rw [witnesses_of_mem index hindex]
    simpa [FormulaSolution, Function.comp_def] using
      (indexToSolution ⟨index, hindex⟩).2
  have hdistinct : M ⊨ L[[M]].distinctConstantsTheory (indices : Set κ.out) := by
    rw [L[[M]].model_distinctConstantsTheory]
    intro left hleft right hright hequal
    change witnesses left = witnesses right at hequal
    rw [witnesses_of_mem left hleft, witnesses_of_mem right hright] at hequal
    have hchosen :
        indexToSolution ⟨left, hleft⟩ = indexToSolution ⟨right, hright⟩ := by
      apply Subtype.ext
      exact hequal
    have hindices : (⟨left, hleft⟩ : indices) = ⟨right, hright⟩ :=
      indexToSolution.injective hchosen
    exact congrArg Subtype.val hindices
  letI : M ⊨ oneSetStageTheory formula parameters κ indices :=
    hbase.union hsolutions |>.union hdistinct
  exact Theory.Model.isSatisfiable M

theorem oneSetEnlargementTheory_isSatisfiable {arity : ℕ}
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → M)
    (κ : Cardinal.{0}) (hInfinite : Infinite (FormulaSolution M formula parameters)) :
    (oneSetEnlargementTheory formula parameters κ).IsSatisfiable := by
  rw [oneSetEnlargementTheory,
    Theory.isSatisfiable_directed_union_iff
      (Monotone.directed_le (oneSetStageTheory_mono formula parameters κ))]
  exact fun indices =>
    oneSetStageTheory_isSatisfiable formula parameters κ indices hInfinite

/-- A sentence asserting that two witness constants have different values. -/
def inequalitySentence {indexType : Type} (left right : indexType) :
    L[[M]][[indexType]].Sentence :=
  ((L[[M]].con left).term.equal (L[[M]].con right).term).not

omit [L.Structure M] in
theorem realize_inequalitySentence {P : Type} [L.Structure P]
    {indexType : Type} (base : M → P) (witnesses : indexType → P)
    (left right : indexType) :
    letI : (constantsOn M).Structure P := constantsOn.structure base
    letI : L[[M]].Structure P := inferInstance
    letI : (constantsOn indexType).Structure P := constantsOn.structure witnesses
    letI : L[[M]][[indexType]].Structure P := inferInstance
    P ⊨ inequalitySentence (L := L) (M := M) left right ↔
      witnesses left ≠ witnesses right := by
  letI : (constantsOn M).Structure P := constantsOn.structure base
  letI : L[[M]].Structure P := inferInstance
  letI : (constantsOn indexType).Structure P := constantsOn.structure witnesses
  letI : L[[M]][[indexType]].Structure P := inferInstance
  change (↑(L[[M]].con left) ≠ (↑(L[[M]].con right) : P)) ↔ _
  change witnesses left ≠ witnesses right ↔ witnesses left ≠ witnesses right
  rfl

/-- A code for an infinite unary set definable over the current structure. -/
structure InfiniteDefinableRequest (L : Language.{0, 0}) (M : Type)
    [L.Structure M] where
  arity : ℕ
  formula : L.Formula (Fin 1 ⊕ Fin arity)
  parameters : Fin arity → M
  infinite : Infinite (FormulaSolution M formula parameters)

abbrev RequestWitnessIndex (L : Language.{0, 0}) (M : Type) [L.Structure M]
    (κ : Cardinal.{0}) := InfiniteDefinableRequest L M × κ.out

def requestSolutionSentence (request : InfiniteDefinableRequest L M) (κ : Cardinal.{0})
    (index : κ.out) : L[[M]][[RequestWitnessIndex L M κ]].Sentence :=
  solutionSentence request.formula request.parameters (request, index)

def simultaneousSolutionTheory (κ : Cardinal.{0}) (indices : Set κ.out) :
    L[[M]][[RequestWitnessIndex L M κ]].Theory :=
  (fun requestIndex : RequestWitnessIndex L M κ =>
    requestSolutionSentence requestIndex.1 κ requestIndex.2) ''
    (Set.univ ×ˢ indices)

def simultaneousDistinctTheory (κ : Cardinal.{0}) (indices : Set κ.out) :
    L[[M]][[RequestWitnessIndex L M κ]].Theory :=
  {sentence | ∃ (request : InfiniteDefinableRequest L M) (left right : κ.out),
      left ∈ indices ∧ right ∈ indices ∧ left ≠ right ∧
        sentence = inequalitySentence (M := M) (request, left) (request, right)}

/-- A finite-index stage of the simultaneous enlargement theory. -/
def simultaneousStageTheory (κ : Cardinal.{0}) (indices : Finset κ.out) :
    L[[M]][[RequestWitnessIndex L M κ]].Theory :=
  (L[[M]].lhomWithConstants (RequestWitnessIndex L M κ)).onTheory
      (L.elementaryDiagram M) ∪
    simultaneousSolutionTheory (L := L) (M := M) κ indices ∪
      simultaneousDistinctTheory (L := L) (M := M) κ indices

/-- The compactness theory simultaneously enlarging every infinite set definable over `M`. -/
def simultaneousEnlargementTheory (κ : Cardinal.{0}) :
    L[[M]][[RequestWitnessIndex L M κ]].Theory :=
  ⋃ indices : Finset κ.out, simultaneousStageTheory (L := L) (M := M) κ indices

theorem simultaneousStageTheory_mono (κ : Cardinal.{0}) :
    Monotone (simultaneousStageTheory (L := L) (M := M) κ) := by
  intro source target hsubset
  apply Set.union_subset_union
  · apply Set.union_subset_union Set.Subset.rfl
    simpa only [simultaneousSolutionTheory] using
      Set.image_mono (Set.prod_mono Set.Subset.rfl (Finset.coe_subset.mpr hsubset))
  · intro sentence hsentence
    obtain ⟨request, left, right, hleft, hright, hne, rfl⟩ := hsentence
    exact ⟨request, left, right, Finset.coe_subset.mpr hsubset hleft,
      Finset.coe_subset.mpr hsubset hright, hne, rfl⟩

theorem simultaneousStageTheory_isSatisfiable [Nonempty M] (κ : Cardinal.{0})
    (indices : Finset κ.out) :
    (simultaneousStageTheory (L := L) (M := M) κ indices).IsSatisfiable := by
  classical
  let requestEmbedding (request : InfiniteDefinableRequest L M) :
      indices ↪ FormulaSolution M request.formula request.parameters :=
    letI : Infinite (FormulaSolution M request.formula request.parameters) := request.infinite
    ((Fintype.equivFin indices).toEmbedding.trans Fin.valEmbedding).trans
      (Infinite.natEmbedding (FormulaSolution M request.formula request.parameters))
  let requestFallback (request : InfiniteDefinableRequest L M) : M :=
    letI : Infinite (FormulaSolution M request.formula request.parameters) := request.infinite
    (Infinite.natEmbedding (FormulaSolution M request.formula request.parameters) 0).1
  let witnesses : RequestWitnessIndex L M κ → M := fun requestIndex =>
    if hindex : requestIndex.2 ∈ indices
    then (requestEmbedding requestIndex.1 ⟨requestIndex.2, hindex⟩).1
    else requestFallback requestIndex.1
  have witnesses_of_mem (request : InfiniteDefinableRequest L M)
      (index : κ.out) (hindex : index ∈ indices) :
      witnesses (request, index) = (requestEmbedding request ⟨index, hindex⟩).1 := by
    simp only [witnesses, dif_pos hindex]
  letI : (constantsOn M).Structure M := constantsOn.structure id
  letI : L[[M]].Structure M := inferInstance
  letI : (constantsOn (RequestWitnessIndex L M κ)).Structure M :=
    constantsOn.structure witnesses
  letI : L[[M]][[RequestWitnessIndex L M κ]].Structure M := inferInstance
  have hbase : M ⊨
      (L[[M]].lhomWithConstants (RequestWitnessIndex L M κ)).onTheory
        (L.elementaryDiagram M) :=
    (LHom.onTheory_model (L[[M]].lhomWithConstants (RequestWitnessIndex L M κ))
      (L.elementaryDiagram M)).mpr inferInstance
  have hsolutions : M ⊨
      simultaneousSolutionTheory (L := L) (M := M) κ (indices : Set κ.out) := by
    rw [Theory.model_iff]
    intro sentence hsentence
    obtain ⟨⟨request, index⟩, ⟨_, hindex⟩, rfl⟩ := hsentence
    apply (realize_solutionSentence request.formula request.parameters id witnesses
      (request, index)).mpr
    rw [witnesses_of_mem request index hindex]
    simpa [FormulaSolution, Function.comp_def] using
      (requestEmbedding request ⟨index, hindex⟩).2
  have hdistinct : M ⊨
      simultaneousDistinctTheory (L := L) (M := M) κ (indices : Set κ.out) := by
    rw [Theory.model_iff]
    intro sentence hsentence
    obtain ⟨request, left, right, hleft, hright, hne, rfl⟩ := hsentence
    apply (realize_inequalitySentence id witnesses (request, left) (request, right)).mpr
    rw [witnesses_of_mem request left hleft, witnesses_of_mem request right hright]
    intro hequal
    have hchosen :
        requestEmbedding request ⟨left, hleft⟩ =
          requestEmbedding request ⟨right, hright⟩ := Subtype.ext hequal
    exact hne (congrArg (fun index : indices => index.1)
      ((requestEmbedding request).injective hchosen))
  letI : M ⊨ simultaneousStageTheory (L := L) (M := M) κ indices :=
    hbase.union hsolutions |>.union hdistinct
  exact Theory.Model.isSatisfiable M

theorem simultaneousEnlargementTheory_isSatisfiable [Nonempty M] (κ : Cardinal.{0}) :
    (simultaneousEnlargementTheory (L := L) (M := M) κ).IsSatisfiable := by
  rw [simultaneousEnlargementTheory,
    Theory.isSatisfiable_directed_union_iff
      (Monotone.directed_le (simultaneousStageTheory_mono (L := L) (M := M) κ))]
  exact simultaneousStageTheory_isSatisfiable (L := L) (M := M) κ

abbrev RequestSyntaxCode (L : Language.{0, 0}) :=
  Σ arity : ℕ, L.Formula (Fin 1 ⊕ Fin arity)

def infiniteDefinableRequestCode (request : InfiniteDefinableRequest L M) :
    RequestSyntaxCode L × List M :=
  (⟨request.arity, request.formula⟩, List.ofFn request.parameters)

theorem infiniteDefinableRequestCode_injective :
    Function.Injective (infiniteDefinableRequestCode (L := L) (M := M)) := by
  rintro ⟨sourceArity, sourceFormula, sourceParameters, sourceInfinite⟩
    ⟨targetArity, targetFormula, targetParameters, targetInfinite⟩ hequal
  have hsyntax :
      (⟨sourceArity, sourceFormula⟩ : RequestSyntaxCode L) =
        ⟨targetArity, targetFormula⟩ := congrArg Prod.fst hequal
  have hparametersList : List.ofFn sourceParameters = List.ofFn targetParameters :=
    congrArg Prod.snd hequal
  cases hsyntax
  have hparameters : sourceParameters = targetParameters := by
    exact List.ofFn_injective hparametersList
  cases hparameters
  rfl

theorem infiniteDefinableRequest_card_le (hL : L.card ≤ ℵ₀) :
    #(InfiniteDefinableRequest L M) ≤ max ℵ₀ #M := by
  letI : Countable L.Symbols := Cardinal.mk_le_aleph0_iff.mp hL
  have hsyntax : #(RequestSyntaxCode L) ≤ ℵ₀ :=
    Cardinal.mk_le_aleph0_iff.mpr inferInstance
  calc
    #(InfiniteDefinableRequest L M) ≤ #(RequestSyntaxCode L × List M) :=
      Cardinal.mk_le_of_injective infiniteDefinableRequestCode_injective
    _ = #(RequestSyntaxCode L) * #(List M) := by simp
    _ ≤ max ℵ₀ #M * max ℵ₀ #M :=
      mul_le_mul' (hsyntax.trans (le_max_left _ _)) (Cardinal.mk_list_le_max M)
    _ = max ℵ₀ #M := Cardinal.mul_eq_self (le_max_left _ _)

theorem simultaneousEnlargementLanguage_card_le (hL : L.card ≤ ℵ₀)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (hM : #M ≤ κ) :
    L[[M]][[RequestWitnessIndex L M κ]].card ≤ κ := by
  have hrequest : #(InfiniteDefinableRequest L M) ≤ κ :=
    (infiniteDefinableRequest_card_le (L := L) (M := M) hL).trans
      (max_le hκ hM)
  calc
    L[[M]][[RequestWitnessIndex L M κ]].card =
        (L.card + #M) + (#(InfiniteDefinableRequest L M) * κ) := by
      simp only [Language.card_withConstants, Cardinal.lift_id, Cardinal.mk_prod,
        Cardinal.mk_out]
    _ ≤ (κ + κ) + (κ * κ) :=
      add_le_add (add_le_add (hL.trans hκ) hM) (mul_le_mul' hrequest le_rfl)
    _ = κ := by rw [Cardinal.add_eq_self hκ, Cardinal.mul_eq_self hκ,
      Cardinal.add_eq_self hκ]

omit [L.Structure M] in
theorem realize_solutionSentence_reduct {P : Type} {indexType : Type}
    [L[[M]][[indexType]].Structure P] {arity : ℕ}
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → M)
    (index : indexType) :
    let parameterStructure : L[[M]].Structure P :=
      (L[[M]].lhomWithConstants indexType).reduct P
    let baseStructure : L.Structure P :=
      @LHom.reduct L L[[M]] (L.lhomWithConstants M) P parameterStructure
    @Sentence.Realize L[[M]][[indexType]] P inferInstance
        (solutionSentence formula parameters index) ↔
      @Formula.Realize L P baseStructure (Fin 1 ⊕ Fin arity) formula
        (Sum.elim (fun _ : Fin 1 =>
          @Structure.funMap L[[M]][[indexType]] P inferInstance 0
            (L[[M]].con index) default)
          (fun parameter =>
            @Structure.funMap L[[M]] P parameterStructure 0
              (L.con (parameters parameter)) default)) := by
  let parameterStructure : L[[M]].Structure P :=
    (L[[M]].lhomWithConstants indexType).reduct P
  let baseStructure : L.Structure P :=
    @LHom.reduct L L[[M]] (L.lhomWithConstants M) P parameterStructure
  letI : L[[M]].Structure P := parameterStructure
  letI : L.Structure P := baseStructure
  letI : (baseToWitnessLanguage (L := L) (M := M) indexType).IsExpansionOn P :=
    Transport.isExpansionOn_comp (P := P) (L.lhomWithConstants M)
      (L[[M]].lhomWithConstants indexType) baseStructure parameterStructure
      (inferInstance : L[[M]][[indexType]].Structure P) inferInstance inferInstance
  rw [solutionSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst,
    LHom.realize_onBoundedFormula]
  have hassignment :
      (fun freeVariable =>
        Term.realize (default : Empty → P)
          (Sum.elim (fun _ : Fin 1 => (L[[M]].con index).term)
            (fun parameter =>
              (L[[M]].lhomWithConstants indexType).onTerm
                (L.con (parameters parameter)).term) freeVariable)) =
        Sum.elim (fun _ : Fin 1 =>
          @Structure.funMap L[[M]][[indexType]] P inferInstance 0
            (L[[M]].con index) default)
          (fun parameter =>
            @Structure.funMap L[[M]] P parameterStructure 0
              (L.con (parameters parameter)) default) := by
    funext freeVariable
    cases freeVariable with
    | inl _ =>
        change Structure.funMap (L[[M]].con index) _ =
          Structure.funMap (L[[M]].con index) default
        congr
        exact Subsingleton.elim _ _
    | inr parameter =>
        change Structure.funMap (L.con (parameters parameter)) _ =
          Structure.funMap (L.con (parameters parameter)) default
        congr
        exact Subsingleton.elim _ _
  rw [hassignment]
  rfl

omit [L.Structure M] in
theorem realize_inequalitySentence_reduct {P : Type} {indexType : Type}
    [L[[M]][[indexType]].Structure P] (left right : indexType) :
    @Sentence.Realize L[[M]][[indexType]] P inferInstance
        (inequalitySentence (L := L) (M := M) left right) ↔
      @Structure.funMap L[[M]][[indexType]] P inferInstance 0
          (L[[M]].con left) default ≠
        @Structure.funMap L[[M]][[indexType]] P inferInstance 0
          (L[[M]].con right) default := by
  simp only [inequalitySentence, Sentence.Realize, Formula.realize_not,
    Formula.realize_equal, Term.realize_constants]
  have hleft : (↑(L[[M]].con left) : P) =
      @Structure.funMap L[[M]][[indexType]] P inferInstance 0
        (L[[M]].con left) default := by
    change Structure.funMap (L[[M]].con left) _ = Structure.funMap (L[[M]].con left) default
    congr
  have hright : (↑(L[[M]].con right) : P) =
      @Structure.funMap L[[M]][[indexType]] P inferInstance 0
        (L[[M]].con right) default := by
    change Structure.funMap (L[[M]].con right) _ = Structure.funMap (L[[M]].con right) default
    congr
  rw [hleft, hright]

theorem elementaryDiagramTheory_subset_simultaneous (κ : Cardinal.{0}) :
    (L[[M]].lhomWithConstants (RequestWitnessIndex L M κ)).onTheory
        (L.elementaryDiagram M) ⊆
      simultaneousEnlargementTheory (L := L) (M := M) κ := by
  intro sentence hsentence
  apply Set.mem_iUnion.mpr
  exact ⟨∅, Or.inl (Or.inl hsentence)⟩

theorem requestSolutionSentence_mem_simultaneous
    (request : InfiniteDefinableRequest L M) (κ : Cardinal.{0}) (index : κ.out) :
    requestSolutionSentence request κ index ∈
      simultaneousEnlargementTheory (L := L) (M := M) κ := by
  apply Set.mem_iUnion.mpr
  refine ⟨{index}, Or.inl (Or.inr ?_)⟩
  exact ⟨(request, index), ⟨Set.mem_univ _, by simp⟩, rfl⟩

theorem requestInequalitySentence_mem_simultaneous
    (request : InfiniteDefinableRequest L M) (κ : Cardinal.{0})
    {left right : κ.out} (hne : left ≠ right) :
    inequalitySentence (M := M) (request, left) (request, right) ∈
      simultaneousEnlargementTheory (L := L) (M := M) κ := by
  classical
  apply Set.mem_iUnion.mpr
  refine ⟨{left, right}, Or.inr ?_⟩
  exact ⟨request, left, right, by simp, by simp, hne, rfl⟩

omit [L.Structure M] in
def expansionParameterValue {P : Type} {indexType : Type}
    [L[[M]][[indexType]].Structure P] (parameter : M) : P :=
  @Structure.funMap L[[M]] P ((L[[M]].lhomWithConstants indexType).reduct P) 0
    (L.con parameter) default

omit [L.Structure M] in
def expansionWitnessValue {P : Type} {indexType : Type}
    [L[[M]][[indexType]].Structure P] (index : indexType) : P :=
  @Structure.funMap L[[M]][[indexType]] P inferInstance 0
    (L[[M]].con index) default

/-- The named source copy and all indexed witnesses that a small elementary submodel must retain. -/
def simultaneousEnlargementSeed (κ : Cardinal.{0}) (P : Type)
    [L[[M]][[RequestWitnessIndex L M κ]].Structure P] : Set P :=
  Set.range (expansionParameterValue (L := L) (M := M) (P := P)
    (indexType := RequestWitnessIndex L M κ)) ∪
    Set.range (expansionWitnessValue (L := L) (M := M) (P := P)
      (indexType := RequestWitnessIndex L M κ))

theorem simultaneousEnlargementSeed_card_le (hL : L.card ≤ ℵ₀)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (hM : #M ≤ κ) (P : Type)
    [L[[M]][[RequestWitnessIndex L M κ]].Structure P] :
    #(simultaneousEnlargementSeed (L := L) (M := M) κ P) ≤ κ := by
  have hrequest : #(InfiniteDefinableRequest L M) ≤ κ :=
    (infiniteDefinableRequest_card_le (L := L) (M := M) hL).trans
      (max_le hκ hM)
  calc
    #(simultaneousEnlargementSeed (L := L) (M := M) κ P) ≤
        #(Set.range (expansionParameterValue (L := L) (M := M) (P := P))) +
          #(Set.range (expansionWitnessValue (L := L) (M := M) (P := P))) :=
      by
        simpa [simultaneousEnlargementSeed] using
          Cardinal.mk_union_le
            (Set.range (expansionParameterValue (L := L) (M := M) (P := P)
              (indexType := RequestWitnessIndex L M κ)))
            (Set.range (expansionWitnessValue (L := L) (M := M) (P := P)
              (indexType := RequestWitnessIndex L M κ)))
    _ ≤ #M + #(RequestWitnessIndex L M κ) :=
      add_le_add Cardinal.mk_range_le Cardinal.mk_range_le
    _ = #M + (#(InfiniteDefinableRequest L M) * κ) := by
      simp only [RequestWitnessIndex, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_out]
    _ ≤ κ + (κ * κ) := add_le_add hM (mul_le_mul' hrequest le_rfl)
    _ = κ := by rw [Cardinal.mul_eq_self hκ, Cardinal.add_eq_self hκ]

def universeRequest [Infinite M] : InfiniteDefinableRequest L M where
  arity := 0
  formula := ⊤
  parameters := Fin.elim0
  infinite := by
    apply Infinite.of_injective (fun element : M =>
      (⟨element, by simp⟩ : FormulaSolution M (⊤ : L.Formula (Fin 1 ⊕ Fin 0))
        Fin.elim0))
    intro left right hequal
    exact congrArg Subtype.val hequal

theorem cardinal_le_of_model_simultaneousEnlargementTheory [Infinite M]
    (κ : Cardinal.{0}) (P : Type) [Nonempty P]
    [L[[M]][[RequestWitnessIndex L M κ]].Structure P]
    [P ⊨ simultaneousEnlargementTheory (L := L) (M := M) κ] :
    κ ≤ #P := by
  let witnessEmbedding : κ.out ↪ P := {
    toFun index := expansionWitnessValue (L := L) (M := M)
      (P := P) (universeRequest (L := L) (M := M), index)
    inj' := by
      intro left right hequal
      by_contra hne
      have hrealize : P ⊨ inequalitySentence (M := M)
          (universeRequest (L := L) (M := M), left)
          (universeRequest (L := L) (M := M), right) :=
        Theory.Model.realize_of_mem
        (inequalitySentence (M := M)
          (universeRequest (L := L) (M := M), left)
          (universeRequest (L := L) (M := M), right))
        (requestInequalitySentence_mem_simultaneous
          (universeRequest (L := L) (M := M)) κ hne)
      have hvalues := (realize_inequalitySentence_reduct
        (L := L) (M := M) (P := P)
        (universeRequest (L := L) (M := M), left)
        (universeRequest (L := L) (M := M), right)).mp hrealize
      exact hvalues hequal
    }
  rw [← Cardinal.mk_out κ]
  exact Cardinal.mk_le_of_injective witnessEmbedding.injective

/-- An exact-size elementary extension enlarging every infinite set definable over the source. -/
structure SimultaneousElementaryExtension {T : L.Theory}
    (source : Theory.ModelType.{0, 0, 0} T) (κ : Cardinal.{0}) where
  target : Theory.ModelType.{0, 0, 0} T
  embedding : source ↪ₑ[L] target
  card_eq : #target = κ
  request_large : ∀ request : InfiniteDefinableRequest L source,
    κ ≤ DefinableSolutionCard target request.formula (embedding ∘ request.parameters)

theorem exists_simultaneousElementaryExtension {T : L.Theory}
    (source : Theory.ModelType.{0, 0, 0} T) (hL : L.card ≤ ℵ₀)
    [Infinite source] {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (hsource : #source ≤ κ) :
    Nonempty (SimultaneousElementaryExtension source κ) := by
  classical
  obtain ⟨Q⟩ := simultaneousEnlargementTheory_isSatisfiable
    (L := L) (M := source) κ
  let seed := simultaneousEnlargementSeed (L := L) (M := source) κ Q
  have hseed : #seed ≤ κ :=
    simultaneousEnlargementSeed_card_le (L := L) (M := source)
      hL hκ hsource Q
  have hlanguage :
      L[[source]][[RequestWitnessIndex L source κ]].card ≤ κ :=
    simultaneousEnlargementLanguage_card_le (L := L) (M := source)
      hL hκ hsource
  have hQ : κ ≤ #Q := cardinal_le_of_model_simultaneousEnlargementTheory
    (L := L) (M := source) κ Q
  obtain ⟨S, hseedS, hScard⟩ :=
    exists_elementarySubstructure_card_eq
      L[[source]][[RequestWitnessIndex L source κ]] seed κ hκ
        (by simpa using hseed) (by simpa using hlanguage) (by simpa using hQ)
  let expandedSubmodel : Theory.ModelType.{0, 0, 0}
      (simultaneousEnlargementTheory (L := L) (M := source) κ) :=
    Theory.ModelType.of _ S
  let baseImageModel : Theory.ModelType.{0, 0, 0}
      ((L[[source]].lhomWithConstants (RequestWitnessIndex L source κ)).onTheory
        (L.elementaryDiagram source)) :=
    (expandedSubmodel.is_model.mono
      (elementaryDiagramTheory_subset_simultaneous (L := L) (M := source) κ)).bundled
  let parameterModel : Theory.ModelType.{0, 0, 0} (L.elementaryDiagram source) :=
    baseImageModel.reduct (L[[source]].lhomWithConstants (RequestWitnessIndex L source κ))
  let originalStructure : L.Structure parameterModel :=
    (L.lhomWithConstants source).reduct parameterModel
  letI : L.Structure parameterModel := originalStructure
  let elementaryEmbedding : source ↪ₑ[L] parameterModel :=
    ElementaryEmbedding.ofModelsElementaryDiagram L source parameterModel
  let target : Theory.ModelType.{0, 0, 0} T := {
    Carrier := parameterModel
    struc := originalStructure
    nonempty' := inferInstance
    is_model := (elementaryEmbedding.theory_model_iff T).mp source.is_model
  }
  have htargetCard : #target = κ := by
    set_option backward.isDefEq.respectTransparency false in
      simpa [target, parameterModel, baseImageModel, expandedSubmodel] using hScard
  have elementaryEmbedding_apply (parameter : source) :
      elementaryEmbedding parameter =
        expansionParameterValue (L := L) (M := source) (P := S)
          (indexType := RequestWitnessIndex L source κ) parameter := by
    change @Structure.funMap L[[source]] parameterModel parameterModel.struc 0
        (L.con parameter) _ =
      @Structure.funMap L[[source]] S
        ((L[[source]].lhomWithConstants (RequestWitnessIndex L source κ)).reduct S) 0
        (L.con parameter) default
    dsimp [parameterModel, baseImageModel, expandedSubmodel, elementaryEmbedding,
      expansionParameterValue]
    congr
  have hrequestLarge (request : InfiniteDefinableRequest L source) :
      κ ≤ DefinableSolutionCard target request.formula
        (elementaryEmbedding ∘ request.parameters) := by
    let solutionEmbedding : κ.out ↪
        FormulaSolution target request.formula
          (elementaryEmbedding ∘ request.parameters) := {
      toFun := fun index =>
        ⟨expansionWitnessValue (L := L) (M := source) (P := S)
            (request, index), by
          have hsentence : S ⊨ requestSolutionSentence request κ index :=
            Theory.Model.realize_of_mem (requestSolutionSentence request κ index)
              (requestSolutionSentence_mem_simultaneous request κ index)
          have hsolution := (realize_solutionSentence_reduct
            (L := L) (M := source) (P := S) request.formula request.parameters
            (request, index)).mp hsentence
          change @Formula.Realize L S
            (@LHom.reduct L L[[source]] (L.lhomWithConstants source) S
              ((L[[source]].lhomWithConstants (RequestWitnessIndex L source κ)).reduct S))
            (Fin 1 ⊕ Fin request.arity) request.formula
            (Sum.elim (fun _ : Fin 1 =>
              expansionWitnessValue (L := L) (M := source) (P := S)
                (request, index))
              (elementaryEmbedding ∘ request.parameters))
          convert hsolution using 1
          funext freeVariable
          cases freeVariable with
          | inl _ => rfl
          | inr parameter =>
              exact elementaryEmbedding_apply (request.parameters parameter)⟩
      inj' := by
        intro left right hequal
        by_contra hne
        have hsentence : S ⊨ inequalitySentence (M := source)
            (request, left) (request, right) :=
          Theory.Model.realize_of_mem
            (inequalitySentence (M := source) (request, left) (request, right))
            (requestInequalitySentence_mem_simultaneous request κ hne)
        have hvalues := (realize_inequalitySentence_reduct
          (L := L) (M := source) (P := S) (request, left) (request, right)).mp
            hsentence
        exact hvalues (congrArg Subtype.val hequal)
      }
    rw [← Cardinal.mk_out κ]
    exact Cardinal.mk_le_of_injective solutionEmbedding.injective
  exact ⟨⟨target, elementaryEmbedding, htargetCard, hrequestLarge⟩⟩

/-- The one-formula specialization of simultaneous definable-set enlargement. -/
structure OneSetElementaryExtension {T : L.Theory}
    (source : Theory.ModelType.{0, 0, 0} T) {arity : ℕ}
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → source)
    (κ : Cardinal.{0}) where
  target : Theory.ModelType.{0, 0, 0} T
  embedding : source ↪ₑ[L] target
  card_eq : #target = κ
  solution_large : κ ≤
    DefinableSolutionCard target formula (embedding ∘ parameters)

theorem exists_oneSetElementaryExtension {T : L.Theory}
    (source : Theory.ModelType.{0, 0, 0} T) (hL : L.card ≤ ℵ₀)
    [Infinite source] {arity : ℕ} (formula : L.Formula (Fin 1 ⊕ Fin arity))
    (parameters : Fin arity → source)
    (hInfinite : Infinite (FormulaSolution source formula parameters))
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (hsource : #source ≤ κ) :
    Nonempty (OneSetElementaryExtension source formula parameters κ) := by
  obtain ⟨extension⟩ := exists_simultaneousElementaryExtension source hL hκ hsource
  let request : InfiniteDefinableRequest L source :=
    ⟨arity, formula, parameters, hInfinite⟩
  exact ⟨⟨extension.target, extension.embedding, extension.card_eq,
    extension.request_large request⟩⟩

theorem SimultaneousElementaryExtension.card_le {T : L.Theory}
    {source : Theory.ModelType.{0, 0, 0} T} {κ : Cardinal.{0}}
    (extension : SimultaneousElementaryExtension source κ) :
    #extension.target ≤ κ := extension.card_eq.le

end DefinableEnlargement

end Submission.ModelTheory
