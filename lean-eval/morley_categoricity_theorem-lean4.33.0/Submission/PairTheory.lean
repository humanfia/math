import Submission.VaughtianPairs

open Cardinal

namespace Submission.ModelTheory

open FirstOrder FirstOrder.Language

namespace Vaughtian

noncomputable section

variable {L : Language.{0, 0}}

def predicateGuards (arity : ℕ) : (PairLanguage L).BoundedFormula Empty arity :=
  BoundedFormula.iInf fun index : Fin arity =>
    (predicateRelation (L := L)).boundedFormula₁ (.var (Sum.inr index))

def ambientWitnessExists (arity : ℕ) (formula : L.BoundedFormula Empty (arity + 1)) :
    (PairLanguage L).BoundedFormula Empty arity :=
  (LHom.sumInl.onBoundedFormula formula).ex

def pairTarskiVaughtBody (arity : ℕ) (formula : L.BoundedFormula Empty (arity + 1)) :
    (PairLanguage L).BoundedFormula Empty arity :=
  ((predicateGuards arity) ⊓ (ambientWitnessExists arity formula)).imp
    (pairWitnessExists arity formula)

def pairTarskiVaughtSentence (arity : ℕ)
    (formula : L.BoundedFormula Empty (arity + 1)) : (PairLanguage L).Sentence :=
  (pairTarskiVaughtBody arity formula).alls

theorem realize_predicateGuards {M : Type} [L.Structure M] (predicate : Set M)
    (arity : ℕ) (parameters : Fin arity → M) :
    letI : (PairLanguage L).Structure M := pairStructure M predicate
    (predicateGuards (L := L) arity).Realize default parameters ↔
      ∀ index, parameters index ∈ predicate := by
  letI : (PairLanguage L).Structure M := pairStructure M predicate
  rw [predicateGuards, BoundedFormula.realize_iInf]
  apply forall_congr'
  intro index
  rw [BoundedFormula.realize_rel₁]
  simp only [Term.realize_var, Sum.elim_inr]
  rfl

theorem pairExpansion_realize_tarskiVaught {T : L.Theory} (pair : VaughtianPair T)
    (arity : ℕ) (formula : L.BoundedFormula Empty (arity + 1)) :
    letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
    pair.large ⊨ pairTarskiVaughtSentence arity formula := by
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  rw [pairTarskiVaughtSentence, Sentence.Realize, BoundedFormula.realize_alls]
  intro parameters
  rw [pairTarskiVaughtBody, BoundedFormula.realize_imp, BoundedFormula.realize_inf]
  rintro ⟨hparameters, hambient⟩
  rw [ambientWitnessExists, BoundedFormula.realize_ex] at hambient
  simp only [LHom.realize_onBoundedFormula] at hambient
  obtain ⟨witness, hwitness⟩ := hambient
  rw [realize_pairWitnessExists]
  exact exists_pairPredicate_witness pair arity formula parameters witness
    ((realize_predicateGuards (pairPredicateSet pair) arity parameters).mp hparameters)
    hwitness

def pairTarskiVaughtTheory : (PairLanguage L).Theory :=
  Set.range fun request : Σ arity, L.BoundedFormula Empty (arity + 1) =>
    pairTarskiVaughtSentence request.1 request.2

def PairTheory (T : L.Theory) : (PairLanguage L).Theory :=
  LHom.sumInl.onTheory T ∪ pairTarskiVaughtTheory

theorem pairExpansion_models_pairTheory {T : L.Theory} (pair : VaughtianPair T) :
    letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
    pair.large ⊨ PairTheory T := by
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  rw [Theory.model_iff]
  intro sentence hsentence
  rcases hsentence with hbase | hscheme
  · have hmodel : pair.large ⊨ LHom.sumInl.onTheory T :=
      (LHom.onTheory_model (LHom.sumInl : L →ᴸ PairLanguage L) T).2
        pair.large.is_model
    exact Theory.realize_sentence_of_mem (LHom.sumInl.onTheory T) hbase
  · obtain ⟨request, rfl⟩ := hscheme
    exact pairExpansion_realize_tarskiVaught pair request.1 request.2

def abstractPredicateSet (M : Type) [(PairLanguage L).Structure M] : Set M :=
  {element | Structure.RelMap (predicateRelation (L := L)) ![element]}

theorem realize_abstractPredicateGuards {M : Type} [(PairLanguage L).Structure M]
    (arity : ℕ) (parameters : Fin arity → M) :
    (predicateGuards (L := L) arity).Realize default parameters ↔
      ∀ index, parameters index ∈ abstractPredicateSet (L := L) M := by
  rw [predicateGuards, BoundedFormula.realize_iInf]
  apply forall_congr'
  intro index
  rw [BoundedFormula.realize_rel₁]
  simp only [Term.realize_var, Sum.elim_inr]
  rfl

theorem model_pairTheory_realize_tarskiVaught {T : L.Theory}
    {M : Type} [(PairLanguage L).Structure M] [M ⊨ PairTheory T]
    (arity : ℕ) (formula : L.BoundedFormula Empty (arity + 1)) :
    M ⊨ pairTarskiVaughtSentence arity formula := by
  exact Theory.realize_sentence_of_mem (PairTheory T)
    (Set.mem_union_right _ ⟨⟨arity, formula⟩, rfl⟩)

theorem model_pairTheory_exists_predicate_witness {T : L.Theory}
    {M : Type} [(PairLanguage L).Structure M] [M ⊨ PairTheory T]
    (arity : ℕ) (formula : L.BoundedFormula Empty (arity + 1))
    (parameters : Fin arity → M) (witness : M)
    (hparameters : ∀ index, parameters index ∈ abstractPredicateSet (L := L) M)
    (hrealize :
      letI : L.Structure M := (LHom.sumInl : L →ᴸ PairLanguage L).reduct M
      formula.Realize default (Fin.snoc parameters witness)) :
    ∃ predicateWitness : M,
      letI : L.Structure M := (LHom.sumInl : L →ᴸ PairLanguage L).reduct M
      formula.Realize default (Fin.snoc parameters predicateWitness) ∧
        predicateWitness ∈ abstractPredicateSet (L := L) M := by
  letI : L.Structure M := (LHom.sumInl : L →ᴸ PairLanguage L).reduct M
  have hscheme := model_pairTheory_realize_tarskiVaught
    (T := T) (M := M) arity formula
  rw [pairTarskiVaughtSentence, Sentence.Realize,
    BoundedFormula.realize_alls] at hscheme
  have hbody := hscheme parameters
  rw [pairTarskiVaughtBody, BoundedFormula.realize_imp] at hbody
  have hguarded :
      (predicateGuards (L := L) arity ⊓ ambientWitnessExists arity formula).Realize
        default parameters := by
    rw [BoundedFormula.realize_inf]
    refine ⟨(realize_abstractPredicateGuards arity parameters).mpr hparameters, ?_⟩
    rw [ambientWitnessExists, BoundedFormula.realize_ex]
    exact ⟨witness,
      (LHom.realize_onBoundedFormula
        (LHom.sumInl : L →ᴸ PairLanguage L) formula).mpr hrealize⟩
  have hexists := hbody hguarded
  rw [pairWitnessExists, BoundedFormula.realize_ex] at hexists
  obtain ⟨predicateWitness, hwitness⟩ := hexists
  rw [pairWitnessBody, BoundedFormula.realize_inf] at hwitness
  refine ⟨predicateWitness,
    (LHom.realize_onBoundedFormula
      (LHom.sumInl : L →ᴸ PairLanguage L) formula).mp hwitness.1, ?_⟩
  rw [BoundedFormula.realize_rel₁] at hwitness
  simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_last] at hwitness
  exact hwitness.2

def functionWitnessFormula {arity : ℕ} (function : L.Functions arity) :
    L.BoundedFormula Empty (arity + 1) :=
  (Term.func function (fun index => Term.var (Sum.inr index.castSucc))).bdEqual
    (Term.var (Sum.inr (Fin.last arity)))

theorem realize_functionWitnessFormula {M : Type} [L.Structure M]
    {arity : ℕ} (function : L.Functions arity) (parameters : Fin arity → M)
    (witness : M) :
    (functionWitnessFormula function).Realize default (Fin.snoc parameters witness) ↔
      Structure.funMap function parameters = witness := by
  rw [functionWitnessFormula, BoundedFormula.realize_bdEqual]
  simp only [Term.realize_func, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc,
    Fin.snoc_last]

def abstractPredicateSubstructure {T : L.Theory}
    (M : Type) [(PairLanguage L).Structure M] [M ⊨ PairTheory T] :
    letI : L.Structure M := (LHom.sumInl : L →ᴸ PairLanguage L).reduct M
    L.Substructure M := by
  letI : L.Structure M := (LHom.sumInl : L →ᴸ PairLanguage L).reduct M
  exact
    { carrier := abstractPredicateSet (L := L) M
      fun_mem := by
        intro arity function tuple htuple
        obtain ⟨predicateWitness, hwitness, hpredicateWitness⟩ :=
          model_pairTheory_exists_predicate_witness (T := T) arity
            (functionWitnessFormula function) tuple (Structure.funMap function tuple)
            htuple ((realize_functionWitnessFormula function tuple _).mpr rfl)
        exact (realize_functionWitnessFormula function tuple predicateWitness).mp hwitness ▸
          hpredicateWitness }

@[simp]
theorem mem_abstractPredicateSubstructure {T : L.Theory}
    (M : Type) [(PairLanguage L).Structure M] [M ⊨ PairTheory T] (element : M) :
    letI : L.Structure M := (LHom.sumInl : L →ᴸ PairLanguage L).reduct M
    element ∈ abstractPredicateSubstructure (T := T) M ↔
      element ∈ abstractPredicateSet (L := L) M := by
  rfl

theorem abstractPredicateSubstructure_isElementary {T : L.Theory}
    (M : Type) [(PairLanguage L).Structure M] [M ⊨ PairTheory T] :
    letI : L.Structure M := (LHom.sumInl : L →ᴸ PairLanguage L).reduct M
    (abstractPredicateSubstructure (T := T) M).IsElementary := by
  letI : L.Structure M := (LHom.sumInl : L →ᴸ PairLanguage L).reduct M
  apply (abstractPredicateSubstructure (T := T) M).isElementary_of_exists
  intro arity formula parameters witness hrealize
  let ambientParameters : Fin arity → M := fun index => (parameters index).1
  obtain ⟨predicateWitness, hwitness, hpredicateWitness⟩ :=
    model_pairTheory_exists_predicate_witness (T := T) arity formula
      ambientParameters witness
      (fun index => (mem_abstractPredicateSubstructure (T := T) M
        (parameters index).1).mp (parameters index).2) hrealize
  exact ⟨⟨predicateWitness, hpredicateWitness⟩, hwitness⟩

def abstractPredicateElementarySubstructure {T : L.Theory}
    (M : Type) [(PairLanguage L).Structure M] [M ⊨ PairTheory T] :
    letI : L.Structure M := (LHom.sumInl : L →ᴸ PairLanguage L).reduct M
    L.ElementarySubstructure M := by
  letI : L.Structure M := (LHom.sumInl : L →ᴸ PairLanguage L).reduct M
  exact ⟨abstractPredicateSubstructure (T := T) M,
    abstractPredicateSubstructure_isElementary (T := T) M⟩

theorem pairTheory_reduct_models {T : L.Theory}
    (M : Type) [(PairLanguage L).Structure M] [M ⊨ PairTheory T] :
    letI : L.Structure M := (LHom.sumInl : L →ᴸ PairLanguage L).reduct M
    M ⊨ T := by
  letI : L.Structure M := (LHom.sumInl : L →ᴸ PairLanguage L).reduct M
  apply (LHom.onTheory_model (LHom.sumInl : L →ᴸ PairLanguage L) T).mp
  exact ⟨fun sentence hsentence =>
    Theory.realize_sentence_of_mem (PairTheory T) (Set.mem_union_left _ hsentence)⟩

/-- The formula saying that every distinguished solution belongs to the pair predicate. -/
def distinguishedNoNewFormula {arity : ℕ}
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) :
    (PairLanguage L).Formula (Fin arity) :=
  (((LHom.sumInl : L →ᴸ PairLanguage L).onBoundedFormula
      (BoundedFormula.relabel
        (fun freeVariable : Fin 1 ⊕ Fin arity =>
          Sum.elim (fun _ => Sum.inr 0) Sum.inl freeVariable) formula)).imp
    ((predicateRelation (L := L)).boundedFormula₁
      (.var (Sum.inr (0 : Fin 1))))).all

theorem realize_distinguishedNoNewFormula {M : Type} [(PairLanguage L).Structure M]
    {arity : ℕ} (formula : L.Formula (Fin 1 ⊕ Fin arity))
    (parameters : Fin arity → M) :
    letI : L.Structure M := (LHom.sumInl : L →ᴸ PairLanguage L).reduct M
    (distinguishedNoNewFormula formula).Realize parameters ↔
      ∀ element : M,
        formula.Realize (Sum.elim (fun _ : Fin 1 => element) parameters) →
          element ∈ abstractPredicateSet (L := L) M := by
  letI : L.Structure M := (LHom.sumInl : L →ᴸ PairLanguage L).reduct M
  rw [distinguishedNoNewFormula, Formula.Realize, BoundedFormula.realize_all]
  apply forall_congr'
  intro element
  rw [BoundedFormula.realize_imp, LHom.realize_onBoundedFormula,
    BoundedFormula.realize_relabel, BoundedFormula.realize_rel₁]
  simp only [Term.realize_var, Sum.elim_inr]
  have hfree :
      (Sum.elim parameters (Fin.snoc (default : Fin 0 → M) element ∘ Fin.castAdd 0) ∘
        fun freeVariable : Fin 1 ⊕ Fin arity =>
          Sum.elim (fun _ => Sum.inr 0) Sum.inl freeVariable) =
        Sum.elim (fun _ : Fin 1 => element) parameters := by
    funext freeVariable
    cases freeVariable with
    | inl index =>
        rw [show index = 0 from Subsingleton.elim _ _]
        change Fin.snoc (n := 0) (α := fun _ => M)
          (default : Fin 0 → M) element (0 : Fin 1) = element
        simpa using
          (@Fin.snoc_last 0 (fun _ => M) element (default : Fin 0 → M))
    | inr index => rfl
  have hbound : Fin.snoc (default : Fin 0 → M) element ∘ Fin.natAdd 1 =
      (default : Fin 0 → M) := by
    funext index
    exact Fin.elim0 index
  rw [hfree, hbound]
  have hlast : Fin.snoc (n := 0) (α := fun _ => M)
      (default : Fin 0 → M) element (0 : Fin 1) = element := by
    simpa using
      (@Fin.snoc_last 0 (fun _ => M) element (default : Fin 0 → M))
  rw [hlast]
  rfl

end


end Vaughtian

end Submission.ModelTheory
