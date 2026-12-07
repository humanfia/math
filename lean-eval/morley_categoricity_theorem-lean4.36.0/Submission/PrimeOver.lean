import Mathlib.ModelTheory.Topology.Types
import Mathlib.Order.Zorn
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Submission.ParameterSupport

open Cardinal Set

namespace Submission.ModelTheory

open FirstOrder FirstOrder.Language

universe u v w w' z q

def topologicallyIsolatedPoints (X : Type*) [TopologicalSpace X] : Set X :=
  {x | IsOpen ({x} : Set X)}

theorem dense_topologicallyIsolatedPoints (X : Type*) [TopologicalSpace X]
    [T1Space X] [BaireSpace X] [Countable X] :
    Dense (topologicallyIsolatedPoints X) := by
  have hcover : (Set.univ : Set X) ⊆ ⋃ x : X, ({x} : Set X) := by
    intro x _
    exact Set.mem_iUnion.2 ⟨x, Set.mem_singleton x⟩
  have hdense : Dense (⋃ x : X, interior ({x} : Set X)) :=
    IsGδ.dense_iUnion_interior_of_closed isOpen_univ.isGδ dense_univ
      (fun _ => isClosed_singleton) hcover
  have heq : (⋃ x : X, interior ({x} : Set X)) = topologicallyIsolatedPoints X := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hxy⟩ := Set.mem_iUnion.1 hx
      have hxy' : x = y := Set.mem_singleton_iff.mp (interior_subset hxy)
      subst y
      change IsOpen ({x} : Set X)
      rw [← interior_eq_iff_isOpen]
      exact Set.Subset.antisymm interior_subset (Set.singleton_subset_iff.mpr hxy)
    · intro hx
      change IsOpen ({x} : Set X) at hx
      apply Set.mem_iUnion.2
      refine ⟨x, ?_⟩
      rw [interior_eq_iff_isOpen.mpr hx]
      exact Set.mem_singleton x
  rwa [heq] at hdense

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- The parameter set obtained by adjoining the entries of a tuple. -/
def adjoinTuple (A : Set M) {α : Type w'} (tuple : α → M) : Set M :=
  A ∪ Set.range tuple

noncomputable def adjoinTupleIndex (A : Set M) {α : Type w'} (tuple : α → M)
    (b : adjoinTuple A tuple) : A ⊕ α := by
  classical
  exact if h : b.1 ∈ A then Sum.inl ⟨b.1, h⟩
    else Sum.inr (Classical.choose (b.2.resolve_left h))

theorem adjoinTupleIndex_value (A : Set M) {α : Type w'} (tuple : α → M)
    (b : adjoinTuple A tuple) :
    Sum.elim ((↑) : A → M) tuple (adjoinTupleIndex A tuple b) = b.1 := by
  classical
  unfold adjoinTupleIndex
  split
  · rfl
  · exact Classical.choose_spec (b.2.resolve_left ‹_›)

/-- Replace each constant from `A ∪ range tuple` by an `A`-constant or a tuple constant. -/
noncomputable def adjoinTupleLHom (A : Set M) {α : Type w'} (tuple : α → M) :
    L[[(adjoinTuple A tuple)]] →ᴸ L[[A]][[α]] :=
  (Transport.mergeConstants L A α).invLHom.comp
    (L.lhomWithConstantsMap (adjoinTupleIndex A tuple))

theorem adjoinTupleLHom_isExpansionOn (A : Set M) {α : Type w'} (tuple : α → M) :
    letI : (constantsOn (adjoinTuple A tuple)).Structure M := constantsOn.structure (↑)
    letI : (constantsOn A).Structure M := constantsOn.structure (↑)
    letI : (constantsOn α).Structure M := constantsOn.structure tuple
    (adjoinTupleLHom (L := L) A tuple).IsExpansionOn M := by
  letI : (constantsOn (adjoinTuple A tuple)).Structure M := constantsOn.structure (↑)
  letI : (constantsOn A).Structure M := constantsOn.structure (↑)
  letI : (constantsOn α).Structure M := constantsOn.structure tuple
  letI : (constantsOn (A ⊕ α)).Structure M :=
    constantsOn.structure (Sum.elim ((↑) : A → M) tuple)
  have hindex : (Sum.elim ((↑) : A → M) tuple) ∘ adjoinTupleIndex A tuple =
      ((↑) : adjoinTuple A tuple → M) := by
    funext b
    exact adjoinTupleIndex_value A tuple b
  letI : (LHom.constantsOnMap (adjoinTupleIndex A tuple)).IsExpansionOn M :=
    constantsOnMap_isExpansionOn hindex
  letI : (L.lhomWithConstantsMap (adjoinTupleIndex A tuple)).IsExpansionOn M :=
    LHom.sumMap_isExpansionOn _ _ M
  letI : (Transport.mergeConstants L A α).invLHom.IsExpansionOn M := by
    constructor
    · intro n f xs
      rcases f with g | ab
      · rfl
      · cases n with
        | zero => rcases ab with a | b <;> rfl
        | succ n => exact isEmptyElim ab
    · intro n r xs
      rcases r with s | ab
      · rfl
      · exact isEmptyElim ab
  letI : (adjoinTupleLHom (L := L) A tuple).IsExpansionOn M :=
    Transport.isExpansionOn_comp
      (L.lhomWithConstantsMap (adjoinTupleIndex A tuple))
      (Transport.mergeConstants L A α).invLHom
      (inferInstance : L[[(adjoinTuple A tuple)]].Structure M)
      (inferInstance : L[[A ⊕ α]].Structure M)
      (inferInstance : L[[A]][[α]].Structure M) inferInstance inferInstance
  exact inferInstance

theorem realize_adjoinTuple (A : Set M) {α : Type w'} (tuple : α → M)
    (φ : L[[(adjoinTuple A tuple)]].Sentence) :
    letI : (constantsOn (adjoinTuple A tuple)).Structure M := constantsOn.structure (↑)
    letI : (constantsOn A).Structure M := constantsOn.structure (↑)
    letI : (constantsOn α).Structure M := constantsOn.structure tuple
    M ⊨ (adjoinTupleLHom A tuple).onSentence φ ↔ M ⊨ φ := by
  letI : (constantsOn (adjoinTuple A tuple)).Structure M := constantsOn.structure (↑)
  letI : (constantsOn A).Structure M := constantsOn.structure (↑)
  letI : (constantsOn α).Structure M := constantsOn.structure tuple
  letI : (adjoinTupleLHom (L := L) A tuple).IsExpansionOn M :=
    adjoinTupleLHom_isExpansionOn (L := L) A tuple
  exact Transport.realize_onSentence (adjoinTupleLHom A tuple) φ

noncomputable def adjoinTupleVariablesLHom (A : Set M) {α : Type w'}
    (tuple : α → M) (β : Type z) :
    L[[(adjoinTuple A tuple)]][[β]] →ᴸ L[[A]][[α ⊕ β]] :=
  (Transport.mergeConstants L[[A]] α β).toLHom.comp
    ((adjoinTupleLHom A tuple).addConstants β)

theorem realize_adjoinTupleVariables (A : Set M) {α : Type w'} (tuple : α → M)
    {β : Type z} (b : β → M) (φ : L[[(adjoinTuple A tuple)]][[β]].Sentence) :
    letI : (constantsOn (adjoinTuple A tuple)).Structure M := constantsOn.structure (↑)
    letI : (constantsOn A).Structure M := constantsOn.structure (↑)
    letI : (constantsOn α).Structure M := constantsOn.structure tuple
    letI : (constantsOn β).Structure M := constantsOn.structure b
    letI : (constantsOn (α ⊕ β)).Structure M :=
      constantsOn.structure (Sum.elim tuple b)
    M ⊨ (adjoinTupleVariablesLHom A tuple β).onSentence φ ↔ M ⊨ φ := by
  letI : (constantsOn (adjoinTuple A tuple)).Structure M := constantsOn.structure (↑)
  letI : (constantsOn A).Structure M := constantsOn.structure (↑)
  letI : (constantsOn α).Structure M := constantsOn.structure tuple
  letI : (constantsOn β).Structure M := constantsOn.structure b
  letI : (constantsOn (α ⊕ β)).Structure M :=
    constantsOn.structure (Sum.elim tuple b)
  letI : (adjoinTupleLHom (L := L) A tuple).IsExpansionOn M :=
    adjoinTupleLHom_isExpansionOn (L := L) A tuple
  letI : ((adjoinTupleLHom (L := L) A tuple).addConstants β).IsExpansionOn M := by
    infer_instance
  rw [adjoinTupleVariablesLHom, Transport.comp_onSentence]
  exact (Transport.realize_mergeConstants L[[A]] α β tuple b _).trans
    (Transport.realize_onSentence ((adjoinTupleLHom A tuple).addConstants β) φ)

/-- Interpret the parameters adjoined by `tuple` using arbitrary base and tuple interpretations. -/
noncomputable def adjoinTupleInterpretation (A : Set M) {α : Type w'}
    (tuple : α → M) {P : Type q} (base : A → P) (candidate : α → P) :
    adjoinTuple A tuple → P :=
  Sum.elim base candidate ∘ adjoinTupleIndex A tuple

omit [L.Structure M] in
@[simp]
theorem adjoinTupleInterpretation_apply (A : Set M) {α : Type w'}
    (tuple : α → M) {P : Type q} (base : A → P) (candidate : α → P)
    (element : adjoinTuple A tuple) :
    adjoinTupleInterpretation A tuple base candidate element =
      Sum.elim base candidate (adjoinTupleIndex A tuple element) :=
  rfl

omit [L.Structure M] in
theorem adjoinTupleLHom_isExpansionOn_with (A : Set M) {α : Type w'}
    (tuple : α → M) {P : Type q} [L.Structure P]
    (base : A → P) (candidate : α → P) :
    letI : (constantsOn (adjoinTuple A tuple)).Structure P :=
      constantsOn.structure (adjoinTupleInterpretation A tuple base candidate)
    letI : (constantsOn A).Structure P := constantsOn.structure base
    letI : (constantsOn α).Structure P := constantsOn.structure candidate
    (adjoinTupleLHom (L := L) A tuple).IsExpansionOn P := by
  letI : (constantsOn (adjoinTuple A tuple)).Structure P :=
    constantsOn.structure (adjoinTupleInterpretation A tuple base candidate)
  letI : (constantsOn A).Structure P := constantsOn.structure base
  letI : (constantsOn α).Structure P := constantsOn.structure candidate
  letI : (constantsOn (A ⊕ α)).Structure P :=
    constantsOn.structure (Sum.elim base candidate)
  letI : (LHom.constantsOnMap (adjoinTupleIndex A tuple)).IsExpansionOn P :=
    constantsOnMap_isExpansionOn rfl
  letI : (L.lhomWithConstantsMap (adjoinTupleIndex A tuple)).IsExpansionOn P :=
    LHom.sumMap_isExpansionOn _ _ P
  letI : (Transport.mergeConstants L A α).invLHom.IsExpansionOn P := by
    constructor
    · intro n f xs
      rcases f with g | ab
      · rfl
      · cases n with
        | zero => rcases ab with a | b <;> rfl
        | succ n => exact isEmptyElim ab
    · intro n r xs
      rcases r with s | ab
      · rfl
      · exact isEmptyElim ab
  letI : (adjoinTupleLHom (L := L) A tuple).IsExpansionOn P :=
    Transport.isExpansionOn_comp
      (L.lhomWithConstantsMap (adjoinTupleIndex A tuple))
      (Transport.mergeConstants L A α).invLHom
      (inferInstance : L[[(adjoinTuple A tuple)]].Structure P)
      (inferInstance : L[[A ⊕ α]].Structure P)
      (inferInstance : L[[A]][[α]].Structure P) inferInstance inferInstance
  exact inferInstance

omit [L.Structure M] in
theorem realize_adjoinTuple_with (A : Set M) {α : Type w'} (tuple : α → M)
    {P : Type q} [L.Structure P] (base : A → P) (candidate : α → P)
    (φ : L[[(adjoinTuple A tuple)]].Sentence) :
    letI : (constantsOn (adjoinTuple A tuple)).Structure P :=
      constantsOn.structure (adjoinTupleInterpretation A tuple base candidate)
    letI : (constantsOn A).Structure P := constantsOn.structure base
    letI : (constantsOn α).Structure P := constantsOn.structure candidate
    P ⊨ (adjoinTupleLHom (L := L) A tuple).onSentence φ ↔ P ⊨ φ := by
  letI : (constantsOn (adjoinTuple A tuple)).Structure P :=
    constantsOn.structure (adjoinTupleInterpretation A tuple base candidate)
  letI : (constantsOn A).Structure P := constantsOn.structure base
  letI : (constantsOn α).Structure P := constantsOn.structure candidate
  letI : (adjoinTupleLHom (L := L) A tuple).IsExpansionOn P :=
    adjoinTupleLHom_isExpansionOn_with A tuple base candidate
  exact Transport.realize_onSentence (adjoinTupleLHom A tuple) φ

omit [L.Structure M] in
theorem realize_adjoinTupleVariables_with (A : Set M) {α : Type w'}
    (tuple : α → M) {P : Type q} [L.Structure P]
    (base : A → P) (candidate : α → P) {β : Type z} (extra : β → P)
    (φ : L[[(adjoinTuple A tuple)]][[β]].Sentence) :
    letI : (constantsOn (adjoinTuple A tuple)).Structure P :=
      constantsOn.structure (adjoinTupleInterpretation A tuple base candidate)
    letI : (constantsOn A).Structure P := constantsOn.structure base
    letI : (constantsOn α).Structure P := constantsOn.structure candidate
    letI : (constantsOn β).Structure P := constantsOn.structure extra
    letI : (constantsOn (α ⊕ β)).Structure P :=
      constantsOn.structure (Sum.elim candidate extra)
    P ⊨ (adjoinTupleVariablesLHom (L := L) A tuple β).onSentence φ ↔ P ⊨ φ := by
  letI : (constantsOn (adjoinTuple A tuple)).Structure P :=
    constantsOn.structure (adjoinTupleInterpretation A tuple base candidate)
  letI : (constantsOn A).Structure P := constantsOn.structure base
  letI : (constantsOn α).Structure P := constantsOn.structure candidate
  letI : (constantsOn β).Structure P := constantsOn.structure extra
  letI : (constantsOn (α ⊕ β)).Structure P :=
    constantsOn.structure (Sum.elim candidate extra)
  letI : (adjoinTupleLHom (L := L) A tuple).IsExpansionOn P :=
    adjoinTupleLHom_isExpansionOn_with A tuple base candidate
  letI : ((adjoinTupleLHom (L := L) A tuple).addConstants β).IsExpansionOn P := by
    infer_instance
  rw [adjoinTupleVariablesLHom, Transport.comp_onSentence]
  exact (Transport.realize_mergeConstants L[[A]] α β candidate extra _).trans
    (Transport.realize_onSentence ((adjoinTupleLHom A tuple).addConstants β) φ)

section IsolationComposition

variable [Nonempty M]

def parameterValue {A : Set M} {P : Type q} [L[[A]].Structure P] (a : A) : P :=
  @Structure.funMap L[[A]] P _ 0 (Sum.inr a) default

omit [L.Structure M] [Nonempty M] in
theorem mem_typeOf_iff_realize_sentence {T : L.Theory} {P : Type q}
    [L.Structure P] [Nonempty P] [P ⊨ T] {γ : Type w'} (tuple : γ → P)
    (φ : L[[γ]].Sentence) :
    φ ∈ T.typeOf tuple ↔
      @Sentence.Realize L[[γ]] P
        (@Language.withConstantsStructure L P _ γ (constantsOn.structure tuple)) φ :=
  Theory.CompleteType.mem_typeOf.trans
    (Formula.realize_equivSentence_symm P φ tuple)

theorem typeOf_eq_apply_eq {A : Set M} {α : Type w'} (tuple : α → M)
    {P : Type q} [L[[A]].Structure P] [Nonempty P] [P ⊨ TheoryOver (L := L) A]
    (candidate : α → P)
    (htype : (TheoryOver (L := L) A).typeOf candidate = typeOverOf (L := L) A tuple)
    {i j : α} (hij : tuple i = tuple j) : candidate i = candidate j := by
  let θ : L[[A]].Formula α := (Term.var i).equal (Term.var j)
  have hmemM : Formula.equivSentence θ ∈ typeOverOf (L := L) A tuple := by
    unfold typeOverOf
    rw [Theory.CompleteType.formula_mem_typeOf]
    simp [θ, hij]
  have hmemP : Formula.equivSentence θ ∈ (TheoryOver (L := L) A).typeOf candidate := by
    rw [htype]
    exact hmemM
  rw [Theory.CompleteType.formula_mem_typeOf] at hmemP
  simpa [θ] using hmemP

theorem typeOf_eq_named {A : Set M} {α : Type w'} (tuple : α → M)
    {P : Type q} [L[[A]].Structure P] [Nonempty P] [P ⊨ TheoryOver (L := L) A]
    (candidate : α → P)
    (htype : (TheoryOver (L := L) A).typeOf candidate = typeOverOf (L := L) A tuple)
    (i : α) (a : A) (hia : tuple i = a.1) :
    candidate i = parameterValue (L := L) a := by
  let θ : L[[A]].Formula α :=
    (Term.var i).equal ((L.con a).term : L[[A]].Term α)
  have hmemM : Formula.equivSentence θ ∈ typeOverOf (L := L) A tuple := by
    unfold typeOverOf
    rw [Theory.CompleteType.formula_mem_typeOf]
    simp [θ, hia]
  have hmemP : Formula.equivSentence θ ∈ (TheoryOver (L := L) A).typeOf candidate := by
    rw [htype]
    exact hmemM
  rw [Theory.CompleteType.formula_mem_typeOf] at hmemP
  have hnamed : candidate i = (L.con a : P) := by
    simpa [θ] using hmemP
  refine hnamed.trans ?_
  unfold parameterValue
  change @Structure.funMap L[[A]] P _ 0 (Sum.inr a) default =
    @Structure.funMap L[[A]] P _ 0 (Sum.inr a) default
  rfl

def adjoinTupleBase (A : Set M) {α : Type w'} (tuple : α → M) (a : A) :
    adjoinTuple A tuple :=
  ⟨a.1, Set.mem_union_left (Set.range tuple) a.2⟩

def adjoinTupleEntry (A : Set M) {α : Type w'} (tuple : α → M) (i : α) :
    adjoinTuple A tuple :=
  ⟨tuple i, Set.mem_union_right A (Set.mem_range_self i)⟩

def restoreTupleConstantsLHom (A : Set M) {α : Type w'} (tuple : α → M)
    (β : Type*) : constantsOn (α ⊕ β) →ᴸ L[[(adjoinTuple A tuple)]][[β]] where
  onFunction := fun {n} symbol =>
    match n, symbol with
    | 0, Sum.inl i => Sum.inl (Sum.inr (adjoinTupleEntry A tuple i))
    | 0, Sum.inr j => Sum.inr j
  onRelation := fun {_} relation => isEmptyElim relation

def restoreTupleVariablesLHom (A : Set M) {α : Type w'} (tuple : α → M)
    (β : Type*) : L[[A]][[α ⊕ β]] →ᴸ L[[(adjoinTuple A tuple)]][[β]] :=
  LHom.sumElim
    ((L[[(adjoinTuple A tuple)]].lhomWithConstants β).comp
      (L.lhomWithConstantsMap (adjoinTupleBase A tuple)))
    (restoreTupleConstantsLHom (L := L) A tuple β)

omit [L.Structure M] [Nonempty M] in
theorem restoreTupleVariablesLHom_isExpansionOn (A : Set M) {α : Type w'}
    (tuple : α → M) {P : Type q} [L[[A]].Structure P]
    (candidate : α → P) {β : Type z} (extra : β → P)
    (adjoined : adjoinTuple A tuple → P)
    (hbase : ∀ a : A,
      adjoined (adjoinTupleBase A tuple a) = parameterValue (L := L) a)
    (htuple : ∀ i : α, adjoined (adjoinTupleEntry A tuple i) = candidate i) :
    letI : L.Structure P := (L.lhomWithConstants A).reduct P
    letI : (constantsOn (adjoinTuple A tuple)).Structure P :=
      constantsOn.structure adjoined
    letI : (constantsOn β).Structure P := constantsOn.structure extra
    letI : (constantsOn (α ⊕ β)).Structure P :=
      constantsOn.structure (Sum.elim candidate extra)
    (restoreTupleVariablesLHom (L := L) A tuple β).IsExpansionOn P := by
  letI : L.Structure P := (L.lhomWithConstants A).reduct P
  letI : (constantsOn (adjoinTuple A tuple)).Structure P :=
    constantsOn.structure adjoined
  letI : (constantsOn β).Structure P := constantsOn.structure extra
  letI : (constantsOn (α ⊕ β)).Structure P :=
    constantsOn.structure (Sum.elim candidate extra)
  constructor
  · intro n f xs
    rcases f with f | ab
    · rcases f with f | a
      · rfl
      · cases n with
        | zero =>
            calc
              _ = adjoined (adjoinTupleBase A tuple a) := rfl
              _ = parameterValue (L := L) a := hbase a
              _ = _ := by
                unfold parameterValue
                congr
                funext i
                exact Fin.elim0 i
        | succ n => exact isEmptyElim a
    · cases n with
      | zero =>
          rcases ab with i | j
          · change adjoined (adjoinTupleEntry A tuple i) = candidate i
            exact htuple i
          · rfl
      | succ n => exact isEmptyElim ab
  · intro n r xs
    rcases r with r | ab
    · rcases r with r | a
      · rfl
      · exact isEmptyElim a
    · exact isEmptyElim ab

omit [L.Structure M] [Nonempty M] in
theorem realize_restoreTupleVariables (A : Set M) {α : Type w'}
    (tuple : α → M) {P : Type q} [L[[A]].Structure P]
    (candidate : α → P) {β : Type z} (extra : β → P)
    (adjoined : adjoinTuple A tuple → P)
    (hbase : ∀ a : A,
      adjoined (adjoinTupleBase A tuple a) = parameterValue (L := L) a)
    (htuple : ∀ i : α, adjoined (adjoinTupleEntry A tuple i) = candidate i)
    (φ : L[[A]][[α ⊕ β]].Sentence) :
    letI : L.Structure P := (L.lhomWithConstants A).reduct P
    letI : (constantsOn (adjoinTuple A tuple)).Structure P :=
      constantsOn.structure adjoined
    letI : (constantsOn β).Structure P := constantsOn.structure extra
    letI : (constantsOn (α ⊕ β)).Structure P :=
      constantsOn.structure (Sum.elim candidate extra)
    P ⊨ (restoreTupleVariablesLHom (L := L) A tuple β).onSentence φ ↔ P ⊨ φ := by
  letI : L.Structure P := (L.lhomWithConstants A).reduct P
  letI : (constantsOn (adjoinTuple A tuple)).Structure P :=
    constantsOn.structure adjoined
  letI : (constantsOn β).Structure P := constantsOn.structure extra
  letI : (constantsOn (α ⊕ β)).Structure P :=
    constantsOn.structure (Sum.elim candidate extra)
  letI : (restoreTupleVariablesLHom (L := L) A tuple β).IsExpansionOn P :=
    restoreTupleVariablesLHom_isExpansionOn A tuple candidate extra adjoined hbase htuple
  exact Transport.realize_onSentence (restoreTupleVariablesLHom A tuple β) φ

omit [L.Structure M] [Nonempty M] in
theorem adjoinTupleLHom_isExpansionOn_typeModel (A : Set M) {α : Type w'}
    (tuple : α → M) {P : Type q} [L[[A]].Structure P] (candidate : α → P) :
    letI : L.Structure P := (L.lhomWithConstants A).reduct P
    letI : (constantsOn (adjoinTuple A tuple)).Structure P :=
      constantsOn.structure
        (adjoinTupleInterpretation A tuple (parameterValue (L := L)) candidate)
    letI : (constantsOn α).Structure P := constantsOn.structure candidate
    (adjoinTupleLHom (L := L) A tuple).IsExpansionOn P := by
  letI : L.Structure P := (L.lhomWithConstants A).reduct P
  letI : (constantsOn (adjoinTuple A tuple)).Structure P :=
    constantsOn.structure
      (adjoinTupleInterpretation A tuple (parameterValue (L := L)) candidate)
  letI : (constantsOn α).Structure P := constantsOn.structure candidate
  letI : (constantsOn (A ⊕ α)).Structure P :=
    constantsOn.structure (Sum.elim (parameterValue (L := L)) candidate)
  letI : (LHom.constantsOnMap (adjoinTupleIndex A tuple)).IsExpansionOn P :=
    constantsOnMap_isExpansionOn rfl
  letI : (L.lhomWithConstantsMap (adjoinTupleIndex A tuple)).IsExpansionOn P :=
    LHom.sumMap_isExpansionOn _ _ P
  letI : (Transport.mergeConstants L A α).invLHom.IsExpansionOn P := by
    constructor
    · intro n f xs
      rcases f with f | ab
      · rfl
      · cases n with
        | zero =>
            rcases ab with a | i
            · change @Structure.funMap L[[A]] P _ 0 (Sum.inr a) xs =
                parameterValue (L := L) a
              unfold parameterValue
              congr
              funext j
              exact Fin.elim0 j
            · rfl
        | succ n => exact isEmptyElim ab
    · intro n r xs
      rcases r with r | ab
      · rfl
      · exact isEmptyElim ab
  exact Transport.isExpansionOn_comp
    (L.lhomWithConstantsMap (adjoinTupleIndex A tuple))
    (Transport.mergeConstants L A α).invLHom
    (inferInstance : L[[(adjoinTuple A tuple)]].Structure P)
    (inferInstance : L[[A ⊕ α]].Structure P)
    (inferInstance : L[[A]][[α]].Structure P) inferInstance inferInstance

omit [L.Structure M] [Nonempty M] in
theorem realize_adjoinTuple_typeModel (A : Set M) {α : Type w'}
    (tuple : α → M) {P : Type q} [L[[A]].Structure P] (candidate : α → P)
    (φ : L[[(adjoinTuple A tuple)]].Sentence) :
    letI : L.Structure P := (L.lhomWithConstants A).reduct P
    letI : (constantsOn (adjoinTuple A tuple)).Structure P :=
      constantsOn.structure
        (adjoinTupleInterpretation A tuple (parameterValue (L := L)) candidate)
    letI : (constantsOn α).Structure P := constantsOn.structure candidate
    P ⊨ (adjoinTupleLHom (L := L) A tuple).onSentence φ ↔ P ⊨ φ := by
  letI : L.Structure P := (L.lhomWithConstants A).reduct P
  letI : (constantsOn (adjoinTuple A tuple)).Structure P :=
    constantsOn.structure
      (adjoinTupleInterpretation A tuple (parameterValue (L := L)) candidate)
  letI : (constantsOn α).Structure P := constantsOn.structure candidate
  letI : (adjoinTupleLHom (L := L) A tuple).IsExpansionOn P :=
    adjoinTupleLHom_isExpansionOn_typeModel A tuple candidate
  exact Transport.realize_onSentence (adjoinTupleLHom A tuple) φ

theorem models_theoryOver_adjoinTuple_of_typeOf_eq {A : Set M} {α : Type w'}
    (tuple : α → M) {P : Type q} [L[[A]].Structure P] [Nonempty P]
    [P ⊨ TheoryOver (L := L) A] (candidate : α → P)
    (htype : (TheoryOver (L := L) A).typeOf candidate = typeOverOf (L := L) A tuple) :
    letI : L.Structure P := (L.lhomWithConstants A).reduct P
    letI : (constantsOn (adjoinTuple A tuple)).Structure P :=
      constantsOn.structure
        (adjoinTupleInterpretation A tuple (parameterValue (L := L)) candidate)
    P ⊨ TheoryOver (L := L) (adjoinTuple A tuple) := by
  letI : L.Structure P := (L.lhomWithConstants A).reduct P
  letI : (constantsOn (adjoinTuple A tuple)).Structure P :=
    constantsOn.structure
      (adjoinTupleInterpretation A tuple (parameterValue (L := L)) candidate)
  refine ⟨fun φ hφ => ?_⟩
  have hMφ : M ⊨ φ := mem_completeTheory.mp hφ
  have hmemM : (adjoinTupleLHom (L := L) A tuple).onSentence φ ∈
      typeOverOf (L := L) A tuple := by
    unfold typeOverOf
    rw [mem_typeOf_iff_realize_sentence]
    exact (realize_adjoinTuple A tuple φ).2 hMφ
  have hmemP : (adjoinTupleLHom (L := L) A tuple).onSentence φ ∈
      (TheoryOver (L := L) A).typeOf candidate := by
    rw [htype]
    exact hmemM
  apply (realize_adjoinTuple_typeModel A tuple candidate φ).1
  exact (mem_typeOf_iff_realize_sentence candidate _).1 hmemP

omit [L.Structure M] [Nonempty M] in
theorem realize_prefixTupleVariables {A : Set M} {P : Type q} [L[[A]].Structure P]
    {α : Type w'} (candidate : α → P) {β : Type z} (extra : β → P)
    (φ : L[[A]][[α]].Sentence) :
    letI : (constantsOn α).Structure P := constantsOn.structure candidate
    letI : (constantsOn (α ⊕ β)).Structure P :=
      constantsOn.structure (Sum.elim candidate extra)
    P ⊨ (L[[A]].lhomWithConstantsMap (Sum.inl : α → α ⊕ β)).onSentence φ ↔
      P ⊨ φ := by
  letI : (constantsOn α).Structure P := constantsOn.structure candidate
  letI : (constantsOn (α ⊕ β)).Structure P :=
    constantsOn.structure (Sum.elim candidate extra)
  letI : (LHom.constantsOnMap (Sum.inl : α → α ⊕ β)).IsExpansionOn P :=
    constantsOnMap_isExpansionOn rfl
  letI : (L[[A]].lhomWithConstantsMap (Sum.inl : α → α ⊕ β)).IsExpansionOn P :=
    LHom.sumMap_isExpansionOn _ _ P
  exact Transport.realize_onSentence
    (L[[A]].lhomWithConstantsMap (Sum.inl : α → α ⊕ β)) φ

omit [L.Structure M] [Nonempty M] in
theorem realize_adjoinTupleVariables_typeModel (A : Set M) {α : Type w'}
    (tuple : α → M) {P : Type q} [L[[A]].Structure P]
    (candidate : α → P) {β : Type z} (extra : β → P)
    (φ : L[[(adjoinTuple A tuple)]][[β]].Sentence) :
    letI : L.Structure P := (L.lhomWithConstants A).reduct P
    letI : (constantsOn (adjoinTuple A tuple)).Structure P :=
      constantsOn.structure
        (adjoinTupleInterpretation A tuple (parameterValue (L := L)) candidate)
    letI : (constantsOn α).Structure P := constantsOn.structure candidate
    letI : (constantsOn β).Structure P := constantsOn.structure extra
    letI : (constantsOn (α ⊕ β)).Structure P :=
      constantsOn.structure (Sum.elim candidate extra)
    P ⊨ (adjoinTupleVariablesLHom (L := L) A tuple β).onSentence φ ↔ P ⊨ φ := by
  letI : L.Structure P := (L.lhomWithConstants A).reduct P
  letI : (constantsOn (adjoinTuple A tuple)).Structure P :=
    constantsOn.structure
      (adjoinTupleInterpretation A tuple (parameterValue (L := L)) candidate)
  letI : (constantsOn α).Structure P := constantsOn.structure candidate
  letI : (constantsOn β).Structure P := constantsOn.structure extra
  letI : (constantsOn (α ⊕ β)).Structure P :=
    constantsOn.structure (Sum.elim candidate extra)
  letI : (adjoinTupleLHom (L := L) A tuple).IsExpansionOn P :=
    adjoinTupleLHom_isExpansionOn_typeModel A tuple candidate
  letI : ((adjoinTupleLHom (L := L) A tuple).addConstants β).IsExpansionOn P := by
    infer_instance
  rw [adjoinTupleVariablesLHom, Transport.comp_onSentence]
  exact (Transport.realize_mergeConstants L[[A]] α β candidate extra _).trans
    (Transport.realize_onSentence ((adjoinTupleLHom A tuple).addConstants β) φ)

theorem adjoinTupleInterpretation_entry_eq {A : Set M} {α : Type w'} (tuple : α → M)
    {P : Type q} [L[[A]].Structure P] [Nonempty P] [P ⊨ TheoryOver (L := L) A]
    (candidate : α → P)
    (htype : (TheoryOver (L := L) A).typeOf candidate = typeOverOf (L := L) A tuple)
    (i : α) :
    adjoinTupleInterpretation A tuple (parameterValue (L := L)) candidate
        (adjoinTupleEntry A tuple i) = candidate i := by
  classical
  rw [adjoinTupleInterpretation_apply]
  unfold adjoinTupleIndex
  split
  · simp only [Sum.elim_inl]
    exact (typeOf_eq_named tuple candidate htype i _ rfl).symm
  · simp only [Sum.elim_inr]
    apply typeOf_eq_apply_eq tuple candidate htype
    exact Classical.choose_spec (Set.mem_range_self i)

omit [L.Structure M] [Nonempty M] in
theorem adjoinTupleInterpretation_base_eq {A : Set M} {α : Type w'} (tuple : α → M)
    {P : Type q} [L[[A]].Structure P] (candidate : α → P) (a : A) :
    adjoinTupleInterpretation A tuple (parameterValue (L := L)) candidate
        (adjoinTupleBase A tuple a) = parameterValue (L := L) a := by
  classical
  rw [adjoinTupleInterpretation_apply]
  unfold adjoinTupleIndex adjoinTupleBase
  simp

noncomputable def isolationCompositionFormula {A : Set M} {α : Type w'} (tuple : α → M)
    {β : Type z} (prefixFormula : L[[A]][[α]].Sentence)
    (extensionFormula : L[[(adjoinTuple A tuple)]][[β]].Sentence) :
    L[[A]][[α ⊕ β]].Sentence :=
  (L[[A]].lhomWithConstantsMap (Sum.inl : α → α ⊕ β)).onSentence prefixFormula ⊓
    (adjoinTupleVariablesLHom (L := L) A tuple β).onSentence extensionFormula

theorem isIsolated_sum_of_adjoinTuple {A : Set M} {α : Type w'} (tuple : α → M)
    {β : Type z} (extra : β → M)
    (hprefix : IsIsolated (typeOverOf (L := L) A tuple))
    (hextension : IsIsolated
      (typeOverOf (L := L) (adjoinTuple A tuple) extra)) :
    IsIsolated (typeOverOf (L := L) A (Sum.elim tuple extra)) := by
  rcases hprefix with ⟨φ, hφ, hφunique⟩
  rcases hextension with ⟨ψ, hψ, hψunique⟩
  refine ⟨isolationCompositionFormula tuple φ ψ, ?_, ?_⟩
  · unfold typeOverOf at hφ hψ ⊢
    rw [mem_typeOf_iff_realize_sentence, isolationCompositionFormula,
      Sentence.realize_inf]
    constructor
    · apply (realize_prefixTupleVariables tuple extra φ).2
      exact (mem_typeOf_iff_realize_sentence tuple φ).1 hφ
    · apply (realize_adjoinTupleVariables A tuple extra ψ).2
      exact (mem_typeOf_iff_realize_sentence extra ψ).1 hψ
  · intro q hq
    obtain ⟨P, hP⟩ := exists_model_realizing q
    rcases hP with ⟨combined, hcombined⟩
    rw [← hcombined] at hq ⊢
    let candidate : α → P := combined ∘ Sum.inl
    let additional : β → P := combined ∘ Sum.inr
    have hsplit : Sum.elim candidate additional = combined := by
      funext index
      rcases index with i | j <;> rfl
    rw [← hsplit] at hq ⊢
    have hqreal := (mem_typeOf_iff_realize_sentence (Sum.elim candidate additional) _).1 hq
    rw [isolationCompositionFormula, Sentence.realize_inf] at hqreal
    have hprefixMem : φ ∈ (TheoryOver (L := L) A).typeOf candidate := by
      rw [mem_typeOf_iff_realize_sentence]
      exact (realize_prefixTupleVariables candidate additional φ).1 hqreal.1
    have hprefixEq : (TheoryOver (L := L) A).typeOf candidate =
        typeOverOf (L := L) A tuple :=
      hφunique _ hprefixMem
    let adjoined : adjoinTuple A tuple → P :=
      adjoinTupleInterpretation A tuple (parameterValue (L := L)) candidate
    letI : L.Structure P := (L.lhomWithConstants A).reduct P
    letI : (constantsOn (adjoinTuple A tuple)).Structure P :=
      constantsOn.structure adjoined
    letI : (constantsOn α).Structure P := constantsOn.structure candidate
    letI : (constantsOn β).Structure P := constantsOn.structure additional
    letI : (constantsOn (α ⊕ β)).Structure P :=
      constantsOn.structure (Sum.elim candidate additional)
    have hAdjoin : P ⊨ TheoryOver (L := L) (adjoinTuple A tuple) :=
      models_theoryOver_adjoinTuple_of_typeOf_eq tuple candidate hprefixEq
    letI : P ⊨ TheoryOver (L := L) (adjoinTuple A tuple) := hAdjoin
    have hExtensionMem : ψ ∈
        (TheoryOver (L := L) (adjoinTuple A tuple)).typeOf additional := by
      rw [mem_typeOf_iff_realize_sentence]
      exact (realize_adjoinTupleVariables_typeModel A tuple candidate additional ψ).1 hqreal.2
    have hExtensionEq :
        (TheoryOver (L := L) (adjoinTuple A tuple)).typeOf additional =
          typeOverOf (L := L) (adjoinTuple A tuple) extra :=
      hψunique _ hExtensionMem
    have hbaseP : ∀ a : A,
        adjoined (adjoinTupleBase A tuple a) = parameterValue (L := L) a := by
      intro a
      exact adjoinTupleInterpretation_base_eq tuple candidate a
    have htupleP : ∀ i : α,
        adjoined (adjoinTupleEntry A tuple i) = candidate i := by
      intro i
      exact adjoinTupleInterpretation_entry_eq tuple candidate hprefixEq i
    letI : (constantsOn α).Structure M := constantsOn.structure tuple
    letI : (constantsOn β).Structure M := constantsOn.structure extra
    letI : (constantsOn (α ⊕ β)).Structure M :=
      constantsOn.structure (Sum.elim tuple extra)
    apply SetLike.ext
    intro θ
    calc
      θ ∈ (TheoryOver (L := L) A).typeOf (Sum.elim candidate additional) ↔
          P ⊨ θ :=
        mem_typeOf_iff_realize_sentence (Sum.elim candidate additional) θ
      _ ↔ P ⊨ (restoreTupleVariablesLHom (L := L) A tuple β).onSentence θ :=
        (realize_restoreTupleVariables A tuple candidate additional adjoined
          hbaseP htupleP θ).symm
      _ ↔ (restoreTupleVariablesLHom (L := L) A tuple β).onSentence θ ∈
          (TheoryOver (L := L) (adjoinTuple A tuple)).typeOf additional :=
        (mem_typeOf_iff_realize_sentence additional _).symm
      _ ↔ (restoreTupleVariablesLHom (L := L) A tuple β).onSentence θ ∈
          typeOverOf (L := L) (adjoinTuple A tuple) extra := by
        rw [hExtensionEq]
      _ ↔ M ⊨ (restoreTupleVariablesLHom (L := L) A tuple β).onSentence θ := by
        unfold typeOverOf
        exact mem_typeOf_iff_realize_sentence extra _
      _ ↔ M ⊨ θ :=
        realize_restoreTupleVariables A tuple (Sum.elim tuple extra ∘ Sum.inl)
          (Sum.elim tuple extra ∘ Sum.inr) ((↑) : adjoinTuple A tuple → M)
          (fun _ => rfl) (fun _ => rfl) θ
      _ ↔ θ ∈ typeOverOf (L := L) A (Sum.elim tuple extra) := by
        unfold typeOverOf
        exact (mem_typeOf_iff_realize_sentence (Sum.elim tuple extra) θ).symm

/-- An isolator over the union `A ∪ B` also isolates the corresponding nested type over `B` in
the language where `A` is already named. -/
theorem IsIsolated.nested_of_adjoinSubtype {A B : Set M} {β : Type z}
    (extra : β → M)
    (hisolated : IsIsolated
      (typeOverOf (L := L) (adjoinTuple A ((↑) : B → M)) extra)) :
    IsIsolated (typeOverOf (L := L[[A]]) B extra) := by
  rcases hisolated with ⟨φ, hφ, hφunique⟩
  let flattened := (adjoinTupleVariablesLHom (L := L) A ((↑) : B → M) β).onSentence φ
  let merge := Transport.mergeConstants L[[A]] B β
  let nested : L[[A]][[B]][[β]].Sentence := merge.onSentence.symm flattened
  letI : (constantsOn A).Structure M := constantsOn.structure ((↑) : A → M)
  letI : (constantsOn B).Structure M := constantsOn.structure ((↑) : B → M)
  letI : (constantsOn β).Structure M := constantsOn.structure extra
  letI : (constantsOn (B ⊕ β)).Structure M :=
    constantsOn.structure (Sum.elim ((↑) : B → M) extra)
  letI : (constantsOn (adjoinTuple A ((↑) : B → M))).Structure M :=
    constantsOn.structure ((↑) : adjoinTuple A ((↑) : B → M) → M)
  refine ⟨nested, ?_, ?_⟩
  · unfold typeOverOf at hφ ⊢
    rw [mem_typeOf_iff_realize_sentence]
    have hflat : M ⊨ flattened := by
      exact (realize_adjoinTupleVariables A ((↑) : B → M) extra φ).2
        ((mem_typeOf_iff_realize_sentence extra φ).1 hφ)
    have hmerge : merge.toLHom.onSentence nested = flattened :=
      merge.onSentence.apply_symm_apply flattened
    apply (Transport.realize_mergeConstants L[[A]] B β ((↑) : B → M) extra nested).1
    rwa [hmerge]
  · intro q hnested
    obtain ⟨P, hP⟩ := exists_model_realizing q
    rcases hP with ⟨additional, hadditional⟩
    let candidate : B → P := parameterValue (L := L[[A]])
    let originalP : L[[A]][[B]].Structure P := P.struc
    let baseP : L[[A]].Structure P :=
      @LHom.reduct L[[A]] L[[A]][[B]] (L[[A]].lhomWithConstants B) P originalP
    let constantsP : (constantsOn B).Structure P := constantsOn.structure candidate
    let generatedP : L[[A]][[B]].Structure P :=
      @sumStructure L[[A]] (constantsOn B) P baseP constantsP
    have hgenerated : generatedP = originalP := by
      apply Structure.ext
      · funext n function
        rcases function with function | parameter
        · rfl
        · cases n with
          | zero =>
              funext tuple
              change candidate parameter =
                @Structure.funMap L[[A]][[B]] P originalP 0 (Sum.inr parameter)
                  tuple
              dsimp [candidate, parameterValue]
              rw [Unique.eq_default tuple]
          | succ n => exact isEmptyElim parameter
      · funext n relation
        rcases relation with relation | parameter
        · rfl
        · exact isEmptyElim parameter
    letI : L[[A]].Structure P := baseP
    letI : (constantsOn B).Structure P := constantsP
    letI : L[[A]][[B]].Structure P := originalP
    have hbase : P ⊨ TheoryOver (L := L) A := by
      rw [Theory.model_iff]
      intro θ hθ
      have hMθ : M ⊨ θ := mem_completeTheory.mp hθ
      have hMmap : M ⊨ (L[[A]].lhomWithConstants B).onSentence θ :=
        (Transport.realize_onSentence (L[[A]].lhomWithConstants B) θ).2 hMθ
      have hPmap : P ⊨ (L[[A]].lhomWithConstants B).onSentence θ := by
        exact (theoryOver_realize_iff B P _).2 hMmap
      exact (Transport.realize_onSentence (L[[A]].lhomWithConstants B) θ).1 hPmap
    letI : P ⊨ TheoryOver (L := L) A := hbase
    have hprefixEq :
        (TheoryOver (L := L) A).typeOf candidate =
          typeOverOf (L := L) A ((↑) : B → M) := by
      apply SetLike.ext
      intro θ
      calc
        θ ∈ (TheoryOver (L := L) A).typeOf candidate ↔
            @Sentence.Realize L[[A]][[B]] P generatedP θ :=
          mem_typeOf_iff_realize_sentence candidate θ
        _ ↔ @Sentence.Realize L[[A]][[B]] P originalP θ := by
          rw [hgenerated]
        _ ↔ M ⊨ θ := theoryOver_realize_iff B P θ
        _ ↔ θ ∈ typeOverOf (L := L) A ((↑) : B → M) := by
          unfold typeOverOf
          exact (mem_typeOf_iff_realize_sentence ((↑) : B → M) θ).symm
    let adjoined : adjoinTuple A ((↑) : B → M) → P :=
      adjoinTupleInterpretation A ((↑) : B → M)
        (parameterValue (L := L)) candidate
    letI : L.Structure P := (L.lhomWithConstants A).reduct P
    letI : (constantsOn (adjoinTuple A ((↑) : B → M))).Structure P :=
      constantsOn.structure adjoined
    letI : (constantsOn B).Structure P := constantsOn.structure candidate
    letI : (constantsOn β).Structure P := constantsOn.structure additional
    letI : (constantsOn (B ⊕ β)).Structure P :=
      constantsOn.structure (Sum.elim candidate additional)
    have hAdjoin : P ⊨ TheoryOver (L := L) (adjoinTuple A ((↑) : B → M)) :=
      models_theoryOver_adjoinTuple_of_typeOf_eq ((↑) : B → M) candidate hprefixEq
    letI : P ⊨ TheoryOver (L := L) (adjoinTuple A ((↑) : B → M)) := hAdjoin
    have hnestedRealize : P ⊨ nested := by
      rw [← hadditional] at hnested
      exact (mem_typeOf_iff_realize_sentence additional nested).1 hnested
    let generatedPβ : L[[A]][[B]][[β]].Structure P :=
      @sumStructure L[[A]][[B]] (constantsOn β) P generatedP
        (constantsOn.structure additional)
    let originalPβ : L[[A]][[B]][[β]].Structure P :=
      @sumStructure L[[A]][[B]] (constantsOn β) P originalP
        (constantsOn.structure additional)
    have hgeneratedβ : generatedPβ = originalPβ := by
      change
        @sumStructure L[[A]][[B]] (constantsOn β) P generatedP
            (constantsOn.structure additional) =
          @sumStructure L[[A]][[B]] (constantsOn β) P originalP
            (constantsOn.structure additional)
      rw [hgenerated]
    have hflatRealize : P ⊨ flattened := by
      have hmerge := (Transport.realize_mergeConstants L[[A]] B β candidate additional nested).2
        (show @Sentence.Realize L[[A]][[B]][[β]] P generatedPβ nested from by
          rw [hgeneratedβ]
          exact hnestedRealize)
      rwa [show merge.toLHom.onSentence nested = flattened from
        merge.onSentence.apply_symm_apply flattened] at hmerge
    have hφRealize : P ⊨ φ := by
      exact (realize_adjoinTupleVariables_typeModel A ((↑) : B → M)
        candidate additional φ).1 hflatRealize
    have hExtensionMem : φ ∈
        (TheoryOver (L := L) (adjoinTuple A ((↑) : B → M))).typeOf additional := by
      exact (mem_typeOf_iff_realize_sentence additional φ).2 hφRealize
    have hExtensionEq :
        (TheoryOver (L := L) (adjoinTuple A ((↑) : B → M))).typeOf additional =
          typeOverOf (L := L) (adjoinTuple A ((↑) : B → M)) extra :=
      hφunique _ hExtensionMem
    have hbaseP : ∀ a : A,
        adjoined (adjoinTupleBase A ((↑) : B → M) a) =
          parameterValue (L := L) a := by
      intro a
      exact adjoinTupleInterpretation_base_eq ((↑) : B → M) candidate a
    have htupleP : ∀ b : B,
        adjoined (adjoinTupleEntry A ((↑) : B → M) b) = candidate b := by
      intro b
      exact adjoinTupleInterpretation_entry_eq ((↑) : B → M) candidate hprefixEq b
    rw [← hadditional]
    apply SetLike.ext
    intro θ
    let flatθ := merge.toLHom.onSentence θ
    let restored := (restoreTupleVariablesLHom (L := L) A ((↑) : B → M) β).onSentence flatθ
    calc
      θ ∈ (TheoryOver (L := L[[A]]) B).typeOf additional ↔
          @Sentence.Realize L[[A]][[B]][[β]] P originalPβ θ :=
        mem_typeOf_iff_realize_sentence additional θ
      _ ↔ @Sentence.Realize L[[A]][[B]][[β]] P generatedPβ θ := by
        rw [hgeneratedβ]
      _ ↔ P ⊨ flatθ :=
        (Transport.realize_mergeConstants L[[A]] B β candidate additional θ).symm
      _ ↔ P ⊨ restored :=
        (realize_restoreTupleVariables A ((↑) : B → M) candidate additional adjoined
          hbaseP htupleP flatθ).symm
      _ ↔ restored ∈
          (TheoryOver (L := L) (adjoinTuple A ((↑) : B → M))).typeOf additional :=
        (mem_typeOf_iff_realize_sentence additional restored).symm
      _ ↔ restored ∈ typeOverOf (L := L)
          (adjoinTuple A ((↑) : B → M)) extra := by rw [hExtensionEq]
      _ ↔ M ⊨ restored := by
        unfold typeOverOf
        exact mem_typeOf_iff_realize_sentence extra restored
      _ ↔ M ⊨ flatθ := realize_restoreTupleVariables A ((↑) : B → M)
        ((↑) : B → M) extra ((↑) : adjoinTuple A ((↑) : B → M) → M)
        (fun _ => rfl) (fun _ => rfl) flatθ
      _ ↔ M ⊨ θ := Transport.realize_mergeConstants L[[A]] B β ((↑) : B → M)
        extra θ
      _ ↔ θ ∈ typeOverOf (L := L[[A]]) B extra := by
        unfold typeOverOf
        exact (mem_typeOf_iff_realize_sentence extra θ).symm



/-- An isolator only uses finitely many named parameters and remains isolating after restricting
to any intermediate parameter set containing that support. -/
theorem IsIsolated.restrict_parameters {A C : Set M} {β : Type w'} [Fintype β] [DecidableEq β]
    (tuple : β → M) (φ : L[[A]][[β]].Sentence)
    (hφ : φ ∈ typeOverOf (L := L) A tuple)
    (hφunique : ∀ q : TypeOver (L := L) A β, φ ∈ q →
      q = typeOverOf (L := L) A tuple)
    (hsupport : sentencePresentationParameterSet φ ⊆ C) (hCA : C ⊆ A) :
    IsIsolated (typeOverOf (L := L) C tuple) := by
  let B := C
  let ψ := sentencePresentationImageSentenceTo φ hsupport
  have hBA : B ⊆ A := hCA
  have hmap : (parameterInclusionVariablesLHom (L := L) hBA β).onSentence ψ = φ :=
    sentencePresentationImageSentenceTo_map φ hsupport hCA
  refine ⟨ψ, ?_, ?_⟩
  · unfold typeOverOf at hφ ⊢
    rw [mem_typeOf_iff_realize_sentence]
    apply (realize_parameterInclusionVariables_base hBA tuple ψ).1
    rw [hmap]
    exact (mem_typeOf_iff_realize_sentence tuple φ).1 hφ
  · intro q hq
    obtain ⟨Q, candidate, hcandidate⟩ := exists_model_realizing q
    rw [← hcandidate] at hq ⊢
    letI : (constantsOn β).Structure Q := constantsOn.structure candidate
    letI : L[[B]][[β]].Structure Q := inferInstance
    letI : L[[B]].Structure M := inferInstance
    have htransfer (θ : L[[B]][[β]].Sentence) :
        @Sentence.Realize L[[B]][[β]] M
          (@Language.withConstantsStructure L[[B]] M _ β
            (constantsOn.structure tuple)) θ → Q ⊨ θ := by
      intro hMθ
      by_contra hQθ
      let ρ : L[[B]][[β]].Sentence := ψ ⊓ θ.not
      let χ : L[[B]].Formula β := Formula.equivSentence.symm ρ
      have hQψ : Q ⊨ ψ :=
        (mem_typeOf_iff_realize_sentence candidate ψ).1 hq
      have hQρ : Q ⊨ ρ := by
        change Q ⊨ ψ ⊓ θ.not
        rw [Sentence.realize_inf, Sentence.realize_not]
        exact ⟨hQψ, hQθ⟩
      have hQexists : Q ⊨ χ.exClosure := by
        apply Formula.realize_exClosure_of_realize_equivSentence
        simpa only [χ, Equiv.apply_symm_apply] using hQρ
      have hMexists : M ⊨ χ.exClosure :=
        (theoryOver_realize_iff B Q χ.exClosure).1 hQexists
      obtain ⟨other, hother⟩ :=
        Formula.exists_realize_equivSentence_iff_realize_exClosure.mpr hMexists
      letI : (constantsOn β).Structure M := constantsOn.structure other
      letI : L[[B]][[β]].Structure M := inferInstance
      have hMρ : M ⊨ ρ := by
        simpa only [χ, Equiv.apply_symm_apply] using hother
      change M ⊨ ψ ⊓ θ.not at hMρ
      rw [Sentence.realize_inf] at hMρ
      have hMψ : M ⊨ ψ := hMρ.1
      have hMnotθ : M ⊨ θ.not := hMρ.2
      have hMφ : M ⊨ φ := by
        have hincluded := (realize_parameterInclusionVariables_base hBA other ψ).2 hMψ
        rwa [hmap] at hincluded
      have hotherType : typeOverOf (L := L) A other = typeOverOf (L := L) A tuple :=
        hφunique _ ((mem_typeOf_iff_realize_sentence other φ).2 hMφ)
      have hMθIncluded :=
        (realize_parameterInclusionVariables_base hBA tuple θ).2 hMθ
      have hθmem : (parameterInclusionVariablesLHom (L := L) hBA β).onSentence θ ∈
          typeOverOf (L := L) A tuple :=
        (mem_typeOf_iff_realize_sentence tuple _).2 hMθIncluded
      have hotherθIncluded :=
        (mem_typeOf_iff_realize_sentence other _).1 (hotherType.symm ▸ hθmem)
      have hotherθ :=
        (realize_parameterInclusionVariables_base hBA other θ).1 hotherθIncluded
      exact (by rw [Sentence.realize_not] at hMnotθ; exact hMnotθ hotherθ)
    apply SetLike.ext
    intro θ
    constructor
    · intro hQmem
      have hQθ : Q ⊨ θ := (mem_typeOf_iff_realize_sentence candidate θ).1 hQmem
      by_contra hMmem
      have hMnotMem : θ.not ∈ typeOverOf (L := L) B tuple :=
        (typeOverOf (L := L) B tuple).not_mem_iff θ |>.2 hMmem
      have hMnotθ :=
        (mem_typeOf_iff_realize_sentence tuple θ.not).1 hMnotMem
      have hQnotθ := htransfer θ.not hMnotθ
      exact (by rw [Sentence.realize_not] at hQnotθ; exact hQnotθ hQθ)
    · intro hMmem
      exact (mem_typeOf_iff_realize_sentence candidate θ).2
        (htransfer θ ((mem_typeOf_iff_realize_sentence tuple θ).1 hMmem))

/-- Isolation is invariant under a bijective reindexing of tuple variables. -/
theorem IsIsolated.reindex {A : Set M} {α : Type w'} {β : Type z}
    (equiv : α ≃ β) (tuple : β → M)
    (hisolated : IsIsolated (typeOverOf (L := L) A tuple)) :
    IsIsolated (typeOverOf (L := L) A (tuple ∘ equiv)) := by
  rcases hisolated with ⟨φ, hφ, hφunique⟩
  let g := Transport.constantsEquiv L[[A]] equiv
  let ψ : L[[A]][[α]].Sentence := g.onSentence.symm φ
  refine ⟨ψ, ?_, ?_⟩
  · unfold typeOverOf at hφ ⊢
    rw [mem_typeOf_iff_realize_sentence]
    letI : (constantsOn α).Structure M := constantsOn.structure (tuple ∘ equiv)
    letI : (constantsOn β).Structure M := constantsOn.structure tuple
    letI : g.toLHom.IsExpansionOn M := by
      constructor
      · intro n function xs
        rcases function with function | parameter
        · rfl
        · cases n with
          | zero => rfl
          | succ n => exact isEmptyElim parameter
      · intro n relation xs
        rcases relation with relation | parameter
        · rfl
        · exact isEmptyElim parameter
    apply (Transport.realize_onSentence g.toLHom ψ).1
    rw [show g.toLHom.onSentence ψ = φ from g.onSentence.apply_symm_apply φ]
    exact (mem_typeOf_iff_realize_sentence tuple φ).1 hφ
  · intro q hq
    obtain ⟨Q, candidate, hcandidate⟩ := exists_model_realizing q
    rw [← hcandidate] at hq ⊢
    let expanded : β → Q := candidate ∘ equiv.symm
    have hψrealize :
        letI : (constantsOn α).Structure Q := constantsOn.structure candidate
        Q ⊨ ψ :=
      (mem_typeOf_iff_realize_sentence candidate ψ).1 hq
    have hφrealize :
        letI : (constantsOn β).Structure Q := constantsOn.structure expanded
        Q ⊨ φ := by
      letI : (constantsOn α).Structure Q := constantsOn.structure candidate
      letI : (constantsOn β).Structure Q := constantsOn.structure expanded
      letI : g.toLHom.IsExpansionOn Q := by
        constructor
        · intro n function xs
          rcases function with function | parameter
          · rfl
          · cases n with
            | zero =>
                change expanded (equiv parameter) = candidate parameter
                exact congrArg candidate (equiv.symm_apply_apply parameter)
            | succ n => exact isEmptyElim parameter
        · intro n relation xs
          rcases relation with relation | parameter
          · rfl
          · exact isEmptyElim parameter
      have hmapped := (Transport.realize_onSentence g.toLHom ψ).2 hψrealize
      rwa [show g.toLHom.onSentence ψ = φ from g.onSentence.apply_symm_apply φ] at hmapped
    have hfull : (TheoryOver (L := L) A).typeOf expanded =
        typeOverOf (L := L) A tuple :=
      hφunique _ ((mem_typeOf_iff_realize_sentence expanded φ).2 hφrealize)
    letI : (constantsOn α).Structure Q := constantsOn.structure candidate
    letI : (constantsOn β).Structure Q := constantsOn.structure expanded
    letI : (constantsOn α).Structure M := constantsOn.structure (tuple ∘ equiv)
    letI : (constantsOn β).Structure M := constantsOn.structure tuple
    apply SetLike.ext
    intro θ
    let mapped := g.toLHom.onSentence θ
    calc
      θ ∈ (TheoryOver (L := L) A).typeOf candidate ↔ Q ⊨ θ :=
        mem_typeOf_iff_realize_sentence candidate θ
      _ ↔ Q ⊨ mapped := by
        letI : (constantsOn α).Structure Q := constantsOn.structure candidate
        letI : (constantsOn β).Structure Q := constantsOn.structure expanded
        letI : g.toLHom.IsExpansionOn Q := by
          constructor
          · intro n function xs
            rcases function with function | parameter
            · rfl
            · cases n with
              | zero =>
                  change expanded (equiv parameter) = candidate parameter
                  exact congrArg candidate (equiv.symm_apply_apply parameter)
              | succ n => exact isEmptyElim parameter
          · intro n relation xs
            rcases relation with relation | parameter
            · rfl
            · exact isEmptyElim parameter
        exact (Transport.realize_onSentence g.toLHom θ).symm
      _ ↔ mapped ∈ (TheoryOver (L := L) A).typeOf expanded :=
        (mem_typeOf_iff_realize_sentence expanded mapped).symm
      _ ↔ mapped ∈ typeOverOf (L := L) A tuple := by rw [hfull]
      _ ↔ M ⊨ mapped := mem_typeOf_iff_realize_sentence tuple mapped
      _ ↔ M ⊨ θ := by
        letI : (constantsOn α).Structure M := constantsOn.structure (tuple ∘ equiv)
        letI : (constantsOn β).Structure M := constantsOn.structure tuple
        letI : g.toLHom.IsExpansionOn M := by
          constructor
          · intro n function xs
            rcases function with function | parameter
            · rfl
            · cases n with
              | zero => rfl
              | succ n => exact isEmptyElim parameter
          · intro n relation xs
            rcases relation with relation | parameter
            · rfl
            · exact isEmptyElim parameter
        exact Transport.realize_onSentence g.toLHom θ
      _ ↔ θ ∈ typeOverOf (L := L) A (tuple ∘ equiv) :=
        (mem_typeOf_iff_realize_sentence (tuple ∘ equiv) θ).symm

/-- Every subtuple of an isolated sum type has isolated type. -/
theorem IsIsolated.prefix_of_sum {A : Set M} {α : Type w'} {β : Type z}
    [Fintype β] [DecidableEq β] (initial : α → M) (extra : β → M)
    (hisolated : IsIsolated
      (typeOverOf (L := L) A (Sum.elim initial extra))) :
    IsIsolated (typeOverOf (L := L) A initial) := by
  rcases hisolated with ⟨φ, hφ, hφunique⟩
  let merge := Transport.mergeConstants L[[A]] α β
  let nested : L[[A]][[α]][[β]].Sentence := merge.onSentence.symm φ
  let witnessFormula : L[[A]][[α]].Formula β := Formula.equivSentence.symm nested
  let projected : L[[A]][[α]].Sentence := witnessFormula.exClosure
  refine ⟨projected, ?_, ?_⟩
  · letI : (constantsOn α).Structure M := constantsOn.structure initial
    letI : L[[A]][[α]].Structure M := inferInstance
    unfold typeOverOf
    rw [mem_typeOf_iff_realize_sentence]
    apply Formula.exists_realize_equivSentence_iff_realize_exClosure.mp
    refine ⟨extra, ?_⟩
    have hφrealize :=
      (mem_typeOf_iff_realize_sentence (Sum.elim initial extra) φ).1 hφ
    have hnested :
        letI : (constantsOn α).Structure M := constantsOn.structure initial
        letI : (constantsOn β).Structure M := constantsOn.structure extra
        M ⊨ nested := by
      apply (Transport.realize_mergeConstants L[[A]] α β initial extra nested).1
      rwa [show merge.toLHom.onSentence nested = φ from
        merge.onSentence.apply_symm_apply φ]
    simpa only [witnessFormula, Equiv.apply_symm_apply] using hnested
  · intro q hq
    obtain ⟨Q, candidate, hcandidate⟩ := exists_model_realizing q
    rw [← hcandidate] at hq ⊢
    letI : (constantsOn α).Structure Q := constantsOn.structure candidate
    letI : L[[A]][[α]].Structure Q := inferInstance
    have hprojected :
        letI : (constantsOn α).Structure Q := constantsOn.structure candidate
        Q ⊨ projected :=
      (mem_typeOf_iff_realize_sentence candidate projected).1 hq
    obtain ⟨additional, hnested⟩ :=
      Formula.exists_realize_equivSentence_iff_realize_exClosure.mpr hprojected
    letI : (constantsOn (α ⊕ β)).Structure Q :=
      constantsOn.structure (Sum.elim candidate additional)
    letI : (constantsOn (α ⊕ β)).Structure M :=
      constantsOn.structure (Sum.elim initial extra)
    letI : (constantsOn α).Structure M := constantsOn.structure initial
    letI : L[[A]][[α]].Structure M := inferInstance
    have hnested' :
        letI : (constantsOn α).Structure Q := constantsOn.structure candidate
        letI : (constantsOn β).Structure Q := constantsOn.structure additional
        Q ⊨ nested := by
      simpa only [witnessFormula, Equiv.apply_symm_apply] using hnested
    have hφrealize :
        letI : (constantsOn (α ⊕ β)).Structure Q :=
          constantsOn.structure (Sum.elim candidate additional)
        Q ⊨ φ := by
      have hmerged :=
        (Transport.realize_mergeConstants L[[A]] α β candidate additional nested).2 hnested'
      rwa [show merge.toLHom.onSentence nested = φ from
        merge.onSentence.apply_symm_apply φ] at hmerged
    have hjoint :
        (TheoryOver (L := L) A).typeOf (Sum.elim candidate additional) =
          typeOverOf (L := L) A (Sum.elim initial extra) :=
      hφunique _ ((mem_typeOf_iff_realize_sentence
        (Sum.elim candidate additional) φ).2 hφrealize)
    apply SetLike.ext
    intro θ
    let included := (L[[A]].lhomWithConstantsMap
      (Sum.inl : α → α ⊕ β)).onSentence θ
    calc
      θ ∈ (TheoryOver (L := L) A).typeOf candidate ↔ Q ⊨ θ :=
        mem_typeOf_iff_realize_sentence candidate θ
      _ ↔ Q ⊨ included :=
        (realize_prefixTupleVariables candidate additional θ).symm
      _ ↔ included ∈ (TheoryOver (L := L) A).typeOf
          (Sum.elim candidate additional) :=
        (mem_typeOf_iff_realize_sentence (Sum.elim candidate additional) included).symm
      _ ↔ included ∈ typeOverOf (L := L) A (Sum.elim initial extra) := by
        rw [hjoint]
      _ ↔ M ⊨ included := by
        unfold typeOverOf
        exact mem_typeOf_iff_realize_sentence (Sum.elim initial extra) included
      _ ↔ M ⊨ θ := realize_prefixTupleVariables initial extra θ
      _ ↔ θ ∈ typeOverOf (L := L) A initial := by
        unfold typeOverOf
        exact (mem_typeOf_iff_realize_sentence initial θ).symm


/-- Projecting an isolated finite tuple to a subtype of its coordinates preserves isolation. -/
theorem IsIsolated.subtype_of_finite_subset {A : Set M} {C F : Set M} (hCF : C ⊆ F) (hF : F.Finite)
    (hisolated : IsIsolated (typeOverOf (L := L) A ((↑) : F → M))) :
    IsIsolated (typeOverOf (L := L) A ((↑) : C → M)) := by
  classical
  letI : Fintype ↥(F \ C) := (show (F \ C).Finite from hF.sdiff).fintype
  let partition := Equiv.Set.sumDiffSubset hCF
  have hsum := hisolated.reindex partition
  have htuple : ((↑) : F → M) ∘ partition =
      Sum.elim ((↑) : C → M) ((↑) : ↥(F \ C) → M) := by
    funext index
    rcases index with element | element <;> rfl
  rw [htuple] at hsum
  exact hsum.prefix_of_sum ((↑) : C → M) ((↑) : ↥(F \ C) → M)



omit [L.Structure M] [Nonempty M] in
/-- Renaming a finite block of constants according to their interpretations preserves semantics. -/
theorem realize_lhomWithConstantsMap {K : Language.{u, v}} {P : Type q}
    [K.Structure P] {α : Type w'} {β : Type z} (f : α → β)
    (values : β → P) (θ : K[[α]].Sentence) :
    letI : (constantsOn α).Structure P := constantsOn.structure (values ∘ f)
    letI : (constantsOn β).Structure P := constantsOn.structure values
    P ⊨ (K.lhomWithConstantsMap f).onSentence θ ↔ P ⊨ θ := by
  letI : (constantsOn α).Structure P := constantsOn.structure (values ∘ f)
  letI : (constantsOn β).Structure P := constantsOn.structure values
  letI : (LHom.constantsOnMap f).IsExpansionOn P :=
    constantsOnMap_isExpansionOn rfl
  letI : (K.lhomWithConstantsMap f).IsExpansionOn P :=
    LHom.sumMap_isExpansionOn _ _ P
  exact Transport.realize_onSentence (K.lhomWithConstantsMap f) θ


omit [L.Structure M] [Nonempty M] in
theorem realize_duplicateEqualities {K : Language.{u, v}} {P : Type q}
    [K.Structure P] {α : Type w'} [Finite α] (candidate : α → P) (g : α → α) :
    letI : (constantsOn α).Structure P := constantsOn.structure candidate
    P ⊨ Formula.equivSentence (L := K) (Formula.iInf fun i : α =>
      (Term.var i).equal (Term.var (g i))) ↔ ∀ i, candidate i = candidate (g i) := by
  letI : (constantsOn α).Structure P := constantsOn.structure candidate
  rw [Formula.realize_equivSentence]
  change (Formula.iInf fun i : α =>
    (Term.var i).equal (Term.var (g i))).Realize candidate ↔ _
  simp only [Formula.realize_iInf, Formula.realize_equal, Term.realize_var]

theorem IsIsolated.surjective_reindex {A : Set M} {α : Type w'} {β : Type z}
    [Fintype α] [DecidableEq α] (f : α → β) (hf : Function.Surjective f)
    (tuple : β → M) (hisolated : IsIsolated (typeOverOf (L := L) A tuple)) :
    IsIsolated (typeOverOf (L := L) A (tuple ∘ f)) := by
  rcases hisolated with ⟨φ, hφ, hφunique⟩
  let inverse : β → α := Function.surjInv hf
  have hinverse : Function.RightInverse inverse f := Function.rightInverse_surjInv hf
  let rename := L[[A]].lhomWithConstantsMap inverse
  let mapped := rename.onSentence φ
  let equalities : L[[A]].Formula α := Formula.iInf fun i : α =>
    (Term.var i).equal (Term.var (inverse (f i)))
  let equalitySentence : L[[A]][[α]].Sentence := Formula.equivSentence equalities
  let ψ := mapped ⊓ equalitySentence
  refine ⟨ψ, ?_, ?_⟩
  · unfold typeOverOf at hφ ⊢
    rw [mem_typeOf_iff_realize_sentence]
    letI : (constantsOn α).Structure M := constantsOn.structure (tuple ∘ f)
    change M ⊨ mapped ⊓ equalitySentence
    rw [Sentence.realize_inf]
    constructor
    · have htuple : (tuple ∘ f) ∘ inverse = tuple := by
        funext b
        simp [Function.comp_apply, hinverse b]
      have hsourceRealize :
          letI : (constantsOn β).Structure M :=
            constantsOn.structure ((tuple ∘ f) ∘ inverse)
          M ⊨ φ := by
        rw [htuple]
        exact (mem_typeOf_iff_realize_sentence tuple φ).1 hφ
      exact (realize_lhomWithConstantsMap inverse (tuple ∘ f) φ).2 hsourceRealize
    · apply (realize_duplicateEqualities (tuple ∘ f) (fun i => inverse (f i))).2
      intro i
      simp [Function.comp_apply, hinverse (f i)]
  · intro q hq
    obtain ⟨Q, candidate, hcandidate⟩ := exists_model_realizing q
    rw [← hcandidate] at hq ⊢
    letI : (constantsOn α).Structure Q := constantsOn.structure candidate
    have hψrealize := (mem_typeOf_iff_realize_sentence candidate ψ).1 hq
    change Q ⊨ mapped ⊓ equalitySentence at hψrealize
    rw [Sentence.realize_inf] at hψrealize
    let source : β → Q := candidate ∘ inverse
    have hφrealize :
        letI : (constantsOn β).Structure Q := constantsOn.structure source
        Q ⊨ φ := by
      exact (realize_lhomWithConstantsMap inverse candidate φ).1 hψrealize.1
    have hsourceType : (TheoryOver (L := L) A).typeOf source =
        typeOverOf (L := L) A tuple :=
      hφunique _ ((mem_typeOf_iff_realize_sentence source φ).2 hφrealize)
    have hcandidateEq : candidate = source ∘ f := by
      funext i
      exact (realize_duplicateEqualities candidate (fun i => inverse (f i))).1 hψrealize.2 i
    rw [hcandidateEq]
    letI : (constantsOn α).Structure Q := constantsOn.structure (source ∘ f)
    letI : (constantsOn β).Structure Q := constantsOn.structure source
    letI : (constantsOn α).Structure M := constantsOn.structure (tuple ∘ f)
    letI : (constantsOn β).Structure M := constantsOn.structure tuple
    apply SetLike.ext
    intro θ
    let variableMap := L[[A]].lhomWithConstantsMap f
    calc
      θ ∈ (TheoryOver (L := L) A).typeOf (source ∘ f) ↔ Q ⊨ θ :=
        mem_typeOf_iff_realize_sentence (source ∘ f) θ
      _ ↔ Q ⊨ variableMap.onSentence θ :=
        (realize_lhomWithConstantsMap f source θ).symm
      _ ↔ variableMap.onSentence θ ∈ (TheoryOver (L := L) A).typeOf source :=
        (mem_typeOf_iff_realize_sentence source _).symm
      _ ↔ variableMap.onSentence θ ∈ typeOverOf (L := L) A tuple := by rw [hsourceType]
      _ ↔ M ⊨ variableMap.onSentence θ := mem_typeOf_iff_realize_sentence tuple _
      _ ↔ M ⊨ θ := realize_lhomWithConstantsMap f tuple θ
      _ ↔ θ ∈ typeOverOf (L := L) A (tuple ∘ f) :=
        (mem_typeOf_iff_realize_sentence (tuple ∘ f) θ).symm

omit [Nonempty M] in
/-- Removing an empty parameter block from an isolated realized type preserves isolation. -/
theorem ModelType.isIsolated_typeOf_of_emptyParameters {A : Set M}
    (P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A))
    {β : Type w'} (tuple : β → P)
    (hisolated : IsIsolated
      (typeOverOf (L := L[[A]]) (∅ : Set P) tuple)) :
    IsIsolated ((TheoryOver (L := L) A).typeOf tuple) := by
  rcases hisolated with ⟨φ, hφ, hφunique⟩
  let E : Set P := ∅
  let add := LEquiv.addEmptyConstants L[[A]] E
  let addVariables := Transport.addConstants add β
  let ψ : L[[A]][[β]].Sentence := addVariables.onSentence.symm φ
  refine ⟨ψ, ?_, ?_⟩
  · letI : (constantsOn E).Structure P := constantsOn.structure ((↑) : E → P)
    letI : L[[A]][[E]].Structure P := inferInstance
    letI : (constantsOn β).Structure P := constantsOn.structure tuple
    rw [mem_typeOf_iff_realize_sentence]
    letI : add.toLHom.IsExpansionOn P := by infer_instance
    letI : addVariables.toLHom.IsExpansionOn P := by
      change (add.toLHom.addConstants β).IsExpansionOn P
      infer_instance
    apply (Transport.realize_onSentence addVariables.toLHom ψ).1
    rw [show addVariables.toLHom.onSentence ψ = φ from
      addVariables.onSentence.apply_symm_apply φ]
    exact (mem_typeOf_iff_realize_sentence tuple φ).1 hφ
  · intro q hq
    obtain ⟨Q, candidate, hcandidate⟩ := exists_model_realizing q
    rw [← hcandidate] at hq ⊢
    letI : (constantsOn E).Structure P := constantsOn.structure ((↑) : E → P)
    letI : L[[A]][[E]].Structure P := inferInstance
    letI : (constantsOn E).Structure Q := constantsOn.structure (fun e : E => isEmptyElim e)
    letI : L[[A]][[E]].Structure Q := inferInstance
    letI : (constantsOn β).Structure Q := constantsOn.structure candidate
    letI : add.toLHom.IsExpansionOn P := by infer_instance
    letI : add.toLHom.IsExpansionOn Q := by
      refine { map_onFunction := ?_, map_onRelation := ?_ }
      · intro n function xs
        rfl
      · intro n relation xs
        rfl
    have hQempty : Q ⊨ TheoryOver (L := L[[A]]) E := by
      rw [Theory.model_iff]
      intro θ hθ
      let χ : L[[A]].Sentence := add.onSentence.symm θ
      have hPθ : P ⊨ θ := mem_completeTheory.mp hθ
      have hPχ : P ⊨ χ := by
        apply (Transport.realize_onSentence add.toLHom χ).1
        rwa [show add.toLHom.onSentence χ = θ from add.onSentence.apply_symm_apply θ]
      have hQχ : Q ⊨ χ :=
        (theoryOver_realize_iff A Q χ).2 ((theoryOver_realize_iff A P χ).1 hPχ)
      have hQθ := (Transport.realize_onSentence add.toLHom χ).2 hQχ
      rwa [show add.toLHom.onSentence χ = θ from add.onSentence.apply_symm_apply θ] at hQθ
    letI : Q ⊨ TheoryOver (L := L[[A]]) E := hQempty
    letI : addVariables.toLHom.IsExpansionOn Q := by
      change (add.toLHom.addConstants β).IsExpansionOn Q
      infer_instance
    have hψrealize := (mem_typeOf_iff_realize_sentence candidate ψ).1 hq
    have hφrealize :
        letI : (constantsOn β).Structure Q := constantsOn.structure candidate
        Q ⊨ φ := by
      have hmapped := (Transport.realize_onSentence addVariables.toLHom ψ).2 hψrealize
      rwa [show addVariables.toLHom.onSentence ψ = φ from
        addVariables.onSentence.apply_symm_apply φ] at hmapped
    have hemptyType :
        (TheoryOver (L := L[[A]]) E).typeOf candidate =
          typeOverOf (L := L[[A]]) E tuple :=
      hφunique _ ((mem_typeOf_iff_realize_sentence candidate φ).2 hφrealize)
    apply SetLike.ext
    intro θ
    let mapped := addVariables.toLHom.onSentence θ
    letI : (constantsOn β).Structure Q := constantsOn.structure candidate
    letI : (constantsOn β).Structure P := constantsOn.structure tuple
    letI : addVariables.toLHom.IsExpansionOn P := by
      change (add.toLHom.addConstants β).IsExpansionOn P
      infer_instance
    calc
      θ ∈ (TheoryOver (L := L) A).typeOf candidate ↔ Q ⊨ θ :=
        mem_typeOf_iff_realize_sentence candidate θ
      _ ↔ Q ⊨ mapped := (Transport.realize_onSentence addVariables.toLHom θ).symm
      _ ↔ mapped ∈ (TheoryOver (L := L[[A]]) E).typeOf candidate :=
        (mem_typeOf_iff_realize_sentence candidate mapped).symm
      _ ↔ mapped ∈ typeOverOf (L := L[[A]]) E tuple := by rw [hemptyType]
      _ ↔ P ⊨ mapped := mem_typeOf_iff_realize_sentence tuple mapped
      _ ↔ P ⊨ θ := Transport.realize_onSentence addVariables.toLHom θ
      _ ↔ θ ∈ (TheoryOver (L := L) A).typeOf tuple :=
        (mem_typeOf_iff_realize_sentence tuple θ).symm

end IsolationComposition

/-- A complete type is topologically isolated when its singleton is open in the type space. -/
def IsTopologicallyIsolated {A : Set M} {β : Type z}
    (p : TypeOver (L := L) A β) : Prop :=
  IsOpen ({p} : Set (TypeOver (L := L) A β))

theorem isIsolated_iff_isOpen_singleton {A : Set M} {β : Type z}
    (p : TypeOver (L := L) A β) :
    IsIsolated p ↔ IsOpen ({p} : Set (TypeOver (L := L) A β)) := by
  rw [isIsolated_iff_unique]
  constructor
  · rintro ⟨φ, _, hφ⟩
    rw [← hφ]
    exact CompleteType.isOpen_typesWith φ
  · intro hp
    obtain ⟨_, ⟨φ, rfl⟩, hpφ, hφ⟩ :=
      CompleteType.isTopologicalBasis_range_typesWith.exists_subset_of_mem_open
        (show p ∈ ({p} : Set (TypeOver (L := L) A β)) by simp) hp
    refine ⟨φ, hpφ, Set.Subset.antisymm hφ ?_⟩
    rintro q rfl
    exact hpφ

theorem isIsolated_iff_isTopologicallyIsolated {A : Set M} {β : Type z}
    (p : TypeOver (L := L) A β) :
    IsIsolated p ↔ IsTopologicallyIsolated p := by
  exact isIsolated_iff_isOpen_singleton p

/-- The isolated points in a complete type space. -/
def isolatedTypes (A : Set M) (β : Type z) : Set (TypeOver (L := L) A β) :=
  {p | IsIsolated p}

@[simp]
theorem mem_isolatedTypes {A : Set M} {β : Type z} {p : TypeOver (L := L) A β} :
    p ∈ isolatedTypes (L := L) A β ↔ IsIsolated p :=
  Iff.rfl

/-- Isolated types are dense when every nonempty open set in the type space contains one. -/
def IsolatedTypesDense (A : Set M) (β : Type z) : Prop :=
  Dense (isolatedTypes (L := L) A β)

theorem isolatedTypesDense_iff (A : Set M) (β : Type z) :
    IsolatedTypesDense (L := L) A β ↔
      ∀ φ : L[[A]][[β]].Sentence,
        ((TheoryOver (L := L) A).typesWith φ).Nonempty →
          ∃ p : TypeOver (L := L) A β, φ ∈ p ∧ IsIsolated p := by
  rw [IsolatedTypesDense,
    CompleteType.isTopologicalBasis_range_typesWith.dense_iff]
  constructor
  · intro h φ hφ
    obtain ⟨p, hpφ, hp⟩ := h _ ⟨φ, rfl⟩ hφ
    exact ⟨p, hpφ, hp⟩
  · rintro h _ ⟨φ, rfl⟩ hφ
    obtain ⟨p, hpφ, hp⟩ := h φ hφ
    exact ⟨p, hpφ, hp⟩

theorem isolatedTypesDense_of_countable (A : Set M) (β : Type z)
    [Countable (TypeOver (L := L) A β)] :
    IsolatedTypesDense (L := L) A β := by
  have hdense := dense_topologicallyIsolatedPoints (TypeOver (L := L) A β)
  have heq : topologicallyIsolatedPoints (TypeOver (L := L) A β) =
      isolatedTypes (L := L) A β := by
    ext p
    exact (isIsolated_iff_isOpen_singleton p).symm
  rwa [heq] at hdense

theorem isolatedTypesDense_of_mk_le_aleph0 (A : Set M) (β : Type z)
    (hβ : #(TypeOver (L := L) A β) ≤ ℵ₀) :
    IsolatedTypesDense (L := L) A β := by
  letI : Countable (TypeOver (L := L) A β) := countable_of_mk_le_aleph0 hβ
  exact isolatedTypesDense_of_countable A β

theorem omegaStable_countable_oneTypes {T : L.Theory} (hω : OmegaStable T)
    (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) (hA : #A ≤ ℵ₀) :
    Countable (TypeOver (L := L) A (Fin 1)) :=
  countable_of_mk_le_aleph0 (hω N A hA)

theorem OmegaStable.isolatedTypesDense_one {T : L.Theory} (hω : OmegaStable T)
    (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) (hA : #A ≤ ℵ₀) :
    IsolatedTypesDense (L := L) A (Fin 1) :=
  isolatedTypesDense_of_mk_le_aleph0 A (Fin 1) (hω N A hA)

theorem OmegaStable.exists_isolated_oneType_extending {T : L.Theory} (hω : OmegaStable T)
    (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) (hA : #A ≤ ℵ₀)
    (φ : L[[A]][[Fin 1]].Sentence) (hφ : ((TheoryOver (L := L) A).typesWith φ).Nonempty) :
    ∃ p : TypeOver (L := L) A (Fin 1), φ ∈ p ∧ IsIsolated p :=
  (isolatedTypesDense_iff A (Fin 1)).mp (hω.isolatedTypesDense_one N A hA) φ hφ

theorem exists_sentence_splitting_nonisolated_open {A : Set M} {β : Type z}
    {φ : L[[A]][[β]].Sentence}
    (hφ : ((TheoryOver (L := L) A).typesWith φ).Nonempty)
    (hno : ∀ p : TypeOver (L := L) A β, φ ∈ p → ¬IsIsolated p) :
    ∃ ψ : L[[A]][[β]].Sentence,
      ((TheoryOver (L := L) A).typesWith (φ ⊓ ψ)).Nonempty ∧
        ((TheoryOver (L := L) A).typesWith (φ ⊓ ∼ψ)).Nonempty := by
  obtain ⟨p, hp⟩ := hφ
  have hother : ∃ q : TypeOver (L := L) A β, φ ∈ q ∧ q ≠ p := by
    by_contra h
    have hall : ∀ q : TypeOver (L := L) A β, φ ∈ q → q = p := by
      intro q hq
      by_contra hqp
      exact h ⟨q, hq, hqp⟩
    exact hno p hp ⟨φ, hp, hall⟩
  obtain ⟨q, hq, hqp⟩ := hother
  have hdiff : ∃ ψ : L[[A]][[β]].Sentence, ¬(ψ ∈ p ↔ ψ ∈ q) := by
    apply Classical.not_forall.mp
    intro h
    exact hqp (SetLike.ext h).symm
  obtain ⟨ψ, hψ⟩ := hdiff
  by_cases hpψ : ψ ∈ p
  · have hqψ : ψ ∉ q := by
      intro hqψ
      exact hψ ⟨fun _ => hqψ, fun _ => hpψ⟩
    refine ⟨ψ, ?_, ?_⟩
    · rw [Theory.CompleteType.typesWith_inf]
      exact ⟨p, hp, hpψ⟩
    · rw [Theory.CompleteType.typesWith_inf, Theory.CompleteType.typesWith_not]
      exact ⟨q, hq, hqψ⟩
  · have hqψ : ψ ∈ q := by
      by_contra hqψ
      exact hψ (iff_of_false hpψ hqψ)
    refine ⟨ψ, ?_, ?_⟩
    · rw [Theory.CompleteType.typesWith_inf]
      exact ⟨q, hq, hqψ⟩
    · rw [Theory.CompleteType.typesWith_inf, Theory.CompleteType.typesWith_not]
      exact ⟨p, hp, hpψ⟩

structure NonisolatedSplittingNode {A : Set M} {β : Type z}
    (root : L[[A]][[β]].Sentence) where
  sentence : L[[A]][[β]].Sentence
  nonempty : ((TheoryOver (L := L) A).typesWith sentence).Nonempty
  subset_root : (TheoryOver (L := L) A).typesWith sentence ⊆
    (TheoryOver (L := L) A).typesWith root

def nonisolatedSplittingRoot {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hroot : ((TheoryOver (L := L) A).typesWith root).Nonempty) :
    NonisolatedSplittingNode (L := L) root where
  sentence := root
  nonempty := hroot
  subset_root := fun _ h => h

noncomputable def nonisolatedSplittingSeparator {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p)
    (node : NonisolatedSplittingNode (L := L) root) : L[[A]][[β]].Sentence :=
  Classical.choose (exists_sentence_splitting_nonisolated_open node.nonempty
    fun p hp => hno p (node.subset_root hp))

theorem nonisolatedSplittingSeparator_spec {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p)
    (node : NonisolatedSplittingNode (L := L) root) :
    ((TheoryOver (L := L) A).typesWith
        (node.sentence ⊓ nonisolatedSplittingSeparator hno node)).Nonempty ∧
      ((TheoryOver (L := L) A).typesWith
        (node.sentence ⊓ ∼(nonisolatedSplittingSeparator hno node))).Nonempty :=
  Classical.choose_spec (exists_sentence_splitting_nonisolated_open node.nonempty
    fun p hp => hno p (node.subset_root hp))

noncomputable def nonisolatedSplittingChild {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p)
    (node : NonisolatedSplittingNode (L := L) root) (bit : Bool) :
    NonisolatedSplittingNode (L := L) root where
  sentence := if bit then
    node.sentence ⊓ ∼(nonisolatedSplittingSeparator hno node)
  else
    node.sentence ⊓ nonisolatedSplittingSeparator hno node
  nonempty := by
    cases bit
    · exact (nonisolatedSplittingSeparator_spec hno node).1
    · exact (nonisolatedSplittingSeparator_spec hno node).2
  subset_root := by
    intro p hp
    apply node.subset_root
    cases bit
    · simp only [Bool.false_eq_true, if_false] at hp
      rw [Theory.CompleteType.typesWith_inf] at hp
      exact hp.1
    · simp only [if_true] at hp
      rw [Theory.CompleteType.typesWith_inf] at hp
      exact hp.1

noncomputable def nonisolatedSplittingTreeNode {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hroot : ((TheoryOver (L := L) A).typesWith root).Nonempty)
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p) :
    List Bool → NonisolatedSplittingNode (L := L) root
  | [] => nonisolatedSplittingRoot hroot
  | bit :: path => nonisolatedSplittingChild hno
      (nonisolatedSplittingTreeNode hroot hno path) bit

@[simp]
theorem nonisolatedSplittingTreeNode_nil {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hroot : ((TheoryOver (L := L) A).typesWith root).Nonempty)
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p) :
    nonisolatedSplittingTreeNode hroot hno [] = nonisolatedSplittingRoot hroot :=
  rfl

@[simp]
theorem nonisolatedSplittingTreeNode_cons {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hroot : ((TheoryOver (L := L) A).typesWith root).Nonempty)
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p)
    (bit : Bool) (path : List Bool) :
    nonisolatedSplittingTreeNode hroot hno (bit :: path) =
      nonisolatedSplittingChild hno
        (nonisolatedSplittingTreeNode hroot hno path) bit :=
  rfl

noncomputable def nonisolatedSplittingTreeParameterSet {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hroot : ((TheoryOver (L := L) A).typesWith root).Nonempty)
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p) : Set M :=
  sentencePresentationParameterSet root ∪
    ⋃ path : List Bool, sentencePresentationParameterSet
      (nonisolatedSplittingSeparator hno
        (nonisolatedSplittingTreeNode hroot hno path))

theorem nonisolatedSplittingTreeParameterSet_subset {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hroot : ((TheoryOver (L := L) A).typesWith root).Nonempty)
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p) :
    nonisolatedSplittingTreeParameterSet hroot hno ⊆ A := by
  intro a ha
  rcases ha with ha | ha
  · exact sentencePresentationParameterSet_subset root ha
  · obtain ⟨path, ha⟩ := Set.mem_iUnion.mp ha
    exact sentencePresentationParameterSet_subset
      (nonisolatedSplittingSeparator hno
        (nonisolatedSplittingTreeNode hroot hno path)) ha

theorem nonisolatedSplittingTreeParameterSet_countable {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hroot : ((TheoryOver (L := L) A).typesWith root).Nonempty)
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p) :
    Countable (nonisolatedSplittingTreeParameterSet hroot hno) := by
  have hcount : Set.Countable (nonisolatedSplittingTreeParameterSet hroot hno) :=
    (sentencePresentationParameterSet_finite root).countable.union
    (Set.countable_iUnion fun path =>
      (sentencePresentationParameterSet_finite
        (nonisolatedSplittingSeparator hno
          (nonisolatedSplittingTreeNode hroot hno path))).countable)
  letI : Encodable (nonisolatedSplittingTreeParameterSet hroot hno) := hcount.toEncodable
  infer_instance

theorem rootParameterSet_subset_splittingTreeParameterSet {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hroot : ((TheoryOver (L := L) A).typesWith root).Nonempty)
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p) :
    sentencePresentationParameterSet root ⊆
      nonisolatedSplittingTreeParameterSet hroot hno :=
  Set.subset_union_left

theorem separatorParameterSet_subset_splittingTreeParameterSet {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hroot : ((TheoryOver (L := L) A).typesWith root).Nonempty)
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p)
    (path : List Bool) :
    sentencePresentationParameterSet
        (nonisolatedSplittingSeparator hno
          (nonisolatedSplittingTreeNode hroot hno path)) ⊆
      nonisolatedSplittingTreeParameterSet hroot hno := by
  intro a ha
  apply Or.inr
  exact Set.mem_iUnion.2 ⟨path, ha⟩

noncomputable def nonisolatedSplittingTreeRootSentence {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hroot : ((TheoryOver (L := L) A).typesWith root).Nonempty)
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p) :
    L[[nonisolatedSplittingTreeParameterSet hroot hno]][[β]].Sentence :=
  sentencePresentationImageSentenceTo root
    (rootParameterSet_subset_splittingTreeParameterSet hroot hno)

noncomputable def nonisolatedSplittingTreeSeparatorSentence {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hroot : ((TheoryOver (L := L) A).typesWith root).Nonempty)
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p)
    (path : List Bool) :
    L[[nonisolatedSplittingTreeParameterSet hroot hno]][[β]].Sentence :=
  sentencePresentationImageSentenceTo
    (nonisolatedSplittingSeparator hno
      (nonisolatedSplittingTreeNode hroot hno path))
    (separatorParameterSet_subset_splittingTreeParameterSet hroot hno path)

noncomputable def nonisolatedSplittingTreeSentence {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hroot : ((TheoryOver (L := L) A).typesWith root).Nonempty)
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p) :
    List Bool → L[[nonisolatedSplittingTreeParameterSet hroot hno]][[β]].Sentence
  | [] => nonisolatedSplittingTreeRootSentence hroot hno
  | bit :: path => if bit then
      nonisolatedSplittingTreeSentence hroot hno path ⊓
        ∼(nonisolatedSplittingTreeSeparatorSentence hroot hno path)
    else
      nonisolatedSplittingTreeSentence hroot hno path ⊓
        nonisolatedSplittingTreeSeparatorSentence hroot hno path

theorem nonisolatedSplittingTreeSentence_map {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hroot : ((TheoryOver (L := L) A).typesWith root).Nonempty)
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p)
    (path : List Bool) :
    (parameterInclusionVariablesLHom (L := L)
      (nonisolatedSplittingTreeParameterSet_subset hroot hno) β).onSentence
        (nonisolatedSplittingTreeSentence hroot hno path) =
      (nonisolatedSplittingTreeNode hroot hno path).sentence := by
  induction path with
  | nil =>
      exact sentencePresentationImageSentenceTo_map root
        (rootParameterSet_subset_splittingTreeParameterSet hroot hno)
        (nonisolatedSplittingTreeParameterSet_subset hroot hno)
  | cons bit path ih =>
      cases bit
      · change (parameterInclusionVariablesLHom (L := L)
            (nonisolatedSplittingTreeParameterSet_subset hroot hno) β).onSentence
            (nonisolatedSplittingTreeSentence hroot hno path) ⊓
          (parameterInclusionVariablesLHom (L := L)
            (nonisolatedSplittingTreeParameterSet_subset hroot hno) β).onSentence
            (nonisolatedSplittingTreeSeparatorSentence hroot hno path) =
        (nonisolatedSplittingTreeNode hroot hno path).sentence ⊓
          nonisolatedSplittingSeparator hno
            (nonisolatedSplittingTreeNode hroot hno path)
        rw [ih]
        exact congrArg ((nonisolatedSplittingTreeNode hroot hno path).sentence ⊓ ·)
          (sentencePresentationImageSentenceTo_map
            (nonisolatedSplittingSeparator hno
              (nonisolatedSplittingTreeNode hroot hno path))
            (separatorParameterSet_subset_splittingTreeParameterSet hroot hno path)
            (nonisolatedSplittingTreeParameterSet_subset hroot hno))
      · change (parameterInclusionVariablesLHom (L := L)
            (nonisolatedSplittingTreeParameterSet_subset hroot hno) β).onSentence
            (nonisolatedSplittingTreeSentence hroot hno path) ⊓
          ∼((parameterInclusionVariablesLHom (L := L)
            (nonisolatedSplittingTreeParameterSet_subset hroot hno) β).onSentence
              (nonisolatedSplittingTreeSeparatorSentence hroot hno path)) =
        (nonisolatedSplittingTreeNode hroot hno path).sentence ⊓
          ∼(nonisolatedSplittingSeparator hno
            (nonisolatedSplittingTreeNode hroot hno path))
        rw [ih]
        exact congrArg (fun sentence =>
          (nonisolatedSplittingTreeNode hroot hno path).sentence ⊓ ∼sentence)
          (sentencePresentationImageSentenceTo_map
            (nonisolatedSplittingSeparator hno
              (nonisolatedSplittingTreeNode hroot hno path))
            (separatorParameterSet_subset_splittingTreeParameterSet hroot hno path)
            (nonisolatedSplittingTreeParameterSet_subset hroot hno))

theorem nonisolatedSplittingChild_subset_parent {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p)
    (node : NonisolatedSplittingNode (L := L) root) (bit : Bool) :
    (TheoryOver (L := L) A).typesWith
        (nonisolatedSplittingChild hno node bit).sentence ⊆
      (TheoryOver (L := L) A).typesWith node.sentence := by
  intro p hp
  cases bit
  · simp only [nonisolatedSplittingChild, Bool.false_eq_true, if_false] at hp
    rw [Theory.CompleteType.typesWith_inf] at hp
    exact hp.1
  · simp only [nonisolatedSplittingChild, if_true] at hp
    rw [Theory.CompleteType.typesWith_inf] at hp
    exact hp.1

def nonisolatedSplittingBranchPath (branch : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => branch n :: nonisolatedSplittingBranchPath branch n

@[simp]
theorem nonisolatedSplittingBranchPath_zero (branch : ℕ → Bool) :
    nonisolatedSplittingBranchPath branch 0 = [] :=
  rfl

@[simp]
theorem nonisolatedSplittingBranchPath_succ (branch : ℕ → Bool) (n : ℕ) :
    nonisolatedSplittingBranchPath branch (n + 1) =
      branch n :: nonisolatedSplittingBranchPath branch n :=
  rfl

theorem nonisolatedSplittingBranch_iInter_nonempty {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hroot : ((TheoryOver (L := L) A).typesWith root).Nonempty)
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p)
    (branch : ℕ → Bool) :
    (⋂ n : ℕ, (TheoryOver (L := L) A).typesWith
      (nonisolatedSplittingTreeNode hroot hno
        (nonisolatedSplittingBranchPath branch n)).sentence).Nonempty := by
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
  · intro n
    exact nonisolatedSplittingChild_subset_parent hno
      (nonisolatedSplittingTreeNode hroot hno
        (nonisolatedSplittingBranchPath branch n)) (branch n)
  · intro n
    exact (nonisolatedSplittingTreeNode hroot hno
      (nonisolatedSplittingBranchPath branch n)).nonempty
  · exact (CompleteType.isClosed_typesWith _).isCompact
  · intro n
    exact CompleteType.isClosed_typesWith _

noncomputable def nonisolatedSplittingBranchType {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hroot : ((TheoryOver (L := L) A).typesWith root).Nonempty)
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p)
    (branch : ℕ → Bool) : TypeOver (L := L) A β :=
  Classical.choose (nonisolatedSplittingBranch_iInter_nonempty hroot hno branch)

theorem nonisolatedSplittingBranchType_mem {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hroot : ((TheoryOver (L := L) A).typesWith root).Nonempty)
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p)
    (branch : ℕ → Bool) (n : ℕ) :
    (nonisolatedSplittingTreeNode hroot hno
      (nonisolatedSplittingBranchPath branch n)).sentence ∈
        nonisolatedSplittingBranchType hroot hno branch := by
  exact Set.mem_iInter.mp
    (Classical.choose_spec (nonisolatedSplittingBranch_iInter_nonempty hroot hno branch)) n

noncomputable def nonisolatedSplittingRestrictedBranchType {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hroot : ((TheoryOver (L := L) A).typesWith root).Nonempty)
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p)
    (branch : ℕ → Bool) :
    TypeOver (L := L) (nonisolatedSplittingTreeParameterSet hroot hno) β :=
  restrictType (nonisolatedSplittingTreeParameterSet_subset hroot hno)
    (nonisolatedSplittingBranchType hroot hno branch)

theorem nonisolatedSplittingRestrictedBranchType_mem {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hroot : ((TheoryOver (L := L) A).typesWith root).Nonempty)
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p)
    (branch : ℕ → Bool) (n : ℕ) :
    nonisolatedSplittingTreeSentence hroot hno
        (nonisolatedSplittingBranchPath branch n) ∈
      nonisolatedSplittingRestrictedBranchType hroot hno branch := by
  rw [nonisolatedSplittingRestrictedBranchType, mem_restrictType_iff,
    nonisolatedSplittingTreeSentence_map]
  exact nonisolatedSplittingBranchType_mem hroot hno branch n

theorem nonisolatedSplittingBranchPath_eq_of_lt
    (left right : ℕ → Bool) (n : ℕ)
    (h : ∀ m < n, left m = right m) :
    nonisolatedSplittingBranchPath left n =
      nonisolatedSplittingBranchPath right n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [nonisolatedSplittingBranchPath_succ,
        nonisolatedSplittingBranchPath_succ, h n (Nat.lt_succ_self n)]
      exact congrArg (List.cons (right n))
        (ih fun m hm => h m (Nat.lt_succ_of_lt hm))

theorem CompleteType.right_mem_of_inf_mem {T : L.Theory} {β : Type z}
    {p : T.CompleteType β} {φ ψ : L[[β]].Sentence} (h : φ ⊓ ψ ∈ p) : ψ ∈ p := by
  change p ∈ T.typesWith (φ ⊓ ψ) at h
  rw [Theory.CompleteType.typesWith_inf] at h
  exact h.2

theorem nonisolatedSplittingRestrictedBranchType_injective {A : Set M} {β : Type z}
    {root : L[[A]][[β]].Sentence}
    (hroot : ((TheoryOver (L := L) A).typesWith root).Nonempty)
    (hno : ∀ p : TypeOver (L := L) A β, root ∈ p → ¬IsIsolated p) :
    Function.Injective (nonisolatedSplittingRestrictedBranchType hroot hno) := by
  intro left right heq
  by_contra hne
  have hexists : ∃ n, left n ≠ right n := Function.ne_iff.mp hne
  let n := Nat.find hexists
  have hdiff : left n ≠ right n := Nat.find_spec hexists
  have hprevious : ∀ m < n, left m = right m := by
    intro m hm
    exact not_ne_iff.mp (Nat.find_min hexists hm)
  have hpath : nonisolatedSplittingBranchPath left n =
      nonisolatedSplittingBranchPath right n :=
    nonisolatedSplittingBranchPath_eq_of_lt left right n hprevious
  have hleft := nonisolatedSplittingRestrictedBranchType_mem hroot hno left (n + 1)
  have hright := nonisolatedSplittingRestrictedBranchType_mem hroot hno right (n + 1)
  change nonisolatedSplittingTreeSentence hroot hno
      (left n :: nonisolatedSplittingBranchPath left n) ∈
    nonisolatedSplittingRestrictedBranchType hroot hno left at hleft
  change nonisolatedSplittingTreeSentence hroot hno
      (right n :: nonisolatedSplittingBranchPath right n) ∈
    nonisolatedSplittingRestrictedBranchType hroot hno right at hright
  rw [← hpath] at hright
  cases hl : left n <;> cases hr : right n
  · exact hdiff (hl.trans hr.symm)
  · simp only [nonisolatedSplittingTreeSentence, hl, hr, Bool.false_eq_true,
      if_false, if_true] at hleft hright
    have hseparator := CompleteType.right_mem_of_inf_mem hleft
    have hnot_right := CompleteType.right_mem_of_inf_mem hright
    have hnot_left :
        ∼(nonisolatedSplittingTreeSeparatorSentence hroot hno
          (nonisolatedSplittingBranchPath left n)) ∈
        nonisolatedSplittingRestrictedBranchType hroot hno left := by
      rw [heq]
      exact hnot_right
    exact (Theory.CompleteType.not_mem_iff _ _).mp hnot_left hseparator
  · simp only [nonisolatedSplittingTreeSentence, hl, hr, Bool.false_eq_true,
      if_false, if_true] at hleft hright
    have hnot_left := CompleteType.right_mem_of_inf_mem hleft
    have hseparator_right := CompleteType.right_mem_of_inf_mem hright
    have hseparator_left :
        nonisolatedSplittingTreeSeparatorSentence hroot hno
          (nonisolatedSplittingBranchPath left n) ∈
        nonisolatedSplittingRestrictedBranchType hroot hno left := by
      rw [heq]
      exact hseparator_right
    exact (Theory.CompleteType.not_mem_iff _ _).mp hnot_left hseparator_left
  · exact hdiff (hl.trans hr.symm)

theorem mk_nat_bool_eq_continuum : #(ℕ → Bool) = 𝔠 := by
  rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat]
  simp only [Cardinal.lift_ofNat, Cardinal.lift_aleph0]
  rfl

theorem OmegaStable.exists_isolated_oneType_extending_arbitrary {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N)
    (φ : L[[A]][[Fin 1]].Sentence)
    (hφ : ((TheoryOver (L := L) A).typesWith φ).Nonempty) :
    ∃ p : TypeOver (L := L) A (Fin 1), φ ∈ p ∧ IsIsolated p := by
  by_contra hresult
  have hno : ∀ p : TypeOver (L := L) A (Fin 1), φ ∈ p → ¬IsIsolated p := by
    intro p hp hisolated
    exact hresult ⟨p, hp, hisolated⟩
  let B := nonisolatedSplittingTreeParameterSet hφ hno
  letI : Countable B := by
    dsimp only [B]
    exact nonisolatedSplittingTreeParameterSet_countable hφ hno
  have hB : #B ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hbranches : Cardinal.lift.{max u v} #(ℕ → Bool) ≤
      #(TypeOver (L := L) B (Fin 1)) := by
    simpa only [Cardinal.lift_uzero] using Cardinal.lift_mk_le'.mpr
      (show Nonempty ((ℕ → Bool) ↪ TypeOver (L := L) B (Fin 1)) from
        ⟨⟨nonisolatedSplittingRestrictedBranchType hφ hno,
          nonisolatedSplittingRestrictedBranchType_injective hφ hno⟩⟩)
  have hcountable : Cardinal.lift.{max u v} #(ℕ → Bool) ≤ ℵ₀ :=
    hbranches.trans (hω N B hB)
  have huncountable : ¬Cardinal.lift.{max u v} #(ℕ → Bool) ≤ ℵ₀ := by
    rw [mk_nat_bool_eq_continuum, Cardinal.lift_continuum]
    exact not_le_of_gt Cardinal.aleph0_lt_continuum
  exact huncountable hcountable

theorem OmegaStable.isolatedTypesDense_one_arbitrary {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    IsolatedTypesDense (L := L) A (Fin 1) := by
  rw [isolatedTypesDense_iff]
  exact fun φ hφ => hω.exists_isolated_oneType_extending_arbitrary N A φ hφ

/-- An isolated type over a complete parameter theory is realized in every model of that theory. -/
theorem IsIsolated.isRealizedIn {A : Set M} {β : Type w'} [Finite β] [DecidableEq β]
    {p : TypeOver (L := L) A β} (hp : IsIsolated p)
    (P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A)) :
  IsRealizedIn p P := by
  rcases hp with ⟨φ, hφ, hφunique⟩
  let R := realizingModel p
  let tuple := realizingTuple p
  let ψ : L[[A]].Formula β := Formula.equivSentence.symm φ
  have hRφ :
      letI : (constantsOn β).Structure R := constantsOn.structure tuple
      R ⊨ φ := by
    apply (mem_typeOf_iff_realize_sentence (L := L[[A]])
      (T := TheoryOver (L := L) A) tuple φ).mp
    simpa only [R, tuple, typeOf_realizingTuple] using hφ
  have hRexists : R ⊨ ψ.exClosure := by
    apply Formula.exists_realize_equivSentence_iff_realize_exClosure.mp
    refine ⟨tuple, ?_⟩
    simpa only [ψ, Equiv.apply_symm_apply] using hRφ
  have hPexists : P ⊨ ψ.exClosure := by
    rw [theoryOver_realize_iff A P, ← theoryOver_realize_iff A R]
    exact hRexists
  obtain ⟨candidate, hcandidate⟩ :=
    Formula.exists_realize_equivSentence_iff_realize_exClosure.mpr hPexists
  refine ⟨candidate, hφunique _ ?_⟩
  rw [mem_typeOf_iff_realize_sentence]
  simpa only [ψ, Equiv.apply_symm_apply] using hcandidate

/-- Restrict an elementary embedding to a partial elementary equivalence between a parameter set
and its image. -/
noncomputable def ElementaryEmbedding.parameterEquiv {N : Type z} [L.Structure N]
    (f : M ↪ₑ[L] N) (A : Set M) :
    ParameterEquiv (L := L) A (f '' A) where
  toEquiv := Equiv.Set.image f A f.injective
  elementary := by
    let e := Equiv.Set.image f A f.injective
    let g := Transport.constantsEquiv L e
    let N' := f.toEmbedding.withConstants A
    letI : (constantsOn (f '' A)).Structure N' :=
      constantsOn.structure (fun b => (b.1 : N))
    letI : L[[(f '' A)]].Structure N' := inferInstance
    letI : (LHom.constantsOnMap e).IsExpansionOn N' :=
      constantsOnMap_isExpansionOn (by
        funext a
        rfl)
    letI : g.toLHom.IsExpansionOn N' := LHom.sumMap_isExpansionOn _ _ N'
    have hrealize (φ : L[[A]].Sentence) : N' ⊨ g.toLHom.onSentence φ ↔ M ⊨ φ := by
      exact (Transport.realize_onSentence g.toLHom φ).trans
        ((f.liftWithConstants A).map_sentence φ).symm
    ext θ
    constructor
    · rw [LHom.mem_onTheory]
      rintro ⟨φ, hφ, rfl⟩
      exact (hrealize φ).mpr (mem_completeTheory.mp hφ)
    · intro hθ
      let φ := g.onSentence.symm θ
      have hφ : M ⊨ φ := by
        apply (hrealize φ).mp
        have hθ' : N' ⊨ θ := by
          change N ⊨ θ
          exact mem_completeTheory.mp hθ
        rw [show g.toLHom.onSentence φ = θ from g.onSentence.apply_symm_apply θ]
        exact hθ'
      rw [LHom.mem_onTheory]
      exact ⟨φ, mem_completeTheory.mpr hφ, g.onSentence.apply_symm_apply θ⟩

@[simp]
theorem ElementaryEmbedding.parameterEquiv_apply {N : Type z} [L.Structure N]
    (f : M ↪ₑ[L] N) (A : Set M) (a : A) :
    (((ElementaryEmbedding.parameterEquiv f A).toEquiv a : f '' A) : N) = f a :=
  rfl

theorem parameterValue_injective {A : Set M}
    (P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A)) :
    Function.Injective (parameterValue (L := L) : A → P) := by
  have hM : M ⊨ L.distinctConstantsTheory (Set.univ : Set A) := by
    rw [L.model_distinctConstantsTheory]
    exact Set.injOn_of_injective Subtype.val_injective
  have hsubset : L.distinctConstantsTheory (Set.univ : Set A) ⊆
      TheoryOver (L := L) A := by
    intro φ hφ
    exact mem_completeTheory.mpr ((Theory.model_iff _).mp hM φ hφ)
  have hP : P ⊨ L.distinctConstantsTheory (Set.univ : Set A) :=
    P.is_model.mono hsubset
  have hinjective : Function.Injective (fun a : A => (L.con a : P)) := by
    exact Set.injOn_univ.mp ((L.model_distinctConstantsTheory Set.univ).mp hP)
  exact fun a b hab => hinjective (by
    change parameterValue (L := L) (P := P) a = parameterValue (L := L) (P := P) b
    exact hab)

/-- Every model of a complete parameter theory identifies the original parameter set with the
image of its named constants by a partial elementary equivalence. -/
noncomputable def ModelType.parameterEquiv {A : Set M}
    (P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A)) :
    @ParameterEquiv L M P _ ((L.lhomWithConstants A).reduct P) A
      (Set.range (@parameterValue L M A P P.struc)) := by
  letI : L.Structure P := (L.lhomWithConstants A).reduct P
  refine
    { toEquiv := (Equiv.Set.univ A).symm |>.trans
        ((Equiv.Set.image (@parameterValue L M A P P.struc) Set.univ
          (parameterValue_injective (L := L) (M := M) P)).trans
            (Set.equivOfEq Set.image_univ))
      elementary := ?_ }
  let value : A → P := parameterValue (L := L)
  let B : Set P := Set.range value
  let e : A ≃ B := (Equiv.Set.univ A).symm |>.trans
    ((Equiv.Set.image value Set.univ (parameterValue_injective P)).trans
      (Set.equivOfEq Set.image_univ))
  letI : (constantsOn B).Structure P := constantsOn.structure ((↑) : B → P)
  letI : L[[B]].Structure P := inferInstance
  let g := Transport.constantsEquiv L e
  letI : g.toLHom.IsExpansionOn P := by
    constructor
    · intro n f xs
      rcases f with f | a
      · rfl
      · cases n with
        | zero =>
          rw [Unique.eq_default xs]
          change (e a : P) = parameterValue (L := L) a
          rfl
        | succ n => exact isEmptyElim a
    · intro _ r _
      rcases r with r | a
      · rfl
      · exact isEmptyElim a
  have hrealize (φ : L[[A]].Sentence) : P ⊨ g.toLHom.onSentence φ ↔ M ⊨ φ :=
    (Transport.realize_onSentence g.toLHom φ).trans (theoryOver_realize_iff A P φ)
  ext θ
  constructor
  · rw [LHom.mem_onTheory]
    rintro ⟨φ, hφ, rfl⟩
    exact (hrealize φ).mpr (mem_completeTheory.mp hφ)
  · intro hθ
    let φ := g.onSentence.symm θ
    have hφ : M ⊨ φ := by
      apply (hrealize φ).mp
      rw [show g.toLHom.onSentence φ = θ from g.onSentence.apply_symm_apply θ]
      exact mem_completeTheory.mp hθ
    rw [LHom.mem_onTheory]
    exact ⟨φ, mem_completeTheory.mpr hφ, g.onSentence.apply_symm_apply θ⟩

@[simp]
theorem ModelType.parameterEquiv_apply {A : Set M}
    (P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A)) (a : A) :
    (((@ParameterEquiv.toEquiv L M P _ ((L.lhomWithConstants A).reduct P) A
        (Set.range (@parameterValue L M A P P.struc))
        (ModelType.parameterEquiv (L := L) (M := M) P)) a :
        Set.range (@parameterValue L M A P P.struc)) : P) =
      parameterValue (L := L) (P := P) a := by
  letI : L.Structure P := (L.lhomWithConstants A).reduct P
  rfl

noncomputable def ParameterEquiv.changeTargetStructure {N : Type z}
    {source target : L.Structure N} (hstructure : source = target)
    {A : Set M} {B : Set N}
    (e : @ParameterEquiv L M N _ source A B) :
    @ParameterEquiv L M N _ target A B := by
  subst target
  exact e

theorem ParameterEquiv.changeTargetStructure_toEquiv {N : Type z}
    {source target : L.Structure N} (hstructure : source = target)
    {A : Set M} {B : Set N} (e : @ParameterEquiv L M N _ source A B) (a : A) :
    (@ParameterEquiv.toEquiv L M N _ target A B
        (ParameterEquiv.changeTargetStructure hstructure e) a).1 =
      (@ParameterEquiv.toEquiv L M N _ source A B e a).1 := by
  subst target
  rfl

omit [L.Structure M] in
theorem typeOf_eq_of_structure_eq {K : Language} {T : K.Theory} {X : Type q}
    (source target : K.Structure X) (hstructure : source = target)
    (hX : Nonempty X) (hsource : @Theory.Model K X source T)
    (htarget : @Theory.Model K X target T) {β : Type w'} (tuple : β → X) :
    @Theory.typeOf K T β X source hX hsource tuple =
      @Theory.typeOf K T β X target hX htarget tuple := by
  subst target
  rfl

theorem ParameterEquiv.typeEquiv_typeOf_comapModel {N : Type z} [L.Structure N]
    {A : Set M} {B : Set N} (e : ParameterEquiv (L := L) A B)
    (Q : Theory.ModelType.{max u z, v, q} (TheoryOver (L := L) B))
    {β : Type w'} (tuple : β → Q) :
    e.typeEquiv β
        ((TheoryOver (L := L) A).typeOf
          (show β → e.comapModel Q from tuple)) =
      (TheoryOver (L := L) B).typeOf tuple := by
  rw [e.typeEquiv_typeOf]
  have hstruc := e.mapModel_comapModel_struc Q
  exact typeOf_eq_of_structure_eq (e.mapModel (e.comapModel Q)).struc Q.struc hstruc
    Q.nonempty' (e.mapModel (e.comapModel Q)).is_model Q.is_model tuple

theorem ParameterEquiv.comapModel_parameterValue {N : Type z} [L.Structure N]
    {A : Set M} {B : Set N} (e : ParameterEquiv (L := L) A B)
    (Q : Theory.ModelType.{max u z, v, q} (TheoryOver (L := L) B)) (a : A) :
    parameterValue (L := L) (P := e.comapModel Q) a =
      parameterValue (L := L) (P := Q) (e.toEquiv a) := by
  classical
  letI : Inhabited Q := Classical.inhabited_of_nonempty'
  let source : L[[B]].Structure Q := Q.struc
  let target : L[[A]].Structure Q := (e.comapModel Q).struc
  letI : L[[B]].Structure Q := source
  letI : L[[A]].Structure Q := target
  letI : e.symm.languageEquiv.toLHom.IsExpansionOn Q :=
    @LHom.Injective.isExpansionOn_default L[[B]] L[[A]]
      e.symm.languageEquiv.toLHom _ _
      (Transport.toLHom_injective e.symm.languageEquiv) Q _ source
  have h := LHom.map_onFunction (ϕ := e.symm.languageEquiv.toLHom)
    (show L[[B]].Functions 0 from Sum.inr (e.toEquiv a)) (default : Fin 0 → Q)
  have hsymbol : e.symm.languageEquiv.toLHom.onFunction
      (show L[[B]].Functions 0 from Sum.inr (e.toEquiv a)) =
      (show L[[A]].Functions 0 from Sum.inr a) := by
    exact congrArg Sum.inr (e.toEquiv.symm_apply_apply a)
  rw [hsymbol] at h
  unfold parameterValue
  calc
    _ = @Structure.funMap L[[A]] Q target 0 (Sum.inr a)
        (@default (Fin 0 → Q) Pi.instInhabited) := by
      congr 1
      funext i
      exact Fin.elim0 i
    _ = @Structure.funMap L[[B]] Q source 0 (Sum.inr (e.toEquiv a))
        (@default (Fin 0 → Q) Pi.instInhabited) := h
    _ = _ := by
      congr 1
      funext i
      exact Fin.elim0 i

theorem ParameterEquiv.mapModel_parameterValue {N : Type z} [L.Structure N]
    {A : Set M} {B : Set N} (e : ParameterEquiv (L := L) A B)
    (P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A)) (b : B) :
    parameterValue (L := L) (P := e.mapModel P) b =
      parameterValue (L := L) (P := P) (e.toEquiv.symm b) := by
  exact e.symm.comapModel_parameterValue P b

theorem ParameterEquiv.comapModel_reduct_struc {N : Type z} [L.Structure N]
    {A : Set M} {B : Set N} (e : ParameterEquiv (L := L) A B)
    (Q : Theory.ModelType.{max u z, v, q} (TheoryOver (L := L) B)) :
    @LHom.reduct L L[[A]] (L.lhomWithConstants A) (e.comapModel Q)
        (e.comapModel Q).struc =
      @LHom.reduct L L[[B]] (L.lhomWithConstants B) Q Q.struc := by
  classical
  letI : Inhabited Q := Classical.inhabited_of_nonempty'
  let source : L[[B]].Structure Q := Q.struc
  let target : L[[A]].Structure Q := (e.comapModel Q).struc
  letI : L[[B]].Structure Q := source
  letI : L[[A]].Structure Q := target
  letI : e.symm.languageEquiv.toLHom.IsExpansionOn Q :=
    @LHom.Injective.isExpansionOn_default L[[B]] L[[A]]
      e.symm.languageEquiv.toLHom _ _
      (Transport.toLHom_injective e.symm.languageEquiv) Q _ source
  apply Structure.ext
  · funext n f
    funext xs
    have h := LHom.map_onFunction (ϕ := e.symm.languageEquiv.toLHom)
      (show L[[B]].Functions n from Sum.inl f) xs
    have hsymbol : e.symm.languageEquiv.toLHom.onFunction
        (show L[[B]].Functions n from Sum.inl f) =
        (show L[[A]].Functions n from Sum.inl f) := rfl
    rw [hsymbol] at h
    exact h
  · funext n r
    funext xs
    have h := LHom.map_onRelation (ϕ := e.symm.languageEquiv.toLHom)
      (show L[[B]].Relations n from Sum.inl r) xs
    have hsymbol : e.symm.languageEquiv.toLHom.onRelation
        (show L[[B]].Relations n from Sum.inl r) =
        (show L[[A]].Relations n from Sum.inl r) := rfl
    rw [hsymbol] at h
    exact h

/-- Extend a partial elementary parameter equivalence by tuples having corresponding complete
types.  The new equivalence agrees with the old map on base parameters and sends every adjoined
tuple entry to the prescribed target entry. -/
theorem ParameterEquiv.exists_adjoinTuple [Nonempty M]
    {N : Type z} [L.Structure N] [Nonempty N]
    {A : Set M} {B : Set N} (e : ParameterEquiv (L := L) A B)
    {α : Type w'} (tuple : α → M) (candidate : α → N)
    (htype : typeOverOf (L := L) B candidate =
      e.typeEquiv α (typeOverOf (L := L) A tuple)) :
    ∃ (C : Set N) (extension : ParameterEquiv (L := L) (adjoinTuple A tuple) C),
      (∀ a : A,
        (extension.toEquiv (adjoinTupleBase A tuple a) : N) = (e.toEquiv a : N)) ∧
      ∀ i : α,
        (extension.toEquiv (adjoinTupleEntry A tuple i) : N) = candidate i := by
  let Q : Theory.ModelType.{max u z, v, z} (TheoryOver (L := L) B) :=
    (inferInstance : N ⊨ TheoryOver (L := L) B).bundled
  have hQvalue (b : B) : parameterValue (L := L) (P := Q) b = (b : N) := by
    change (L.con b : N) = b
    exact coe_con L B
  let R := e.comapModel Q
  letI : L[[A]].Structure R := R.struc
  have hcandidate :
      (TheoryOver (L := L) A).typeOf (show α → R from candidate) =
        typeOverOf (L := L) A tuple := by
    apply (e.typeEquiv α).injective
    calc
      e.typeEquiv α ((TheoryOver (L := L) A).typeOf
          (show α → R from candidate)) = typeOverOf (L := L) B candidate :=
        e.typeEquiv_typeOf_comapModel Q candidate
      _ = e.typeEquiv α (typeOverOf (L := L) A tuple) := htype
  let joinedValue : adjoinTuple A tuple → R :=
    adjoinTupleInterpretation A tuple (parameterValue (L := L)) candidate
  have hjoinedBase (a : A) : joinedValue (adjoinTupleBase A tuple a) =
      parameterValue (L := L) (P := R) a := by
    exact adjoinTupleInterpretation_base_eq (P := R) tuple candidate a
  have hjoinedEntry (i : α) : joinedValue (adjoinTupleEntry A tuple i) = candidate i := by
    exact adjoinTupleInterpretation_entry_eq (P := R) tuple candidate hcandidate i
  have hQbase : @LHom.reduct L L[[B]] (L.lhomWithConstants B) Q Q.struc =
      (inferInstance : L.Structure N) := by
    apply Structure.ext
    · funext n f
      rfl
    · funext n r
      rfl
  let sourceBase : L.Structure R := (L.lhomWithConstants A).reduct R
  let targetBase : L.Structure R := (L.lhomWithConstants B).reduct Q
  have hbase : sourceBase = targetBase := e.comapModel_reduct_struc Q
  let joinedConstants : (constantsOn (adjoinTuple A tuple)).Structure R :=
    constantsOn.structure joinedValue
  let sourceJoined : L[[(adjoinTuple A tuple)]].Structure R :=
    @Language.withConstantsStructure L R sourceBase (adjoinTuple A tuple) joinedConstants
  let targetJoined : L[[(adjoinTuple A tuple)]].Structure R :=
    @Language.withConstantsStructure L R targetBase (adjoinTuple A tuple) joinedConstants
  have hjoinedStructure : sourceJoined = targetJoined :=
    congrArg (fun base : L.Structure R =>
      @Language.withConstantsStructure L R base (adjoinTuple A tuple) joinedConstants) hbase
  have hjoinedSource : @Theory.Model L[[(adjoinTuple A tuple)]] R sourceJoined
      (TheoryOver (L := L) (adjoinTuple A tuple)) := by
    letI : L.Structure R := sourceBase
    letI : (constantsOn (adjoinTuple A tuple)).Structure R := joinedConstants
    exact models_theoryOver_adjoinTuple_of_typeOf_eq (P := R) tuple candidate hcandidate
  have hjoined : @Theory.Model L[[(adjoinTuple A tuple)]] R targetJoined
      (TheoryOver (L := L) (adjoinTuple A tuple)) := by
    rw [← hjoinedStructure]
    exact hjoinedSource
  letI : L.Structure R := targetBase
  letI : (constantsOn (adjoinTuple A tuple)).Structure R := joinedConstants
  letI : L[[(adjoinTuple A tuple)]].Structure R := targetJoined
  letI : R ⊨ TheoryOver (L := L) (adjoinTuple A tuple) := hjoined
  let J : Theory.ModelType.{max u w, v, z}
      (TheoryOver (L := L) (adjoinTuple A tuple)) := hjoined.bundled
  let C : Set N := Set.range (parameterValue (L := L) : adjoinTuple A tuple → J)
  let raw : @ParameterEquiv L M N _ targetBase (adjoinTuple A tuple) C :=
    ModelType.parameterEquiv J
  let extension : ParameterEquiv (L := L) (adjoinTuple A tuple) C :=
    ParameterEquiv.changeTargetStructure hQbase raw
  refine ⟨C, extension, ?_, ?_⟩
  · intro a
    calc
      (extension.toEquiv (adjoinTupleBase A tuple a) : N) =
          (raw.toEquiv (adjoinTupleBase A tuple a) : N) :=
        ParameterEquiv.changeTargetStructure_toEquiv hQbase raw _
      _ = (show N from joinedValue (adjoinTupleBase A tuple a)) := by
        rfl
      _ = (show N from parameterValue (L := L) (P := R) a) := hjoinedBase a
      _ =
          (show N from parameterValue (L := L) (P := Q) (e.toEquiv a)) :=
        e.comapModel_parameterValue Q a
      _ = (e.toEquiv a : N) := hQvalue (e.toEquiv a)
  · intro i
    calc
      (extension.toEquiv (adjoinTupleEntry A tuple i) : N) =
          (raw.toEquiv (adjoinTupleEntry A tuple i) : N) :=
        ParameterEquiv.changeTargetStructure_toEquiv hQbase raw _
      _ = (show N from joinedValue (adjoinTupleEntry A tuple i)) := by
        rfl
      _ = candidate i := hjoinedEntry i

/-- A directed family of partial elementary parameter equivalences whose maps agree whenever one
stage is included in another. -/
structure DirectedParameterEquivFamily (ι : Type*) [Preorder ι]
    (M : Type w) (N : Type z) [L.Structure M] [L.Structure N] where
  source : ι → Set M
  target : ι → Set N
  equiv : ∀ i, ParameterEquiv (L := L) (source i) (target i)
  source_mono : Monotone source
  target_mono : Monotone target
  coherent : ∀ {i j : ι} (hij : i ≤ j) (a : source i),
    ((equiv j).toEquiv ⟨a.1, source_mono hij a.2⟩ : N) = ((equiv i).toEquiv a : N)

namespace DirectedParameterEquivFamily

variable {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  {N : Type z} [L.Structure N]
  (family : DirectedParameterEquivFamily (L := L) ι M N)

def sourceUnion : Set M := ⋃ i, family.source i

def targetUnion : Set N := ⋃ i, family.target i

noncomputable def sourceStage (a : family.sourceUnion) : ι :=
  Classical.choose (Set.mem_iUnion.mp a.2)

omit [Nonempty ι] [IsDirectedOrder ι] in
theorem sourceStage_mem (a : family.sourceUnion) :
    a.1 ∈ family.source (family.sourceStage a) :=
  Classical.choose_spec (Set.mem_iUnion.mp a.2)

noncomputable def unionFun (a : family.sourceUnion) : N :=
  ((family.equiv (family.sourceStage a)).toEquiv
    ⟨a.1, family.sourceStage_mem a⟩ : N)

omit [Nonempty ι] [IsDirectedOrder ι] in
theorem unionFun_mem (a : family.sourceUnion) : family.unionFun a ∈ family.targetUnion := by
  apply Set.mem_iUnion.2
  exact ⟨family.sourceStage a,
    (family.equiv (family.sourceStage a)).toEquiv
      ⟨a.1, family.sourceStage_mem a⟩ |>.2⟩

omit [Nonempty ι] in
theorem unionFun_eq_stage (a : family.sourceUnion) (i : ι)
    (ha : a.1 ∈ family.source i) :
    family.unionFun a = ((family.equiv i).toEquiv ⟨a.1, ha⟩ : N) := by
  obtain ⟨k, hchosen, hi⟩ := exists_ge_ge (family.sourceStage a) i
  calc
    family.unionFun a =
        ((family.equiv k).toEquiv
          ⟨a.1, family.source_mono hchosen (family.sourceStage_mem a)⟩ : N) :=
      (family.coherent hchosen
        ⟨a.1, family.sourceStage_mem a⟩).symm
    _ = ((family.equiv k).toEquiv
          ⟨a.1, family.source_mono hi ha⟩ : N) := by
      congr 1
    _ = ((family.equiv i).toEquiv ⟨a.1, ha⟩ : N) :=
      family.coherent hi ⟨a.1, ha⟩

omit [Nonempty ι] in
theorem unionFun_injective : Function.Injective family.unionFun := by
  intro a b hab
  obtain ⟨i, hai⟩ := Set.mem_iUnion.mp a.2
  obtain ⟨j, hbj⟩ := Set.mem_iUnion.mp b.2
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  have hstage : ((family.equiv i).toEquiv ⟨a.1, hai⟩ : N) =
      ((family.equiv j).toEquiv ⟨b.1, hbj⟩ : N) := by
    rw [← family.unionFun_eq_stage a i hai, ← family.unionFun_eq_stage b j hbj]
    exact hab
  have hk : (family.equiv k).toEquiv
      ⟨a.1, family.source_mono hik hai⟩ =
      (family.equiv k).toEquiv
        ⟨b.1, family.source_mono hjk hbj⟩ := by
    apply Subtype.ext
    calc
      ((family.equiv k).toEquiv
          ⟨a.1, family.source_mono hik hai⟩ : N) =
          ((family.equiv i).toEquiv ⟨a.1, hai⟩ : N) :=
        family.coherent hik ⟨a.1, hai⟩
      _ = ((family.equiv j).toEquiv ⟨b.1, hbj⟩ : N) := hstage
      _ = ((family.equiv k).toEquiv
          ⟨b.1, family.source_mono hjk hbj⟩ : N) :=
        (family.coherent hjk ⟨b.1, hbj⟩).symm
  have hsource : (⟨a.1, family.source_mono hik hai⟩ : family.source k) =
      ⟨b.1, family.source_mono hjk hbj⟩ :=
    (family.equiv k).toEquiv.injective hk
  have habValue : a.1 = b.1 :=
    congrArg (fun x : family.source k => x.1) hsource
  exact Subtype.ext habValue

omit [Nonempty ι] in
theorem unionFun_surjective :
    Function.Surjective (fun a : family.sourceUnion =>
      (⟨family.unionFun a, family.unionFun_mem a⟩ : family.targetUnion)) := by
  intro b
  obtain ⟨i, hbi⟩ := Set.mem_iUnion.mp b.2
  let stageTarget : family.target i := ⟨b.1, hbi⟩
  let stageSource : family.source i := (family.equiv i).toEquiv.symm stageTarget
  let a : family.sourceUnion :=
    ⟨stageSource.1, Set.mem_iUnion.2 ⟨i, stageSource.2⟩⟩
  refine ⟨a, Subtype.ext ?_⟩
  change family.unionFun a = b.1
  rw [family.unionFun_eq_stage a i stageSource.2]
  exact congrArg Subtype.val ((family.equiv i).toEquiv.apply_symm_apply stageTarget)

noncomputable def unionEquiv : family.sourceUnion ≃ family.targetUnion :=
  Equiv.ofBijective
    (fun a => ⟨family.unionFun a, family.unionFun_mem a⟩)
    ⟨fun _ _ h => family.unionFun_injective (congrArg Subtype.val h),
      family.unionFun_surjective⟩

omit [Nonempty ι] in
@[simp]
theorem unionEquiv_apply (a : family.sourceUnion) :
    (family.unionEquiv a : N) = family.unionFun a :=
  rfl

omit [Nonempty ι] in
theorem unionEquiv_eq_stage (a : family.sourceUnion) (i : ι)
    (ha : a.1 ∈ family.source i) :
    (family.unionEquiv a : N) = ((family.equiv i).toEquiv ⟨a.1, ha⟩ : N) :=
  family.unionFun_eq_stage a i ha

omit [Nonempty ι] [IsDirectedOrder ι] in
theorem source_subset_union (i : ι) : family.source i ⊆ family.sourceUnion := by
  intro a ha
  exact Set.mem_iUnion.2 ⟨i, ha⟩

omit [Nonempty ι] [IsDirectedOrder ι] in
theorem target_subset_union (i : ι) : family.target i ⊆ family.targetUnion := by
  intro b hb
  exact Set.mem_iUnion.2 ⟨i, hb⟩

theorem exists_stage_of_finite_source {C : Set M} (hC : C.Finite)
    (hCsub : C ⊆ family.sourceUnion) :
    ∃ i : ι, C ⊆ family.source i := by
  classical
  let stage : C → ι := fun a => family.sourceStage ⟨a.1, hCsub a.2⟩
  letI : Fintype C := hC.fintype
  obtain ⟨i, hi⟩ := Finset.exists_le (Finset.univ.image stage)
  refine ⟨i, fun a ha => ?_⟩
  let element : C := ⟨a, ha⟩
  have hstage : stage element ≤ i := hi (stage element) (by simp)
  exact family.source_mono hstage (family.sourceStage_mem ⟨a, hCsub ha⟩)

omit [Nonempty ι] in
theorem union_languageEquiv_comp_inclusion (i : ι) :
    (Transport.constantsEquiv L family.unionEquiv).toLHom.comp
        (parameterInclusionLHom (L := L) (family.source_subset_union i)) =
      (parameterInclusionLHom (L := L) (family.target_subset_union i)).comp
        (family.equiv i).languageEquiv.toLHom := by
  apply LHom.funext
  · funext n f
    rcases f with f | a
    · rfl
    · cases n with
      | zero =>
          exact congrArg Sum.inr (Subtype.ext
            (family.unionEquiv_eq_stage
              ⟨a.1, family.source_subset_union i a.2⟩ i a.2))
      | succ n => exact isEmptyElim a
  · funext n r
    rcases r with r | a
    · rfl
    · exact isEmptyElim a

omit [Nonempty ι] in
theorem union_formula_map_eq_stage (i : ι) (φ : L[[(family.source i)]].Sentence) :
    (Transport.constantsEquiv L family.unionEquiv).toLHom.onSentence
        ((parameterInclusionLHom (L := L) (family.source_subset_union i)).onSentence φ) =
      (parameterInclusionLHom (L := L) (family.target_subset_union i)).onSentence
        ((family.equiv i).languageEquiv.toLHom.onSentence φ) := by
  rw [← Transport.comp_onSentence, ← Transport.comp_onSentence,
    family.union_languageEquiv_comp_inclusion i]

omit [Nonempty ι] [IsDirectedOrder ι] in
theorem addEmptyConstants_comp_parameterInclusion (i : ι) :
    (LEquiv.addEmptyConstants L[[family.sourceUnion]] Empty).toLHom.comp
        (parameterInclusionLHom (L := L) (family.source_subset_union i)) =
      (parameterInclusionVariablesLHom (L := L) (family.source_subset_union i) Empty).comp
        (LEquiv.addEmptyConstants L[[(family.source i)]] Empty).toLHom := by
  apply LHom.funext
  · funext n f
    rcases f with f | a
    · rfl
    · cases n with
      | zero => rfl
      | succ n => exact isEmptyElim a
  · funext n r
    rcases r with r | a
    · rfl
    · exact isEmptyElim a

theorem exists_stage_sentence (φ : L[[family.sourceUnion]].Sentence) :
    ∃ (i : ι) (ψ : L[[(family.source i)]].Sentence),
      (parameterInclusionLHom (L := L) (family.source_subset_union i)).onSentence ψ = φ := by
  let addUnion := LEquiv.addEmptyConstants L[[family.sourceUnion]] Empty
  let φ' : L[[family.sourceUnion]][[Empty]].Sentence := addUnion.toLHom.onSentence φ
  let C := sentencePresentationParameterSet φ'
  have hCfinite : C.Finite := sentencePresentationParameterSet_finite φ'
  have hCunion : C ⊆ family.sourceUnion := sentencePresentationParameterSet_subset φ'
  obtain ⟨i, hCi⟩ := family.exists_stage_of_finite_source hCfinite hCunion
  let ψ' : L[[(family.source i)]][[Empty]].Sentence :=
    sentencePresentationImageSentenceTo φ' hCi
  let addStage := LEquiv.addEmptyConstants L[[(family.source i)]] Empty
  let ψ : L[[(family.source i)]].Sentence := addStage.onSentence.symm ψ'
  refine ⟨i, ψ, ?_⟩
  apply addUnion.onSentence.injective
  change addUnion.toLHom.onSentence
      ((parameterInclusionLHom (L := L)
        (family.source_subset_union i)).onSentence ψ) = addUnion.toLHom.onSentence φ
  calc
    _ = ((addUnion.toLHom.comp
        (parameterInclusionLHom (L := L)
          (family.source_subset_union i))).onSentence ψ) := by
      rw [Transport.comp_onSentence]
    _ = ((parameterInclusionVariablesLHom (L := L)
        (family.source_subset_union i) Empty).comp addStage.toLHom).onSentence ψ := by
      rw [family.addEmptyConstants_comp_parameterInclusion i]
    _ = (parameterInclusionVariablesLHom (L := L)
        (family.source_subset_union i) Empty).onSentence
          (addStage.toLHom.onSentence ψ) := by
      rw [Transport.comp_onSentence]
    _ = (parameterInclusionVariablesLHom (L := L)
        (family.source_subset_union i) Empty).onSentence ψ' := by
      rw [show addStage.toLHom.onSentence ψ = ψ' from addStage.onSentence.apply_symm_apply ψ']
    _ = φ' := sentencePresentationImageSentenceTo_map φ' hCi
      (family.source_subset_union i)
    _ = addUnion.toLHom.onSentence φ := rfl

omit [Nonempty ι] [IsDirectedOrder ι] in
theorem stage_sentence_realize_iff (i : ι) (φ : L[[(family.source i)]].Sentence) :
    N ⊨ (family.equiv i).languageEquiv.toLHom.onSentence φ ↔ M ⊨ φ := by
  change (family.equiv i).languageEquiv.toLHom.onSentence φ ∈
      TheoryOver (L := L) (family.target i) ↔
    φ ∈ TheoryOver (L := L) (family.source i)
  rw [← (family.equiv i).elementary, LHom.mem_onTheory]
  constructor
  · rintro ⟨ψ, hψ, hmap⟩
    have hψφ : ψ = φ :=
      (family.equiv i).languageEquiv.onSentence.injective hmap
    simpa only [hψφ] using hψ
  · intro hφ
    exact ⟨φ, hφ, rfl⟩

theorem union_sentence_realize_iff (φ : L[[family.sourceUnion]].Sentence) :
    N ⊨ (Transport.constantsEquiv L family.unionEquiv).toLHom.onSentence φ ↔ M ⊨ φ := by
  obtain ⟨i, ψ, hψ⟩ := family.exists_stage_sentence φ
  let sourceInclusion := parameterInclusionLHom (L := L) (family.source_subset_union i)
  let targetInclusion := parameterInclusionLHom (L := L) (family.target_subset_union i)
  letI : sourceInclusion.IsExpansionOn M :=
    L.map_constants_inclusion_isExpansionOn (family.source_subset_union i)
  letI : targetInclusion.IsExpansionOn N :=
    L.map_constants_inclusion_isExpansionOn (family.target_subset_union i)
  rw [← hψ, family.union_formula_map_eq_stage i ψ]
  exact (Transport.realize_onSentence targetInclusion
    ((family.equiv i).languageEquiv.toLHom.onSentence ψ)).trans
      ((family.stage_sentence_realize_iff i ψ).trans
        (Transport.realize_onSentence sourceInclusion ψ).symm)

/-- The elementary parameter equivalence induced on the unions of a coherent directed family. -/
noncomputable def unionParameterEquiv :
    ParameterEquiv (L := L) family.sourceUnion family.targetUnion where
  toEquiv := family.unionEquiv
  elementary := by
    let g := Transport.constantsEquiv L family.unionEquiv
    have hrealize (φ : L[[family.sourceUnion]].Sentence) :
        N ⊨ g.toLHom.onSentence φ ↔ M ⊨ φ :=
      family.union_sentence_realize_iff φ
    ext θ
    constructor
    · rw [LHom.mem_onTheory]
      rintro ⟨φ, hφ, rfl⟩
      exact mem_completeTheory.mpr ((hrealize φ).mpr (mem_completeTheory.mp hφ))
    · intro hθ
      let φ := g.onSentence.symm θ
      have hφ : M ⊨ φ := by
        apply (hrealize φ).mp
        rw [show g.toLHom.onSentence φ = θ from g.onSentence.apply_symm_apply θ]
        exact mem_completeTheory.mp hθ
      rw [LHom.mem_onTheory]
      exact ⟨φ, mem_completeTheory.mpr hφ, g.onSentence.apply_symm_apply θ⟩

@[simp]
theorem unionParameterEquiv_toEquiv : family.unionParameterEquiv.toEquiv = family.unionEquiv :=
  rfl

end DirectedParameterEquivFamily

/-- An isolated type can be transported along a partial elementary parameter equivalence and then
realized in the target structure.  This is the successor step in the prime-model recursion. -/
theorem IsIsolated.exists_target_realization {N : Type z} [L.Structure N] [Nonempty N]
    {A : Set M} {B : Set N} {β : Type w'} [Finite β] [DecidableEq β]
    (e : ParameterEquiv (L := L) A B) {p : TypeOver (L := L) A β}
    (hp : IsIsolated p) :
    ∃ tuple : β → N,
      typeOverOf (L := L) B tuple = e.typeEquiv β p := by
  have hisolated : IsIsolated (e.typeEquiv β p) :=
    (e.isIsolated_typeEquiv p).mpr hp
  have hrealized := hisolated.isRealizedIn
    ((inferInstance : N ⊨ TheoryOver (L := L) B).bundled)
  exact hrealized

theorem IsIsolated.exists_target_element {N : Type z} [L.Structure N] [Nonempty N]
    {A : Set M} {B : Set N} (e : ParameterEquiv (L := L) A B)
    {p : TypeOver (L := L) A (Fin 1)} (hp : IsIsolated p) :
    ∃ element : N,
      typeOverOf (L := L) B (fun _ : Fin 1 => element) = e.typeEquiv (Fin 1) p := by
  obtain ⟨tuple, htuple⟩ := hp.exists_target_realization e
  have htuple_const : tuple = fun _ : Fin 1 => tuple 0 := by
    funext i
    exact congrArg tuple (Subsingleton.elim i 0)
  exact ⟨tuple 0, htuple_const ▸ htuple⟩

/-- Density plus completeness makes an isolated extension uniformly realizable in every target
model of the parameter theory. -/
theorem OmegaStable.exists_uniform_isolated_oneType {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N)
    (φ : L[[A]][[Fin 1]].Sentence)
    (hφ : ((TheoryOver (L := L) A).typesWith φ).Nonempty)
    (P : Theory.ModelType.{max u (max u v), v, q} (TheoryOver (L := L) A)) :
    ∃ p : TypeOver (L := L) A (Fin 1),
      φ ∈ p ∧ IsIsolated p ∧ IsRealizedIn p P := by
  obtain ⟨p, hpφ, hp⟩ := hω.exists_isolated_oneType_extending_arbitrary N A φ hφ
  exact ⟨p, hpφ, hp, hp.isRealizedIn P⟩

theorem OmegaStable.exists_uniform_isolated_witness {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N)
    (φ : L[[A]][[Fin 1]].Sentence)
    (hφ : ((TheoryOver (L := L) A).typesWith φ).Nonempty)
    (P : Theory.ModelType.{max u (max u v), v, q} (TheoryOver (L := L) A)) :
    ∃ (p : TypeOver (L := L) A (Fin 1)) (element : P),
      φ ∈ p ∧ IsIsolated p ∧
        (TheoryOver (L := L) A).typeOf (fun _ : Fin 1 => element) = p := by
  obtain ⟨p, hpφ, hp, tuple, htuple⟩ := hω.exists_uniform_isolated_oneType N A φ hφ P
  refine ⟨p, tuple 0, hpφ, hp, ?_⟩
  have htuple_const : tuple = fun _ : Fin 1 => tuple 0 := by
    funext i
    exact congrArg tuple (Subsingleton.elim i 0)
  exact htuple_const ▸ htuple

/-- A one-variable requirement in an ambient model, with finitely many named parameters and a
chosen ambient witness. -/
structure AtomicConstructionRequirement (L : Language.{u, v}) (N : Type w)
    [L.Structure N] where
  arity : ℕ
  parameters : Fin arity → N
  formula : L[[Fin arity]][[Fin 1]].Sentence
  witness : N
  realizes :
    letI : (constantsOn (Fin arity)).Structure N := constantsOn.structure parameters
    letI : (constantsOn (Fin 1)).Structure N := constantsOn.structure (fun _ => witness)
    N ⊨ formula

namespace AtomicConstructionRequirement

variable {N : Type w} [L.Structure N]

def parameterMap (requirement : AtomicConstructionRequirement L N) (S : Set N)
    (hparameters : ∀ i, requirement.parameters i ∈ S) : Fin requirement.arity → S :=
  fun i => ⟨requirement.parameters i, hparameters i⟩

def mappedSentence (requirement : AtomicConstructionRequirement L N) (S : Set N)
    (hparameters : ∀ i, requirement.parameters i ∈ S) : L[[S]][[Fin 1]].Sentence :=
  ((L.lhomWithConstantsMap (requirement.parameterMap S hparameters)).addConstants
    (Fin 1)).onSentence requirement.formula

def RealizedBy (requirement : AtomicConstructionRequirement L N) (candidate : N) : Prop :=
  letI : (constantsOn (Fin requirement.arity)).Structure N :=
    constantsOn.structure requirement.parameters
  letI : (constantsOn (Fin 1)).Structure N :=
    constantsOn.structure (fun _ => candidate)
  N ⊨ requirement.formula

noncomputable def tarskiVaughtFormula (n : ℕ)
    (φ : L.BoundedFormula Empty (n + 1)) : L[[Fin n]].Formula (Fin 1) :=
  ((L.lhomWithConstants (Fin n)).onFormula
      (φ.toFormula.relabel (Equiv.emptySum Empty (Fin (n + 1))))) |>.subst
    (Fin.lastCases (Term.var (L := L[[Fin n]]) 0)
      (fun i => Constants.term (L := L[[Fin n]]) (L.con i)))

noncomputable def tarskiVaughtSentence (n : ℕ)
    (φ : L.BoundedFormula Empty (n + 1)) : L[[Fin n]][[Fin 1]].Sentence :=
  Formula.equivSentence (tarskiVaughtFormula n φ)

theorem realize_tarskiVaughtSentence (n : ℕ)
    (φ : L.BoundedFormula Empty (n + 1)) (parameters : Fin n → N) (candidate : N) :
    letI : (constantsOn (Fin n)).Structure N := constantsOn.structure parameters
    letI : (constantsOn (Fin 1)).Structure N := constantsOn.structure (fun _ => candidate)
    N ⊨ tarskiVaughtSentence n φ ↔
      φ.Realize default (Fin.snoc parameters candidate) := by
  letI : (constantsOn (Fin n)).Structure N := constantsOn.structure parameters
  letI : (constantsOn (Fin 1)).Structure N :=
    constantsOn.structure (fun _ => candidate)
  rw [tarskiVaughtSentence, Formula.realize_equivSentence]
  unfold tarskiVaughtFormula
  rw [Formula.Realize, BoundedFormula.realize_subst]
  change Formula.Realize ((L.lhomWithConstants (Fin n)).onFormula _) _ ↔ _
  rw [LHom.realize_onFormula, Formula.realize_relabel,
    BoundedFormula.realize_toFormula]
  let valuation : Fin (n + 1) → N := fun i =>
    Term.realize (fun a : Fin 1 => (L[[Fin n]].con a : N))
      (Fin.lastCases (Term.var (L := L[[Fin n]]) 0)
        (fun j => Constants.term (L := L[[Fin n]]) (L.con j)) i)
  change φ.Realize
      ((valuation ∘ (Equiv.emptySum Empty (Fin (n + 1)))) ∘ Sum.inl)
      ((valuation ∘ (Equiv.emptySum Empty (Fin (n + 1)))) ∘ Sum.inr) ↔ _
  have hfree : ((valuation ∘ (Equiv.emptySum Empty (Fin (n + 1)))) ∘ Sum.inl) =
      (default : Empty → N) := Subsingleton.elim _ _
  have hbound :
      ((valuation ∘ (Equiv.emptySum Empty (Fin (n + 1)))) ∘ Sum.inr) =
        Fin.snoc parameters candidate := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Function.comp_apply, Function.comp_apply,
        _root_.Equiv.emptySum_apply_inr]
      dsimp only [valuation]
      rw [Fin.lastCases_last, Fin.snoc_last, Term.realize_var]
      change candidate = candidate
      rfl
    · rw [Function.comp_apply, Function.comp_apply,
        _root_.Equiv.emptySum_apply_inr]
      dsimp only [valuation]
      rw [Fin.lastCases_castSucc, Fin.snoc_castSucc, Term.realize_constants]
      change parameters j = parameters j
      rfl
  rw [hfree, hbound]

noncomputable def ofTarskiVaught (n : ℕ)
    (φ : L.BoundedFormula Empty (n + 1)) (parameters : Fin n → N) (witness : N)
    (hrealize : φ.Realize default (Fin.snoc parameters witness)) :
    AtomicConstructionRequirement L N where
  arity := n
  parameters := parameters
  formula := tarskiVaughtSentence n φ
  witness := witness
  realizes := (realize_tarskiVaughtSentence n φ parameters witness).2 hrealize

theorem realizes_mappedSentence [Nonempty N]
    (requirement : AtomicConstructionRequirement L N) (S : Set N)
    (hparameters : ∀ i, requirement.parameters i ∈ S) :
    letI : (constantsOn S).Structure N := constantsOn.structure ((↑) : S → N)
    letI : (constantsOn (Fin 1)).Structure N :=
      constantsOn.structure (fun _ => requirement.witness)
    N ⊨ requirement.mappedSentence S hparameters := by
  letI : (constantsOn (Fin requirement.arity)).Structure N :=
    constantsOn.structure requirement.parameters
  letI : (constantsOn S).Structure N := constantsOn.structure ((↑) : S → N)
  letI : (constantsOn (Fin 1)).Structure N :=
    constantsOn.structure (fun _ => requirement.witness)
  let parameterHom := L.lhomWithConstantsMap (requirement.parameterMap S hparameters)
  have hmap : ((↑) : S → N) ∘ requirement.parameterMap S hparameters =
      requirement.parameters := by
    funext i
    rfl
  letI : (LHom.constantsOnMap (requirement.parameterMap S hparameters)).IsExpansionOn N :=
    constantsOnMap_isExpansionOn hmap
  letI : parameterHom.IsExpansionOn N := LHom.sumMap_isExpansionOn _ _ N
  letI : (parameterHom.addConstants (Fin 1)).IsExpansionOn N :=
    LHom.sumMap_isExpansionOn _ _ N
  exact (Transport.realize_onSentence (parameterHom.addConstants (Fin 1))
    requirement.formula).2 requirement.realizes

theorem mappedSentence_typesWith_nonempty [Nonempty N]
    (requirement : AtomicConstructionRequirement L N) (S : Set N)
    (hparameters : ∀ i, requirement.parameters i ∈ S) :
    ((TheoryOver (L := L) S).typesWith
      (requirement.mappedSentence S hparameters)).Nonempty := by
  refine ⟨typeOverOf (L := L) S (fun _ : Fin 1 => requirement.witness), ?_⟩
  change requirement.mappedSentence S hparameters ∈
    typeOverOf (L := L) S (fun _ : Fin 1 => requirement.witness)
  unfold typeOverOf
  rw [mem_typeOf_iff_realize_sentence]
  exact requirement.realizes_mappedSentence S hparameters

theorem mappedSentence_mem_typeOverOf_iff [Nonempty N]
    (requirement : AtomicConstructionRequirement L N) (S : Set N)
    (hparameters : ∀ i, requirement.parameters i ∈ S) (candidate : N) :
    requirement.mappedSentence S hparameters ∈
        typeOverOf (L := L) S (fun _ : Fin 1 => candidate) ↔
      requirement.RealizedBy candidate := by
  letI : (constantsOn (Fin requirement.arity)).Structure N :=
    constantsOn.structure requirement.parameters
  letI : (constantsOn S).Structure N := constantsOn.structure ((↑) : S → N)
  letI : (constantsOn (Fin 1)).Structure N :=
    constantsOn.structure (fun _ => candidate)
  let parameterHom := L.lhomWithConstantsMap (requirement.parameterMap S hparameters)
  have hmap : ((↑) : S → N) ∘ requirement.parameterMap S hparameters =
      requirement.parameters := by
    funext i
    rfl
  letI : (LHom.constantsOnMap (requirement.parameterMap S hparameters)).IsExpansionOn N :=
    constantsOnMap_isExpansionOn hmap
  letI : parameterHom.IsExpansionOn N := LHom.sumMap_isExpansionOn _ _ N
  letI : (parameterHom.addConstants (Fin 1)).IsExpansionOn N :=
    LHom.sumMap_isExpansionOn _ _ N
  unfold typeOverOf RealizedBy mappedSentence
  rw [mem_typeOf_iff_realize_sentence]
  exact Transport.realize_onSentence (parameterHom.addConstants (Fin 1)) requirement.formula

end AtomicConstructionRequirement

/-- A scheduler requirement whose consistency witness is propositional rather than output data. -/
structure AtomicRequirementCode (L : Language.{u, v}) (N : Type w) [L.Structure N]
    (S : Set N) where
  arity : ℕ
  parameters : Fin arity → S
  formula : L[[Fin arity]][[Fin 1]].Sentence
  nonempty : ∃ witness : N,
    letI : (constantsOn (Fin arity)).Structure N :=
      constantsOn.structure (Subtype.val ∘ parameters)
    letI : (constantsOn (Fin 1)).Structure N := constantsOn.structure (fun _ => witness)
    N ⊨ formula

namespace AtomicRequirementCode

variable {N : Type w} [L.Structure N] {S : Set N}

abbrev Signature (L : Language.{u, v}) (S : Type w) :=
  Σ arity : ℕ, (Fin arity → S) × L[[Fin arity]][[Fin 1]].Sentence

def signature (code : AtomicRequirementCode L N S) : Signature L S :=
  ⟨code.arity, code.parameters, code.formula⟩

theorem signature_injective : Function.Injective (signature (L := L) (N := N) (S := S)) := by
  intro first second hequal
  cases first
  cases second
  cases hequal
  rfl

def signatureEmbedding : AtomicRequirementCode L N S ↪ Signature L S where
  toFun := signature
  inj' := signature_injective

theorem tuple_card_le (S : Type w) (arity : ℕ) :
    #(Fin arity → S) ≤ max ℵ₀ #S := by
  rw [show #(Fin arity → S) = #S ^ arity by rw [Cardinal.mk_pi]; simp]
  exact (Cardinal.power_le_power_right (le_max_right ℵ₀ #S)).trans
    (Cardinal.pow_le (le_max_left ℵ₀ #S) Cardinal.natCast_lt_aleph0)

theorem card_le {L : Language.{0, 0}} {N : Type} [L.Structure N] {S : Set N}
    (hL : L.card ≤ ℵ₀) : #(AtomicRequirementCode L N S) ≤ max ℵ₀ #S := by
  letI : Countable L.Symbols := countable_symbols_of_card_le hL
  have hsentence (arity : ℕ) : #(L[[Fin arity]][[Fin 1]].Sentence) ≤ ℵ₀ :=
    Cardinal.mk_le_aleph0_iff.mpr inferInstance
  let bound := max ℵ₀ #S
  have hboundInfinite : ℵ₀ ≤ bound := le_max_left ℵ₀ #S
  have hboundNonzero : bound ≠ 0 :=
    (Cardinal.aleph0_pos.trans_le hboundInfinite).ne'
  calc
    #(AtomicRequirementCode L N S) ≤ #(Signature L S) :=
      Cardinal.mk_le_of_injective signatureEmbedding.injective
    _ = Cardinal.sum
        (fun arity : ℕ => #((Fin arity → S) × L[[Fin arity]][[Fin 1]].Sentence)) :=
      Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : ℕ => bound) := by
      apply Cardinal.sum_le_sum
      intro arity
      rw [Cardinal.mk_prod]
      simp only [Cardinal.lift_id]
      calc
        #(Fin arity → S) * #(L[[Fin arity]][[Fin 1]].Sentence) ≤
            bound * bound :=
          mul_le_mul' (tuple_card_le S arity)
            ((hsentence arity).trans hboundInfinite)
        _ = bound := Cardinal.mul_eq_left hboundInfinite le_rfl hboundNonzero
    _ = #ℕ * bound := Cardinal.sum_const' ℕ bound
    _ = bound := by
      rw [Cardinal.mk_nat]
      exact Cardinal.mul_eq_right hboundInfinite hboundInfinite Cardinal.aleph0_pos.ne'

end AtomicRequirementCode

structure AtomicIsolatedWitness {N : Type w} [L.Structure N] [Nonempty N]
    (S : Set N) (φ : L[[S]][[Fin 1]].Sentence) where
  element : N
  formula_mem : φ ∈ typeOverOf (L := L) S (fun _ : Fin 1 => element)
  isolated : IsIsolated (typeOverOf (L := L) S (fun _ : Fin 1 => element))

noncomputable def OmegaStable.chooseAtomicIsolatedWitness {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (S : Set N)
    (φ : L[[S]][[Fin 1]].Sentence)
    (hφ : ((TheoryOver (L := L) S).typesWith φ).Nonempty) :
    AtomicIsolatedWitness S φ := by
  let ambient := Theory.ModelType.of (TheoryOver (L := L) S) N
  let existence := hω.exists_uniform_isolated_witness N S φ hφ ambient
  let p := Classical.choose existence
  let elementExistence := Classical.choose_spec existence
  let element := Classical.choose elementExistence
  let properties := Classical.choose_spec elementExistence
  change N at element
  change φ ∈ p ∧ IsIsolated p ∧
    (TheoryOver (L := L) S).typeOf (fun _ : Fin 1 => element) = p at properties
  exact {
    element := element
    formula_mem := by
      unfold typeOverOf
      rw [properties.2.2]
      exact properties.1
    isolated := by
      unfold typeOverOf
      rw [properties.2.2]
      exact properties.2.1 }

abbrev AtomicConstructionIndex (L : Language.{u, v}) (N : Type w) [L.Structure N] :=
  ℕ × AtomicConstructionRequirement L N

def atomicConstructionIndexLt {N : Type w} [L.Structure N] :
    AtomicConstructionIndex L N → AtomicConstructionIndex L N → Prop :=
  Prod.Lex (fun first second : ℕ => first < second) WellOrderingRel

instance atomicConstructionIndex_isWellOrder {N : Type w} [L.Structure N] :
    IsWellOrder (AtomicConstructionIndex L N) (atomicConstructionIndexLt (L := L)) :=
  @instIsWellOrderProdLex ℕ (AtomicConstructionRequirement L N)
    (fun first second => first < second) WellOrderingRel
    isWellOrder_lt WellOrderingRel.isWellOrder

def atomicSelectedBefore {N : Type w} [L.Structure N] (A : Set N)
    {i : AtomicConstructionIndex L N}
    (previous : ∀ j, atomicConstructionIndexLt (L := L) j i → Option N) : Set N :=
  A ∪ {x | ∃ (j : AtomicConstructionIndex L N)
    (hji : atomicConstructionIndexLt (L := L) j i), previous j hji = some x}

noncomputable def atomicConstructionStep {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N)
    (i : AtomicConstructionIndex L N)
    (previous : ∀ j, atomicConstructionIndexLt (L := L) j i → Option N) : Option N := by
  classical
  let S := atomicSelectedBefore (L := L) A previous
  let requirement := i.2
  exact if hparameters : ∀ k, requirement.parameters k ∈ S then
    some (hω.chooseAtomicIsolatedWitness N S
      (requirement.mappedSentence S hparameters)
      (requirement.mappedSentence_typesWith_nonempty S hparameters)).element
  else none

noncomputable def atomicConstructionSelection {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    AtomicConstructionIndex L N → Option N :=
  (atomicConstructionIndex_isWellOrder (L := L)).wf.fix
    (atomicConstructionStep hω N A)

noncomputable def atomicSelectedBeforeStage {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N)
    (i : AtomicConstructionIndex L N) : Set N :=
  atomicSelectedBefore (L := L) (i := i) A
    (fun j _ => atomicConstructionSelection hω N A j)

def atomicSelectedSet {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) : Set N :=
  A ∪ {x | ∃ i, atomicConstructionSelection hω N A i = some x}

noncomputable def atomicSelectionStageOf {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N)
    (x : N) : ℕ := by
  classical
  exact if hexists : ∃ i, atomicConstructionSelection hω N A i = some x then
    (Classical.choose hexists).1 + 1
  else 0

theorem atomicSelectionStageOf_spec {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N)
    {x : N} (hxSelected : x ∈ atomicSelectedSet hω N A) (hxA : x ∉ A) :
    ∃ i, atomicConstructionSelection hω N A i = some x ∧
      i.1 < atomicSelectionStageOf hω N A x := by
  have hexists : ∃ i, atomicConstructionSelection hω N A i = some x :=
    hxSelected.resolve_left hxA
  let i := Classical.choose hexists
  refine ⟨i, Classical.choose_spec hexists, ?_⟩
  rw [atomicSelectionStageOf, dif_pos hexists]
  exact Nat.lt_succ_self i.1

theorem exists_atomicRequirement_stage {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N)
    (requirement : AtomicConstructionRequirement L N)
    (hparameters : ∀ k, requirement.parameters k ∈ atomicSelectedSet hω N A) :
    ∃ i : AtomicConstructionIndex L N, i.2 = requirement ∧
      ∀ k, requirement.parameters k ∈ atomicSelectedBeforeStage hω N A i := by
  classical
  let stage := (∑ k : Fin requirement.arity,
    atomicSelectionStageOf hω N A (requirement.parameters k)) + 1
  let i : AtomicConstructionIndex L N := (stage, requirement)
  refine ⟨i, rfl, ?_⟩
  intro k
  by_cases hkA : requirement.parameters k ∈ A
  · exact Set.mem_union_left _ hkA
  · obtain ⟨j, hjSelection, hjStage⟩ :=
      atomicSelectionStageOf_spec hω N A (hparameters k) hkA
    apply Set.mem_union_right A
    refine ⟨j, ?_, hjSelection⟩
    rw [atomicConstructionIndexLt, Prod.lex_def]
    apply Or.inl
    have hterm : atomicSelectionStageOf hω N A (requirement.parameters k) ≤
        ∑ l : Fin requirement.arity,
          atomicSelectionStageOf hω N A (requirement.parameters l) := by
      exact Finset.single_le_sum
        (f := fun l : Fin requirement.arity =>
          atomicSelectionStageOf hω N A (requirement.parameters l))
        (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ k)
    exact hjStage.trans_le hterm |>.trans (Nat.lt_succ_self _)

theorem exists_atomicRequirement_output {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N)
    (requirement : AtomicConstructionRequirement L N)
    (hparameters : ∀ k, requirement.parameters k ∈ atomicSelectedSet hω N A) :
    ∃ (i : AtomicConstructionIndex L N) (element : N),
      atomicConstructionSelection hω N A i = some element ∧
        requirement.RealizedBy element := by
  obtain ⟨i, hiRequirement, hiParameters⟩ :=
    exists_atomicRequirement_stage hω N A requirement hparameters
  subst requirement
  let witness := hω.chooseAtomicIsolatedWitness N (atomicSelectedBeforeStage hω N A i)
    (i.2.mappedSentence (atomicSelectedBeforeStage hω N A i) hiParameters)
    (i.2.mappedSentence_typesWith_nonempty
      (atomicSelectedBeforeStage hω N A i) hiParameters)
  have hselection : atomicConstructionSelection hω N A i = some witness.element := by
    rw [atomicConstructionSelection, WellFounded.fix_eq, atomicConstructionStep]
    split
    · rfl
    · contradiction
  refine ⟨i, witness.element, hselection, ?_⟩
  exact (i.2.mappedSentence_mem_typeOverOf_iff
    (atomicSelectedBeforeStage hω N A i) hiParameters witness.element).mp
      witness.formula_mem

theorem exists_atomicRequirement_realization {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N)
    (requirement : AtomicConstructionRequirement L N)
    (hparameters : ∀ k, requirement.parameters k ∈ atomicSelectedSet hω N A) :
    ∃ element : N, element ∈ atomicSelectedSet hω N A ∧
      requirement.RealizedBy element := by
  obtain ⟨i, element, hselection, hrealize⟩ :=
    exists_atomicRequirement_output hω N A requirement hparameters
  exact ⟨element, Set.mem_union_right A ⟨i, hselection⟩, hrealize⟩

def atomicFunctionFormula {n : ℕ} (function : L.Functions n) :
    L.BoundedFormula Empty (n + 1) :=
  (Term.func function (fun i => Term.var (Sum.inr i.castSucc))).bdEqual
    (Term.var (Sum.inr (Fin.last n)))

theorem realize_atomicFunctionFormula {N : Type w} [L.Structure N]
    {n : ℕ} (function : L.Functions n) (tuple : Fin n → N) :
    (atomicFunctionFormula function).Realize default
      (Fin.snoc tuple (Structure.funMap function tuple)) := by
  rw [atomicFunctionFormula, BoundedFormula.realize_bdEqual]
  simp only [Term.realize_func, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc,
    Fin.snoc_last]

noncomputable def atomicSelectedSubstructure {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    L.Substructure N where
  carrier := atomicSelectedSet hω N A
  fun_mem := by
    intro n function tuple htuple
    let requirement := AtomicConstructionRequirement.ofTarskiVaught n
      (atomicFunctionFormula function) tuple (Structure.funMap function tuple)
      (realize_atomicFunctionFormula function tuple)
    obtain ⟨element, helement, hrealize⟩ :=
      exists_atomicRequirement_realization hω N A requirement htuple
    have hformula : (atomicFunctionFormula function).Realize default
        (Fin.snoc tuple element) := by
      exact (AtomicConstructionRequirement.realize_tarskiVaughtSentence n
        (atomicFunctionFormula function) tuple element).mp hrealize
    rw [atomicFunctionFormula, BoundedFormula.realize_bdEqual] at hformula
    simp only [Term.realize_func, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc,
      Fin.snoc_last] at hformula
    exact hformula ▸ helement

theorem atomicSelectedSubstructure_carrier {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    (atomicSelectedSubstructure hω N A : Set N) = atomicSelectedSet hω N A :=
  rfl

theorem atomicSelectedSubstructure_tarskiVaught {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    ∀ (n : ℕ) (φ : L.BoundedFormula Empty (n + 1))
      (tuple : Fin n → atomicSelectedSubstructure hω N A) (witness : N),
      φ.Realize default (Fin.snoc (Subtype.val ∘ tuple) witness) →
        ∃ element : atomicSelectedSubstructure hω N A,
          φ.Realize default (Fin.snoc (Subtype.val ∘ tuple) element.1) := by
  intro n φ tuple witness hrealize
  let parameters : Fin n → N := Subtype.val ∘ tuple
  let requirement := AtomicConstructionRequirement.ofTarskiVaught n φ parameters witness
    hrealize
  have hparameters : ∀ k, requirement.parameters k ∈ atomicSelectedSet hω N A := by
    intro k
    exact (tuple k).2
  obtain ⟨element, helement, helementRealize⟩ :=
    exists_atomicRequirement_realization hω N A requirement hparameters
  refine ⟨⟨element, helement⟩, ?_⟩
  exact (AtomicConstructionRequirement.realize_tarskiVaughtSentence n φ parameters element).mp
    helementRealize

noncomputable def atomicSelectedElementarySubstructure {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    L.ElementarySubstructure N :=
  (atomicSelectedSubstructure hω N A).toElementarySubstructure
    (atomicSelectedSubstructure_tarskiVaught hω N A)

theorem atomicSelectedElementarySubstructure_carrier {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    (atomicSelectedElementarySubstructure hω N A : Set N) = atomicSelectedSet hω N A :=
  rfl

theorem subset_atomicSelectedSet {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    A ⊆ atomicSelectedSet hω N A :=
  Set.subset_union_left

def atomicBaseParameters {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    Set (atomicSelectedElementarySubstructure hω N A).toModel :=
  {element | (element.1 : N) ∈ A}

theorem atomicSelectedSubtype_image_baseParameters {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    (atomicSelectedElementarySubstructure hω N A).subtype ''
        atomicBaseParameters hω N A = A := by
  ext element
  constructor
  · rintro ⟨source, hsource, rfl⟩
    exact hsource
  · intro helement
    let source : atomicSelectedElementarySubstructure hω N A :=
      ⟨element, subset_atomicSelectedSet hω N A helement⟩
    exact ⟨source, helement, rfl⟩

omit [L.Structure M] in
def ParameterEquiv.castTarget {K : Language} {X : Type q} {Y : Type z}
    [K.Structure X] [K.Structure Y] {S : Set X} {T T' : Set Y}
    (h : T = T') (e : ParameterEquiv (L := K) S T) : ParameterEquiv (L := K) S T' :=
  h ▸ e

omit [L.Structure M] in
theorem ParameterEquiv.castTarget_apply {K : Language} {X : Type q} {Y : Type z}
    [K.Structure X] [K.Structure Y] {S : Set X} {T T' : Set Y}
    (h : T = T') (e : ParameterEquiv (L := K) S T) (x : S) :
    (((ParameterEquiv.castTarget h e).toEquiv x : T') : Y) =
      (e.toEquiv x : Y) := by
  cases h
  rfl

noncomputable def atomicBaseParameterEquiv {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    ParameterEquiv (L := L) (atomicBaseParameters hω N A) A := by
  let imageEquiv := ElementaryEmbedding.parameterEquiv
      (atomicSelectedElementarySubstructure hω N A).subtype
      (atomicBaseParameters hω N A)
  exact ParameterEquiv.castTarget
    (atomicSelectedSubtype_image_baseParameters hω N A) imageEquiv

set_option backward.isDefEq.respectTransparency false in
theorem atomicBaseParameterEquiv_apply {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N)
    (a : atomicBaseParameters hω N A) :
    (((atomicBaseParameterEquiv hω N A).toEquiv a : A) : N) = a.1.1 := by
  unfold atomicBaseParameterEquiv
  rw [ParameterEquiv.castTarget_apply]
  rfl

noncomputable def atomicSourceModel {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    Theory.ModelType (TheoryOver (L := L) (atomicBaseParameters hω N A)) :=
  Theory.ModelType.of (TheoryOver (L := L) (atomicBaseParameters hω N A))
    (atomicSelectedElementarySubstructure hω N A).toModel

/-- The elementary selected model, with its named copy of `A` reindexed by the original
parameters. -/
noncomputable def atomicModelOver {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    Theory.ModelType (TheoryOver (L := L) A) :=
  (atomicBaseParameterEquiv hω N A).mapModel (atomicSourceModel hω N A)

theorem atomicModelOver_carrier {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    (atomicModelOver hω N A : Type _) =
      (atomicSelectedElementarySubstructure hω N A : Type _) :=
  rfl

def atomicParameterEqualityFormula : L.BoundedFormula Empty 2 :=
  (Term.var (Sum.inr (Fin.castSucc 0))).bdEqual
    (Term.var (Sum.inr (Fin.last 1)))

theorem realize_atomicParameterEqualityFormula {N : Type w} [L.Structure N]
    (element : N) :
    atomicParameterEqualityFormula (L := L) |>.Realize default
      (Fin.snoc (fun _ : Fin 1 => element) element) := by
  rw [atomicParameterEqualityFormula, BoundedFormula.realize_bdEqual]
  simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]

theorem atomicSelectedSet_exists_output {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N)
    {element : N} (helement : element ∈ atomicSelectedSet hω N A) :
    ∃ i, atomicConstructionSelection hω N A i = some element := by
  rcases helement with helementA | ⟨i, hi⟩
  · let requirement := AtomicConstructionRequirement.ofTarskiVaught 1
      (atomicParameterEqualityFormula (L := L)) (fun _ : Fin 1 => element) element
      (realize_atomicParameterEqualityFormula element)
    have hparameters : ∀ k, requirement.parameters k ∈ atomicSelectedSet hω N A := by
      intro k
      exact Set.mem_union_left _ helementA
    obtain ⟨i, candidate, hcandidate, hrealize⟩ :=
      exists_atomicRequirement_output hω N A requirement hparameters
    have heq : element = candidate := by
      have hformula := (AtomicConstructionRequirement.realize_tarskiVaughtSentence 1
        (atomicParameterEqualityFormula (L := L)) (fun _ : Fin 1 => element) candidate).mp
          hrealize
      rw [atomicParameterEqualityFormula, BoundedFormula.realize_bdEqual] at hformula
      simpa only [Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc,
        Fin.snoc_last] using hformula
    exact ⟨i, heq ▸ hcandidate⟩
  · exact ⟨i, hi⟩

def atomicOutputIndexSet {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N)
    (element : N) : Set (AtomicConstructionIndex L N) :=
  {i | atomicConstructionSelection hω N A i = some element}

noncomputable def atomicFirstOutputIndex {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N)
    (element : N) (helement : element ∈ atomicSelectedSet hω N A) :
    AtomicConstructionIndex L N :=
  (atomicConstructionIndex_isWellOrder (L := L)).wf.min
    (atomicOutputIndexSet hω N A element)
    (by
      obtain ⟨i, hi⟩ := atomicSelectedSet_exists_output hω N A helement
      exact ⟨i, hi⟩)

theorem atomicFirstOutputIndex_selection {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N)
    (element : N) (helement : element ∈ atomicSelectedSet hω N A) :
    atomicConstructionSelection hω N A
      (atomicFirstOutputIndex hω N A element helement) = some element := by
  exact (atomicConstructionIndex_isWellOrder (L := L)).wf.min_mem
    (atomicOutputIndexSet hω N A element) _

theorem atomicFirstOutputIndex_eq_or_lt {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N)
    (element : N) (helement : element ∈ atomicSelectedSet hω N A)
    (i : AtomicConstructionIndex L N)
    (hi : atomicConstructionSelection hω N A i = some element) :
    atomicFirstOutputIndex hω N A element helement = i ∨
      atomicConstructionIndexLt (L := L)
        (atomicFirstOutputIndex hω N A element helement) i := by
  let first := atomicFirstOutputIndex hω N A element helement
  have hnot : ¬atomicConstructionIndexLt (L := L) i first :=
    (atomicConstructionIndex_isWellOrder (L := L)).wf.not_lt_min
      (atomicOutputIndexSet hω N A element) hi
  rcases @trichotomous (AtomicConstructionIndex L N)
      (atomicConstructionIndexLt (L := L)) _ first i with hlt | heq | hgt
  · exact Or.inr hlt
  · exact Or.inl heq
  · exact (hnot hgt).elim

noncomputable def atomicModelConstructionCode {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    atomicModelOver hω N A → AtomicConstructionIndex L N :=
  fun element => atomicFirstOutputIndex hω N A element.1 element.2

theorem atomicModelConstructionCode_injective {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    Function.Injective (atomicModelConstructionCode hω N A) := by
  intro first second heq
  have hfirst : atomicConstructionSelection hω N A
      (atomicModelConstructionCode hω N A first) = some first.1 := by
    exact atomicFirstOutputIndex_selection hω N A first.1 first.2
  have hsecond : atomicConstructionSelection hω N A
      (atomicModelConstructionCode hω N A second) = some second.1 := by
    exact atomicFirstOutputIndex_selection hω N A second.1 second.2
  rw [heq] at hfirst
  have hvalue : first.1 = second.1 := Option.some.inj (hfirst.symm.trans hsecond)
  exact Subtype.ext hvalue

def atomicModelConstructionLt {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    atomicModelOver hω N A → atomicModelOver hω N A → Prop :=
  Function.onFun (atomicConstructionIndexLt (L := L))
    (atomicModelConstructionCode hω N A)

theorem atomicModelConstructionLt_isWellOrder {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    IsWellOrder (atomicModelOver hω N A) (atomicModelConstructionLt hω N A) :=
  (atomicModelConstructionCode_injective hω N A).isWellOrder
    (atomicConstructionIndexLt (L := L))

def atomicModelPredecessors {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N)
    (element : atomicModelOver hω N A) : Set (atomicModelOver hω N A) :=
  {prior | atomicModelConstructionLt hω N A prior element}

theorem atomicSelectedBefore_first_eq_adjoin {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N)
    (element : atomicModelOver hω N A) :
    atomicSelectedBeforeStage hω N A (atomicModelConstructionCode hω N A element) =
      adjoinTuple A (fun prior : atomicModelPredecessors hω N A element =>
        (prior.1.1 : N)) := by
  ext value
  constructor
  · rintro (hvalueA | ⟨i, hi, hselection⟩)
    · exact Set.mem_union_left _ hvalueA
    · have hvalueSelected : value ∈ atomicSelectedSet hω N A :=
        Set.mem_union_right A ⟨i, hselection⟩
      let prior : atomicModelOver hω N A := ⟨value, hvalueSelected⟩
      rcases atomicFirstOutputIndex_eq_or_lt hω N A value hvalueSelected i hselection with
        hfirst | hfirst
      · subst i
        apply Set.mem_union_right A
        exact ⟨⟨prior, hi⟩, rfl⟩
      · apply Set.mem_union_right A
        refine ⟨⟨prior, ?_⟩, rfl⟩
        exact IsTrans.trans _ _ _ hfirst hi
  · rintro (hvalueA | ⟨prior, rfl⟩)
    · exact Set.mem_union_left _ hvalueA
    · apply Set.mem_union_right A
      refine ⟨atomicModelConstructionCode hω N A prior.1, prior.2, ?_⟩
      exact atomicFirstOutputIndex_selection hω N A prior.1.1 prior.1.2

omit [L.Structure M] in
def ElementaryEmbedding.changeSourceStructure {K : Language} {X : Type q} {Y : Type z}
    {source source' : K.Structure X} {target : K.Structure Y}
    (hsource : source = source')
    (embedding : @ElementaryEmbedding K X Y source target) :
    @ElementaryEmbedding K X Y source' target :=
  hsource ▸ embedding

omit [L.Structure M] in
@[simp]
theorem ElementaryEmbedding.changeSourceStructure_apply {K : Language}
    {X : Type q} {Y : Type z} {source source' : K.Structure X}
    {target : K.Structure Y} (hsource : source = source')
    (embedding : @ElementaryEmbedding K X Y source target) (x : X) :
    (@ElementaryEmbedding.changeSourceStructure K X Y source source' target
      hsource embedding) x = embedding x := by
  cases hsource
  rfl

omit [L.Structure M] in
def ElementaryEmbedding.liftWithConstantMap {K : Language} {X : Type q} {Y : Type z}
    [K.Structure X] [K.Structure Y] {α : Type w'}
    [(constantsOn α).Structure X] [(constantsOn α).Structure Y]
    (embedding : X ↪ₑ[K] Y)
    (hconstants : ∀ a : α, embedding (K.con a : X) = (K.con a : Y)) :
    X ↪ₑ[K[[α]]] Y := by
  refine ⟨embedding, ?_⟩
  intro n φ tuple
  have hvalues :
      (Sum.elim (fun a => (K.con a : Y)) (embedding ∘ tuple) : α ⊕ Fin n → Y) =
        embedding ∘ Sum.elim (fun a => (K.con a : X)) tuple := by
    funext index
    rcases index with a | i
    · simpa only [Sum.elim_inl, Function.comp_apply] using (hconstants a).symm
    · rfl
  simpa only [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, hvalues] using!
    embedding.map_formula (BoundedFormula.constantsVarsEquiv φ)
      (Sum.elim (fun a => (K.con a : X)) tuple)

/-- An elementary embedding carries a realized type over a parameter set to the realized type of
the image tuple over the image parameter set. -/
theorem ElementaryEmbedding.parameterEquiv_typeOverOf {K : Language.{u, v}}
    {X : Type w} {Y : Type z} [K.Structure X] [K.Structure Y]
    [Nonempty X] [Nonempty Y] (embedding : X ↪ₑ[K] Y) (S : Set X)
    {β : Type q} (tuple : β → X) :
    let e := ElementaryEmbedding.parameterEquiv embedding S
    e.typeEquiv β (typeOverOf (L := K) S tuple) =
      typeOverOf (L := K) (embedding '' S) (embedding ∘ tuple) := by
  let e := ElementaryEmbedding.parameterEquiv embedding S
  letI : (constantsOn S).Structure X := constantsOn.structure ((↑) : S → X)
  letI : (constantsOn S).Structure Y :=
    constantsOn.structure (embedding ∘ ((↑) : S → X))
  letI : (constantsOn (embedding '' S)).Structure Y :=
    constantsOn.structure ((↑) : embedding '' S → Y)
  letI : (constantsOn β).Structure X := constantsOn.structure tuple
  letI : (constantsOn β).Structure Y := constantsOn.structure (embedding ∘ tuple)
  let sourceNamedEmbedding : X ↪ₑ[K[[S]]] Y :=
    ElementaryEmbedding.liftWithConstantMap embedding (fun _ => rfl)
  let sourceTupleEmbedding : X ↪ₑ[K[[S]][[β]]] Y :=
    ElementaryEmbedding.liftWithConstantMap sourceNamedEmbedding (fun _ => rfl)
  let g := Transport.addConstants e.languageEquiv β
  letI : e.languageEquiv.toLHom.IsExpansionOn Y := by
    constructor
    · intro n function xs
      rcases function with function | parameter
      · rfl
      · cases n with
        | zero =>
            change ((e.toEquiv parameter : embedding '' S) : Y) = embedding parameter
            rfl
        | succ n => exact isEmptyElim parameter
    · intro n relation xs
      rcases relation with relation | parameter
      · rfl
      · exact isEmptyElim parameter
  letI : g.toLHom.IsExpansionOn Y := by
    change (e.languageEquiv.toLHom.addConstants β).IsExpansionOn Y
    infer_instance
  have hrealize (φ : K[[S]][[β]].Sentence) :
      Y ⊨ g.toLHom.onSentence φ ↔ X ⊨ φ :=
    (Transport.realize_onSentence g.toLHom φ).trans
      (sourceTupleEmbedding.map_sentence φ).symm
  apply SetLike.ext
  intro ψ
  let φ := (e.formulaEquiv β).symm ψ
  calc
    ψ ∈ e.typeEquiv β (typeOverOf (L := K) S tuple) ↔
        e.formulaEquiv β φ ∈ e.typeEquiv β (typeOverOf (L := K) S tuple) := by
      rw [show e.formulaEquiv β φ = ψ from (e.formulaEquiv β).apply_symm_apply ψ]
    _ ↔ φ ∈ typeOverOf (L := K) S tuple := e.mem_typeEquiv _ φ
    _ ↔ X ⊨ φ := mem_typeOf_iff_realize_sentence tuple φ
    _ ↔ Y ⊨ g.toLHom.onSentence φ := (hrealize φ).symm
    _ ↔ g.toLHom.onSentence φ ∈
        typeOverOf (L := K) (embedding '' S) (embedding ∘ tuple) :=
      (mem_typeOf_iff_realize_sentence (embedding ∘ tuple) _).symm
    _ ↔ ψ ∈ typeOverOf (L := K) (embedding '' S) (embedding ∘ tuple) := by
      rw [show g.toLHom.onSentence φ = ψ from (e.formulaEquiv β).apply_symm_apply ψ]

omit [L.Structure M] in
theorem sumStructure_of_reducts_eq {K K' : Language} {X : Type q}
    (struc : (K.sum K').Structure X) :
    @sumStructure K K' X
        (@LHom.reduct K (K.sum K') LHom.sumInl X struc)
        (@LHom.reduct K' (K.sum K') LHom.sumInr X struc) = struc := by
  apply Structure.ext
  · funext n function
    rcases function with function | function <;> rfl
  · funext n relation
    rcases relation with relation | relation <;> rfl

noncomputable def atomicModelElementaryEmbedding {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    atomicModelOver hω N A ↪ₑ[L[[A]]] N := by
  let e := atomicBaseParameterEquiv hω N A
  let sourceModel := atomicSourceModel hω N A
  let sourceModelStructure : L[[(atomicBaseParameters hω N A)]].Structure
      (atomicModelOver hω N A) := sourceModel.struc
  let sourceEmbedding :
      @ElementaryEmbedding L (atomicModelOver hω N A) N
        (@LHom.reduct L L[[(atomicBaseParameters hω N A)]]
          (L.lhomWithConstants (atomicBaseParameters hω N A))
          (atomicModelOver hω N A) sourceModelStructure) N.struc :=
    (atomicSelectedElementarySubstructure hω N A).subtype
  let originalStructure : L[[A]].Structure (atomicModelOver hω N A) :=
    (atomicModelOver hω N A).struc
  let sourceBase : L.Structure (atomicModelOver hω N A) :=
    @LHom.reduct L L[[A]] (L.lhomWithConstants A) (atomicModelOver hω N A)
      originalStructure
  let sourceConstants : (constantsOn A).Structure (atomicModelOver hω N A) :=
    @LHom.reduct (constantsOn A) L[[A]] LHom.sumInr (atomicModelOver hω N A)
      originalStructure
  letI : L.Structure (atomicModelOver hω N A) := sourceBase
  letI : (constantsOn A).Structure (atomicModelOver hω N A) := sourceConstants
  let generatedStructure : L[[A]].Structure (atomicModelOver hω N A) :=
    @sumStructure L (constantsOn A) (atomicModelOver hω N A) sourceBase sourceConstants
  letI : L[[A]].Structure (atomicModelOver hω N A) := generatedStructure
  have hreduct :
      sourceBase =
        @LHom.reduct L L[[(atomicBaseParameters hω N A)]]
          (L.lhomWithConstants (atomicBaseParameters hω N A)) (atomicModelOver hω N A)
          sourceModelStructure := by
    exact e.symm.comapModel_reduct_struc sourceModel
  let baseEmbedding : atomicModelOver hω N A ↪ₑ[L] N :=
    ElementaryEmbedding.changeSourceStructure hreduct.symm sourceEmbedding
  have hconstants : ∀ a : A, baseEmbedding (L.con a : atomicModelOver hω N A) =
      (L.con a : N) := by
    intro a
    dsimp only [baseEmbedding]
    rw [ElementaryEmbedding.changeSourceStructure_apply]
    change (((L.con a : atomicModelOver hω N A).1 : N)) = a.1
    change ((@Structure.funMap L[[A]] (atomicModelOver hω N A) originalStructure 0
      (Sum.inr a) (default : Fin 0 → atomicModelOver hω N A)).1 : N) = a.1
    have hparam := e.mapModel_parameterValue sourceModel a
    unfold parameterValue at hparam
    calc
      ((@Structure.funMap L[[A]] (atomicModelOver hω N A) originalStructure 0
          (Sum.inr a) (default : Fin 0 → atomicModelOver hω N A)).1 : N) =
          ((@Structure.funMap L[[(atomicBaseParameters hω N A)]] sourceModel
            sourceModel.struc 0 (Sum.inr (e.toEquiv.symm a))
            (default : Fin 0 → sourceModel)).1 : N) :=
        congrArg (fun x : atomicModelOver hω N A => (x.1 : N)) hparam
      _ = (e.toEquiv.symm a).1.1 := rfl
      _ = ((e.toEquiv (e.toEquiv.symm a) : A) : N) :=
        (atomicBaseParameterEquiv_apply hω N A (e.toEquiv.symm a)).symm
      _ = a.1 := congrArg Subtype.val (e.toEquiv.apply_symm_apply a)
  let lifted :=
    Submission.ModelTheory.ElementaryEmbedding.liftWithConstantMap baseEmbedding hconstants
  have hgenerated : generatedStructure = originalStructure :=
    sumStructure_of_reducts_eq originalStructure
  exact ElementaryEmbedding.changeSourceStructure hgenerated lifted

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem atomicModelElementaryEmbedding_apply {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N)
    (element : atomicModelOver hω N A) :
    atomicModelElementaryEmbedding hω N A element = element.1 := by
  unfold atomicModelElementaryEmbedding
  dsimp only
  rw [ElementaryEmbedding.changeSourceStructure_apply]
  change (ElementaryEmbedding.changeSourceStructure _
    (atomicSelectedElementarySubstructure hω N A).subtype element : N) = element.1
  rw [ElementaryEmbedding.changeSourceStructure_apply]
  rfl

/-- At every active construction stage the selected point realizes an isolated type over all
points selected earlier. -/
theorem atomicConstructionSelection_spec {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N)
    (i : AtomicConstructionIndex L N) {element : N}
    (helement : atomicConstructionSelection hω N A i = some element) :
    ∃ hparameters : ∀ k, i.2.parameters k ∈ atomicSelectedBeforeStage hω N A i,
      i.2.mappedSentence
          (atomicSelectedBeforeStage hω N A i) hparameters ∈
        typeOverOf (L := L)
          (atomicSelectedBeforeStage hω N A i)
          (fun _ : Fin 1 => element) ∧
      IsIsolated (typeOverOf (L := L)
        (atomicSelectedBeforeStage hω N A i)
        (fun _ : Fin 1 => element)) := by
  rw [atomicConstructionSelection, WellFounded.fix_eq, atomicConstructionStep] at helement
  split at helement
  · rename_i hparameters
    let witness := hω.chooseAtomicIsolatedWitness N
      (atomicSelectedBeforeStage hω N A i)
      (i.2.mappedSentence
        (atomicSelectedBeforeStage hω N A i) hparameters)
      (i.2.mappedSentence_typesWith_nonempty
        (atomicSelectedBeforeStage hω N A i) hparameters)
    have hwitness : witness.element = element := Option.some.inj helement
    refine ⟨hparameters, ?_, ?_⟩
    · exact hwitness ▸ witness.formula_mem
    · exact hwitness ▸ witness.isolated
  · contradiction

/-- The parameters selected strictly before `x` in a construction order. -/
def constructionInitialSegment {P : Type q} (lt : P → P → Prop) (x : P) : Set P :=
  {y | lt y x}

/-- A constructibility witness records a well-order of a model such that every successor has an
isolated one-type over all earlier selected elements. -/
structure ConstructibilityWitness {A : Set M}
    (P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A)) where
  lt : P → P → Prop
  wellOrder : IsWellOrder P lt
  isolated : ∀ x : P,
    IsIsolated (typeOverOf (L := L[[A]]) (constructionInitialSegment lt x)
      (fun _ : Fin 1 => x))

def IsConstructibleModel {A : Set M}
    (P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A)) : Prop :=
  Nonempty (ConstructibilityWitness P)

/-- The witness-scheduled elementary submodel is constructible over the original parameter set. -/
noncomputable def OmegaStable.atomicModelConstructibilityWitness {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    ConstructibilityWitness (atomicModelOver hω N A) where
  lt := atomicModelConstructionLt hω N A
  wellOrder := atomicModelConstructionLt_isWellOrder hω N A
  isolated := by
    intro element
    let embedding := atomicModelElementaryEmbedding hω N A
    let predecessors := constructionInitialSegment
      (atomicModelConstructionLt hω N A) element
    let image : Set N := embedding '' predecessors
    have hselection : atomicConstructionSelection hω N A
        (atomicModelConstructionCode hω N A element) = some element.1 :=
      atomicFirstOutputIndex_selection hω N A element.1 element.2
    obtain ⟨_, _, hisolatedStage⟩ :=
      atomicConstructionSelection_spec hω N A
        (atomicModelConstructionCode hω N A element) hselection
    have hbefore :
        atomicSelectedBeforeStage hω N A
            (atomicModelConstructionCode hω N A element) =
          adjoinTuple A ((↑) : image → N) := by
      rw [atomicSelectedBefore_first_eq_adjoin]
      ext value
      simp only [adjoinTuple, Set.mem_union, Set.mem_range]
      constructor
      · rintro (hvalue | ⟨prior, rfl⟩)
        · exact Or.inl hvalue
        · apply Or.inr
          let source : predecessors := prior
          let target : image := ⟨embedding source, ⟨source, source.2, rfl⟩⟩
          exact ⟨target, by simp [target, source, embedding]⟩
      · rintro (hvalue | ⟨target, rfl⟩)
        · exact Or.inl hvalue
        · rcases target.2 with ⟨source, hsource, htarget⟩
          apply Or.inr
          let prior : atomicModelPredecessors hω N A element := ⟨source, hsource⟩
          refine ⟨prior, ?_⟩
          rw [← htarget]
          exact (atomicModelElementaryEmbedding_apply hω N A source).symm
    have hisolatedImage : IsIsolated
        (typeOverOf (L := L) (adjoinTuple A ((↑) : image → N))
          (fun _ : Fin 1 => element.1)) := by
      rw [← hbefore]
      exact hisolatedStage
    have hnested : IsIsolated
        (typeOverOf (L := L[[A]]) image (fun _ : Fin 1 => element.1)) :=
      IsIsolated.nested_of_adjoinSubtype (L := L) (A := A) (B := image)
        (fun _ : Fin 1 => element.1) hisolatedImage
    let e := ElementaryEmbedding.parameterEquiv embedding predecessors
    let sourceType := typeOverOf (L := L[[A]]) predecessors
      (fun _ : Fin 1 => element)
    have hisolatedTarget : IsIsolated (e.typeEquiv (Fin 1) sourceType) := by
      rw [ElementaryEmbedding.parameterEquiv_typeOverOf embedding predecessors
        (fun _ : Fin 1 => element)]
      change IsIsolated (typeOverOf (L := L[[A]]) image
        (embedding ∘ fun _ : Fin 1 => element))
      have htuple : (embedding ∘ fun _ : Fin 1 => element) =
          (fun _ : Fin 1 => element.1) := by
        funext i
        exact atomicModelElementaryEmbedding_apply hω N A element
      rw [htuple]
      exact hnested
    exact (e.isIsolated_typeEquiv sourceType).mp hisolatedTarget

theorem OmegaStable.atomicModelOver_isConstructible {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    IsConstructibleModel (atomicModelOver hω N A) :=
  ⟨hω.atomicModelConstructibilityWitness N A⟩

/-- The empty parameter sets of two models of the same complete parameter theory are elementarily
equivalent.  This is the base object for extending a constructibility map. -/
noncomputable def ModelType.emptyParameterEquiv {A : Set M}
    (P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A))
    (Q : Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) A)) :
    ParameterEquiv (L := L[[A]]) (∅ : Set P) (∅ : Set Q) where
  toEquiv := Equiv.equivOfIsEmpty (∅ : Set P) (∅ : Set Q)
  elementary := by
    let sourceEmpty : Set P := ∅
    let targetEmpty : Set Q := ∅
    let e : sourceEmpty ≃ targetEmpty := Equiv.equivOfIsEmpty sourceEmpty targetEmpty
    let g := Transport.constantsEquiv L[[A]] e
    let addSource := LEquiv.addEmptyConstants L[[A]] sourceEmpty
    let addTarget := LEquiv.addEmptyConstants L[[A]] targetEmpty
    have hhom : g.toLHom.comp addSource.toLHom = addTarget.toLHom := by
      apply LHom.funext
      · funext n f
        rfl
      · funext n r
        rfl
    letI : addSource.toLHom.IsExpansionOn P := by infer_instance
    letI : addTarget.toLHom.IsExpansionOn Q := by infer_instance
    have hrealize (φ : L[[A]][[sourceEmpty]].Sentence) :
        Q ⊨ g.toLHom.onSentence φ ↔ P ⊨ φ := by
      let ψ : L[[A]].Sentence := addSource.onSentence.symm φ
      have hsource : addSource.toLHom.onSentence ψ = φ :=
        addSource.onSentence.apply_symm_apply φ
      calc
        Q ⊨ g.toLHom.onSentence φ ↔
            Q ⊨ g.toLHom.onSentence (addSource.toLHom.onSentence ψ) := by rw [hsource]
        _ ↔ Q ⊨ addTarget.toLHom.onSentence ψ := by
          rw [← Transport.comp_onSentence, hhom]
        _ ↔ Q ⊨ ψ := Transport.realize_onSentence addTarget.toLHom ψ
        _ ↔ M ⊨ ψ := theoryOver_realize_iff A Q ψ
        _ ↔ P ⊨ ψ := (theoryOver_realize_iff A P ψ).symm
        _ ↔ P ⊨ addSource.toLHom.onSentence ψ :=
          (Transport.realize_onSentence addSource.toLHom ψ).symm
        _ ↔ P ⊨ φ := by rw [hsource]
    ext θ
    constructor
    · rw [LHom.mem_onTheory]
      rintro ⟨φ, hφ, rfl⟩
      exact mem_completeTheory.mpr ((hrealize φ).mpr (mem_completeTheory.mp hφ))
    · intro hθ
      let φ := g.onSentence.symm θ
      have hφ : P ⊨ φ := by
        apply (hrealize φ).mp
        rw [show g.toLHom.onSentence φ = θ from g.onSentence.apply_symm_apply θ]
        exact mem_completeTheory.mp hθ
      rw [LHom.mem_onTheory]
      exact ⟨φ, mem_completeTheory.mpr hφ, g.onSentence.apply_symm_apply θ⟩

omit [L.Structure M] in
theorem ParameterEquiv.castSource_apply {K : Language} {X : Type q} {Y : Type z}
    [K.Structure X] [K.Structure Y] {S S' : Set X} {T : Set Y}
    (h : S = S') (e : ParameterEquiv (L := K) S T) (x : X) (hx : x ∈ S) :
    (((h ▸ e).toEquiv ⟨x, h ▸ hx⟩ : T) : Y) = (e.toEquiv ⟨x, hx⟩ : Y) := by
  cases h
  rfl

namespace ConstructibilityWitness

variable {A : Set M}
  {P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A)}

theorem wellFounded (construction : ConstructibilityWitness P) :
    WellFounded construction.lt :=
  construction.wellOrder.wf

/-- A partial elementary map on the strict initial segment below one construction point. -/
structure InitialMap (construction : ConstructibilityWitness P)
    (Q : Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) A)) (x : P) where
  target : Set Q
  parameterEquiv : ParameterEquiv (L := L[[A]])
    (constructionInitialSegment construction.lt x) target

def InitialMap.toFun {construction : ConstructibilityWitness P}
    {Q : Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) A)} {x : P}
    (f : construction.InitialMap Q x) :
    constructionInitialSegment construction.lt x → Q :=
  fun y => f.parameterEquiv.toEquiv y

/-- A one-point extension of an initial map, with explicit agreement on the previous segment. -/
structure InitialMap.Extension {construction : ConstructibilityWitness P}
    {Q : Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) A)} {x : P}
    (f : construction.InitialMap Q x) where
  element : Q
  target : Set Q
  parameterEquiv : ParameterEquiv (L := L[[A]])
    (adjoinTuple (constructionInitialSegment construction.lt x) (fun _ : Fin 1 => x)) target
  agrees : ∀ a : constructionInitialSegment construction.lt x,
    (parameterEquiv.toEquiv
      (adjoinTupleBase (constructionInitialSegment construction.lt x)
        (fun _ : Fin 1 => x) a) : Q) = f.toFun a
  maps_point : (parameterEquiv.toEquiv
    (adjoinTupleEntry (constructionInitialSegment construction.lt x)
      (fun _ : Fin 1 => x) 0) : Q) = element

noncomputable def InitialMap.ofElementaryEmbedding (construction : ConstructibilityWitness P)
    {Q : Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) A)}
    (f : P ↪ₑ[L[[A]]] Q) (x : P) : construction.InitialMap Q x where
  target := f '' constructionInitialSegment construction.lt x
  parameterEquiv := ElementaryEmbedding.parameterEquiv f
    (constructionInitialSegment construction.lt x)

/-- Every compatible partial elementary map on an initial segment has a target realization for the
next isolated successor type. -/
theorem InitialMap.exists_successor (construction : ConstructibilityWitness P)
    {Q : Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) A)} {x : P}
    (f : construction.InitialMap Q x) :
    ∃ y : Q,
      typeOverOf (L := L[[A]]) f.target (fun _ : Fin 1 => y) =
        f.parameterEquiv.typeEquiv (Fin 1)
          (typeOverOf (L := L[[A]]) (constructionInitialSegment construction.lt x)
            (fun _ : Fin 1 => x)) := by
  exact (construction.isolated x).exists_target_element f.parameterEquiv

theorem InitialMap.exists_extension (construction : ConstructibilityWitness P)
    {Q : Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) A)} {x : P}
    (f : construction.InitialMap Q x) : Nonempty f.Extension := by
  obtain ⟨element, helement⟩ := f.exists_successor construction
  obtain ⟨target, extension, hagrees, hpoint⟩ :=
    f.parameterEquiv.exists_adjoinTuple (fun _ : Fin 1 => x)
      (fun _ : Fin 1 => element) helement
  exact ⟨{
    element := element
    target := target
    parameterEquiv := extension
    agrees := fun a => (hagrees a).trans rfl
    maps_point := hpoint 0 }⟩

/-- Data presenting a graph as a partial elementary map whose source is downward closed in the
construction order.  Graphs, rather than dependent bundled maps, are used as the Zorn order. -/
structure PartialMapGraphWitness (construction : ConstructibilityWitness P)
    (Q : Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) A))
    (graph : Set (P × Q)) where
  source : Set P
  target : Set Q
  parameterEquiv : ParameterEquiv (L := L[[A]]) source target
  source_initial : ∀ ⦃x y : P⦄, x ∈ source → construction.lt y x → y ∈ source
  mem_graph_iff : ∀ p q, (p, q) ∈ graph ↔
    ∃ hp : p ∈ source, (parameterEquiv.toEquiv ⟨p, hp⟩ : Q) = q

def IsPartialMapGraph (construction : ConstructibilityWitness P)
    (Q : Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) A))
    (graph : Set (P × Q)) : Prop :=
  Nonempty (construction.PartialMapGraphWitness Q graph)

noncomputable def partialMapGraphWitness {construction : ConstructibilityWitness P}
    {Q : Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) A)}
    {graph : Set (P × Q)} (hgraph : construction.IsPartialMapGraph Q graph) :
    construction.PartialMapGraphWitness Q graph :=
  Classical.choice hgraph

theorem empty_isPartialMapGraph (construction : ConstructibilityWitness P)
    (Q : Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) A)) :
    construction.IsPartialMapGraph Q ∅ := by
  let e := ModelType.emptyParameterEquiv P Q
  exact ⟨{
    source := ∅
    target := ∅
    parameterEquiv := e
    source_initial := by simp
    mem_graph_iff := by
      intro p q
      constructor
      · intro h
        exact (Set.notMem_empty (p, q) h).elim
      · rintro ⟨hp, _⟩
        exact (Set.notMem_empty p hp).elim }⟩

noncomputable def partialMapChainFamily (construction : ConstructibilityWitness P)
    (Q : Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) A))
    {chain : Set (Set (P × Q))}
    (hchain : ∀ graph ∈ chain, construction.IsPartialMapGraph Q graph) :
    DirectedParameterEquivFamily (L := L[[A]]) chain P Q where
  source graph := (partialMapGraphWitness (hchain graph.1 graph.2)).source
  target graph := (partialMapGraphWitness (hchain graph.1 graph.2)).target
  equiv graph := (partialMapGraphWitness (hchain graph.1 graph.2)).parameterEquiv
  source_mono := by
    intro first second hsubset p hp
    let firstWitness := partialMapGraphWitness (hchain first.1 first.2)
    let secondWitness := partialMapGraphWitness (hchain second.1 second.2)
    let q : Q := firstWitness.parameterEquiv.toEquiv ⟨p, hp⟩
    have hpairFirst : (p, q) ∈ first.1 :=
      (firstWitness.mem_graph_iff p q).2 ⟨hp, rfl⟩
    have hpairSecond : (p, q) ∈ second.1 := hsubset hpairFirst
    exact Classical.choose ((secondWitness.mem_graph_iff p q).1 hpairSecond)
  target_mono := by
    intro first second hsubset q hq
    let firstWitness := partialMapGraphWitness (hchain first.1 first.2)
    let secondWitness := partialMapGraphWitness (hchain second.1 second.2)
    let pSource : firstWitness.source :=
      firstWitness.parameterEquiv.toEquiv.symm ⟨q, hq⟩
    let p : P := pSource.1
    have hpvalue :
        (firstWitness.parameterEquiv.toEquiv pSource : Q) = q :=
      congrArg Subtype.val
        (firstWitness.parameterEquiv.toEquiv.apply_symm_apply ⟨q, hq⟩)
    have hpairFirst : (p, q) ∈ first.1 :=
      (firstWitness.mem_graph_iff p q).2 ⟨pSource.2, hpvalue⟩
    have hpairSecond : (p, q) ∈ second.1 := hsubset hpairFirst
    obtain ⟨hpSecond, hvalue⟩ :=
      (secondWitness.mem_graph_iff p q).1 hpairSecond
    have htarget :=
      (secondWitness.parameterEquiv.toEquiv ⟨p, hpSecond⟩).2
    simpa only [hvalue] using htarget
  coherent := by
    intro first second hsubset p
    let firstWitness := partialMapGraphWitness (hchain first.1 first.2)
    let secondWitness := partialMapGraphWitness (hchain second.1 second.2)
    let q : Q := firstWitness.parameterEquiv.toEquiv p
    have hpairFirst : (p.1, q) ∈ first.1 :=
      (firstWitness.mem_graph_iff p.1 q).2 ⟨p.2, rfl⟩
    have hpairSecond : (p.1, q) ∈ second.1 := hsubset hpairFirst
    obtain ⟨hpSecond, hvalue⟩ :=
      (secondWitness.mem_graph_iff p.1 q).1 hpairSecond
    change (secondWitness.parameterEquiv.toEquiv ⟨p.1, _⟩ : Q) =
      (firstWitness.parameterEquiv.toEquiv p : Q)
    calc
      (secondWitness.parameterEquiv.toEquiv ⟨p.1, _⟩ : Q) =
          (secondWitness.parameterEquiv.toEquiv ⟨p.1, hpSecond⟩ : Q) := by
        congr 2
      _ = q := hvalue
      _ = (firstWitness.parameterEquiv.toEquiv p : Q) := rfl

theorem sUnion_isPartialMapGraph (construction : ConstructibilityWitness P)
    (Q : Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) A))
    {chain : Set (Set (P × Q))}
    (hgraphs : ∀ graph ∈ chain, construction.IsPartialMapGraph Q graph)
    (hchain : IsChain (· ⊆ ·) chain) (hnonempty : chain.Nonempty) :
    construction.IsPartialMapGraph Q (⋃₀ chain) := by
  letI : Nonempty chain := hnonempty.to_subtype
  letI : IsDirectedOrder chain := ⟨fun first second => by
    rcases hchain.total first.2 second.2 with hsubset | hsubset
    · exact ⟨second, hsubset, le_rfl⟩
    · exact ⟨first, le_rfl, hsubset⟩⟩
  let family := partialMapChainFamily construction Q hgraphs
  let unionMap := family.unionParameterEquiv
  exact ⟨{
    source := family.sourceUnion
    target := family.targetUnion
    parameterEquiv := unionMap
    source_initial := by
      intro x y hx hyx
      obtain ⟨stage, hxStage⟩ := Set.mem_iUnion.mp hx
      have hyStage :=
        (partialMapGraphWitness (hgraphs stage.1 stage.2)).source_initial hxStage hyx
      exact Set.mem_iUnion.2 ⟨stage, hyStage⟩
    mem_graph_iff := by
      intro p q
      constructor
      · intro hpq
        obtain ⟨graph, hgraphChain, hpqGraph⟩ := Set.mem_sUnion.mp hpq
        let stage : chain := ⟨graph, hgraphChain⟩
        let witness := partialMapGraphWitness (hgraphs graph hgraphChain)
        obtain ⟨hpStage, hvalue⟩ := (witness.mem_graph_iff p q).1 hpqGraph
        have hpUnion : p ∈ family.sourceUnion :=
          family.source_subset_union stage hpStage
        refine ⟨hpUnion, ?_⟩
        calc
          (unionMap.toEquiv ⟨p, hpUnion⟩ : Q) =
              (family.unionEquiv ⟨p, hpUnion⟩ : Q) := rfl
          _ = (witness.parameterEquiv.toEquiv ⟨p, hpStage⟩ : Q) :=
            family.unionEquiv_eq_stage ⟨p, hpUnion⟩ stage hpStage
          _ = q := hvalue
      · rintro ⟨hpUnion, hvalue⟩
        obtain ⟨stage, hpStage⟩ := Set.mem_iUnion.mp hpUnion
        let witness := partialMapGraphWitness (hgraphs stage.1 stage.2)
        have hstageValue :
            (witness.parameterEquiv.toEquiv ⟨p, hpStage⟩ : Q) = q := by
          rw [← hvalue]
          exact (family.unionEquiv_eq_stage ⟨p, hpUnion⟩ stage hpStage).symm
        apply Set.mem_sUnion_of_mem
          ((witness.mem_graph_iff p q).2 ⟨hpStage, hstageValue⟩)
        exact stage.2 }⟩

theorem exists_maximal_partialMapGraph (construction : ConstructibilityWitness P)
    (Q : Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) A)) :
    ∃ graph : Set (P × Q),
      Maximal (construction.IsPartialMapGraph Q) graph := by
  let candidates : Set (Set (P × Q)) :=
    {graph | construction.IsPartialMapGraph Q graph}
  obtain ⟨graph, _, hmaximal⟩ := zorn_subset_nonempty candidates (by
    intro chain hchainCandidates hchain hnonempty
    refine ⟨⋃₀ chain, ?_, fun graph hgraph => Set.subset_sUnion_of_mem hgraph⟩
    exact construction.sUnion_isPartialMapGraph Q
      (fun candidate hcandidate => hchainCandidates hcandidate) hchain hnonempty)
    ∅ (construction.empty_isPartialMapGraph Q)
  exact ⟨graph, hmaximal⟩

theorem exists_strict_partialMapGraph_extension (construction : ConstructibilityWitness P)
    (Q : Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) A))
    {graph : Set (P × Q)} (hgraph : construction.IsPartialMapGraph Q graph)
    (hsource : (partialMapGraphWitness hgraph).source ≠ Set.univ) :
    ∃ extendedGraph : Set (P × Q),
      construction.IsPartialMapGraph Q extendedGraph ∧
      graph ⊆ extendedGraph ∧ extendedGraph ≠ graph := by
  let witness := partialMapGraphWitness hgraph
  letI : IsWellOrder P construction.lt := construction.wellOrder
  have hexists : ∃ x : P, x ∉ witness.source := by
    by_contra h
    apply hsource
    apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    exact h ⟨x, hx⟩
  have hcomplement : witness.sourceᶜ.Nonempty := by
    obtain ⟨x, hx⟩ := hexists
    exact ⟨x, hx⟩
  obtain ⟨x, hxComplement, hxMinimal⟩ :=
    construction.wellFounded.has_min witness.sourceᶜ hcomplement
  have hxNotSource : x ∉ witness.source := hxComplement
  have hsourceInitial : witness.source = constructionInitialSegment construction.lt x := by
    apply Set.Subset.antisymm
    · intro y hy
      rcases @trichotomous P construction.lt _ y x with hyx | hyx | hxy
      · exact hyx
      · subst y
        exact (hxNotSource hy).elim
      · exact (hxNotSource (witness.source_initial hy hxy)).elim
    · intro y hyx
      by_contra hyNotSource
      exact hxMinimal y hyNotSource hyx
  let initialMap : construction.InitialMap Q x := {
    target := witness.target
    parameterEquiv := hsourceInitial ▸ witness.parameterEquiv }
  obtain ⟨extension⟩ := initialMap.exists_extension construction
  let tuple : Fin 1 → P := fun _ => x
  have hadjoin :
      adjoinTuple (constructionInitialSegment construction.lt x) tuple =
        insert x (constructionInitialSegment construction.lt x) := by
    ext y
    simp only [adjoinTuple, Set.mem_union, Set.mem_range, Set.mem_insert_iff,
      constructionInitialSegment]
    constructor
    · rintro (hy | ⟨i, rfl⟩)
      · exact Or.inr hy
      · exact Or.inl rfl
    · rintro (rfl | hy)
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inl hy
  let extendedGraph : Set (P × Q) :=
    {pair | ∃ hp : pair.1 ∈ adjoinTuple
        (constructionInitialSegment construction.lt x) tuple,
      (extension.parameterEquiv.toEquiv ⟨pair.1, hp⟩ : Q) = pair.2}
  have hf_apply (p : P) (hp : p ∈ witness.source) :
      (initialMap.parameterEquiv.toEquiv ⟨p, hsourceInitial ▸ hp⟩ : Q) =
        (witness.parameterEquiv.toEquiv ⟨p, hp⟩ : Q) := by
    exact ParameterEquiv.castSource_apply hsourceInitial witness.parameterEquiv p hp
  have hcandidate : construction.IsPartialMapGraph Q extendedGraph := by
    exact ⟨{
      source := adjoinTuple (constructionInitialSegment construction.lt x) tuple
      target := extension.target
      parameterEquiv := extension.parameterEquiv
      source_initial := by
        intro a b ha hba
        rw [hadjoin] at ha ⊢
        simp only [Set.mem_insert_iff] at ha ⊢
        rcases ha with rfl | hax
        · exact Or.inr hba
        · exact Or.inr (IsTrans.trans b a x hba hax)
      mem_graph_iff := by
        intro p q
        rfl }⟩
  have hsubset : graph ⊆ extendedGraph := by
    rintro ⟨p, q⟩ hpq
    obtain ⟨hpSource, hpValue⟩ := (witness.mem_graph_iff p q).1 hpq
    let a : constructionInitialSegment construction.lt x :=
      ⟨p, hsourceInitial ▸ hpSource⟩
    have hpAdjoin : p ∈ adjoinTuple
        (constructionInitialSegment construction.lt x) tuple :=
      Set.mem_union_left (Set.range tuple) a.2
    refine ⟨hpAdjoin, ?_⟩
    calc
      (extension.parameterEquiv.toEquiv ⟨p, hpAdjoin⟩ : Q) =
          (extension.parameterEquiv.toEquiv
            (adjoinTupleBase (constructionInitialSegment construction.lt x) tuple a) : Q) := by
        congr 2
      _ = initialMap.toFun a := extension.agrees a
      _ = (witness.parameterEquiv.toEquiv ⟨p, hpSource⟩ : Q) := hf_apply p hpSource
      _ = q := hpValue
  have hxAdjoin : x ∈ adjoinTuple
      (constructionInitialSegment construction.lt x) tuple :=
    (adjoinTupleEntry (constructionInitialSegment construction.lt x) tuple 0).2
  have hnew : (x, extension.element) ∈ extendedGraph := by
    refine ⟨hxAdjoin, ?_⟩
    calc
      (extension.parameterEquiv.toEquiv ⟨x, hxAdjoin⟩ : Q) =
          (extension.parameterEquiv.toEquiv
            (adjoinTupleEntry (constructionInitialSegment construction.lt x) tuple 0) : Q) := by
        congr 2
      _ = extension.element := extension.maps_point
  have hnotOld : (x, extension.element) ∉ graph := by
    intro hold
    exact hxNotSource (Classical.choose ((witness.mem_graph_iff x extension.element).1 hold))
  exact ⟨extendedGraph, hcandidate, hsubset, fun heq => hnotOld (heq ▸ hnew)⟩

end ConstructibilityWitness

omit [L.Structure M] in
noncomputable def ParameterEquiv.elementaryEmbeddingOfSourceUniv
    {K : Language} {X : Type q} {Y : Type z} [K.Structure X] [K.Structure Y]
    {B : Set Y} (e : ParameterEquiv (L := K) (Set.univ : Set X) B) :
    X ↪ₑ[K] Y := by
  let sourceEquiv : X ≃ (Set.univ : Set X) := (Equiv.Set.univ X).symm
  let totalEquiv : X ≃ B := sourceEquiv.trans e.toEquiv
  let g := Transport.constantsEquiv K totalEquiv
  let target : X → Y := fun x => (totalEquiv x : Y)
  letI : (constantsOn B).Structure Y := constantsOn.structure ((↑) : B → Y)
  letI : K[[B]].Structure Y := inferInstance
  letI : (constantsOn X).Structure Y := constantsOn.structure target
  letI : K[[X]].Structure Y := inferInstance
  letI : g.toLHom.IsExpansionOn Y := by
    constructor
    · intro n f tuple
      rcases f with f | f
      · rfl
      · cases n with
        | zero => rfl
        | succ n => exact isEmptyElim f
    · intro n r tuple
      rcases r with r | r
      · rfl
      · exact isEmptyElim r
  have hdiagram : Y ⊨ K.elementaryDiagram X := by
    rw [Theory.model_iff]
    intro φ hφ
    apply (Transport.realize_onSentence g.toLHom φ).mp
    have hsource :
        (Transport.constantsEquiv K sourceEquiv).toLHom.onSentence φ ∈
          TheoryOver (L := K) (Set.univ : Set X) := by
      rw [mem_completeTheory]
      letI : (Transport.constantsEquiv K sourceEquiv).toLHom.IsExpansionOn X := by
        constructor
        · intro n f tuple
          rcases f with f | f
          · rfl
          · cases n with
            | zero =>
                change ((sourceEquiv f : Set.univ) : X) = f
                rfl
            | succ n => exact isEmptyElim f
        · intro n r tuple
          rcases r with r | r
          · rfl
          · exact isEmptyElim r
      exact (Transport.realize_onSentence
        (Transport.constantsEquiv K sourceEquiv).toLHom φ).2
        (mem_completeTheory.mp hφ)
    have htarget : g.toLHom.onSentence φ ∈ TheoryOver (L := K) B := by
      rw [← e.elementary, LHom.mem_onTheory]
      refine ⟨(Transport.constantsEquiv K sourceEquiv).toLHom.onSentence φ,
        hsource, ?_⟩
      rw [← Transport.comp_onSentence,
        ← Transport.constantsEquiv_trans_toLHom sourceEquiv e.toEquiv]
    exact mem_completeTheory.mp htarget
  letI : Y ⊨ K.elementaryDiagram X := hdiagram
  exact ElementaryEmbedding.ofModelsElementaryDiagram K X Y

namespace ConstructibilityWitness

variable {A : Set M}
  {P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A)}

/-- Every constructible model over `A` admits an elementary embedding into every other model of
the same parameter theory. -/
noncomputable def elementaryEmbedding (construction : ConstructibilityWitness P)
    (Q : Theory.ModelType.{max u w, v, z} (TheoryOver (L := L) A)) :
    P ↪ₑ[L[[A]]] Q := by
  let graph := Classical.choose (construction.exists_maximal_partialMapGraph Q)
  let hmaximal := Classical.choose_spec (construction.exists_maximal_partialMapGraph Q)
  let witness := partialMapGraphWitness hmaximal.prop
  have hsource : witness.source = Set.univ := by
    by_contra hne
    obtain ⟨extendedGraph, hextended, hsubset, hstrict⟩ :=
      construction.exists_strict_partialMapGraph_extension Q hmaximal.prop hne
    exact hstrict (Set.Subset.antisymm
      (hmaximal.2 hextended hsubset) hsubset)
  let totalEquiv : ParameterEquiv (L := L[[A]]) (Set.univ : Set P) witness.target :=
    hsource ▸ witness.parameterEquiv
  exact totalEquiv.elementaryEmbeddingOfSourceUniv

end ConstructibilityWitness

/-- A model over `A` is atomic when the type of every finite tuple is isolated. -/
def IsAtomicModel {A : Set M}
    (P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A)) : Prop :=
  ∀ (n : ℕ) (tuple : Fin n → P),
    IsIsolated ((TheoryOver (L := L) A).typeOf tuple)


namespace ConstructibilityWitness

variable {A : Set M}
  {P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A)}

theorem isIsolated_finiteSet (construction : ConstructibilityWitness P)
    (C : Set P) (hCfinite : C.Finite) :
    IsIsolated (typeOverOf (L := L[[A]]) (∅ : Set P) ((↑) : C → P)) := by
  classical
  letI : IsWellOrder P construction.lt := construction.wellOrder
  letI : LinearOrder P := linearOrderOfSTO construction.lt
  have good : ∀ m : P, ∀ C : Set P, C.Finite → m ∈ C →
      (∀ y ∈ C, y ≤ m) →
      IsIsolated (typeOverOf (L := L[[A]]) (∅ : Set P) ((↑) : C → P)) := by
    intro m
    induction m using construction.wellFounded.induction with
    | h m ih =>
      intro C hCfinite hmC hCmax
      rcases construction.isolated m with ⟨φ, hφ, hφunique⟩
      let support := sentencePresentationParameterSet φ
      let D : Set P := (C \ {m}) ∪ support
      have hsupportFinite : support.Finite :=
        sentencePresentationParameterSet_finite φ
      have hDfinite : D.Finite := (show (C \ {m}).Finite from hCfinite.sdiff).union hsupportFinite
      have hsupportPredecessors : support ⊆ constructionInitialSegment construction.lt m :=
        sentencePresentationParameterSet_subset φ
      have hDlt : ∀ y ∈ D, construction.lt y m := by
        intro y hy
        rcases hy with hy | hy
        · have hyC : y ∈ C := hy.1
          have hyne : y ≠ m := by simpa using hy.2
          have hyle : y ≤ m := hCmax y hyC
          exact lt_of_le_of_ne hyle hyne
        · exact hsupportPredecessors hy
      have hsupportD : support ⊆ D := Set.subset_union_right
      have hDpredecessors : D ⊆ constructionInitialSegment construction.lt m :=
        fun y hy => hDlt y hy
      have hExtension : IsIsolated
          (typeOverOf (L := L[[A]]) D (fun _ : Fin 1 => m)) :=
        IsIsolated.restrict_parameters (L := L[[A]]) (fun _ : Fin 1 => m) φ hφ
          hφunique hsupportD hDpredecessors
      by_cases hDempty : D = ∅
      · rw [hDempty] at hExtension
        have hCsingleton : C = {m} := by
          apply Set.Subset.antisymm
          · intro y hy
            by_contra hyne
            have : y ∈ D := Set.mem_union_left support ⟨hy, by simp [hyne]⟩
            rw [hDempty] at this
            exact this
          · exact Set.singleton_subset_iff.mpr hmC
        let equiv : C ≃ Fin 1 :=
          { toFun := fun _ => 0
            invFun := fun _ => ⟨m, hmC⟩
            left_inv := by
              intro y
              apply Subtype.ext
              have hy : y.1 = m := by
                have : y.1 ∈ ({m} : Set P) := hCsingleton ▸ y.2
                simpa using this
              exact hy.symm
            right_inv := fun i => Subsingleton.elim _ _ }
        have hreindexed := hExtension.reindex equiv (fun _ : Fin 1 => m)
        have htuple : (fun _ : Fin 1 => m) ∘ equiv = ((↑) : C → P) := by
          funext y
          have : y.1 ∈ ({m} : Set P) := hCsingleton ▸ y.2
          simpa using this.symm
        rw [htuple] at hreindexed
        exact hreindexed
      · have hDnonempty : D.Nonempty := Set.nonempty_iff_ne_empty.mpr hDempty
        let Dfin := hDfinite.toFinset
        have hDfinNonempty : Dfin.Nonempty := by
          rcases hDnonempty with ⟨d, hd⟩
          exact ⟨d, hDfinite.mem_toFinset.mpr hd⟩
        let d := Dfin.max' hDfinNonempty
        have hdD : d ∈ D := hDfinite.mem_toFinset.mp (Finset.max'_mem Dfin hDfinNonempty)
        have hdm : construction.lt d m := hDlt d hdD
        have hDmax : ∀ y ∈ D, y ≤ d := by
          intro y hy
          exact Finset.le_max' Dfin y (hDfinite.mem_toFinset.mpr hy)
        have hPrefix : IsIsolated
            (typeOverOf (L := L[[A]]) (∅ : Set P) ((↑) : D → P)) :=
          ih d hdm D hDfinite hdD hDmax
        have hAdjoin : adjoinTuple (∅ : Set P) ((↑) : D → P) = D := by
          ext y
          simp [adjoinTuple]
        rw [← hAdjoin] at hExtension
        have hCombined := isIsolated_sum_of_adjoinTuple
          ((↑) : D → P) (fun _ : Fin 1 => m) hPrefix hExtension
        have hmD : m ∉ D := by
          intro hmD
          exact (irrefl m) (hDlt m hmD)
        let F : Set P := insert m D
        have hFfinite : F.Finite := hDfinite.insert m
        let difference : Set P := F \ D
        have hdifference : ∀ y : difference, y.1 = m := by
          intro y
          exact y.2.1.resolve_right y.2.2
        let differenceEquiv : difference ≃ Fin 1 :=
          { toFun := fun _ => 0
            invFun := fun _ => ⟨m, ⟨Set.mem_insert m D, hmD⟩⟩
            left_inv := by
              intro y
              exact Subtype.ext (hdifference y).symm
            right_inv := fun i => Subsingleton.elim _ _ }
        let domainEquiv : D ⊕ difference ≃ D ⊕ Fin 1 :=
          Equiv.sumCongr (Equiv.refl D) differenceEquiv
        have hPartitioned := hCombined.reindex domainEquiv
          (Sum.elim ((↑) : D → P) (fun _ : Fin 1 => m))
        let hDF : D ⊆ F := Set.subset_insert m D
        let partition : D ⊕ difference ≃ F := Equiv.Set.sumDiffSubset hDF
        have hpartitionedTuple :
            Sum.elim ((↑) : D → P) (fun _ : Fin 1 => m) ∘ domainEquiv =
              ((↑) : F → P) ∘ partition := by
          funext index
          rcases index with element | element
          · rfl
          · exact (hdifference element).symm
        rw [hpartitionedTuple] at hPartitioned
        have hFull := hPartitioned.reindex partition.symm (((↑) : F → P) ∘ partition)
        have hfullTuple : (((↑) : F → P) ∘ partition) ∘ partition.symm =
            ((↑) : F → P) := by
          funext y
          simp
        rw [hfullTuple] at hFull
        have hCF : C ⊆ F := by
          intro y hy
          by_cases hym : y = m
          · exact hym ▸ Set.mem_insert m D
          · exact Set.mem_insert_of_mem m (Set.mem_union_left support ⟨hy, by simp [hym]⟩)
        exact hFull.subtype_of_finite_subset hCF hFfinite
  by_cases hCempty : C = ∅
  · subst C
    let x : P := Classical.choice inferInstance
    let singleton : Set P := {x}
    have hsingleton : IsIsolated
        (typeOverOf (L := L[[A]]) (∅ : Set P) ((↑) : singleton → P)) := by
      apply good x singleton (Set.finite_singleton x) (Set.mem_singleton x)
      intro y hy
      have : y = x := by simpa [singleton] using hy
      exact this ▸ le_rfl
    have hemptySubset : (∅ : Set P) ⊆ singleton := Set.empty_subset _
    have hempty := hsingleton.subtype_of_finite_subset hemptySubset
      (Set.finite_singleton x)
    exact hempty
  · have hCnonempty : C.Nonempty := Set.nonempty_iff_ne_empty.mpr hCempty
    let Cfin := hCfinite.toFinset
    have hCfinNonempty : Cfin.Nonempty := by
      rcases hCnonempty with ⟨c, hc⟩
      exact ⟨c, hCfinite.mem_toFinset.mpr hc⟩
    let m := Cfin.max' hCfinNonempty
    have hmC : m ∈ C := hCfinite.mem_toFinset.mp (Finset.max'_mem Cfin hCfinNonempty)
    have hCmax : ∀ y ∈ C, y ≤ m := by
      intro y hy
      exact Finset.le_max' Cfin y (hCfinite.mem_toFinset.mpr hy)
    exact good m C hCfinite hmC hCmax


/-- Every constructibility witness is atomic over its base parameter theory. -/
theorem isAtomicModel (construction : ConstructibilityWitness P) : IsAtomicModel P := by
  intro n tuple
  let C : Set P := Set.range tuple
  have hCfinite : C.Finite := Set.finite_range tuple
  have hset : IsIsolated
      (typeOverOf (L := L[[A]]) (∅ : Set P) ((↑) : C → P)) :=
    construction.isIsolated_finiteSet C hCfinite
  let f : Fin n → C := fun i => ⟨tuple i, Set.mem_range_self i⟩
  have hf : Function.Surjective f := by
    intro element
    rcases element.2 with ⟨i, hi⟩
    refine ⟨i, Subtype.ext ?_⟩
    exact hi
  have htupleEmpty := hset.surjective_reindex f hf ((↑) : C → P)
  have htuple : ((↑) : C → P) ∘ f = tuple := rfl
  rw [htuple] at htupleEmpty
  exact ModelType.isIsolated_typeOf_of_emptyParameters P tuple htupleEmpty


end ConstructibilityWitness

theorem IsAtomicModel.isIsolated_typeOf {A : Set M}
    {P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A)}
    (hP : IsAtomicModel P) {n : ℕ} (tuple : Fin n → P) :
    IsIsolated ((TheoryOver (L := L) A).typeOf tuple) :=
  hP n tuple

theorem isAtomicModel_iff_realizedTypes_subset {A : Set M}
    (P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A)) :
    IsAtomicModel P ↔
      ∀ n : ℕ, (TheoryOver (L := L) A).realizedTypes P (Fin n) ⊆
        isolatedTypes (L := L) A (Fin n) := by
  constructor
  · intro h n p hp
    obtain ⟨tuple, rfl⟩ := hp
    exact h n tuple
  · intro h n tuple
    exact h n ⟨tuple, rfl⟩

/-- The witness-scheduled model supplied by omega-stability is atomic over the named parameter
set. -/
theorem OmegaStable.atomicModelOver_isAtomic {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    IsAtomicModel (atomicModelOver hω N A) :=
  (hω.atomicModelConstructibilityWitness N A).isAtomicModel

/-- Omega-stability supplies an atomic model of the complete theory over every parameter set in a
model of `T`. -/
theorem OmegaStable.exists_atomicModelOver {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N) :
    ∃ P : Theory.ModelType.{max u v, v, max u v} (TheoryOver (L := L) A),
      IsAtomicModel P :=
  ⟨atomicModelOver hω N A, hω.atomicModelOver_isAtomic N A⟩

/-- The atomic model constructed over `A` embeds elementarily into every model of the same
complete parameter theory. -/
noncomputable def OmegaStable.atomicModelOverEmbedding {T : L.Theory}
    (hω : OmegaStable T) (N : Theory.ModelType.{u, v, max u v} T) (A : Set N)
    (Q : Theory.ModelType.{max u (max u v), v, q} (TheoryOver (L := L) A)) :
    atomicModelOver hω N A ↪ₑ[L[[A]]] Q :=
  (hω.atomicModelConstructibilityWitness N A).elementaryEmbedding Q

end Submission.ModelTheory
