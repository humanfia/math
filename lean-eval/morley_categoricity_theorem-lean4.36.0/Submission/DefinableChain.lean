import Mathlib.ModelTheory.DirectLimit
import Submission.DefinableCardinality

open Cardinal

namespace Submission.ModelTheory

open FirstOrder FirstOrder.Language

namespace DefinableChain

noncomputable section

variable {L : Language.{0, 0}} {T : L.Theory}

section ElementaryDirectLimit

variable {indexType : Type} [LinearOrder indexType] [Nonempty indexType]
variable {G : indexType → Type} [∀ n, L.Structure (G n)]
variable (system : ∀ m n, m ≤ n → G m ↪[L] G n)
variable [DirectedSystem G fun m n hmn => system m n hmn]
variable (elementarySystem : ∀ m n, m ≤ n → G m ↪ₑ[L] G n)
variable (elementarySystem_toEmbedding : ∀ m n hmn,
  (elementarySystem m n hmn).toEmbedding = system m n hmn)

include elementarySystem elementarySystem_toEmbedding in
theorem directLimit_realize_of_iff {freeVariables : Type} {boundVariables : ℕ}
    (formula : L.BoundedFormula freeVariables boundVariables) (stage : indexType)
    (freeTuple : freeVariables → G stage) (boundTuple : Fin boundVariables → G stage) :
    formula.Realize
        (DirectLimit.of L indexType G system stage ∘ freeTuple)
        (DirectLimit.of L indexType G system stage ∘ boundTuple) ↔
      formula.Realize freeTuple boundTuple := by
  induction formula generalizing stage with
  | falsum => rfl
  | equal =>
      simp only [BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term,
        EmbeddingLike.apply_eq_iff_eq]
  | rel =>
      simp only [BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term]
      exact StrongHomClass.map_rel (DirectLimit.of L indexType G system stage) _ _
  | imp left right leftIH rightIH =>
      rw [BoundedFormula.Realize, leftIH, rightIH, BoundedFormula.Realize]
  | all body bodyIH =>
      rw [BoundedFormula.Realize, BoundedFormula.Realize]
      constructor
      · intro h element
        have hspecialized := h (DirectLimit.of L indexType G system stage element)
        rw [← Fin.comp_snoc, bodyIH] at hspecialized
        exact hspecialized
      · intro h element
        obtain ⟨elementStage, stageElement, rfl⟩ := DirectLimit.exists_of element
        let commonStage := max stage elementStage
        have hstageCommon : stage ≤ commonStage := le_max_left _ _
        have helementCommon : elementStage ≤ commonStage := le_max_right _ _
        let transition := elementarySystem stage commonStage hstageCommon
        have hAllCommon :
            (BoundedFormula.all body).Realize
              (transition ∘ freeTuple) (transition ∘ boundTuple) :=
          (transition.map_boundedFormula (BoundedFormula.all body)
            freeTuple boundTuple).mpr h
        have hbodyCommon :=
          hAllCommon (system elementStage commonStage helementCommon stageElement)
        have hbodyLimit := (bodyIH commonStage
          (transition ∘ freeTuple)
          (Fin.snoc (transition ∘ boundTuple)
            (system elementStage commonStage helementCommon stageElement))).mpr hbodyCommon
        have hstageMap :
            DirectLimit.of L indexType G system commonStage ∘ transition =
              DirectLimit.of L indexType G system stage := by
          funext sourceElement
          change DirectLimit.of L indexType G system commonStage
              (transition.toEmbedding sourceElement) = _
          rw [elementarySystem_toEmbedding stage commonStage hstageCommon]
          exact DirectLimit.of_f
        have helementMap :
            DirectLimit.of L indexType G system commonStage
                (system elementStage commonStage helementCommon stageElement) =
              DirectLimit.of L indexType G system elementStage stageElement :=
          DirectLimit.of_f
        have hfreeMap :
            DirectLimit.of L indexType G system commonStage ∘ transition ∘ freeTuple =
              DirectLimit.of L indexType G system stage ∘ freeTuple := by
          funext freeIndex
          change DirectLimit.of L indexType G system commonStage
              (transition (freeTuple freeIndex)) =
            DirectLimit.of L indexType G system stage (freeTuple freeIndex)
          exact congrFun hstageMap (freeTuple freeIndex)
        have hboundMap :
            DirectLimit.of L indexType G system commonStage ∘
                Fin.snoc (transition ∘ boundTuple)
                  (system elementStage commonStage helementCommon stageElement) =
              Fin.snoc (DirectLimit.of L indexType G system stage ∘ boundTuple)
                (DirectLimit.of L indexType G system elementStage stageElement) := by
          rw [Fin.comp_snoc]
          congr 1
          funext boundIndex
          change DirectLimit.of L indexType G system commonStage
              (transition (boundTuple boundIndex)) =
            DirectLimit.of L indexType G system stage (boundTuple boundIndex)
          exact congrFun hstageMap (boundTuple boundIndex)
        rw [hfreeMap, hboundMap] at hbodyLimit
        exact hbodyLimit

noncomputable def directLimitElementaryEmbedding (stage : indexType) :
    G stage ↪ₑ[L] L.DirectLimit G system where
  toFun := DirectLimit.of L indexType G system stage
  map_formula' arity formula tuple := by
    simpa only [Formula.Realize,
      Unique.eq_default (DirectLimit.of L indexType G system stage ∘ default)] using
      directLimit_realize_of_iff system elementarySystem elementarySystem_toEmbedding
        formula stage tuple default

end ElementaryDirectLimit

section DefinableCardinalityFormula

/-- A formula saying that `formula` has at least `solutionCount` distinct solutions. -/
def atLeastSolutionsFormula {arity solutionCount : ℕ}
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) : L.Formula (Fin arity) :=
  ((Formula.iInf fun solution : Fin solutionCount =>
      formula.relabel (Sum.elim (fun _ : Fin 1 => Sum.inr solution) Sum.inl)) ⊓
    (Formula.iInf fun pair :
        {pair : Fin solutionCount × Fin solutionCount // pair.1 ≠ pair.2} =>
      ∼((var (Sum.inr pair.1.1)).equal (var (Sum.inr pair.1.2))))).iExs
        (Fin solutionCount)

theorem realize_atLeastSolutionsFormula {M : Type} [L.Structure M]
    {arity solutionCount : ℕ} (formula : L.Formula (Fin 1 ⊕ Fin arity))
    (parameters : Fin arity → M) :
    (atLeastSolutionsFormula (solutionCount := solutionCount) formula).Realize parameters ↔
      ∃ solutions : Fin solutionCount → M,
        Function.Injective solutions ∧
          ∀ solution, formula.Realize
            (Sum.elim (fun _ : Fin 1 => solutions solution) parameters) := by
  rw [atLeastSolutionsFormula, Formula.realize_iExs]
  simp only [Formula.realize_inf, Formula.realize_iInf, Formula.realize_relabel,
    Formula.realize_not, Formula.realize_equal, Term.realize_var]
  constructor
  · rintro ⟨solutions, hsolutions, hdistinct⟩
    refine ⟨solutions, ?_, ?_⟩
    · intro left right hequal
      by_contra hne
      have hpair := hdistinct (⟨(left, right), hne⟩ :
        {pair : Fin solutionCount × Fin solutionCount // pair.1 ≠ pair.2})
      simpa using hpair hequal
    · intro solution
      have hsolution := hsolutions solution
      rw [show Sum.elim parameters solutions ∘
            Sum.elim (fun _ : Fin 1 => Sum.inr solution) Sum.inl =
          Sum.elim (fun _ : Fin 1 => solutions solution) parameters by
        funext freeIndex
        cases freeIndex <;> rfl] at hsolution
      exact hsolution
  · rintro ⟨solutions, hinjective, hsolutions⟩
    refine ⟨solutions, ?_, ?_⟩
    · intro solution
      rw [show Sum.elim parameters solutions ∘
            Sum.elim (fun _ : Fin 1 => Sum.inr solution) Sum.inl =
          Sum.elim (fun _ : Fin 1 => solutions solution) parameters by
        funext freeIndex
        cases freeIndex <;> rfl]
      exact hsolutions solution
    · intro pair
      simpa using hinjective.ne pair.2

theorem formulaSolution_infinite_of_elementaryEmbedding
    {M N : Type} [L.Structure M] [L.Structure N]
    (embedding : M ↪ₑ[L] N) {arity : ℕ}
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → M)
    (hInfinite : Infinite
      (FormulaSolution N formula (embedding ∘ parameters))) :
    Infinite (FormulaSolution M formula parameters) := by
  letI : Infinite
      (FormulaSolution N formula (embedding ∘ parameters)) := hInfinite
  rw [Cardinal.infinite_iff]
  apply Cardinal.aleph0_le.mpr
  intro solutionCount
  let selected : Fin solutionCount ↪
      FormulaSolution N formula (embedding ∘ parameters) :=
    Fin.valEmbedding.trans (Infinite.natEmbedding _)
  let selectedValues : Fin solutionCount → N := fun index => (selected index).1
  have hselectedInjective : Function.Injective selectedValues := by
    intro left right hequal
    apply selected.injective
    exact Subtype.ext hequal
  have htarget :
      (atLeastSolutionsFormula (solutionCount := solutionCount) formula).Realize
        (embedding ∘ parameters) :=
    (realize_atLeastSolutionsFormula formula (embedding ∘ parameters)).mpr
      ⟨selectedValues, hselectedInjective, fun solution => (selected solution).2⟩
  have hsource :
      (atLeastSolutionsFormula (solutionCount := solutionCount) formula).Realize parameters :=
    (embedding.map_formula
      (atLeastSolutionsFormula (solutionCount := solutionCount) formula) parameters).mp htarget
  obtain ⟨solutions, hinjective, hsolutions⟩ :=
    (realize_atLeastSolutionsFormula formula parameters).mp hsource
  let sourceEmbedding : Fin solutionCount ↪
      FormulaSolution M formula parameters := {
    toFun := fun solution => ⟨solutions solution, hsolutions solution⟩
    inj' := fun left right hequal => hinjective (congrArg Subtype.val hequal)
    }
  rw [← Cardinal.mk_fin solutionCount]
  exact Cardinal.mk_le_of_injective sourceEmbedding.injective

def formulaSolutionEmbedding {M N : Type} [L.Structure M] [L.Structure N]
    (embedding : M ↪ₑ[L] N) {arity : ℕ}
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → M) :
    FormulaSolution M formula parameters ↪
      FormulaSolution N formula (embedding ∘ parameters) where
  toFun solution :=
    ⟨embedding solution.1, by
      rw [show Sum.elim (fun _ : Fin 1 => embedding solution.1)
          (embedding ∘ parameters) =
          embedding ∘ Sum.elim (fun _ : Fin 1 => solution.1) parameters by
        funext freeIndex
        cases freeIndex <;> rfl]
      exact (embedding.map_formula formula _).mpr solution.2⟩
  inj' := fun left right hequal =>
    Subtype.ext (embedding.injective (congrArg Subtype.val hequal))

end DefinableCardinalityFormula

/-- A bundled model whose carrier has the selected cardinality. -/
structure ExactModel (T : L.Theory) (κ : Cardinal.{0}) where
  model : Theory.ModelType.{0, 0, 0} T
  card_eq : #model = κ

noncomputable def nextExtension (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (stage : ExactModel T κ) :
    DefinableEnlargement.SimultaneousElementaryExtension stage.model κ := by
  letI : Infinite stage.model := hInf stage.model
  exact Classical.choice
    (DefinableEnlargement.exists_simultaneousElementaryExtension
      stage.model hL hκ stage.card_eq.le)

noncomputable def nextStage (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (stage : ExactModel T κ) :
    ExactModel T κ where
  model := (nextExtension hL hInf hκ stage).target
  card_eq := (nextExtension hL hInf hκ stage).card_eq

noncomputable def stages (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (initial : ExactModel T κ) :
    ℕ → ExactModel T κ
  | 0 => initial
  | n + 1 => nextStage hL hInf hκ (stages hL hInf hκ initial n)

noncomputable def step (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (initial : ExactModel T κ) (n : ℕ) :
    (stages hL hInf hκ initial n).model ↪ₑ[L]
      (stages hL hInf hκ initial (n + 1)).model := by
  change (stages hL hInf hκ initial n).model ↪ₑ[L]
    (nextExtension hL hInf hκ (stages hL hInf hκ initial n)).target
  exact (nextExtension hL hInf hκ (stages hL hInf hκ initial n)).embedding

noncomputable def transition (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (initial : ExactModel T κ)
    (m n : ℕ) (hmn : m ≤ n) :
    (stages hL hInf hκ initial m).model ↪ₑ[L]
      (stages hL hInf hκ initial n).model :=
  Nat.leRecOn hmn
    (@fun k embedding => (step hL hInf hκ initial k).comp embedding)
    (ElementaryEmbedding.refl L _)

@[simp]
theorem coe_transition (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (initial : ExactModel T κ)
    (m n : ℕ) (hmn : m ≤ n) :
    (transition hL hInf hκ initial m n hmn :
      (stages hL hInf hκ initial m).model →
        (stages hL hInf hκ initial n).model) =
      Nat.leRecOn hmn (@fun k => step hL hInf hκ initial k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  ext element
  induction k with
  | zero => simp [transition, Nat.leRecOn_self]
  | succ k ih =>
      rw [Nat.leRecOn_succ le_self_add, transition, Nat.leRecOn_succ le_self_add,
        ← transition, ElementaryEmbedding.comp_apply, ih]

abbrev systemMap (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (initial : ExactModel T κ) :=
  DirectedSystem.natLERec
    (fun n => (step hL hInf hκ initial n).toEmbedding)

theorem transition_toEmbedding_eq_systemMap (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (initial : ExactModel T κ)
    (m n : ℕ) (hmn : m ≤ n) :
    (transition hL hInf hκ initial m n hmn).toEmbedding =
      systemMap hL hInf hκ initial m n hmn := by
  ext element
  rw [show (transition hL hInf hκ initial m n hmn).toEmbedding element =
      transition hL hInf hκ initial m n hmn element from rfl,
    congrFun (coe_transition hL hInf hκ initial m n hmn) element,
    DirectedSystem.coe_natLERec]
  rfl

abbrev Limit (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (initial : ExactModel T κ) :=
  L.DirectLimit (fun n => (stages hL hInf hκ initial n).model)
    (systemMap hL hInf hκ initial)

noncomputable def stageEmbedding (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (initial : ExactModel T κ) (stage : ℕ) :
    (stages hL hInf hκ initial stage).model ↪ₑ[L] Limit hL hInf hκ initial :=
  directLimitElementaryEmbedding
    (systemMap hL hInf hκ initial)
    (transition hL hInf hκ initial)
    (transition_toEmbedding_eq_systemMap hL hInf hκ initial) stage

theorem stageEmbedding_step (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (initial : ExactModel T κ)
    (stage : ℕ) (element : (stages hL hInf hκ initial stage).model) :
    stageEmbedding hL hInf hκ initial (stage + 1)
        (step hL hInf hκ initial stage element) =
      stageEmbedding hL hInf hκ initial stage element := by
  have hsystem :
      systemMap hL hInf hκ initial stage (stage + 1) (Nat.le_succ stage) element =
        step hL hInf hκ initial stage element := by
    rw [systemMap, DirectedSystem.coe_natLERec]
    simp [Nat.leRecOn_succ, Nat.leRecOn_self]
  change DirectLimit.of L ℕ
      (fun n => (stages hL hInf hκ initial n).model)
      (systemMap hL hInf hκ initial) (stage + 1)
        (step hL hInf hκ initial stage element) = _
  rw [← hsystem]
  exact DirectLimit.of_f

theorem exists_stage_tuple (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (initial : ExactModel T κ)
    {indexType : Type} [Finite indexType]
    (tuple : indexType → Limit hL hInf hκ initial) :
    ∃ (stage : ℕ) (stageTuple : indexType → (stages hL hInf hκ initial stage).model),
      tuple = stageEmbedding hL hInf hκ initial stage ∘ stageTuple := by
  exact DirectLimit.exists_quotient_mk'_sigma_mk'_eq
    (fun n => (stages hL hInf hκ initial n).model)
    (systemMap hL hInf hκ initial) tuple

theorem limit_card_le (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (initial : ExactModel T κ) :
    #(Limit hL hInf hκ initial) ≤ κ := by
  calc
    #(Limit hL hInf hκ initial) ≤
        #(Σ n, (stages hL hInf hκ initial n).model) := Cardinal.mk_quotient_le
    _ = Cardinal.sum (fun n => #((stages hL hInf hκ initial n).model)) :=
      Cardinal.mk_sigma _
    _ = Cardinal.sum (fun _ : ℕ => κ) := by
      congr 1
      funext n
      exact (stages hL hInf hκ initial n).card_eq
    _ = #ℕ * κ := Cardinal.sum_const' ℕ κ
    _ = κ := by
      rw [Cardinal.mk_nat, Cardinal.mul_eq_right hκ hκ aleph0_pos.ne']

theorem limit_card_eq (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (initial : ExactModel T κ) :
    #(Limit hL hInf hκ initial) = κ := by
  apply le_antisymm (limit_card_le hL hInf hκ initial)
  calc
    κ = #initial.model := initial.card_eq.symm
    _ = #((stages hL hInf hκ initial 0).model) := rfl
    _ ≤ #(Limit hL hInf hκ initial) := Cardinal.mk_le_of_injective
      (stageEmbedding hL hInf hκ initial 0).injective

noncomputable def limitModel (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (initial : ExactModel T κ) :
    Theory.ModelType.{0, 0, 0} T where
  Carrier := Limit hL hInf hκ initial
  struc := inferInstance
  nonempty' := ⟨stageEmbedding hL hInf hκ initial 0
    (Classical.choice (inferInstance : Nonempty (stages hL hInf hκ initial 0).model))⟩
  is_model := ((stageEmbedding hL hInf hκ initial 0).theory_model_iff T).mp
    (stages hL hInf hκ initial 0).model.is_model

theorem limitModel_card_eq (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (initial : ExactModel T κ) :
    #(limitModel hL hInf hκ initial) = κ :=
  limit_card_eq hL hInf hκ initial

set_option backward.isDefEq.respectTransparency false in
theorem limitModel_hasMaximalInfiniteDefinableSets (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (initial : ExactModel T κ) :
    HasMaximalInfiniteDefinableSets (L := L) (limitModel hL hInf hκ initial) := by
  intro arity formula parameters hInfinite
  obtain ⟨stage, stageParameters, hparameters⟩ :=
    exists_stage_tuple hL hInf hκ initial parameters
  let currentStage := stages hL hInf hκ initial stage
  let currentToLimit := stageEmbedding hL hInf hκ initial stage
  have hlimitInfinite : Infinite
      (FormulaSolution (Limit hL hInf hκ initial) formula
        (currentToLimit ∘ stageParameters)) := by
    rw [← hparameters]
    exact hInfinite
  have hstageInfinite : Infinite
      (FormulaSolution currentStage.model formula stageParameters) :=
    formulaSolution_infinite_of_elementaryEmbedding currentToLimit formula
      stageParameters hlimitInfinite
  let request : DefinableEnlargement.InfiniteDefinableRequest L currentStage.model :=
    ⟨arity, formula, stageParameters, hstageInfinite⟩
  let extension := nextExtension hL hInf hκ currentStage
  have hnextLarge :
      κ ≤ DefinableSolutionCard extension.target formula
        (extension.embedding ∘ stageParameters) :=
    extension.request_large request
  let nextToLimit : extension.target ↪ₑ[L] Limit hL hInf hκ initial := by
    change (stages hL hInf hκ initial (stage + 1)).model ↪ₑ[L]
      Limit hL hInf hκ initial
    exact stageEmbedding hL hInf hκ initial (stage + 1)
  let solutionMap := formulaSolutionEmbedding nextToLimit formula
    (extension.embedding ∘ stageParameters)
  have hlargeTransported :
      κ ≤ DefinableSolutionCard (Limit hL hInf hκ initial) formula
        (nextToLimit ∘ extension.embedding ∘ stageParameters) :=
    hnextLarge.trans (Cardinal.mk_le_of_injective solutionMap.injective)
  have hparameterCoherence :
      nextToLimit ∘ extension.embedding ∘ stageParameters = parameters := by
    funext parameter
    calc
      nextToLimit (extension.embedding (stageParameters parameter)) =
          stageEmbedding hL hInf hκ initial (stage + 1)
            (step hL hInf hκ initial stage (stageParameters parameter)) := rfl
      _ = stageEmbedding hL hInf hκ initial stage (stageParameters parameter) :=
        stageEmbedding_step hL hInf hκ initial stage (stageParameters parameter)
      _ = parameters parameter := (congrFun hparameters parameter).symm
  rw [hparameterCoherence] at hlargeTransported
  apply le_antisymm (Cardinal.mk_subtype_le _)
  rw [limitModel_card_eq hL hInf hκ initial]
  exact hlargeTransported

theorem exists_maximalDefinableModel (hL : L.card ≤ ℵ₀)
    (hSat : T.IsSatisfiable)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) :
    ∃ model : Theory.ModelType.{0, 0, 0} T,
      #model = κ ∧ HasMaximalInfiniteDefinableSets (L := L) model := by
  obtain ⟨initialModel, hinitialCard⟩ :=
    Theory.exists_model_card_eq ⟨hSat.some, hInf hSat.some⟩ κ hκ
      (by simpa using hL.trans hκ)
  let initial : ExactModel T κ := ⟨initialModel, hinitialCard⟩
  exact ⟨limitModel hL hInf hκ initial,
    limitModel_card_eq hL hInf hκ initial,
    limitModel_hasMaximalInfiniteDefinableSets hL hInf hκ initial⟩

end

end DefinableChain

end Submission.ModelTheory
