import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Set.Card
import Submission.AtomicBase

namespace Submission.ModelTheory

open Cardinal FirstOrder FirstOrder.Language

noncomputable section

variable {L : Language.{0, 0}} {T : L.Theory}

namespace StronglyMinimal

open Lachlan Vaughtian

def solutionSet (model : Theory.ModelType.{0, 0, 0} T) (arity : ℕ)
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → model) : Set model :=
  {element | formula.Realize (Sum.elim (fun _ : Fin 1 => element) parameters)}

def solutionSetEquiv (model : Theory.ModelType.{0, 0, 0} T) (arity : ℕ)
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → model) :
    FormulaSolution model formula parameters ≃ solutionSet model arity formula parameters :=
  Equiv.refl _

def definableSeed (model : Theory.ModelType.{0, 0, 0} T) (arity : ℕ)
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → model) : Set model :=
  Set.range parameters ∪ solutionSet model arity formula parameters

theorem definableSeed_countable (model : Theory.ModelType.{0, 0, 0} T) (arity : ℕ)
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → model)
    (hsolutions : (solutionSet model arity formula parameters).Countable) :
    (definableSeed model arity formula parameters).Countable :=
  (Set.countable_range parameters).union hsolutions

def _root_.FirstOrder.Language.BoundedFormula.IsInfinite
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model) : Prop :=
  Infinite (formula.Realization model)

theorem _root_.FirstOrder.Language.BoundedFormula.top_infinite
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : Infinite model) :
    (⊤ : UnaryParameterFormula model).IsInfinite model := by
  let embedding : model ↪ (⊤ : UnaryParameterFormula model).Realization model := {
    toFun := fun element => ⟨element, by
      change (⊤ : L[[(Set.univ : Set model)]][[Fin 1]].Sentence) ∈
        typeOverOf (L := L) (Set.univ : Set model) (fun _ : Fin 1 => element)
      change typeOverOf (L := L) (Set.univ : Set model)
        (fun _ : Fin 1 => element) ∈
          (TheoryOver (L := L) (Set.univ : Set model)).typesWith ⊤
      rw [Theory.CompleteType.typesWith_top]
      exact Set.mem_univ _⟩
    inj' := fun _ _ hequal => congrArg Subtype.val hequal
  }
  exact Infinite.of_injective embedding embedding.injective

structure InfiniteSplittingNode (model : Theory.ModelType.{0, 0, 0} T) where
  sentence : UnaryParameterFormula model
  uncountable : sentence.IsInfinite model

noncomputable def infiniteSplittingSeparator
    (model : Theory.ModelType.{0, 0, 0} T)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsInfinite model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsInfinite model ∧
          (formula ⊓ ∼separator).IsInfinite model)
    (node : InfiniteSplittingNode model) : UnaryParameterFormula model :=
  Classical.choose (split node.sentence node.uncountable)

theorem infiniteSplittingSeparator_spec
    (model : Theory.ModelType.{0, 0, 0} T)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsInfinite model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsInfinite model ∧
          (formula ⊓ ∼separator).IsInfinite model)
    (node : InfiniteSplittingNode model) :
    (node.sentence ⊓ infiniteSplittingSeparator model split node).IsInfinite model ∧
      (node.sentence ⊓ ∼(infiniteSplittingSeparator model split node)).IsInfinite model :=
  Classical.choose_spec (split node.sentence node.uncountable)

noncomputable def infiniteSplittingChild
    (model : Theory.ModelType.{0, 0, 0} T)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsInfinite model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsInfinite model ∧
          (formula ⊓ ∼separator).IsInfinite model)
    (node : InfiniteSplittingNode model) (bit : Bool) : InfiniteSplittingNode model where
  sentence := if bit then
    node.sentence ⊓ ∼(infiniteSplittingSeparator model split node)
  else
    node.sentence ⊓ infiniteSplittingSeparator model split node
  uncountable := by
    cases bit
    · exact (infiniteSplittingSeparator_spec model split node).1
    · exact (infiniteSplittingSeparator_spec model split node).2

noncomputable def infiniteSplittingTreeNode
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : Infinite model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsInfinite model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsInfinite model ∧
          (formula ⊓ ∼separator).IsInfinite model) :
    List Bool → InfiniteSplittingNode model
  | [] => ⟨⊤, BoundedFormula.top_infinite model hmodel⟩
  | bit :: path => infiniteSplittingChild model split
      (infiniteSplittingTreeNode model hmodel split path) bit

noncomputable def infiniteSplittingTreeParameterSet
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : Infinite model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsInfinite model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsInfinite model ∧
          (formula ⊓ ∼separator).IsInfinite model) : Set model :=
  ⋃ path : List Bool, sentencePresentationParameterSet
    (infiniteSplittingSeparator model split (infiniteSplittingTreeNode model hmodel split path))

theorem infiniteSplittingTreeParameterSet_countable
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : Infinite model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsInfinite model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsInfinite model ∧
          (formula ⊓ ∼separator).IsInfinite model) :
    Countable (infiniteSplittingTreeParameterSet model hmodel split) := by
  have hcount : Set.Countable (infiniteSplittingTreeParameterSet model hmodel split) :=
    Set.countable_iUnion fun path =>
      (sentencePresentationParameterSet_finite
        (infiniteSplittingSeparator model split
          (infiniteSplittingTreeNode model hmodel split path))).countable
  letI : Encodable (infiniteSplittingTreeParameterSet model hmodel split) := hcount.toEncodable
  infer_instance

theorem infiniteSplittingSeparator_support
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : Infinite model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsInfinite model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsInfinite model ∧
          (formula ⊓ ∼separator).IsInfinite model)
    (path : List Bool) :
    sentencePresentationParameterSet
        (infiniteSplittingSeparator model split
          (infiniteSplittingTreeNode model hmodel split path)) ⊆
      infiniteSplittingTreeParameterSet model hmodel split := by
  intro parameter hparameter
  exact Set.mem_iUnion.2 ⟨path, hparameter⟩

noncomputable def infiniteSplittingSeparatorSentence
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : Infinite model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsInfinite model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsInfinite model ∧
          (formula ⊓ ∼separator).IsInfinite model)
    (path : List Bool) :
    L[[infiniteSplittingTreeParameterSet model hmodel split]][[Fin 1]].Sentence :=
  sentencePresentationImageSentenceTo
    (infiniteSplittingSeparator model split
      (infiniteSplittingTreeNode model hmodel split path))
    (infiniteSplittingSeparator_support model hmodel split path)

noncomputable def infiniteSplittingTreeSentence
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : Infinite model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsInfinite model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsInfinite model ∧
          (formula ⊓ ∼separator).IsInfinite model) :
    List Bool → L[[infiniteSplittingTreeParameterSet model hmodel split]][[Fin 1]].Sentence
  | [] => ⊤
  | bit :: path => if bit then
      infiniteSplittingTreeSentence model hmodel split path ⊓
        ∼(infiniteSplittingSeparatorSentence model hmodel split path)
    else
      infiniteSplittingTreeSentence model hmodel split path ⊓
        infiniteSplittingSeparatorSentence model hmodel split path

theorem infiniteSplittingTreeSentence_map
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : Infinite model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsInfinite model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsInfinite model ∧
          (formula ⊓ ∼separator).IsInfinite model)
    (path : List Bool) :
    (parameterInclusionVariablesLHom (L := L) (Set.subset_univ _) (Fin 1)).onSentence
        (infiniteSplittingTreeSentence model hmodel split path) =
      (infiniteSplittingTreeNode model hmodel split path).sentence := by
  induction path with
  | nil =>
      rfl
  | cons bit path ih =>
      cases bit
      · change (parameterInclusionVariablesLHom (L := L)
            (Set.subset_univ _) (Fin 1)).onSentence
            (infiniteSplittingTreeSentence model hmodel split path) ⊓
          (parameterInclusionVariablesLHom (L := L)
            (Set.subset_univ _) (Fin 1)).onSentence
            (infiniteSplittingSeparatorSentence model hmodel split path) =
        (infiniteSplittingTreeNode model hmodel split path).sentence ⊓
          infiniteSplittingSeparator model split
            (infiniteSplittingTreeNode model hmodel split path)
        rw [ih]
        exact congrArg
          ((infiniteSplittingTreeNode model hmodel split path).sentence ⊓ ·)
          (sentencePresentationImageSentenceTo_map
            (infiniteSplittingSeparator model split
              (infiniteSplittingTreeNode model hmodel split path))
            (infiniteSplittingSeparator_support model hmodel split path)
            (Set.subset_univ _))
      · change (parameterInclusionVariablesLHom (L := L)
            (Set.subset_univ _) (Fin 1)).onSentence
            (infiniteSplittingTreeSentence model hmodel split path) ⊓
          ∼((parameterInclusionVariablesLHom (L := L)
            (Set.subset_univ _) (Fin 1)).onSentence
              (infiniteSplittingSeparatorSentence model hmodel split path)) =
        (infiniteSplittingTreeNode model hmodel split path).sentence ⊓
          ∼(infiniteSplittingSeparator model split
            (infiniteSplittingTreeNode model hmodel split path))
        rw [ih]
        exact congrArg
          (fun sentence =>
            (infiniteSplittingTreeNode model hmodel split path).sentence ⊓ ∼sentence)
          (sentencePresentationImageSentenceTo_map
            (infiniteSplittingSeparator model split
              (infiniteSplittingTreeNode model hmodel split path))
            (infiniteSplittingSeparator_support model hmodel split path)
            (Set.subset_univ _))

theorem infiniteSplittingTreeSentence_nonempty
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : Infinite model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsInfinite model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsInfinite model ∧
          (formula ⊓ ∼separator).IsInfinite model)
    (path : List Bool) :
    ((TheoryOver (L := L) (infiniteSplittingTreeParameterSet model hmodel split)).typesWith
      (infiniteSplittingTreeSentence model hmodel split path)).Nonempty := by
  let node := infiniteSplittingTreeNode model hmodel split path
  letI : Infinite (node.sentence.Realization model) := node.uncountable
  let realization := Classical.choice (Infinite.nonempty (node.sentence.Realization model))
  let fullType := typeOverOf (L := L) (Set.univ : Set model)
    (fun _ : Fin 1 => realization.1)
  let restrictedType :
      TypeOver (L := L) (infiniteSplittingTreeParameterSet model hmodel split) (Fin 1) :=
    restrictType (B := infiniteSplittingTreeParameterSet model hmodel split)
      (A := Set.univ) (Set.subset_univ _) fullType
  refine ⟨restrictedType, ?_⟩
  change infiniteSplittingTreeSentence model hmodel split path ∈ restrictedType
  rw [mem_restrictType_iff, infiniteSplittingTreeSentence_map]
  exact realization.2

theorem infiniteSplittingChild_subset_parent
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : Infinite model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsInfinite model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsInfinite model ∧
          (formula ⊓ ∼separator).IsInfinite model)
    (path : List Bool) (bit : Bool) :
    (TheoryOver (L := L) (infiniteSplittingTreeParameterSet model hmodel split)).typesWith
        (infiniteSplittingTreeSentence model hmodel split (bit :: path)) ⊆
      (TheoryOver (L := L) (infiniteSplittingTreeParameterSet model hmodel split)).typesWith
        (infiniteSplittingTreeSentence model hmodel split path) := by
  intro type htype
  cases bit <;>
    simp only [infiniteSplittingTreeSentence, Bool.false_eq_true, if_false, if_true] at htype <;>
    rw [Theory.CompleteType.typesWith_inf] at htype <;>
    exact htype.1

theorem infiniteSplittingBranch_iInter_nonempty
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : Infinite model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsInfinite model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsInfinite model ∧
          (formula ⊓ ∼separator).IsInfinite model)
    (branch : ℕ → Bool) :
    (⋂ n : ℕ,
      (TheoryOver (L := L) (infiniteSplittingTreeParameterSet model hmodel split)).typesWith
        (infiniteSplittingTreeSentence model hmodel split
          (nonisolatedSplittingBranchPath branch n))).Nonempty := by
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
  · intro n
    exact infiniteSplittingChild_subset_parent model hmodel split
      (nonisolatedSplittingBranchPath branch n) (branch n)
  · intro n
    exact infiniteSplittingTreeSentence_nonempty model hmodel split _
  · exact (CompleteType.isClosed_typesWith _).isCompact
  · intro n
    exact CompleteType.isClosed_typesWith _

noncomputable def infiniteSplittingBranchType
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : Infinite model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsInfinite model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsInfinite model ∧
          (formula ⊓ ∼separator).IsInfinite model)
    (branch : ℕ → Bool) :
    TypeOver (L := L) (infiniteSplittingTreeParameterSet model hmodel split) (Fin 1) :=
  Classical.choose (infiniteSplittingBranch_iInter_nonempty model hmodel split branch)

theorem infiniteSplittingBranchType_mem
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : Infinite model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsInfinite model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsInfinite model ∧
          (formula ⊓ ∼separator).IsInfinite model)
    (branch : ℕ → Bool) (n : ℕ) :
    infiniteSplittingTreeSentence model hmodel split
        (nonisolatedSplittingBranchPath branch n) ∈
      infiniteSplittingBranchType model hmodel split branch :=
  Set.mem_iInter.mp
    (Classical.choose_spec
      (infiniteSplittingBranch_iInter_nonempty model hmodel split branch)) n

theorem infiniteSplittingBranchType_injective
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : Infinite model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsInfinite model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsInfinite model ∧
          (formula ⊓ ∼separator).IsInfinite model) :
    Function.Injective (infiniteSplittingBranchType model hmodel split) := by
  intro left right hequal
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
  have hleft := infiniteSplittingBranchType_mem model hmodel split left (n + 1)
  have hright := infiniteSplittingBranchType_mem model hmodel split right (n + 1)
  change infiniteSplittingTreeSentence model hmodel split
      (left n :: nonisolatedSplittingBranchPath left n) ∈
    infiniteSplittingBranchType model hmodel split left at hleft
  change infiniteSplittingTreeSentence model hmodel split
      (right n :: nonisolatedSplittingBranchPath right n) ∈
    infiniteSplittingBranchType model hmodel split right at hright
  rw [← hpath] at hright
  cases hl : left n <;> cases hr : right n
  · exact hdiff (hl.trans hr.symm)
  · simp only [infiniteSplittingTreeSentence, hl, hr, Bool.false_eq_true,
      if_false, if_true] at hleft hright
    have hseparator := CompleteType.right_mem_of_inf_mem hleft
    have hnotRight := CompleteType.right_mem_of_inf_mem hright
    have hnotLeft :
        ∼(infiniteSplittingSeparatorSentence model hmodel split
          (nonisolatedSplittingBranchPath left n)) ∈
        infiniteSplittingBranchType model hmodel split left := by
      rw [hequal]
      exact hnotRight
    exact (Theory.CompleteType.not_mem_iff _ _).mp hnotLeft hseparator
  · simp only [infiniteSplittingTreeSentence, hl, hr, Bool.false_eq_true,
      if_false, if_true] at hleft hright
    have hnotLeft := CompleteType.right_mem_of_inf_mem hleft
    have hseparatorRight := CompleteType.right_mem_of_inf_mem hright
    have hseparatorLeft :
        infiniteSplittingSeparatorSentence model hmodel split
          (nonisolatedSplittingBranchPath left n) ∈
        infiniteSplittingBranchType model hmodel split left := by
      rw [hequal]
      exact hseparatorRight
    exact (Theory.CompleteType.not_mem_iff _ _).mp hnotLeft hseparatorLeft
  · exact hdiff (hl.trans hr.symm)

theorem OmegaStable.exists_minimalFormula
    (hω : OmegaStable T) (model : Theory.ModelType.{0, 0, 0} T)
    (hmodel : Infinite model) :
    ∃ formula : UnaryParameterFormula model,
      formula.IsInfinite model ∧
        ∀ separator : UnaryParameterFormula model,
          ¬(formula ⊓ separator).IsInfinite model ∨
            ¬(formula ⊓ ∼separator).IsInfinite model := by
  by_contra hresult
  push Not at hresult
  let parameters := infiniteSplittingTreeParameterSet model hmodel hresult
  letI : Countable parameters :=
    infiniteSplittingTreeParameterSet_countable model hmodel hresult
  have hbranches : #(ℕ → Bool) ≤
      #(TypeOver (L := L) parameters (Fin 1)) :=
    Cardinal.mk_le_of_injective
      (infiniteSplittingBranchType_injective model hmodel hresult)
  have hcountable : #(ℕ → Bool) ≤ ℵ₀ :=
    hbranches.trans (hω model parameters Cardinal.mk_le_aleph0)
  rw [mk_nat_bool_eq_continuum] at hcountable
  exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hcountable

def MinimalFormula (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model) : Prop :=
  formula.IsInfinite model ∧
    ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsInfinite model ∨
        ¬(formula ⊓ ∼separator).IsInfinite model

theorem OmegaStable.exists_minimal
    (hω : OmegaStable T) (model : Theory.ModelType.{0, 0, 0} T)
    (hmodel : Infinite model) :
    ∃ formula : UnaryParameterFormula model, MinimalFormula model formula :=
  OmegaStable.exists_minimalFormula hω model hmodel

def EliminatesExistsInfinity (T : L.Theory) : Prop :=
  ∀ (arity : ℕ) (formula : L.Formula (Fin 1 ⊕ Fin arity)),
    ∃ bound : ℕ, ∀ (model : Theory.ModelType.{0, 0, 0} T)
      (parameters : Fin arity → model),
      Finite (FormulaSolution model formula parameters) →
        #(FormulaSolution model formula parameters) ≤ bound

def namedParameterPredicateSentence (arity : ℕ) (index : Fin arity) :
    (PairLanguage L)[[Fin arity]].Sentence :=
  ((PairLanguage L).lhomWithConstants (Fin arity)).onBoundedFormula
      ((predicateRelation (L := L)).boundedFormula₁
        (.var (Sum.inl (0 : Fin 1)))) |>.subst
    (fun _ : Fin 1 => ((PairLanguage L).con index).term)

def namedProperPairSentence (arity : ℕ) :
    (PairLanguage L)[[Fin arity]].Sentence :=
  ((PairLanguage L).lhomWithConstants (Fin arity)).onSentence
    (∃' ∼((predicateRelation (L := L)).boundedFormula₁ (&0)))

def namedNoNewSolutionsSentence (arity : ℕ)
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) :
    (PairLanguage L)[[Fin arity]].Sentence :=
  ((PairLanguage L).lhomWithConstants (Fin arity)).onBoundedFormula
      (distinguishedNoNewFormula formula) |>.subst
    (fun index : Fin arity => ((PairLanguage L).con index).term)

def namedAtLeastSolutionsSentence (arity solutionCount : ℕ)
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) :
    (PairLanguage L)[[Fin arity]].Sentence :=
  ((PairLanguage L).lhomWithConstants (Fin arity)).onBoundedFormula
      ((LHom.sumInl : L →ᴸ PairLanguage L).onBoundedFormula
        (DefinableChain.atLeastSolutionsFormula
          (solutionCount := solutionCount) formula)) |>.subst
    (fun index : Fin arity => ((PairLanguage L).con index).term)

def unboundedFiberPairTheory (T : L.Theory) (arity : ℕ)
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) :
    ((PairLanguage L)[[Fin arity]]).Theory :=
  ((PairLanguage L).lhomWithConstants (Fin arity)).onTheory (PairTheory T) ∪
    Set.range (namedParameterPredicateSentence (L := L) arity) ∪
    {namedProperPairSentence (L := L) arity} ∪
    {namedNoNewSolutionsSentence (L := L) arity formula} ∪
    Set.range (fun solutionCount =>
      namedAtLeastSolutionsSentence arity solutionCount formula)

theorem elementaryPair_exists_predicate_witness
    {source target : Theory.ModelType.{0, 0, 0} T}
    (embedding : source ↪ₑ[L] target)
    (arity : ℕ) (formula : L.BoundedFormula Empty (arity + 1))
    (parameters : Fin arity → target) (witness : target)
    (hparameters : ∀ index, parameters index ∈ Set.range embedding)
    (hrealize : formula.Realize default (Fin.snoc parameters witness)) :
    ∃ predicateWitness : target,
      formula.Realize default (Fin.snoc parameters predicateWitness) ∧
        predicateWitness ∈ Set.range embedding := by
  let sourceParameters : Fin arity → source := fun index =>
    Classical.choose (hparameters index)
  have hsourceParameters : embedding ∘ sourceParameters = parameters := by
    funext index
    exact Classical.choose_spec (hparameters index)
  have hambientExists :
      (BoundedFormula.ex formula).Realize default (embedding ∘ sourceParameters) := by
    rw [BoundedFormula.realize_ex, hsourceParameters]
    exact ⟨witness, hrealize⟩
  have hsourceExists :
      (BoundedFormula.ex formula).Realize default sourceParameters := by
    apply (embedding.map_boundedFormula (BoundedFormula.ex formula)
      default sourceParameters).mp
    rw [Unique.eq_default (embedding ∘ default)]
    exact hambientExists
  rw [BoundedFormula.realize_ex] at hsourceExists
  obtain ⟨sourceWitness, hsourceWitness⟩ := hsourceExists
  refine ⟨embedding sourceWitness, ?_, ⟨sourceWitness, rfl⟩⟩
  have hmapped := (embedding.map_boundedFormula formula default
    (Fin.snoc sourceParameters sourceWitness)).mpr hsourceWitness
  rw [Fin.comp_snoc, hsourceParameters] at hmapped
  rw [Unique.eq_default (embedding ∘ default)] at hmapped
  exact hmapped

theorem elementaryPair_realize_tarskiVaught
    {source target : Theory.ModelType.{0, 0, 0} T}
    (embedding : source ↪ₑ[L] target)
    (arity : ℕ) (formula : L.BoundedFormula Empty (arity + 1)) :
    letI : (PairLanguage L).Structure target := pairStructure target (Set.range embedding)
    target ⊨ pairTarskiVaughtSentence arity formula := by
  letI : (PairLanguage L).Structure target := pairStructure target (Set.range embedding)
  rw [pairTarskiVaughtSentence, Sentence.Realize, BoundedFormula.realize_alls]
  intro parameters
  rw [pairTarskiVaughtBody, BoundedFormula.realize_imp, BoundedFormula.realize_inf]
  rintro ⟨hparameters, hambient⟩
  rw [ambientWitnessExists, BoundedFormula.realize_ex] at hambient
  simp only [LHom.realize_onBoundedFormula] at hambient
  obtain ⟨witness, hwitness⟩ := hambient
  rw [realize_pairWitnessExists]
  exact elementaryPair_exists_predicate_witness embedding arity formula parameters witness
    ((realize_predicateGuards (Set.range embedding) arity parameters).mp hparameters)
    hwitness

theorem elementaryPair_models_pairTheory
    {source target : Theory.ModelType.{0, 0, 0} T}
    (embedding : source ↪ₑ[L] target) :
    letI : (PairLanguage L).Structure target := pairStructure target (Set.range embedding)
    target ⊨ PairTheory T := by
  letI : (PairLanguage L).Structure target := pairStructure target (Set.range embedding)
  rw [Theory.model_iff]
  intro sentence hsentence
  rcases hsentence with hbase | hscheme
  · have hmodel : target ⊨ (LHom.sumInl : L →ᴸ PairLanguage L).onTheory T :=
      (LHom.onTheory_model (LHom.sumInl : L →ᴸ PairLanguage L) T).2 target.is_model
    exact Theory.realize_sentence_of_mem _ hbase
  · obtain ⟨request, rfl⟩ := hscheme
    exact elementaryPair_realize_tarskiVaught embedding request.1 request.2

theorem realize_namedParameterPredicateSentence
    {arity : ℕ} {M : Type} [(PairLanguage L)[[Fin arity]].Structure M]
    (index : Fin arity) :
    letI : (PairLanguage L).Structure M :=
      ((PairLanguage L).lhomWithConstants (Fin arity)).reduct M
    M ⊨ namedParameterPredicateSentence (L := L) arity index ↔
      ((PairLanguage L).con index : M) ∈ abstractPredicateSet (L := L) M := by
  letI : (PairLanguage L).Structure M :=
    ((PairLanguage L).lhomWithConstants (Fin arity)).reduct M
  rw [namedParameterPredicateSentence, Sentence.Realize]
  change BoundedFormula.Realize
      ((((PairLanguage L).lhomWithConstants (Fin arity)).onBoundedFormula
        ((predicateRelation (L := L)).boundedFormula₁
          (.var (Sum.inl (0 : Fin 1))))).subst
        (fun _ : Fin 1 => ((PairLanguage L).con index).term)) default default ↔ _
  rw [BoundedFormula.realize_subst, LHom.realize_onBoundedFormula,
    BoundedFormula.realize_rel₁]
  simp only [Term.realize_var, Sum.elim_inl]
  simp [abstractPredicateSet]

theorem realize_namedProperPairSentence
    {arity : ℕ} {M : Type} [(PairLanguage L)[[Fin arity]].Structure M] :
    letI : (PairLanguage L).Structure M :=
      ((PairLanguage L).lhomWithConstants (Fin arity)).reduct M
    M ⊨ namedProperPairSentence (L := L) arity ↔
      ∃ element : M, element ∉ abstractPredicateSet (L := L) M := by
  letI : (PairLanguage L).Structure M :=
    ((PairLanguage L).lhomWithConstants (Fin arity)).reduct M
  rw [namedProperPairSentence, LHom.realize_onSentence, Sentence.Realize]
  change BoundedFormula.Realize
      (∃' ∼((predicateRelation (L := L)).boundedFormula₁ (&0))) default default ↔ _
  rw [BoundedFormula.realize_ex]
  apply exists_congr
  intro element
  rw [BoundedFormula.realize_not, BoundedFormula.realize_rel₁]
  change (¬element ∈ abstractPredicateSet (L := L) M) ↔ _
  rfl

theorem realize_namedNoNewSolutionsSentence
    {arity : ℕ} {M : Type} [(PairLanguage L)[[Fin arity]].Structure M]
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) :
    letI : (PairLanguage L).Structure M :=
      ((PairLanguage L).lhomWithConstants (Fin arity)).reduct M
    letI : L.Structure M := (LHom.sumInl : L →ᴸ PairLanguage L).reduct M
    M ⊨ namedNoNewSolutionsSentence (L := L) arity formula ↔
      ∀ element : M,
        formula.Realize (Sum.elim (fun _ : Fin 1 => element)
          (fun index => ((PairLanguage L).con index : M))) →
        element ∈ abstractPredicateSet (L := L) M := by
  letI : (PairLanguage L).Structure M :=
    ((PairLanguage L).lhomWithConstants (Fin arity)).reduct M
  letI : L.Structure M := (LHom.sumInl : L →ᴸ PairLanguage L).reduct M
  rw [namedNoNewSolutionsSentence, Sentence.Realize]
  change BoundedFormula.Realize
      ((((PairLanguage L).lhomWithConstants (Fin arity)).onBoundedFormula
        (distinguishedNoNewFormula formula)).subst
        (fun index : Fin arity => ((PairLanguage L).con index).term)) default default ↔ _
  rw [BoundedFormula.realize_subst, LHom.realize_onBoundedFormula]
  have hparameters :
      (fun index : Fin arity =>
        Term.realize (default : Empty → M) ((PairLanguage L).con index).term) =
      (fun index => ((PairLanguage L).con index : M)) := by
    funext index
    simp
  rw [hparameters]
  change (distinguishedNoNewFormula formula).Realize
      (fun index => ((PairLanguage L).con index : M)) ↔ _
  exact realize_distinguishedNoNewFormula formula
    (fun index => ((PairLanguage L).con index : M))

theorem realize_namedAtLeastSolutionsSentence
    {arity solutionCount : ℕ} {M : Type}
    [(PairLanguage L)[[Fin arity]].Structure M]
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) :
    letI : (PairLanguage L).Structure M :=
      ((PairLanguage L).lhomWithConstants (Fin arity)).reduct M
    letI : L.Structure M := (LHom.sumInl : L →ᴸ PairLanguage L).reduct M
    M ⊨ namedAtLeastSolutionsSentence arity solutionCount formula ↔
      ∃ solutions : Fin solutionCount → M,
        Function.Injective solutions ∧
          ∀ solution, formula.Realize
            (Sum.elim (fun _ : Fin 1 => solutions solution)
              (fun index => ((PairLanguage L).con index : M))) := by
  letI : (PairLanguage L).Structure M :=
    ((PairLanguage L).lhomWithConstants (Fin arity)).reduct M
  letI : L.Structure M := (LHom.sumInl : L →ᴸ PairLanguage L).reduct M
  rw [namedAtLeastSolutionsSentence, Sentence.Realize]
  change BoundedFormula.Realize
      ((((PairLanguage L).lhomWithConstants (Fin arity)).onBoundedFormula
        ((LHom.sumInl : L →ᴸ PairLanguage L).onBoundedFormula
          (DefinableChain.atLeastSolutionsFormula
            (solutionCount := solutionCount) formula))).subst
        (fun index : Fin arity => ((PairLanguage L).con index).term)) default default ↔ _
  rw [BoundedFormula.realize_subst, LHom.realize_onBoundedFormula,
    LHom.realize_onBoundedFormula]
  have hparameters :
      (fun index : Fin arity =>
        Term.realize (default : Empty → M) ((PairLanguage L).con index).term) =
      (fun index => ((PairLanguage L).con index : M)) := by
    funext index
    simp
  rw [hparameters]
  change (DefinableChain.atLeastSolutionsFormula
      (solutionCount := solutionCount) formula).Realize
      (fun index => ((PairLanguage L).con index : M)) ↔ _
  exact DefinableChain.realize_atLeastSolutionsFormula
    (solutionCount := solutionCount) formula
    (fun index => ((PairLanguage L).con index : M))

theorem formulaSolutionEmbedding_surjective_of_finite
    {M N : Type} [L.Structure M] [L.Structure N]
    (embedding : M ↪ₑ[L] N) {arity : ℕ}
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → M)
    [Finite (FormulaSolution M formula parameters)] :
    Function.Surjective
      (DefinableChain.formulaSolutionEmbedding embedding formula parameters) := by
  have htargetNotInfinite :
      ¬Infinite (FormulaSolution N formula (embedding ∘ parameters)) := by
    intro htarget
    have hsource := DefinableChain.formulaSolution_infinite_of_elementaryEmbedding
      embedding formula parameters htarget
    exact not_infinite_iff_finite.mpr inferInstance hsource
  letI : Finite (FormulaSolution N formula (embedding ∘ parameters)) :=
    Finite.of_not_infinite htargetNotInfinite
  letI : Fintype (FormulaSolution M formula parameters) := Fintype.ofFinite _
  letI : Fintype (FormulaSolution N formula (embedding ∘ parameters)) := Fintype.ofFinite _
  let targetCount := Fintype.card (FormulaSolution N formula (embedding ∘ parameters))
  let targetEnumeration : Fin targetCount ≃
      FormulaSolution N formula (embedding ∘ parameters) :=
    (Fintype.equivFin (FormulaSolution N formula (embedding ∘ parameters))).symm
  have htargetAtLeast :
      (DefinableChain.atLeastSolutionsFormula (solutionCount := targetCount) formula).Realize
        (embedding ∘ parameters) :=
    (DefinableChain.realize_atLeastSolutionsFormula formula
      (embedding ∘ parameters)).mpr
      ⟨fun index => (targetEnumeration index).1,
        fun left right hequal => targetEnumeration.injective (Subtype.ext hequal),
        fun index => (targetEnumeration index).2⟩
  have hsourceAtLeast :
      (DefinableChain.atLeastSolutionsFormula (solutionCount := targetCount) formula).Realize
        parameters :=
    (embedding.map_formula
      (DefinableChain.atLeastSolutionsFormula (solutionCount := targetCount) formula)
      parameters).mp htargetAtLeast
  obtain ⟨sourceValues, hsourceInjective, hsourceRealize⟩ :=
    (DefinableChain.realize_atLeastSolutionsFormula formula parameters).mp hsourceAtLeast
  let sourceSelection : Fin targetCount ↪ FormulaSolution M formula parameters := {
    toFun := fun index => ⟨sourceValues index, hsourceRealize index⟩
    inj' := fun left right hequal => hsourceInjective (congrArg Subtype.val hequal)
  }
  have htargetLeSource :
      Fintype.card (FormulaSolution N formula (embedding ∘ parameters)) ≤
        Fintype.card (FormulaSolution M formula parameters) := by
    simpa [targetCount] using
      (Fintype.card_le_of_injective sourceSelection sourceSelection.injective)
  let solutionEmbedding := DefinableChain.formulaSolutionEmbedding embedding formula parameters
  have hsourceLeTarget :
      Fintype.card (FormulaSolution M formula parameters) ≤
        Fintype.card (FormulaSolution N formula (embedding ∘ parameters)) :=
    Fintype.card_le_of_injective solutionEmbedding solutionEmbedding.injective
  exact (Fintype.bijective_iff_injective_and_card solutionEmbedding).mpr
    ⟨solutionEmbedding.injective, le_antisymm hsourceLeTarget htargetLeSource⟩ |>.2

structure ProperElementaryExtension (source : Theory.ModelType.{0, 0, 0} T) where
  target : Theory.ModelType.{0, 0, 0} T
  embedding : source ↪ₑ[L] target
  proper : ¬Function.Surjective embedding

theorem exists_properElementaryExtension
    (hL : L.card ≤ ℵ₀) (source : Theory.ModelType.{0, 0, 0} T)
    (hsource : Infinite source) : Nonempty (ProperElementaryExtension source) := by
  letI : Infinite source := hsource
  let κ := Order.succ (#source)
  have hlanguage : L.card ≤ κ :=
    hL.trans (Cardinal.aleph0_le_mk source) |>.trans (le_of_lt (Order.lt_succ _))
  have hsourceCard : #source ≤ κ := le_of_lt (Order.lt_succ _)
  obtain ⟨targetCarrier, ⟨embedding⟩, htargetCard⟩ :=
    exists_elementaryEmbedding_card_eq_of_ge L source κ
      (by simpa only [Cardinal.lift_id] using hlanguage)
      (by simpa only [Cardinal.lift_id] using hsourceCard)
  letI : targetCarrier ⊨ T := (embedding.theory_model_iff T).mp source.is_model
  letI : Nonempty targetCarrier :=
    ⟨embedding (Classical.choice (inferInstance : Nonempty source))⟩
  let target : Theory.ModelType.{0, 0, 0} T := Theory.ModelType.of T targetCarrier
  let targetEmbedding : source ↪ₑ[L] target := embedding
  refine ⟨⟨target, targetEmbedding, ?_⟩⟩
  intro hsurjective
  have hequal : #source = #target :=
    Cardinal.mk_congr
      (Equiv.ofBijective targetEmbedding ⟨targetEmbedding.injective, hsurjective⟩)
  have htarget : #target = κ := by
    change #targetCarrier = κ
    exact htargetCard
  have : #source = Order.succ (#source) := hequal.trans htarget
  exact (Order.lt_succ (#source)).ne this

noncomputable def unboundedFiberPairRequirementIndex
    (arity : ℕ) (formula : L.Formula (Fin 1 ⊕ Fin arity))
    (sentence : (PairLanguage L)[[Fin arity]].Sentence) : ℕ := by
  classical
  exact if h : ∃ solutionCount,
        sentence = namedAtLeastSolutionsSentence arity solutionCount formula then
      Classical.choose h
    else 0

theorem unboundedFiberPairRequirementIndex_spec
    (arity : ℕ) (formula : L.Formula (Fin 1 ⊕ Fin arity))
    (sentence : (PairLanguage L)[[Fin arity]].Sentence)
    (h : ∃ solutionCount,
      sentence = namedAtLeastSolutionsSentence arity solutionCount formula) :
    sentence = namedAtLeastSolutionsSentence arity
      (unboundedFiberPairRequirementIndex arity formula sentence) formula := by
  rw [unboundedFiberPairRequirementIndex, dif_pos h]
  exact Classical.choose_spec h

noncomputable def unboundedFiberPairFragmentBound
    (arity : ℕ) (formula : L.Formula (Fin 1 ⊕ Fin arity))
    (fragment : Finset ((PairLanguage L)[[Fin arity]]).Sentence) : ℕ :=
  fragment.sup (unboundedFiberPairRequirementIndex arity formula)

theorem unboundedFiberPairRequirementIndex_le_bound
    (arity : ℕ) (formula : L.Formula (Fin 1 ⊕ Fin arity))
    (fragment : Finset ((PairLanguage L)[[Fin arity]]).Sentence)
    {sentence : (PairLanguage L)[[Fin arity]].Sentence}
    (hsentence : sentence ∈ fragment) :
    unboundedFiberPairRequirementIndex arity formula sentence ≤
      unboundedFiberPairFragmentBound arity formula fragment :=
  Finset.le_sup hsentence

theorem unboundedFiberPairTheory_isFinitelySatisfiable
    (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    (arity : ℕ) (formula : L.Formula (Fin 1 ⊕ Fin arity))
    (hunbounded : ∀ bound : ℕ,
      ∃ (model : Theory.ModelType.{0, 0, 0} T) (parameters : Fin arity → model),
        Finite (FormulaSolution model formula parameters) ∧
          ¬#(FormulaSolution model formula parameters) ≤ bound) :
    (unboundedFiberPairTheory T arity formula).IsFinitelySatisfiable := by
  classical
  intro fragment hfragment
  let bound := unboundedFiberPairFragmentBound arity formula fragment
  obtain ⟨source, parameters, hfinite, hlarge⟩ := hunbounded bound
  letI : Finite (FormulaSolution source formula parameters) := hfinite
  obtain ⟨extension⟩ := exists_properElementaryExtension hL source (hInf source)
  letI : (PairLanguage L).Structure extension.target :=
    pairStructure extension.target (Set.range extension.embedding)
  letI : (constantsOn (Fin arity)).Structure extension.target :=
    constantsOn.structure (extension.embedding ∘ parameters)
  letI : (PairLanguage L)[[Fin arity]].Structure extension.target :=
    Language.sumStructure (PairLanguage L) (constantsOn (Fin arity)) extension.target
  letI : ((PairLanguage L).lhomWithConstants (Fin arity)).IsExpansionOn extension.target := by
    constructor
    · intro functionArity function tuple
      rfl
    · intro relationArity relation tuple
      rfl
  refine ⟨{
    Carrier := extension.target
    struc := inferInstance
    is_model := ?_
    nonempty' := inferInstance
  }⟩
  rw [Theory.model_iff]
  intro sentence hsentence
  have hfull := hfragment hsentence
  rcases hfull with ((((hbase | hparameter) | hproper) | hnonew) | hatleast)
  · have hpair : extension.target ⊨ PairTheory T :=
      elementaryPair_models_pairTheory extension.embedding
    have hexpanded : extension.target ⊨
        ((PairLanguage L).lhomWithConstants (Fin arity)).onTheory (PairTheory T) :=
      (LHom.onTheory_model
        ((PairLanguage L).lhomWithConstants (Fin arity)) (PairTheory T)).2 hpair
    exact Theory.realize_sentence_of_mem _ hbase
  · obtain ⟨index, rfl⟩ := hparameter
    apply (realize_namedParameterPredicateSentence (L := L) index).mpr
    change extension.embedding (parameters index) ∈ Set.range extension.embedding
    exact ⟨parameters index, rfl⟩
  · rw [Set.mem_singleton_iff] at hproper
    subst sentence
    apply (realize_namedProperPairSentence (L := L)).mpr
    change ∃ element : extension.target, element ∉ Set.range extension.embedding
    rw [← not_forall]
    exact extension.proper
  · rw [Set.mem_singleton_iff] at hnonew
    subst sentence
    apply (realize_namedNoNewSolutionsSentence (L := L) formula).mpr
    intro element hrealize
    change element ∈ Set.range extension.embedding
    change formula.Realize
      (Sum.elim (fun _ : Fin 1 => element) (extension.embedding ∘ parameters)) at hrealize
    have htargetRealize : formula.Realize
        (Sum.elim (fun _ : Fin 1 => element) (extension.embedding ∘ parameters)) := by
      exact hrealize
    let targetSolution : FormulaSolution extension.target formula
        (extension.embedding ∘ parameters) := ⟨element, htargetRealize⟩
    obtain ⟨sourceSolution, hsourceSolution⟩ :=
      formulaSolutionEmbedding_surjective_of_finite extension.embedding formula parameters
        targetSolution
    refine ⟨sourceSolution.1, ?_⟩
    exact congrArg Subtype.val hsourceSolution
  · obtain ⟨solutionCount, rfl⟩ := hatleast
    let requirement := namedAtLeastSolutionsSentence arity solutionCount formula
    have hrequirement : requirement ∈ fragment := hsentence
    have hrecognized : ∃ count,
        requirement = namedAtLeastSolutionsSentence arity count formula :=
      ⟨solutionCount, rfl⟩
    have hrequirementSpec := unboundedFiberPairRequirementIndex_spec
      arity formula requirement hrecognized
    change extension.target ⊨ requirement
    rw [hrequirementSpec]
    let selectedCount := unboundedFiberPairRequirementIndex arity formula requirement
    have hselectedBound : selectedCount ≤ bound :=
      unboundedFiberPairRequirementIndex_le_bound arity formula fragment hrequirement
    have hboundLt : (bound : Cardinal.{0}) <
        #(FormulaSolution source formula parameters) := lt_of_not_ge hlarge
    have hselectedCard : (selectedCount : Cardinal.{0}) ≤
        #(FormulaSolution source formula parameters) :=
      (Nat.cast_le.mpr hselectedBound).trans hboundLt.le
    obtain ⟨selection⟩ : Nonempty
        (Fin selectedCount ↪ FormulaSolution source formula parameters) :=
      Cardinal.lift_mk_le'.mp (by simpa using hselectedCard)
    let targetSelection : Fin selectedCount ↪
        FormulaSolution extension.target formula (extension.embedding ∘ parameters) :=
      selection.trans
        (DefinableChain.formulaSolutionEmbedding extension.embedding formula parameters)
    apply (realize_namedAtLeastSolutionsSentence (L := L) formula).mpr
    refine ⟨fun index => (targetSelection index).1, ?_, ?_⟩
    · intro left right hequal
      apply targetSelection.injective
      exact Subtype.ext hequal
    · intro index
      change formula.Realize
        (Sum.elim (fun _ : Fin 1 => (targetSelection index).1)
          (extension.embedding ∘ parameters))
      exact (targetSelection index).2

theorem exists_vaughtianPair_of_unbounded_finite_fibers
    (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    (arity : ℕ) (formula : L.Formula (Fin 1 ⊕ Fin arity))
    (hunbounded : ∀ bound : ℕ,
      ∃ (model : Theory.ModelType.{0, 0, 0} T) (parameters : Fin arity → model),
        Finite (FormulaSolution model formula parameters) ∧
          ¬#(FormulaSolution model formula parameters) ≤ bound) :
    Nonempty (VaughtianPair T) := by
  classical
  have hsatisfiable : (unboundedFiberPairTheory T arity formula).IsSatisfiable :=
    Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr
      (unboundedFiberPairTheory_isFinitelySatisfiable hL hInf arity formula hunbounded)
  let compactModel := hsatisfiable.some
  letI : (PairLanguage L).Structure compactModel :=
    ((PairLanguage L).lhomWithConstants (Fin arity)).reduct compactModel
  have hnamedPair : compactModel ⊨
      ((PairLanguage L).lhomWithConstants (Fin arity)).onTheory (PairTheory T) :=
    Theory.Model.mono compactModel.is_model (by
      intro sentence hsentence
      simp only [unboundedFiberPairTheory, Set.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl hsentence))))
  have hpair : compactModel ⊨ PairTheory T :=
    (LHom.onTheory_model
      ((PairLanguage L).lhomWithConstants (Fin arity)) (PairTheory T)).mp hnamedPair
  let pairModel : Theory.ModelType.{0, 0, 0} (PairTheory T) := {
    Carrier := compactModel
    struc := ((PairLanguage L).lhomWithConstants (Fin arity)).reduct compactModel
    is_model := hpair
    nonempty' := inferInstance
  }
  let small := pairTheoryPredicateModel pairModel
  let large := pairTheoryAmbientModel pairModel
  let embedding : small ↪ₑ[L] large := decodedPairEmbedding pairModel
  have hparameterPredicate (index : Fin arity) :
      ((PairLanguage L).con index : compactModel) ∈
        abstractPredicateSet (L := L) compactModel := by
    apply (realize_namedParameterPredicateSentence (L := L) index).mp
    exact Theory.realize_sentence_of_mem (unboundedFiberPairTheory T arity formula) (by
      simp [unboundedFiberPairTheory])
  let parameters : Fin arity → small := fun index =>
    ⟨((PairLanguage L).con index : compactModel), by
      change ((PairLanguage L).con index : compactModel) ∈
        abstractPredicateSubstructure (T := T) pairModel
      rw [mem_abstractPredicateSubstructure]
      exact hparameterPredicate index⟩
  have hparameterValues : embedding ∘ parameters =
      (fun index => ((PairLanguage L).con index : compactModel)) := by
    rfl
  have hproperSentence : compactModel ⊨ namedProperPairSentence (L := L) arity :=
    Theory.realize_sentence_of_mem (unboundedFiberPairTheory T arity formula) (by
      simp [unboundedFiberPairTheory])
  obtain ⟨outside, houtside⟩ :=
    (realize_namedProperPairSentence (L := L)).mp hproperSentence
  have hproper : ¬Function.Surjective embedding := by
    intro hsurjective
    obtain ⟨source, hsource⟩ := hsurjective outside
    apply houtside
    change outside ∈ abstractPredicateSet (L := L) compactModel
    rw [← hsource]
    exact source.2
  have hnoNewSentence : compactModel ⊨
      namedNoNewSolutionsSentence (L := L) arity formula :=
    Theory.realize_sentence_of_mem (unboundedFiberPairTheory T arity formula) (by
      simp [unboundedFiberPairTheory])
  have hnoNewSemantic :=
    (realize_namedNoNewSolutionsSentence (L := L) formula).mp hnoNewSentence
  have hnoNew : ∀ element : large,
      formula.Realize
        (Sum.elim (fun _ : Fin 1 => element) (embedding ∘ parameters)) →
      ∃ source : small, embedding source = element := by
    intro element helement
    have hsemantic : formula.Realize
        (Sum.elim (fun _ : Fin 1 => (element : compactModel))
          (fun index => ((PairLanguage L).con index : compactModel))) := by
      simpa only [hparameterValues] using helement
    have hpredicate := hnoNewSemantic element hsemantic
    let pairElement : pairModel := element
    refine ⟨⟨pairElement, ?_⟩, rfl⟩
    change pairElement ∈ abstractPredicateSet (L := L) pairModel
    exact hpredicate
  have hinfinite : Infinite (FormulaSolution small formula parameters) := by
    rw [Cardinal.infinite_iff]
    apply Cardinal.aleph0_le.mpr
    intro solutionCount
    have hatLeastSentence : compactModel ⊨
        namedAtLeastSolutionsSentence arity solutionCount formula :=
      Theory.realize_sentence_of_mem (unboundedFiberPairTheory T arity formula) (by
        simp [unboundedFiberPairTheory])
    obtain ⟨ambientValues, hambientInjective, hambientRealize⟩ :=
      (realize_namedAtLeastSolutionsSentence (L := L) formula).mp hatLeastSentence
    have hambientFormula :
        (DefinableChain.atLeastSolutionsFormula
          (solutionCount := solutionCount) formula).Realize
            (embedding ∘ parameters) := by
      apply (DefinableChain.realize_atLeastSolutionsFormula formula
        (embedding ∘ parameters)).mpr
      rw [hparameterValues]
      exact ⟨ambientValues, hambientInjective, hambientRealize⟩
    have hsmallFormula :
        (DefinableChain.atLeastSolutionsFormula
          (solutionCount := solutionCount) formula).Realize parameters :=
      (embedding.map_formula
        (DefinableChain.atLeastSolutionsFormula
          (solutionCount := solutionCount) formula) parameters).mp hambientFormula
    obtain ⟨smallValues, hsmallInjective, hsmallRealize⟩ :=
      (DefinableChain.realize_atLeastSolutionsFormula formula parameters).mp hsmallFormula
    let selection : Fin solutionCount ↪ FormulaSolution small formula parameters := {
      toFun := fun index => ⟨smallValues index, hsmallRealize index⟩
      inj' := fun left right hequal => hsmallInjective (congrArg Subtype.val hequal)
    }
    rw [← Cardinal.mk_fin solutionCount]
    exact Cardinal.mk_le_of_injective selection.injective
  exact ⟨{
    small := small
    large := large
    embedding := embedding
    proper := hproper
    arity := arity
    formula := formula
    parameters := parameters
    infinite := hinfinite
    noNewSolutions := hnoNew
  }⟩

theorem HasNoVaughtianPair.eliminatesExistsInfinity
    (hnoPair : HasNoVaughtianPair T)
    (hL : L.card ≤ ℵ₀)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model) :
    EliminatesExistsInfinity T := by
  intro arity formula
  by_contra hbound
  push Not at hbound
  apply hnoPair
  apply exists_vaughtianPair_of_unbounded_finite_fibers hL hInf arity formula
  intro bound
  obtain ⟨model, parameters, hfinite, hlarge⟩ := hbound bound
  exact ⟨model, parameters, hfinite, hlarge.2⟩

structure UnaryFormulaPresentation
    (model : Theory.ModelType.{0, 0, 0} T) where
  arity : ℕ
  formula : L.Formula (Fin 1 ⊕ Fin arity)
  parameters : Fin arity → model

abbrev UnaryFormulaSupport
    (model : Theory.ModelType.{0, 0, 0} T)
    (namedFormula : UnaryParameterFormula model) :=
  {parameter : (Set.univ : Set model) //
    parameter ∈ (sentencePresentation namedFormula).support}

noncomputable instance unaryFormulaSupportFintype
    (model : Theory.ModelType.{0, 0, 0} T)
    (namedFormula : UnaryParameterFormula model) :
    Fintype (UnaryFormulaSupport model namedFormula) := by
  unfold UnaryFormulaSupport
  exact (sentencePresentation_support_finite namedFormula).fintype

noncomputable def unaryFormulaPresentation
    (model : Theory.ModelType.{0, 0, 0} T)
    (namedFormula : UnaryParameterFormula model) : UnaryFormulaPresentation model := by
  let support := UnaryFormulaSupport model namedFormula
  let supportEquiv := Fintype.equivFin support
  let rawFormula : L.Formula (support ⊕ (Fin 1 ⊕ Empty)) :=
    BoundedFormula.constantsVarsEquiv
      (BoundedFormula.constantsVarsEquiv (sentencePresentation namedFormula).sentence)
  exact {
    arity := Fintype.card support
    formula := rawFormula.relabel fun index =>
      match index with
      | Sum.inl parameter => Sum.inr (supportEquiv parameter)
      | Sum.inr (Sum.inl freeVariable) => Sum.inl freeVariable
      | Sum.inr (Sum.inr impossible) => isEmptyElim impossible
    parameters := fun index => (supportEquiv.symm index).1.1
  }

theorem unaryFormulaPresentation_realize_iff
    (model : Theory.ModelType.{0, 0, 0} T)
    (namedFormula : UnaryParameterFormula model) (element : model) :
    (unaryFormulaPresentation model namedFormula).formula.Realize
        (Sum.elim (fun _ : Fin 1 => element)
          (unaryFormulaPresentation model namedFormula).parameters) ↔
      namedFormula ∈ typeOverOf (L := L) (Set.univ : Set model)
        (fun _ : Fin 1 => element) := by
  classical
  dsimp [unaryFormulaPresentation]
  rw [Formula.realize_relabel]
  have hvalues :
      (Sum.elim (fun _ : Fin 1 => element)
          (fun index =>
            ((Fintype.equivFin (UnaryFormulaSupport model namedFormula)).symm index).1.1) ∘
        fun index =>
          match index with
          | Sum.inl parameter =>
              Sum.inr ((Fintype.equivFin
                (UnaryFormulaSupport model namedFormula)) parameter)
          | Sum.inr (Sum.inl freeVariable) => Sum.inl freeVariable
          | Sum.inr (Sum.inr impossible) => isEmptyElim impossible) =
        Sum.elim
          (fun parameter : UnaryFormulaSupport model namedFormula => parameter.1.1)
          (Sum.elim (fun _ : Fin 1 => element) (fun impossible : Empty => isEmptyElim impossible)) := by
    funext index
    rcases index with parameter | freeVariable
    · simp
    · rcases freeVariable with freeVariable | impossible
      · simp
      · exact isEmptyElim impossible
  let support := UnaryFormulaSupport model namedFormula
  let rawFormula : L.Formula (support ⊕ (Fin 1 ⊕ Empty)) :=
    BoundedFormula.constantsVarsEquiv
      (BoundedFormula.constantsVarsEquiv (sentencePresentation namedFormula).sentence)
  let sourceAssignment : support ⊕ (Fin 1 ⊕ Empty) → model :=
    (Sum.elim (fun _ : Fin 1 => element)
        (fun index =>
          ((Fintype.equivFin (UnaryFormulaSupport model namedFormula)).symm index).1.1) ∘
      fun index =>
        match index with
        | Sum.inl parameter => Sum.inr
            ((Fintype.equivFin (UnaryFormulaSupport model namedFormula)) parameter)
        | Sum.inr (Sum.inl freeVariable) => Sum.inl freeVariable
        | Sum.inr (Sum.inr impossible) => isEmptyElim impossible)
  let targetAssignment : support ⊕ (Fin 1 ⊕ Empty) → model :=
    Sum.elim
      (fun parameter : support => parameter.1.1)
      (Sum.elim (fun _ : Fin 1 => element)
        (fun impossible : Empty => isEmptyElim impossible))
  have hassignment : sourceAssignment = targetAssignment := by
    dsimp [sourceAssignment, targetAssignment]
    funext index
    rcases index with parameter | freeVariable
    · simp
    · rcases freeVariable with freeVariable | impossible
      · simp
      · exact isEmptyElim impossible
  let innerFormula : L[[support]].Formula (Fin 1 ⊕ Empty) :=
    BoundedFormula.constantsVarsEquiv (sentencePresentation namedFormula).sentence
  let innerAssignment : Fin 1 ⊕ Empty → model :=
    Sum.elim (fun _ : Fin 1 => element)
      (fun impossible : Empty => isEmptyElim impossible)
  letI : (constantsOn support).Structure model :=
    constantsOn.structure (fun parameter : support => parameter.1.1)
  letI : L[[support]].Structure model := inferInstance
  letI : (constantsOn (Fin 1)).Structure model :=
    constantsOn.structure (fun _ : Fin 1 => element)
  letI : L[[support]][[Fin 1]].Structure model := inferInstance
  letI : (constantsOn (Set.univ : Set model)).Structure model :=
    constantsOn.structure (fun parameter : (Set.univ : Set model) => parameter.1)
  letI : L[[(Set.univ : Set model)]].Structure model := inferInstance
  letI : L[[(Set.univ : Set model)]][[Fin 1]].Structure model := inferInstance
  letI : model ⊨ TheoryOver (L := L) (Set.univ : Set model) := inferInstance
  let supportBaseMap := L.lhomWithConstantsMap
    ((↑) : support → (Set.univ : Set model))
  letI : supportBaseMap.IsExpansionOn model := by
    constructor
    · intro functionArity function tuple
      rcases function with function | parameter
      · rfl
      · cases functionArity with
        | zero => rfl
        | succ functionArity => exact isEmptyElim parameter
    · intro relationArity relation tuple
      rcases relation with relation | parameter
      · rfl
      · exact isEmptyElim parameter
  let supportMap := parameterSupportLHom (L := L) (Set.univ : Set model) (Fin 1)
    (sentencePresentation namedFormula).support
  letI : supportMap.IsExpansionOn model := by
    change (supportBaseMap.addConstants (Fin 1)).IsExpansionOn model
    infer_instance
  have hsemantic : Formula.Realize rawFormula targetAssignment ↔ model ⊨ namedFormula := by
    calc
      _ ↔ Formula.Realize innerFormula innerAssignment := by
        dsimp [rawFormula, targetAssignment, innerFormula, innerAssignment]
        exact BoundedFormula.realize_constantsVarsEquiv
      _ ↔ model ⊨ (sentencePresentation namedFormula).sentence :=
        BoundedFormula.realize_constantsVarsEquiv
      _ ↔ model ⊨ supportMap.onSentence
          (sentencePresentation namedFormula).sentence :=
        (LHom.realize_onSentence model supportMap
          (sentencePresentation namedFormula).sentence).symm
      _ ↔ model ⊨ namedFormula := by
        rw [(sentencePresentation namedFormula).map_sentence]
  unfold typeOverOf
  rw [mem_typeOf_iff_realize_sentence'
    (T := TheoryOver (L := L) (Set.univ : Set model))
    (fun _ : Fin 1 => element) namedFormula]
  change Formula.Realize rawFormula sourceAssignment ↔ model ⊨ namedFormula
  rw [hassignment]
  exact hsemantic

def refineFormula {baseArity extraArity : ℕ}
    (baseFormula : L.Formula (Fin 1 ⊕ Fin baseArity))
    (extraFormula : L.Formula (Fin 1 ⊕ Fin extraArity)) :
    L.Formula (Fin 1 ⊕ Fin (baseArity + extraArity)) :=
  baseFormula.relabel (Sum.elim Sum.inl (fun index => Sum.inr (Fin.castAdd extraArity index))) ⊓
    extraFormula.relabel (Sum.elim Sum.inl (fun index => Sum.inr (Fin.natAdd baseArity index)))

def refineComplementFormula {baseArity extraArity : ℕ}
    (baseFormula : L.Formula (Fin 1 ⊕ Fin baseArity))
    (extraFormula : L.Formula (Fin 1 ⊕ Fin extraArity)) :
    L.Formula (Fin 1 ⊕ Fin (baseArity + extraArity)) :=
  baseFormula.relabel (Sum.elim Sum.inl (fun index => Sum.inr (Fin.castAdd extraArity index))) ⊓
    ∼(extraFormula.relabel
      (Sum.elim Sum.inl (fun index => Sum.inr (Fin.natAdd baseArity index))))

def combinedParameters {M N : Type} {baseArity extraArity : ℕ}
    (map : M → N) (baseParameters : Fin baseArity → M)
    (extraParameters : Fin extraArity → N) : Fin (baseArity + extraArity) → N :=
  Fin.addCases (map ∘ baseParameters) extraParameters

theorem realize_refineFormula {M N : Type} [L.Structure N]
    {baseArity extraArity : ℕ}
    (baseFormula : L.Formula (Fin 1 ⊕ Fin baseArity))
    (extraFormula : L.Formula (Fin 1 ⊕ Fin extraArity))
    (map : M → N) (baseParameters : Fin baseArity → M)
    (extraParameters : Fin extraArity → N) (element : N) :
    (refineFormula baseFormula extraFormula).Realize
        (Sum.elim (fun _ : Fin 1 => element)
          (combinedParameters map baseParameters extraParameters)) ↔
      baseFormula.Realize
          (Sum.elim (fun _ : Fin 1 => element) (map ∘ baseParameters)) ∧
        extraFormula.Realize
          (Sum.elim (fun _ : Fin 1 => element) extraParameters) := by
  rw [refineFormula, Formula.realize_inf, Formula.realize_relabel,
    Formula.realize_relabel]
  apply and_congr
  · have hvalues :
        Sum.elim (fun _ : Fin 1 => element)
            (combinedParameters map baseParameters extraParameters) ∘
          Sum.elim Sum.inl (fun index => Sum.inr (Fin.castAdd extraArity index)) =
        Sum.elim (fun _ : Fin 1 => element) (map ∘ baseParameters) := by
      funext index
      rcases index with index | index
      · rfl
      · simp [combinedParameters, Function.comp_def]
    rw [hvalues]
  · have hvalues :
        Sum.elim (fun _ : Fin 1 => element)
            (combinedParameters map baseParameters extraParameters) ∘
          Sum.elim Sum.inl (fun index => Sum.inr (Fin.natAdd baseArity index)) =
        Sum.elim (fun _ : Fin 1 => element) extraParameters := by
      funext index
      rcases index with index | index
      · rfl
      · simp [combinedParameters]
    rw [hvalues]

theorem realize_refineComplementFormula {M N : Type} [L.Structure N]
    {baseArity extraArity : ℕ}
    (baseFormula : L.Formula (Fin 1 ⊕ Fin baseArity))
    (extraFormula : L.Formula (Fin 1 ⊕ Fin extraArity))
    (map : M → N) (baseParameters : Fin baseArity → M)
    (extraParameters : Fin extraArity → N) (element : N) :
    (refineComplementFormula baseFormula extraFormula).Realize
        (Sum.elim (fun _ : Fin 1 => element)
          (combinedParameters map baseParameters extraParameters)) ↔
      baseFormula.Realize
          (Sum.elim (fun _ : Fin 1 => element) (map ∘ baseParameters)) ∧
        ¬extraFormula.Realize
          (Sum.elim (fun _ : Fin 1 => element) extraParameters) := by
  rw [refineComplementFormula, Formula.realize_inf, Formula.realize_not,
    Formula.realize_relabel, Formula.realize_relabel]
  apply and_congr
  · have hvalues :
        Sum.elim (fun _ : Fin 1 => element)
            (combinedParameters map baseParameters extraParameters) ∘
          Sum.elim Sum.inl (fun index => Sum.inr (Fin.castAdd extraArity index)) =
        Sum.elim (fun _ : Fin 1 => element) (map ∘ baseParameters) := by
      funext index
      rcases index with index | index
      · rfl
      · simp [combinedParameters, Function.comp_def]
    rw [hvalues]
  · apply not_congr
    have hvalues :
        Sum.elim (fun _ : Fin 1 => element)
            (combinedParameters map baseParameters extraParameters) ∘
          Sum.elim Sum.inl (fun index => Sum.inr (Fin.natAdd baseArity index)) =
        Sum.elim (fun _ : Fin 1 => element) extraParameters := by
      funext index
      rcases index with index | index
      · rfl
      · simp [combinedParameters]
    rw [hvalues]

def namedUnaryFormula
    (model : Theory.ModelType.{0, 0, 0} T) (arity : ℕ)
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → model) :
    UnaryParameterFormula model :=
  let baseMap := (L[[(Set.univ : Set model)]].lhomWithConstants (Fin 1)).comp
    (L.lhomWithConstants (Set.univ : Set model))
  (baseMap.onBoundedFormula formula).subst
    (Sum.elim
      (fun index : Fin 1 => (L[[(Set.univ : Set model)]].con index).term)
      (fun index =>
        (L[[(Set.univ : Set model)]].lhomWithConstants (Fin 1)).onTerm
          (L.con (⟨parameters index, Set.mem_univ _⟩ : (Set.univ : Set model))).term))

theorem namedUnaryFormula_mem_typeOverOf_iff
    (model : Theory.ModelType.{0, 0, 0} T) (arity : ℕ)
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → model)
    (element : model) :
    namedUnaryFormula model arity formula parameters ∈
        typeOverOf (L := L) (Set.univ : Set model) (fun _ : Fin 1 => element) ↔
      formula.Realize (Sum.elim (fun _ : Fin 1 => element) parameters) := by
  classical
  letI : (constantsOn (Set.univ : Set model)).Structure model :=
    constantsOn.structure (fun parameter : (Set.univ : Set model) => parameter.1)
  letI : L[[(Set.univ : Set model)]].Structure model := inferInstance
  letI : (constantsOn (Fin 1)).Structure model :=
    constantsOn.structure (fun _ : Fin 1 => element)
  letI : L[[(Set.univ : Set model)]][[Fin 1]].Structure model := inferInstance
  letI : model ⊨ TheoryOver (L := L) (Set.univ : Set model) := inferInstance
  let baseConstants := L.lhomWithConstants (Set.univ : Set model)
  let outerConstants := L[[(Set.univ : Set model)]].lhomWithConstants (Fin 1)
  let baseMap := outerConstants.comp baseConstants
  letI : baseMap.IsExpansionOn model :=
    Submission.ModelTheory.Transport.isExpansionOn_comp baseConstants outerConstants
      model.struc (inferInstance : L[[(Set.univ : Set model)]].Structure model)
      (inferInstance : L[[(Set.univ : Set model)]][[Fin 1]].Structure model)
      inferInstance inferInstance
  unfold typeOverOf
  rw [mem_typeOf_iff_realize_sentence'
    (T := TheoryOver (L := L) (Set.univ : Set model))
    (fun _ : Fin 1 => element)]
  rw [namedUnaryFormula, Sentence.Realize]
  change BoundedFormula.Realize
      (((((L[[(Set.univ : Set model)]].lhomWithConstants (Fin 1)).comp
        (L.lhomWithConstants (Set.univ : Set model))).onBoundedFormula
        formula).subst _)) default default ↔ _
  rw [BoundedFormula.realize_subst, LHom.realize_onBoundedFormula]
  change formula.Realize
      (fun index => Term.realize (default : Empty → model)
        (Sum.elim
          (fun freeVariable : Fin 1 =>
            (L[[(Set.univ : Set model)]].con freeVariable).term)
          (fun parameter =>
            (L[[(Set.univ : Set model)]].lhomWithConstants (Fin 1)).onTerm
              (L.con (⟨parameters parameter, Set.mem_univ _⟩ :
                (Set.univ : Set model))).term) index)) ↔ _
  have hvalues :
      (fun index => Term.realize (default : Empty → model)
        (Sum.elim
          (fun freeVariable : Fin 1 =>
            (L[[(Set.univ : Set model)]].con freeVariable).term)
          (fun parameter =>
            (L[[(Set.univ : Set model)]].lhomWithConstants (Fin 1)).onTerm
              (L.con (⟨parameters parameter, Set.mem_univ _⟩ :
                (Set.univ : Set model))).term) index)) =
        Sum.elim (fun _ : Fin 1 => element) parameters := by
    funext index
    rcases index with index | index
    · rw [show index = 0 from Subsingleton.elim _ _]
      change element = element
      rfl
    · simp
  rw [hvalues]

def subtypeEquivOfIff {M : Type} {first second : M → Prop}
    (h : ∀ element, first element ↔ second element) :
    {element // first element} ≃ {element // second element} where
  toFun element := ⟨element.1, (h element.1).mp element.2⟩
  invFun element := ⟨element.1, (h element.1).mpr element.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem refineFormula_named_iff
    (model : Theory.ModelType.{0, 0, 0} T)
    (namedFormula : UnaryParameterFormula model)
    (extraArity : ℕ) (extraFormula : L.Formula (Fin 1 ⊕ Fin extraArity))
    (extraParameters : Fin extraArity → model) (element : model) :
    (refineFormula (unaryFormulaPresentation model namedFormula).formula extraFormula).Realize
        (Sum.elim (fun _ : Fin 1 => element)
          (combinedParameters id
            (unaryFormulaPresentation model namedFormula).parameters extraParameters)) ↔
      namedFormula ⊓ namedUnaryFormula model extraArity extraFormula extraParameters ∈
        typeOverOf (L := L) (Set.univ : Set model) (fun _ : Fin 1 => element) := by
  rw [realize_refineFormula]
  simp only [Function.id_comp]
  rw [unaryFormulaPresentation_realize_iff]
  rw [← namedUnaryFormula_mem_typeOverOf_iff]
  change _ ↔ typeOverOf (L := L) (Set.univ : Set model)
      (fun _ : Fin 1 => element) ∈
        (TheoryOver (L := L) (Set.univ : Set model)).typesWith
          (namedFormula ⊓ namedUnaryFormula model extraArity extraFormula extraParameters)
  rw [Theory.CompleteType.typesWith_inf]
  rfl

theorem refineComplementFormula_named_iff
    (model : Theory.ModelType.{0, 0, 0} T)
    (namedFormula : UnaryParameterFormula model)
    (extraArity : ℕ) (extraFormula : L.Formula (Fin 1 ⊕ Fin extraArity))
    (extraParameters : Fin extraArity → model) (element : model) :
    (refineComplementFormula (unaryFormulaPresentation model namedFormula).formula
      extraFormula).Realize
        (Sum.elim (fun _ : Fin 1 => element)
          (combinedParameters id
            (unaryFormulaPresentation model namedFormula).parameters extraParameters)) ↔
      namedFormula ⊓ ∼(namedUnaryFormula model extraArity extraFormula extraParameters) ∈
        typeOverOf (L := L) (Set.univ : Set model) (fun _ : Fin 1 => element) := by
  rw [realize_refineComplementFormula]
  simp only [Function.id_comp]
  rw [unaryFormulaPresentation_realize_iff]
  let completeType := typeOverOf (L := L) (Set.univ : Set model)
    (fun _ : Fin 1 => element)
  have hseparator := namedUnaryFormula_mem_typeOverOf_iff model extraArity extraFormula
    extraParameters element
  change (_ ∧ ¬extraFormula.Realize
      (Sum.elim (fun _ : Fin 1 => element) extraParameters)) ↔
    completeType ∈ (TheoryOver (L := L) (Set.univ : Set model)).typesWith
      (namedFormula ⊓ ∼(namedUnaryFormula model extraArity extraFormula extraParameters))
  rw [Theory.CompleteType.typesWith_inf]
  apply and_congr
  exact Iff.rfl
  change (¬extraFormula.Realize
      (Sum.elim (fun _ : Fin 1 => element) extraParameters)) ↔
    ∼(namedUnaryFormula model extraArity extraFormula extraParameters) ∈ completeType
  rw [Theory.CompleteType.not_mem_iff]
  exact not_congr hseparator.symm

noncomputable def refineFormulaRealizationEquiv
    (model : Theory.ModelType.{0, 0, 0} T)
    (namedFormula : UnaryParameterFormula model)
    (extraArity : ℕ) (extraFormula : L.Formula (Fin 1 ⊕ Fin extraArity))
    (extraParameters : Fin extraArity → model) :
    FormulaSolution model
        (refineFormula (unaryFormulaPresentation model namedFormula).formula extraFormula)
        (combinedParameters id
          (unaryFormulaPresentation model namedFormula).parameters extraParameters) ≃
      (namedFormula ⊓ namedUnaryFormula model extraArity extraFormula extraParameters).Realization
        model :=
  subtypeEquivOfIff
    (refineFormula_named_iff model namedFormula extraArity extraFormula extraParameters)

noncomputable def refineComplementFormulaRealizationEquiv
    (model : Theory.ModelType.{0, 0, 0} T)
    (namedFormula : UnaryParameterFormula model)
    (extraArity : ℕ) (extraFormula : L.Formula (Fin 1 ⊕ Fin extraArity))
    (extraParameters : Fin extraArity → model) :
    FormulaSolution model
        (refineComplementFormula (unaryFormulaPresentation model namedFormula).formula
          extraFormula)
        (combinedParameters id
          (unaryFormulaPresentation model namedFormula).parameters extraParameters) ≃
      (namedFormula ⊓ ∼(namedUnaryFormula model extraArity extraFormula extraParameters)).Realization
        model :=
  subtypeEquivOfIff
    (refineComplementFormula_named_iff model namedFormula extraArity extraFormula extraParameters)

def IsStronglyMinimal
    (base : Theory.ModelType.{0, 0, 0} T)
    (presentation : UnaryFormulaPresentation base) : Prop :=
  Infinite (FormulaSolution base presentation.formula presentation.parameters) ∧
    ∀ (target : Theory.ModelType.{0, 0, 0} T) (embedding : base ↪ₑ[L] target)
      (extraArity : ℕ) (extraFormula : L.Formula (Fin 1 ⊕ Fin extraArity))
      (extraParameters : Fin extraArity → target),
      ¬Infinite (FormulaSolution target
        (refineFormula presentation.formula extraFormula)
        (combinedParameters embedding presentation.parameters extraParameters)) ∨
      ¬Infinite (FormulaSolution target
        (refineComplementFormula presentation.formula extraFormula)
        (combinedParameters embedding presentation.parameters extraParameters))

theorem MinimalFormula.presentation_dichotomy
    {base : Theory.ModelType.{0, 0, 0} T}
    {namedFormula : UnaryParameterFormula base}
    (hminimal : MinimalFormula base namedFormula)
    (extraArity : ℕ) (extraFormula : L.Formula (Fin 1 ⊕ Fin extraArity))
    (extraParameters : Fin extraArity → base) :
    ¬Infinite (FormulaSolution base
      (refineFormula (unaryFormulaPresentation base namedFormula).formula extraFormula)
      (combinedParameters id
        (unaryFormulaPresentation base namedFormula).parameters extraParameters)) ∨
    ¬Infinite (FormulaSolution base
      (refineComplementFormula (unaryFormulaPresentation base namedFormula).formula extraFormula)
      (combinedParameters id
        (unaryFormulaPresentation base namedFormula).parameters extraParameters)) := by
  let separator := namedUnaryFormula base extraArity extraFormula extraParameters
  rcases hminimal.2 separator with hleft | hright
  · exact Or.inl fun hinfinite => hleft
      ((refineFormulaRealizationEquiv base namedFormula extraArity extraFormula
        extraParameters).infinite_iff.mp hinfinite)
  · exact Or.inr fun hinfinite => hright
      ((refineComplementFormulaRealizationEquiv base namedFormula extraArity extraFormula
        extraParameters).infinite_iff.mp hinfinite)

noncomputable def unaryFormulaPresentationRealizationEquiv
    (model : Theory.ModelType.{0, 0, 0} T)
    (namedFormula : UnaryParameterFormula model) :
    FormulaSolution model (unaryFormulaPresentation model namedFormula).formula
        (unaryFormulaPresentation model namedFormula).parameters ≃
      namedFormula.Realization model :=
  subtypeEquivOfIff (unaryFormulaPresentation_realize_iff model namedFormula)

def existsBothLargeFormula {baseArity extraArity firstCount secondCount : ℕ}
    (baseFormula : L.Formula (Fin 1 ⊕ Fin baseArity))
    (extraFormula : L.Formula (Fin 1 ⊕ Fin extraArity)) :
    L.Formula (Fin baseArity) :=
  (((DefinableChain.atLeastSolutionsFormula (solutionCount := firstCount)
      (refineFormula baseFormula extraFormula)) ⊓
    (DefinableChain.atLeastSolutionsFormula (solutionCount := secondCount)
      (refineComplementFormula baseFormula extraFormula))).relabel
        finSumFinEquiv.symm).iExs (Fin extraArity)

theorem realize_existsBothLargeFormula {M : Type} [L.Structure M]
    {baseArity extraArity firstCount secondCount : ℕ}
    (baseFormula : L.Formula (Fin 1 ⊕ Fin baseArity))
    (extraFormula : L.Formula (Fin 1 ⊕ Fin extraArity))
    (baseParameters : Fin baseArity → M) :
    (existsBothLargeFormula (firstCount := firstCount) (secondCount := secondCount)
      baseFormula extraFormula).Realize baseParameters ↔
      ∃ extraParameters : Fin extraArity → M,
        (DefinableChain.atLeastSolutionsFormula (solutionCount := firstCount)
          (refineFormula baseFormula extraFormula)).Realize
            (combinedParameters id baseParameters extraParameters) ∧
        (DefinableChain.atLeastSolutionsFormula (solutionCount := secondCount)
          (refineComplementFormula baseFormula extraFormula)).Realize
            (combinedParameters id baseParameters extraParameters) := by
  rw [existsBothLargeFormula, Formula.realize_iExs]
  apply exists_congr
  intro extraParameters
  rw [Formula.realize_relabel, Formula.realize_inf]
  have hvalues :
      Sum.elim baseParameters extraParameters ∘ finSumFinEquiv.symm =
        combinedParameters id baseParameters extraParameters := by
    funext index
    refine Fin.addCases ?_ ?_ index
    · intro baseIndex
      simp [combinedParameters]
    · intro extraIndex
      simp [combinedParameters]
  rw [hvalues]

theorem realize_atLeastSolutionsFormula_of_infinite
    {M : Type} [L.Structure M] {arity solutionCount : ℕ}
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → M)
    (hinfinite : Infinite (FormulaSolution M formula parameters)) :
    (DefinableChain.atLeastSolutionsFormula (solutionCount := solutionCount) formula).Realize
      parameters := by
  letI : Infinite (FormulaSolution M formula parameters) := hinfinite
  let selected : Fin solutionCount ↪ FormulaSolution M formula parameters :=
    Fin.valEmbedding.trans (Infinite.natEmbedding _)
  apply (DefinableChain.realize_atLeastSolutionsFormula formula parameters).mpr
  exact ⟨fun index => (selected index).1,
    fun left right hequal => selected.injective (Subtype.ext hequal),
    fun index => (selected index).2⟩

theorem infinite_of_realize_atLeastSolutionsFormula_succ
    {M : Type} [L.Structure M] {arity bound : ℕ}
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → M)
    (hbound : Finite (FormulaSolution M formula parameters) →
      #(FormulaSolution M formula parameters) ≤ bound)
    (hlarge : (DefinableChain.atLeastSolutionsFormula
      (solutionCount := bound + 1) formula).Realize parameters) :
    Infinite (FormulaSolution M formula parameters) := by
  by_contra hinfinite
  letI : Finite (FormulaSolution M formula parameters) :=
    Finite.of_not_infinite hinfinite
  letI : Fintype (FormulaSolution M formula parameters) := Fintype.ofFinite _
  obtain ⟨values, hvaluesInjective, hvaluesRealize⟩ :=
    (DefinableChain.realize_atLeastSolutionsFormula formula parameters).mp hlarge
  let selection : Fin (bound + 1) ↪ FormulaSolution M formula parameters := {
    toFun := fun index => ⟨values index, hvaluesRealize index⟩
    inj' := fun left right hequal => hvaluesInjective (congrArg Subtype.val hequal)
  }
  have hlower : bound + 1 ≤ Fintype.card (FormulaSolution M formula parameters) :=
    by simpa using Fintype.card_le_of_injective selection selection.injective
  have hupperCard := hbound inferInstance
  rw [Cardinal.mk_fintype] at hupperCard
  have hupper : Fintype.card (FormulaSolution M formula parameters) ≤ bound := by
    exact_mod_cast hupperCard
  omega

theorem MinimalFormula.isStronglyMinimal
    {base : Theory.ModelType.{0, 0, 0} T}
    {namedFormula : UnaryParameterFormula base}
    (hminimal : MinimalFormula base namedFormula)
    (heliminates : EliminatesExistsInfinity T) :
    IsStronglyMinimal base (unaryFormulaPresentation base namedFormula) := by
  classical
  constructor
  · exact (unaryFormulaPresentationRealizationEquiv base namedFormula).infinite_iff.mpr
      hminimal.1
  · intro target embedding extraArity extraFormula extraParameters
    let presentation := unaryFormulaPresentation base namedFormula
    let firstFormula := refineFormula presentation.formula extraFormula
    let secondFormula := refineComplementFormula presentation.formula extraFormula
    let targetParameters :=
      combinedParameters embedding presentation.parameters extraParameters
    obtain ⟨firstBound, hfirstBound⟩ :=
      heliminates (presentation.arity + extraArity) firstFormula
    obtain ⟨secondBound, hsecondBound⟩ :=
      heliminates (presentation.arity + extraArity) secondFormula
    by_cases hfirst : Infinite (FormulaSolution target firstFormula targetParameters)
    · by_cases hsecond : Infinite (FormulaSolution target secondFormula targetParameters)
      · exfalso
        have htargetFirst :
            (DefinableChain.atLeastSolutionsFormula
              (solutionCount := firstBound + 1) firstFormula).Realize targetParameters :=
          realize_atLeastSolutionsFormula_of_infinite firstFormula targetParameters hfirst
        have htargetSecond :
            (DefinableChain.atLeastSolutionsFormula
              (solutionCount := secondBound + 1) secondFormula).Realize targetParameters :=
          realize_atLeastSolutionsFormula_of_infinite secondFormula targetParameters hsecond
        let transferFormula := existsBothLargeFormula
          (firstCount := firstBound + 1) (secondCount := secondBound + 1)
          presentation.formula extraFormula
        have htargetParameters :
            combinedParameters id (embedding ∘ presentation.parameters) extraParameters =
              targetParameters := by
          funext index
          refine Fin.addCases ?_ ?_ index
          · intro baseIndex
            simp [combinedParameters, targetParameters, Function.comp_def]
          · intro extraIndex
            simp [combinedParameters, targetParameters]
        have htargetTransfer : transferFormula.Realize
            (embedding ∘ presentation.parameters) := by
          apply (realize_existsBothLargeFormula
            (firstCount := firstBound + 1) (secondCount := secondBound + 1)
            presentation.formula extraFormula
            (embedding ∘ presentation.parameters)).mpr
          refine ⟨extraParameters, ?_, ?_⟩
          · rw [htargetParameters]
            exact htargetFirst
          · rw [htargetParameters]
            exact htargetSecond
        have hbaseTransfer : transferFormula.Realize presentation.parameters :=
          (embedding.map_formula transferFormula presentation.parameters).mp htargetTransfer
        obtain ⟨baseExtraParameters, hbaseFirstLarge, hbaseSecondLarge⟩ :=
          (realize_existsBothLargeFormula
            (firstCount := firstBound + 1) (secondCount := secondBound + 1)
            presentation.formula extraFormula presentation.parameters).mp hbaseTransfer
        have hbaseFirstInfinite : Infinite (FormulaSolution base firstFormula
            (combinedParameters id presentation.parameters baseExtraParameters)) :=
          infinite_of_realize_atLeastSolutionsFormula_succ firstFormula
            (combinedParameters id presentation.parameters baseExtraParameters)
            (fun hfinite => hfirstBound base
              (combinedParameters id presentation.parameters baseExtraParameters) hfinite)
            (by simpa [firstFormula] using hbaseFirstLarge)
        have hbaseSecondInfinite : Infinite (FormulaSolution base secondFormula
            (combinedParameters id presentation.parameters baseExtraParameters)) :=
          infinite_of_realize_atLeastSolutionsFormula_succ secondFormula
            (combinedParameters id presentation.parameters baseExtraParameters)
            (fun hfinite => hsecondBound base
              (combinedParameters id presentation.parameters baseExtraParameters) hfinite)
            (by simpa [secondFormula] using hbaseSecondLarge)
        rcases hminimal.presentation_dichotomy extraArity extraFormula baseExtraParameters with
          hnotFirst | hnotSecond
        · exact hnotFirst (by simpa [firstFormula, presentation] using hbaseFirstInfinite)
        · exact hnotSecond (by simpa [secondFormula, presentation] using hbaseSecondInfinite)
      · exact Or.inr hsecond
    · exact Or.inl hfirst

structure StronglyMinimalWitness (T : L.Theory) where
  base : Theory.ModelType.{0, 0, 0} T
  namedFormula : UnaryParameterFormula base
  minimal : MinimalFormula base namedFormula
  stronglyMinimal :
    IsStronglyMinimal base (unaryFormulaPresentation base namedFormula)
  eliminatesExistsInfinity : EliminatesExistsInfinity T
  baseCard : #base = ℵ₀
  embedding : ∀ target : Theory.ModelType.{0, 0, 0} T, base ↪ₑ[L] target

noncomputable def stronglyMinimalWitness
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀) (hT : T.IsComplete)
    (hInf : ∀ candidate : Theory.ModelType.{0, 0, 0} T, Infinite candidate)
    (hnoPair : Vaughtian.HasNoVaughtianPair T) : StronglyMinimalWitness T := by
  let base := AtomicBase.model hω hL hT.1 hInf
  let existence := OmegaStable.exists_minimal hω base (hInf base)
  let namedFormula := Classical.choose existence
  have hminimal := Classical.choose_spec existence
  let heliminates := HasNoVaughtianPair.eliminatesExistsInfinity hnoPair hL hInf
  exact {
    base := base
    namedFormula := namedFormula
    minimal := hminimal
    stronglyMinimal := hminimal.isStronglyMinimal heliminates
    eliminatesExistsInfinity := heliminates
    baseCard := AtomicBase.model_card hω hL hT.1 hInf
    embedding := AtomicBase.embedding hω hL hT hInf
  }

def IsAlgebraicOver (model : Theory.ModelType.{0, 0, 0} T)
    (parameters : Set model) (element : model) : Prop :=
  ∃ solution : Set model,
    parameters.Definable₁ L solution ∧ solution.Finite ∧ element ∈ solution

def atLeastSolutionsFormulaFor {parameterType : Type}
    (solutionCount : ℕ) (formula : L.Formula (Fin 1 ⊕ parameterType)) :
    L.Formula parameterType :=
  ((Formula.iInf fun solution : Fin solutionCount =>
      formula.relabel (Sum.elim (fun _ : Fin 1 => Sum.inr solution) Sum.inl)) ⊓
    (Formula.iInf fun pair :
        {pair : Fin solutionCount × Fin solutionCount // pair.1 ≠ pair.2} =>
      ∼((var (Sum.inr pair.1.1)).equal (var (Sum.inr pair.1.2))))).iExs
        (Fin solutionCount)

theorem realize_atLeastSolutionsFormulaFor {M parameterType : Type} [L.Structure M]
    (solutionCount : ℕ) (formula : L.Formula (Fin 1 ⊕ parameterType))
    (parameters : parameterType → M) :
    (atLeastSolutionsFormulaFor solutionCount formula).Realize parameters ↔
      ∃ solutions : Fin solutionCount → M,
        Function.Injective solutions ∧
          ∀ solution, formula.Realize
            (Sum.elim (fun _ : Fin 1 => solutions solution) parameters) := by
  rw [atLeastSolutionsFormulaFor, Formula.realize_iExs]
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

def binaryAssignment {M : Type} (first second : M) : Fin 2 → M :=
  Fin.cases first (Fin.cases second finZeroElim)

@[simp]
theorem binaryAssignment_zero {M : Type} (first second : M) :
    binaryAssignment first second 0 = first :=
  rfl

@[simp]
theorem binaryAssignment_one {M : Type} (first second : M) :
    binaryAssignment first second 1 = second :=
  rfl

structure UnaryParameterAbstraction (model : Theory.ModelType.{0, 0, 0} T)
    (parameters : Set model) (named : model) (set : Set model) where
  relation : Set (Fin 2 → model)
  definable : parameters.Definable L relation
  fiber : ∀ element, binaryAssignment element named ∈ relation ↔ element ∈ set

noncomputable def unaryParameterAbstraction
    (model : Theory.ModelType.{0, 0, 0} T) (parameters : Set model)
    (named : model) (set : Set model)
    (hdefinable : (parameters ∪ {named}).Definable₁ L set) :
    UnaryParameterAbstraction model parameters named set := by
  classical
  let supportExistence := Set.definable_iff_finitely_definable.mp hdefinable
  let support := Classical.choose supportExistence
  have hsupport := (Classical.choose_spec supportExistence).1
  have hsupportDefinable := (Classical.choose_spec supportExistence).2
  let Support := ↥(support : Set model)
  change (support : Set model).Definable L
    {values : Fin 1 → model | values 0 ∈ set} at hsupportDefinable
  let formulaExistence := Set.definable_iff_exists_formula_sum.mp hsupportDefinable
  let supportFormula := Classical.choose formulaExistence
  have hsupportFormula := Classical.choose_spec formulaExistence
  let relabelSupport (index : Support) : parameters ⊕ Fin 2 :=
    if hequal : index.1 = named then Sum.inr 1
    else Sum.inl ⟨index.1, by
      rcases hsupport index.2 with hparameter | hnamed
      · exact hparameter
      · exact False.elim (hequal (Set.mem_singleton_iff.mp hnamed))⟩
  let relabel : Support ⊕ Fin 1 → parameters ⊕ Fin 2 :=
    Sum.elim relabelSupport (fun _ => Sum.inr 0)
  let relationFormula : L.Formula (parameters ⊕ Fin 2) :=
    supportFormula.relabel relabel
  let relation : Set (Fin 2 → model) :=
    {values | relationFormula.Realize (Sum.elim Subtype.val values)}
  have hrelationDefinable : parameters.Definable L relation := by
    rw [Set.definable_iff_exists_formula_sum]
    exact ⟨relationFormula, rfl⟩
  refine {
    relation := relation
    definable := hrelationDefinable
    fiber := ?_
  }
  intro element
  change relationFormula.Realize
      (Sum.elim Subtype.val (binaryAssignment element named)) ↔ element ∈ set
  dsimp only [relationFormula]
  rw [Formula.realize_relabel]
  have hvalues :
      Sum.elim Subtype.val (binaryAssignment element named) ∘ relabel =
        Sum.elim (Subtype.val : Support → model) (fun _ : Fin 1 => element) := by
    funext index
    rcases index with index | index
    · simp only [Function.comp_apply, relabel, Sum.elim_inl]
      dsimp only [relabelSupport]
      split_ifs with hequal
      · simpa only [Sum.elim_inr, binaryAssignment_one] using hequal.symm
      · rfl
    · have hindex : index = 0 := Subsingleton.elim _ _
      subst index
      rfl
  rw [hvalues]
  have hmembership := Set.ext_iff.mp hsupportFormula (fun _ : Fin 1 => element)
  exact hmembership.symm

def finTwoToUnarySum : Fin 2 → Fin 1 ⊕ Fin 1 :=
  Fin.cases (Sum.inl 0) (Fin.cases (Sum.inr 0) finZeroElim)

structure BoundedBinaryRefinement (model : Theory.ModelType.{0, 0, 0} T)
    (parameters : Set model) (original : Set (Fin 2 → model))
    (named : model) (namedFiber : Set model) where
  relation : Set (Fin 2 → model)
  definable : parameters.Definable L relation
  subset_original : ∀ first second,
    binaryAssignment first second ∈ relation →
      binaryAssignment first second ∈ original
  named_fiber : ∀ first,
    binaryAssignment first named ∈ relation ↔ first ∈ namedFiber
  bound : ℕ
  fiber_bounded : ∀ second,
    ¬∃ selected : Fin (bound + 1) → model,
      Function.Injective selected ∧
        ∀ index, binaryAssignment (selected index) second ∈ relation

noncomputable def boundedBinaryRefinement
    (model : Theory.ModelType.{0, 0, 0} T) (parameters : Set model)
    (original : Set (Fin 2 → model)) (named : model) (namedFiber : Set model)
    (hdefinable : parameters.Definable L original)
    (hfiber : ∀ first, binaryAssignment first named ∈ original ↔ first ∈ namedFiber)
    (hfinite : namedFiber.Finite) :
    BoundedBinaryRefinement model parameters original named namedFiber := by
  classical
  let formulaExistence := hdefinable
  let relationFormula := Classical.choose formulaExistence
  have hrelationFormula := Classical.choose_spec formulaExistence
  letI : Fintype namedFiber := hfinite.fintype
  let familyFormula : (L[[parameters]]).Formula (Fin 1 ⊕ Fin 1) :=
    relationFormula.relabel finTwoToUnarySum
  let bound := Fintype.card namedFiber
  let boundedFormula : (L[[parameters]]).Formula (Fin 2) :=
    relationFormula ⊓
      ∼((atLeastSolutionsFormulaFor (bound + 1) familyFormula).relabel
        (fun _ : Fin 1 => (1 : Fin 2)))
  let relation : Set (Fin 2 → model) :=
    {values | boundedFormula.Realize values}
  have hrelationDefinable : parameters.Definable L relation :=
    ⟨boundedFormula, rfl⟩
  have familyFormula_semantics (first second : model) :
      familyFormula.Realize
          (Sum.elim (fun _ : Fin 1 => first) (fun _ : Fin 1 => second)) ↔
        binaryAssignment first second ∈ original := by
    dsimp only [familyFormula]
    rw [Formula.realize_relabel]
    have hvalues :
        Sum.elim (fun _ : Fin 1 => first) (fun _ : Fin 1 => second) ∘
            finTwoToUnarySum =
          binaryAssignment first second := by
      funext index
      refine Fin.cases ?_ (fun tail => Fin.cases ?_ finZeroElim tail) index <;> rfl
    rw [hvalues]
    have hmembership := Set.ext_iff.mp hrelationFormula (binaryAssignment first second)
    exact hmembership.symm
  have named_bounded :
      ¬(atLeastSolutionsFormulaFor (bound + 1) familyFormula).Realize
        (fun _ : Fin 1 => named) := by
    intro hlarge
    obtain ⟨selected, hselectedInjective, hselected⟩ :=
      (realize_atLeastSolutionsFormulaFor (bound + 1) familyFormula
        (fun _ : Fin 1 => named)).mp hlarge
    let selectedFiber : Fin (bound + 1) → namedFiber := fun index =>
      ⟨selected index, hfiber (selected index) |>.mp
        (familyFormula_semantics (selected index) named |>.mp (hselected index))⟩
    have hselectedFiberInjective : Function.Injective selectedFiber := by
      intro first second hequal
      exact hselectedInjective (congrArg Subtype.val hequal)
    have hcard := Fintype.card_le_of_injective selectedFiber hselectedFiberInjective
    have : bound + 1 ≤ bound := by
      simpa only [Fintype.card_fin, bound] using hcard
    omega
  have boundedFormula_semantics (first second : model) :
      boundedFormula.Realize (binaryAssignment first second) ↔
        binaryAssignment first second ∈ original ∧
          ¬(atLeastSolutionsFormulaFor (bound + 1) familyFormula).Realize
            (fun _ : Fin 1 => second) := by
    dsimp only [boundedFormula]
    rw [Formula.realize_inf, Formula.realize_not, Formula.realize_relabel]
    have hparameterValues :
        binaryAssignment first second ∘ (fun _ : Fin 1 => (1 : Fin 2)) =
          (fun _ : Fin 1 => second) := by
      funext index
      have hindex : index = 0 := Subsingleton.elim _ _
      subst index
      rfl
    rw [hparameterValues]
    have horiginal := Set.ext_iff.mp hrelationFormula (binaryAssignment first second)
    exact and_congr horiginal.symm Iff.rfl
  refine {
    relation := relation
    definable := hrelationDefinable
    subset_original := ?_
    named_fiber := ?_
    bound := bound
    fiber_bounded := ?_
  }
  · intro first second hmem
    exact (boundedFormula_semantics first second).mp hmem |>.1
  · intro first
    rw [show binaryAssignment first named ∈ relation ↔
        binaryAssignment first named ∈ original ∧
          ¬(atLeastSolutionsFormulaFor (bound + 1) familyFormula).Realize
            (fun _ : Fin 1 => named) from boundedFormula_semantics first named]
    exact ⟨fun h => (hfiber first).mp h.1,
      fun h => ⟨(hfiber first).mpr h, named_bounded⟩⟩
  · intro second
    rintro ⟨selected, hselectedInjective, hselected⟩
    have hlarge := (realize_atLeastSolutionsFormulaFor (bound + 1) familyFormula
      (fun _ : Fin 1 => second)).mpr
        ⟨selected, hselectedInjective, fun index =>
          (familyFormula_semantics (selected index) second).mpr
            ((boundedFormula_semantics (selected index) second).mp (hselected index)).1⟩
    exact ((boundedFormula_semantics (selected 0) second).mp (hselected 0)).2 hlarge

theorem secondFiber_definable
    (model : Theory.ModelType.{0, 0, 0} T) (parameters : Set model)
    (relation : Set (Fin 2 → model)) (hrelation : parameters.Definable L relation)
    (fixed : model) (hfixed : fixed ∈ parameters) :
    parameters.Definable₁ L {second | binaryAssignment fixed second ∈ relation} := by
  let fixedFirst : Set (Fin 2 → model) := {values | values 0 = fixed}
  have hfixedFirst : parameters.Definable L fixedFirst := by
    let unaryFixed : Set (Fin 1 → model) := {values | values 0 ∈ ({fixed} : Set model)}
    have hunary : parameters.Definable L unaryFixed :=
      Set.Definable.singleton_of_mem (L := L) hfixed
    have hpullback := hunary.preimage_comp (fun _ : Fin 1 => (0 : Fin 2))
    apply (congrArg (parameters.Definable L) ?_).mp hpullback
    ext values
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Function.comp_apply, unaryFixed,
      Set.mem_singleton_iff, fixedFirst]
  let secondEmbedding : Fin 1 ↪ Fin 2 := {
    toFun := fun _ => 1
    inj' := fun _ _ _ => Subsingleton.elim _ _
  }
  have hprojection := (hrelation.inter hfixedFirst).image_comp_embedding secondEmbedding
  change parameters.Definable L
    {values : Fin 1 → model | values 0 ∈ {second | binaryAssignment fixed second ∈ relation}}
  apply (congrArg (parameters.Definable L) ?_).mp hprojection
  ext values
  constructor
  · rintro ⟨assignment, ⟨hassignment, hfirst⟩, hvalues⟩
    change binaryAssignment fixed (values 0) ∈ relation
    rw [show binaryAssignment fixed (values 0) = assignment by
      funext index
      refine Fin.cases ?_ (fun tail => Fin.cases ?_ finZeroElim tail) index
      · exact hfirst.symm
      · exact congrFun hvalues 0 |>.symm]
    exact hassignment
  · intro hrelationValue
    refine ⟨binaryAssignment fixed (values 0), ⟨hrelationValue, rfl⟩, ?_⟩
    funext index
    have hindex : index = 0 := Subsingleton.elim _ _
    subst index
    rfl

theorem firstFiber_definable
    (model : Theory.ModelType.{0, 0, 0} T) (parameters : Set model)
    (relation : Set (Fin 2 → model)) (hrelation : parameters.Definable L relation)
    (fixed : model) (hfixed : fixed ∈ parameters) :
    parameters.Definable₁ L {first | binaryAssignment first fixed ∈ relation} := by
  let fixedSecond : Set (Fin 2 → model) := {values | values 1 = fixed}
  have hfixedSecond : parameters.Definable L fixedSecond := by
    let unaryFixed : Set (Fin 1 → model) := {values | values 0 ∈ ({fixed} : Set model)}
    have hunary : parameters.Definable L unaryFixed :=
      Set.Definable.singleton_of_mem (L := L) hfixed
    have hpullback := hunary.preimage_comp (fun _ : Fin 1 => (1 : Fin 2))
    apply (congrArg (parameters.Definable L) ?_).mp hpullback
    ext values
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Function.comp_apply, unaryFixed,
      Set.mem_singleton_iff, fixedSecond]
  let firstEmbedding : Fin 1 ↪ Fin 2 := {
    toFun := fun _ => 0
    inj' := fun _ _ _ => Subsingleton.elim _ _
  }
  have hprojection := (hrelation.inter hfixedSecond).image_comp_embedding firstEmbedding
  change parameters.Definable L
    {values : Fin 1 → model | values 0 ∈ {first | binaryAssignment first fixed ∈ relation}}
  apply (congrArg (parameters.Definable L) ?_).mp hprojection
  ext values
  constructor
  · rintro ⟨assignment, ⟨hassignment, hsecond⟩, hvalues⟩
    change binaryAssignment (values 0) fixed ∈ relation
    rw [show binaryAssignment (values 0) fixed = assignment by
      funext index
      refine Fin.cases ?_ (fun tail => Fin.cases ?_ finZeroElim tail) index
      · exact congrFun hvalues 0 |>.symm
      · exact hsecond.symm]
    exact hassignment
  · intro hrelationValue
    refine ⟨binaryAssignment (values 0) fixed, ⟨hrelationValue, rfl⟩, ?_⟩
    funext index
    have hindex : index = 0 := Subsingleton.elim _ _
    subst index
    rfl

abbrev StronglyMinimalWitness.Point (witness : StronglyMinimalWitness T)
    (target : Theory.ModelType.{0, 0, 0} T) (embedding : witness.base ↪ₑ[L] target) :=
  FormulaSolution target
    (unaryFormulaPresentation witness.base witness.namedFormula).formula
    (embedding ∘ (unaryFormulaPresentation witness.base witness.namedFormula).parameters)

def StronglyMinimalWitness.domainSet (witness : StronglyMinimalWitness T)
    (target : Theory.ModelType.{0, 0, 0} T) (embedding : witness.base ↪ₑ[L] target) :
    Set target :=
  solutionSet target (unaryFormulaPresentation witness.base witness.namedFormula).arity
    (unaryFormulaPresentation witness.base witness.namedFormula).formula
    (embedding ∘ (unaryFormulaPresentation witness.base witness.namedFormula).parameters)

theorem StronglyMinimalWitness.mem_domainSet_iff (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (element : target) :
    element ∈ witness.domainSet target embedding ↔
      (unaryFormulaPresentation witness.base witness.namedFormula).formula.Realize
        (Sum.elim (fun _ : Fin 1 => element)
          (embedding ∘
            (unaryFormulaPresentation witness.base witness.namedFormula).parameters)) :=
  Iff.rfl

theorem StronglyMinimalWitness.domainSet_definable (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (parameters : Set target) (hbase : Set.range embedding ⊆ parameters) :
    parameters.Definable₁ L (witness.domainSet target embedding) := by
  let presentation := unaryFormulaPresentation witness.base witness.namedFormula
  let relabel : Fin 1 ⊕ Fin presentation.arity → parameters ⊕ Fin 1 :=
    Sum.elim Sum.inr (fun index => Sum.inl
      ⟨embedding (presentation.parameters index), hbase ⟨presentation.parameters index, rfl⟩⟩)
  let formula : L.Formula (parameters ⊕ Fin 1) :=
    presentation.formula.relabel relabel
  change parameters.Definable L
    {values : Fin 1 → target | values 0 ∈ witness.domainSet target embedding}
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨formula, ?_⟩
  ext values
  change presentation.formula.Realize
      (Sum.elim (fun _ : Fin 1 => values 0) (embedding ∘ presentation.parameters)) ↔
    formula.Realize (Sum.elim Subtype.val values)
  dsimp only [formula]
  rw [Formula.realize_relabel]
  have hvalues : Sum.elim Subtype.val values ∘ relabel =
      Sum.elim (fun _ : Fin 1 => values 0) (embedding ∘ presentation.parameters) := by
    funext index
    rcases index with index | index
    · have hindex : index = 0 := Subsingleton.elim _ _
      subst index
      rfl
    · rfl
  rw [hvalues]

def StronglyMinimalWitness.parameterSet (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding)) : Set target :=
  Set.range embedding ∪ Subtype.val '' elements

theorem StronglyMinimalWitness.parameterSet_insert (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (element : witness.Point target embedding)
    (elements : Set (witness.Point target embedding)) :
    witness.parameterSet embedding (insert element elements) =
      witness.parameterSet embedding elements ∪ {element.1} := by
  ext value
  constructor
  · rintro (hbase | ⟨point, hpoint, rfl⟩)
    · exact Set.mem_union_left _ (Set.mem_union_left _ hbase)
    · rcases hpoint with rfl | hpoint
      · exact Set.mem_union_right _ (Set.mem_singleton _)
      · exact Set.mem_union_left _ (Set.mem_union_right _ ⟨point, hpoint, rfl⟩)
  · rintro (hparameter | helement)
    · rcases hparameter with hbase | ⟨point, hpoint, rfl⟩
      · exact Set.mem_union_left _ hbase
      · exact Set.mem_union_right _ ⟨point, Set.mem_insert_of_mem _ hpoint, rfl⟩
    · rw [Set.mem_singleton_iff] at helement
      subst value
      exact Set.mem_union_right _ ⟨element, Set.mem_insert _ _, rfl⟩

theorem StronglyMinimalWitness.parameterSet_card_le (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding)) :
    #(witness.parameterSet embedding elements) ≤ max ℵ₀ #elements := by
  calc
    #(witness.parameterSet embedding elements) ≤
        #(Set.range embedding) + #(Subtype.val '' elements) :=
      Cardinal.mk_union_le _ _
    _ ≤ ℵ₀ + #elements := add_le_add
      (Cardinal.mk_range_le.trans_eq witness.baseCard)
      Cardinal.mk_image_le
    _ = max ℵ₀ #elements := Cardinal.add_eq_max le_rfl

def StronglyMinimalWitness.smClosure (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding)) :
    Set (witness.Point target embedding) :=
  {element | IsAlgebraicOver target (witness.parameterSet embedding elements) element.1}

theorem StronglyMinimalWitness.subset_smClosure (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding)) :
    elements ⊆ witness.smClosure embedding elements := by
  intro element helement
  refine ⟨{element.1}, Set.Definable.singleton_of_mem (L := L) ?_,
    Set.finite_singleton _, by simp⟩
  exact Set.mem_union_right _ ⟨element, helement, rfl⟩

theorem StronglyMinimalWitness.smClosure_mono (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target) :
    Monotone (witness.smClosure embedding) := by
  intro first second hsubset element
  rintro ⟨solution, hdefinable, hfinite, helement⟩
  refine ⟨solution, hdefinable.mono ?_, hfinite, helement⟩
  intro parameter hparameter
  rcases hparameter with hbase | ⟨point, hpoint, rfl⟩
  · exact Set.mem_union_left _ hbase
  · exact Set.mem_union_right _ ⟨point, hsubset hpoint, rfl⟩

theorem StronglyMinimalWitness.smClosure_finiteCharacter
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding))
    (element : witness.Point target embedding) :
    element ∈ witness.smClosure embedding elements ↔
      ∃ finiteElements : Set (witness.Point target embedding),
        finiteElements.Finite ∧ finiteElements ⊆ elements ∧
          element ∈ witness.smClosure embedding finiteElements := by
  constructor
  · rintro ⟨solution, hdefinable, hfinite, helement⟩
    obtain ⟨finiteParameters, hparameters, hfiniteDefinable⟩ :=
      Set.definable_iff_finitely_definable.mp hdefinable
    let finiteElements : Set (witness.Point target embedding) :=
      elements ∩ Subtype.val ⁻¹' (finiteParameters : Set target)
    have hfiniteElements : finiteElements.Finite := by
      apply Set.Finite.subset
        (Set.Finite.preimage Subtype.val_injective.injOn finiteParameters.finite_toSet)
      exact Set.inter_subset_right
    refine ⟨finiteElements, hfiniteElements, Set.inter_subset_left, ?_⟩
    refine ⟨solution, hfiniteDefinable.mono ?_, hfinite, helement⟩
    intro parameter hparameter
    have hparameterOriginal := hparameters hparameter
    rcases hparameterOriginal with hbase | ⟨point, hpoint, hvalue⟩
    · exact Set.mem_union_left _ hbase
    · exact Set.mem_union_right _ ⟨point,
        ⟨hpoint, by
          change point.1 ∈ (finiteParameters : Set target)
          rw [hvalue]
          exact hparameter⟩, hvalue⟩
  · rintro ⟨finiteElements, _, hsubset, helement⟩
    exact witness.smClosure_mono embedding hsubset helement

theorem IsAlgebraicOver.transitive
    {model : Theory.ModelType.{0, 0, 0} T} {base intermediate : Set model}
    {element : model} (helement : IsAlgebraicOver model intermediate element)
    (hintermediate : ∀ parameter ∈ intermediate,
      IsAlgebraicOver model base parameter) :
    IsAlgebraicOver model base element := by
  classical
  obtain ⟨solution, hsolutionDefinable, hsolutionFinite, helementSolution⟩ := helement
  obtain ⟨support, hsupport, hsolutionSupport⟩ :=
    Set.definable_iff_finitely_definable.mp hsolutionDefinable
  let Support := ↥(support : Set model)
  have hsupportAlgebraic (parameter : Support) :
      IsAlgebraicOver model base parameter.1 :=
    hintermediate parameter.1 (hsupport parameter.2)
  let algebraicSet (parameter : Support) : Set model :=
    Classical.choose (hsupportAlgebraic parameter)
  have algebraicSet_definable (parameter : Support) :
      base.Definable₁ L (algebraicSet parameter) :=
    (Classical.choose_spec (hsupportAlgebraic parameter)).1
  have algebraicSet_finite (parameter : Support) :
      (algebraicSet parameter).Finite :=
    (Classical.choose_spec (hsupportAlgebraic parameter)).2.1
  have algebraicSet_mem (parameter : Support) :
      parameter.1 ∈ algebraicSet parameter :=
    (Classical.choose_spec (hsupportAlgebraic parameter)).2.2
  let allowedParameters : Set (Support → model) :=
    {parameters | ∀ parameter, parameters parameter ∈ algebraicSet parameter}
  have allowedParameters_definable :
      base.Definable L allowedParameters := by
    have hcoordinate (parameter : Support) :
        base.Definable L
          {parameters : Support → model |
            parameters parameter ∈ algebraicSet parameter} := by
      let unarySet : Set (Fin 1 → model) :=
        {values | values 0 ∈ algebraicSet parameter}
      have hunary : base.Definable L unarySet :=
        algebraicSet_definable parameter
      have hpullback := hunary.preimage_comp (fun _ : Fin 1 => parameter)
      apply (congrArg (base.Definable L) ?_).mp hpullback
      ext parameters
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Function.comp_apply, unarySet]
    have hintersection := Set.definable_iInter_of_finite hcoordinate
    apply (congrArg (base.Definable L) ?_).mp hintersection
    ext parameters
    simp only [Set.mem_iInter, Set.mem_setOf_eq, allowedParameters]
  have allowedParameters_finite : allowedParameters.Finite := by
    let parameterChoiceType := (parameter : Support) → algebraicSet parameter
    let parameterEmbedding : allowedParameters ↪ parameterChoiceType := {
      toFun := fun parameters parameter => ⟨parameters.1 parameter, parameters.2 parameter⟩
      inj' := by
        intro first second hequal
        apply Subtype.ext
        funext parameter
        exact congrArg (fun values => (values parameter).1) hequal
    }
    letI (parameter : Support) : Finite (algebraicSet parameter) :=
      Set.finite_coe_iff.mpr (algebraicSet_finite parameter)
    have hfiniteChoice : Finite parameterChoiceType := inferInstance
    exact Set.finite_coe_iff.mp
      (Finite.of_injective parameterEmbedding parameterEmbedding.injective)
  change (support : Set model).Definable L
    {values : Fin 1 → model | values 0 ∈ solution} at hsolutionSupport
  obtain ⟨supportFormula, hsupportFormula⟩ :=
    Set.definable_iff_exists_formula_sum.mp hsolutionSupport
  let relationFormula : L.Formula (Fin 1 ⊕ Support) :=
    supportFormula.relabel Sum.swap
  have relationFormula_original (candidate : model) :
      relationFormula.Realize
          (Sum.elim (fun _ : Fin 1 => candidate) Subtype.val) ↔
        candidate ∈ solution := by
    dsimp only [relationFormula]
    rw [Formula.realize_relabel]
    have hvalues :
        Sum.elim (fun _ : Fin 1 => candidate) (Subtype.val : Support → model) ∘
            (Sum.swap : Support ⊕ Fin 1 → Fin 1 ⊕ Support) =
          Sum.elim (Subtype.val : Support → model) (fun _ : Fin 1 => candidate) := by
      funext index
      cases index <;> rfl
    rw [hvalues]
    have hmembership := Set.ext_iff.mp hsupportFormula
      (fun _ : Fin 1 => candidate)
    exact hmembership.symm
  letI : Fintype solution := hsolutionFinite.fintype
  let solutionCount := Fintype.card solution
  let boundedParameters : Set (Support → model) :=
    {parameters |
      ¬(atLeastSolutionsFormulaFor (solutionCount + 1) relationFormula).Realize parameters}
  have boundedParameters_definable : base.Definable L boundedParameters := by
    have hempty : (∅ : Set model).Definable L boundedParameters := by
      rw [Set.empty_definable_iff]
      refine ⟨∼(atLeastSolutionsFormulaFor (solutionCount + 1) relationFormula), ?_⟩
      ext parameters
      simp only [boundedParameters, Set.mem_setOf_eq, Formula.realize_not]
    exact hempty.mono (Set.empty_subset base)
  let candidateSet : Set ((Fin 1 ⊕ Support) → model) :=
    {assignment | relationFormula.Realize assignment} ∩
      ((fun assignment => assignment ∘ Sum.inr) ⁻¹' allowedParameters) ∩
      ((fun assignment => assignment ∘ Sum.inr) ⁻¹' boundedParameters)
  have candidateSet_definable : base.Definable L candidateSet := by
    have hrelationEmpty : (∅ : Set model).Definable L
        {assignment : (Fin 1 ⊕ Support) → model |
          relationFormula.Realize assignment} := by
      rw [Set.empty_definable_iff]
      exact ⟨relationFormula, rfl⟩
    have hrelation := hrelationEmpty.mono (Set.empty_subset base)
    exact (hrelation.inter
      (allowedParameters_definable.preimage_comp Sum.inr)).inter
        (boundedParameters_definable.preimage_comp Sum.inr)
  have originalParameters_allowed :
      (Subtype.val : Support → model) ∈ allowedParameters := by
    intro parameter
    exact algebraicSet_mem parameter
  have originalParameters_bounded :
      (Subtype.val : Support → model) ∈ boundedParameters := by
    intro hlarge
    obtain ⟨selected, hselectedInjective, hselected⟩ :=
      (realize_atLeastSolutionsFormulaFor (solutionCount + 1) relationFormula
        Subtype.val).mp hlarge
    let selectedSolution : Fin (solutionCount + 1) → solution := fun index =>
      ⟨selected index, (relationFormula_original (selected index)).mp (hselected index)⟩
    have hselectedSolutionInjective : Function.Injective selectedSolution := by
      intro first second hequal
      exact hselectedInjective (congrArg Subtype.val hequal)
    have hcard := Fintype.card_le_of_injective selectedSolution hselectedSolutionInjective
    have : solutionCount + 1 ≤ solutionCount := by
      simpa only [Fintype.card_fin, solutionCount] using hcard
    omega
  have originalAssignment_mem :
      Sum.elim (fun _ : Fin 1 => element) Subtype.val ∈ candidateSet := by
    refine ⟨⟨(relationFormula_original element).mpr helementSolution, ?_⟩, ?_⟩
    · change (Sum.elim (fun _ : Fin 1 => element) Subtype.val ∘ Sum.inr) ∈
        allowedParameters
      simpa only [Sum.elim_comp_inr] using originalParameters_allowed
    · change (Sum.elim (fun _ : Fin 1 => element) Subtype.val ∘ Sum.inr) ∈
        boundedParameters
      simpa only [Sum.elim_comp_inr] using originalParameters_bounded
  let parameterMap : candidateSet → (Support → model) := fun assignment =>
    assignment.1 ∘ Sum.inr
  have parameterMap_allowed (assignment : candidateSet) :
      parameterMap assignment ∈ allowedParameters :=
    assignment.2.1.2
  have parameterMap_fiber_finite (parameters : Support → model)
      (_ : parameters ∈ allowedParameters) :
      (parameterMap ⁻¹' {parameters}).Finite := by
    apply Set.not_infinite.mp
    intro hinfinite
    letI : Infinite (parameterMap ⁻¹' {parameters}) := hinfinite.to_subtype
    let selected : Fin (solutionCount + 1) ↪ (parameterMap ⁻¹' {parameters}) :=
      Fin.valEmbedding.trans (Infinite.natEmbedding _)
    let firstIndex : Fin (solutionCount + 1) := ⟨0, Nat.succ_pos _⟩
    let reference := selected firstIndex
    let referenceParameters : Support → model :=
      reference.1.1 ∘ Sum.inr
    have hreferenceBounded : referenceParameters ∈ boundedParameters :=
      reference.1.2.2
    let selectedValues : Fin (solutionCount + 1) → model := fun index =>
      selected index |>.1.1 (Sum.inl 0)
    have selected_parameter_eq (index : Fin (solutionCount + 1)) :
        parameterMap (selected index).1 = parameters := by
      simpa only [Set.mem_preimage, Set.mem_singleton_iff] using (selected index).2
    have reference_parameter_eq : parameterMap reference.1 = parameters := by
      simpa only [Set.mem_preimage, Set.mem_singleton_iff] using reference.2
    have hselectedInjective : Function.Injective selectedValues := by
      intro first second hequal
      apply selected.injective
      apply Subtype.ext
      apply Subtype.ext
      funext index
      rcases index with index | index
      · have hindex : index = 0 := Subsingleton.elim _ _
        subst index
        exact hequal
      · have hfirst := congrFun (selected_parameter_eq first) index
        have hsecond := congrFun (selected_parameter_eq second) index
        exact hfirst.trans hsecond.symm
    have hselectedRealize (index : Fin (solutionCount + 1)) :
        relationFormula.Realize
          (Sum.elim (fun _ : Fin 1 => selectedValues index) referenceParameters) := by
      have hrelation := (selected index).1.2.1.1
      change relationFormula.Realize (selected index).1.1 at hrelation
      have hassignment : selected index |>.1.1 =
          Sum.elim (fun _ : Fin 1 => selectedValues index) referenceParameters := by
        funext freeIndex
        rcases freeIndex with freeIndex | freeIndex
        · have hfreeIndex : freeIndex = 0 := Subsingleton.elim _ _
          subst freeIndex
          rfl
        · have hselectedParameter := congrFun (selected_parameter_eq index) freeIndex
          have hreferenceParameter := congrFun reference_parameter_eq freeIndex
          exact hselectedParameter.trans hreferenceParameter.symm
      rw [hassignment] at hrelation
      exact hrelation
    apply hreferenceBounded
    exact (realize_atLeastSolutionsFormulaFor (solutionCount + 1) relationFormula
      referenceParameters).mpr ⟨selectedValues, hselectedInjective, hselectedRealize⟩
  have candidateSet_finite : candidateSet.Finite := by
    have hpreimage := allowedParameters_finite.preimage' parameterMap_fiber_finite
    have hpreimageUniv : parameterMap ⁻¹' allowedParameters = Set.univ := by
      apply Set.eq_univ_of_forall
      exact parameterMap_allowed
    rw [hpreimageUniv] at hpreimage
    haveI : Finite candidateSet := Set.finite_univ_iff.mp hpreimage
    exact Set.finite_coe_iff.mp inferInstance
  let resultingSet : Set model :=
    (fun assignment : (Fin 1 ⊕ Support) → model => assignment (Sum.inl 0)) '' candidateSet
  have resultingSet_finite : resultingSet.Finite :=
    candidateSet_finite.image _
  have projectedSet_definable : base.Definable L
      ((fun assignment : (Fin 1 ⊕ Support) → model => assignment ∘ Sum.inl) ''
        candidateSet) :=
    candidateSet_definable.image_comp Sum.inl
  have resultingSet_definable : base.Definable₁ L resultingSet := by
    change base.Definable L {values : Fin 1 → model | values 0 ∈ resultingSet}
    apply (congrArg (base.Definable L) ?_).mp projectedSet_definable
    ext values
    constructor
    · rintro ⟨assignment, hassignment, hvalue⟩
      refine ⟨assignment, hassignment, ?_⟩
      exact congrFun hvalue 0
    · rintro ⟨assignment, hassignment, hvalues⟩
      refine ⟨assignment, hassignment, ?_⟩
      funext index
      have hindex : index = 0 := Subsingleton.elim _ _
      subst index
      exact hvalues
  refine ⟨resultingSet, resultingSet_definable, resultingSet_finite, ?_⟩
  refine ⟨Sum.elim (fun _ : Fin 1 => element) Subtype.val, originalAssignment_mem, ?_⟩
  rfl

theorem StronglyMinimalWitness.smClosure_smClosure_subset
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding)) :
    witness.smClosure embedding (witness.smClosure embedding elements) ⊆
      witness.smClosure embedding elements := by
  intro element helement
  apply IsAlgebraicOver.transitive helement
  intro parameter hparameter
  rcases hparameter with hbase | ⟨point, hpoint, rfl⟩
  · refine ⟨{parameter}, Set.Definable.singleton_of_mem (L := L) ?_,
      Set.finite_singleton _, Set.mem_singleton _⟩
    exact Set.mem_union_left _ hbase
  · exact hpoint

theorem StronglyMinimalWitness.smClosure_idempotent
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding)) :
    witness.smClosure embedding (witness.smClosure embedding elements) =
      witness.smClosure embedding elements :=
  Set.Subset.antisymm (witness.smClosure_smClosure_subset embedding elements)
    (witness.subset_smClosure embedding (witness.smClosure embedding elements))

theorem StronglyMinimalWitness.smClosure_algebraicallyClosed
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding))
    (element : witness.Point target embedding)
    (halgebraic : IsAlgebraicOver target
      (witness.parameterSet embedding (witness.smClosure embedding elements)) element.1) :
    element ∈ witness.smClosure embedding elements :=
  witness.smClosure_smClosure_subset embedding elements halgebraic

theorem StronglyMinimalWitness.definable_dichotomy
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (parameters : Set target) (set : Set target)
    (hdefinable : parameters.Definable₁ L set) :
    {point : witness.Point target embedding | point.1 ∈ set}.Finite ∨
      {point : witness.Point target embedding | point.1 ∉ set}.Finite := by
  classical
  obtain ⟨support, _, hsupportDefinable⟩ :=
    Set.definable_iff_finitely_definable.mp hdefinable
  let Support := ↥(support : Set target)
  change (support : Set target).Definable L
    {values : Fin 1 → target | values 0 ∈ set} at hsupportDefinable
  obtain ⟨supportFormula, hsupportFormula⟩ :=
    Set.definable_iff_exists_formula_sum.mp hsupportDefinable
  let supportEquiv := Fintype.equivFin Support
  let relationFormula : L.Formula (Fin 1 ⊕ Support) :=
    supportFormula.relabel Sum.swap
  let extraFormula : L.Formula (Fin 1 ⊕ Fin (Fintype.card Support)) :=
    relationFormula.relabel (Equiv.sumCongr (Equiv.refl (Fin 1)) supportEquiv)
  let extraParameters : Fin (Fintype.card Support) → target :=
    Subtype.val ∘ supportEquiv.symm
  have extraFormula_semantics (element : target) :
      extraFormula.Realize
          (Sum.elim (fun _ : Fin 1 => element) extraParameters) ↔
        element ∈ set := by
    dsimp only [extraFormula, relationFormula]
    rw [Formula.realize_relabel, Formula.realize_relabel]
    have hvalues :
        (Sum.elim (fun _ : Fin 1 => element) extraParameters ∘
            (Equiv.sumCongr (Equiv.refl (Fin 1)) supportEquiv)) ∘
            (Sum.swap : Support ⊕ Fin 1 → Fin 1 ⊕ Support) =
          Sum.elim (Subtype.val : Support → target) (fun _ : Fin 1 => element) := by
      funext index
      rcases index with index | index
      · change extraParameters (supportEquiv index) = index.1
        simp only [extraParameters, Function.comp_apply, Equiv.symm_apply_apply]
      · rfl
    rw [hvalues]
    have hmembership := Set.ext_iff.mp hsupportFormula
      (fun _ : Fin 1 => element)
    exact hmembership.symm
  let presentation := unaryFormulaPresentation witness.base witness.namedFormula
  let targetParameters := embedding ∘ presentation.parameters
  let allParameters := combinedParameters embedding presentation.parameters extraParameters
  let leftFormula := refineFormula presentation.formula extraFormula
  let rightFormula := refineComplementFormula presentation.formula extraFormula
  let leftSolution := FormulaSolution target leftFormula allParameters
  let rightSolution := FormulaSolution target rightFormula allParameters
  let inDomain := {point : witness.Point target embedding // point.1 ∈ set}
  let outsideDomain := {point : witness.Point target embedding // point.1 ∉ set}
  let leftEquiv : leftSolution ≃ inDomain := {
    toFun := fun solution => by
      have hsplit := (realize_refineFormula presentation.formula extraFormula embedding
        presentation.parameters extraParameters solution.1).mp solution.2
      exact ⟨⟨solution.1, hsplit.1⟩, (extraFormula_semantics solution.1).mp hsplit.2⟩
    invFun := fun point => by
      refine ⟨point.1.1, (realize_refineFormula presentation.formula extraFormula embedding
        presentation.parameters extraParameters point.1.1).mpr ⟨point.1.2, ?_⟩⟩
      exact (extraFormula_semantics point.1.1).mpr point.2
    left_inv := fun solution => by
      apply Subtype.ext
      rfl
    right_inv := fun point => by
      apply Subtype.ext
      apply Subtype.ext
      rfl
  }
  let rightEquiv : rightSolution ≃ outsideDomain := {
    toFun := fun solution => by
      have hsplit := (realize_refineComplementFormula presentation.formula extraFormula embedding
        presentation.parameters extraParameters solution.1).mp solution.2
      exact ⟨⟨solution.1, hsplit.1⟩, fun hmem =>
        hsplit.2 ((extraFormula_semantics solution.1).mpr hmem)⟩
    invFun := fun point => by
      refine ⟨point.1.1,
        (realize_refineComplementFormula presentation.formula extraFormula embedding
          presentation.parameters extraParameters point.1.1).mpr ⟨point.1.2, ?_⟩⟩
      exact fun hrealize => point.2 ((extraFormula_semantics point.1.1).mp hrealize)
    left_inv := fun solution => by
      apply Subtype.ext
      rfl
    right_inv := fun point => by
      apply Subtype.ext
      apply Subtype.ext
      rfl
  }
  rcases witness.stronglyMinimal.2 target embedding (Fintype.card Support)
      extraFormula extraParameters with hleft | hright
  · left
    have hfiniteLeft : Finite leftSolution := Finite.of_not_infinite hleft
    have hfiniteDomain : Finite inDomain := leftEquiv.finite_iff.mp hfiniteLeft
    exact Set.finite_coe_iff.mp hfiniteDomain
  · right
    have hfiniteRight : Finite rightSolution := Finite.of_not_infinite hright
    have hfiniteDomain : Finite outsideDomain := rightEquiv.finite_iff.mp hfiniteRight
    exact Set.finite_coe_iff.mp hfiniteDomain

def finTwoToReverseUnarySum : Fin 2 → Fin 1 ⊕ Fin 1 :=
  Fin.cases (Sum.inr 0) (Fin.cases (Sum.inl 0) finZeroElim)

theorem StronglyMinimalWitness.smClosure_exchange
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding))
    (first second : witness.Point target embedding)
    (hfirst : first ∈ witness.smClosure embedding (insert second elements))
    (hfirstNot : first ∉ witness.smClosure embedding elements) :
    second ∈ witness.smClosure embedding (insert first elements) := by
  classical
  let baseParameters := witness.parameterSet embedding elements
  change IsAlgebraicOver target
      (witness.parameterSet embedding (insert second elements)) first.1 at hfirst
  rw [witness.parameterSet_insert] at hfirst
  change ¬IsAlgebraicOver target baseParameters first.1 at hfirstNot
  change IsAlgebraicOver target
    (witness.parameterSet embedding (insert first elements)) second.1
  rw [witness.parameterSet_insert]
  by_contra hsecondNot
  obtain ⟨firstSolution, hfirstDefinable, hfirstFinite, hfirstSolution⟩ := hfirst
  let abstraction := unaryParameterAbstraction target baseParameters second.1
    firstSolution hfirstDefinable
  let bounded := boundedBinaryRefinement target baseParameters abstraction.relation second.1
    firstSolution abstraction.definable abstraction.fiber hfirstFinite
  let domain := witness.domainSet target embedding
  have hdomainDefinable : baseParameters.Definable₁ L domain :=
    witness.domainSet_definable embedding baseParameters (Set.subset_union_left)
  let enlargedParameters := baseParameters ∪ {first.1}
  let reverseFiber : Set target :=
    {element | binaryAssignment first.1 element ∈ bounded.relation}
  have hreverseDefinable : enlargedParameters.Definable₁ L reverseFiber := by
    apply secondFiber_definable target enlargedParameters bounded.relation
      (bounded.definable.mono Set.subset_union_left) first.1
    exact Set.mem_union_right _ (Set.mem_singleton _)
  have hsecondReverse : second.1 ∈ reverseFiber :=
    (bounded.named_fiber first.1).mpr hfirstSolution
  rcases witness.definable_dichotomy embedding enlargedParameters reverseFiber
      hreverseDefinable with hreverseFinite | hreverseComplementFinite
  · let finiteReverse : Set target := domain ∩ reverseFiber
    have hfiniteReverse : finiteReverse.Finite := by
      have himage := hreverseFinite.image
        (fun point : witness.Point target embedding => point.1)
      apply Set.Finite.subset himage
      intro element helement
      exact ⟨⟨element, helement.1⟩, helement.2, rfl⟩
    have hfiniteReverseDefinable : enlargedParameters.Definable₁ L finiteReverse := by
      change enlargedParameters.Definable L
        {values : Fin 1 → target | values 0 ∈ domain ∩ reverseFiber}
      have hdomainLarge : enlargedParameters.Definable₁ L domain :=
        hdomainDefinable.mono (show baseParameters ⊆ enlargedParameters from
          Set.subset_union_left)
      have hintersection := hdomainLarge.inter hreverseDefinable
      apply (congrArg (enlargedParameters.Definable L) ?_).mp hintersection
      ext values
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    apply hsecondNot
    refine ⟨finiteReverse, hfiniteReverseDefinable, hfiniteReverse, ?_⟩
    exact ⟨second.2, hsecondReverse⟩
  · let badAtFirst : Set target := domain \ reverseFiber
    have hbadAtFirstFinite : badAtFirst.Finite := by
      have himage := hreverseComplementFinite.image
        (fun point : witness.Point target embedding => point.1)
      apply Set.Finite.subset himage
      intro element helement
      exact ⟨⟨element, helement.1⟩, helement.2, rfl⟩
    letI : Fintype badAtFirst := hbadAtFirstFinite.fintype
    let badCount := Fintype.card badAtFirst
    change baseParameters.Definable L
      {values : Fin 1 → target | values 0 ∈ domain} at hdomainDefinable
    obtain ⟨domainFormula, hdomainFormula⟩ := hdomainDefinable
    obtain ⟨relationFormula, hrelationFormula⟩ := bounded.definable
    let complementFamilyFormula : (L[[baseParameters]]).Formula (Fin 1 ⊕ Fin 1) :=
      domainFormula.relabel Sum.inl ⊓
        ∼(relationFormula.relabel finTwoToReverseUnarySum)
    have complementFamilyFormula_semantics (candidate parameter : target) :
        complementFamilyFormula.Realize
            (Sum.elim (fun _ : Fin 1 => candidate) (fun _ : Fin 1 => parameter)) ↔
          candidate ∈ domain ∧
            binaryAssignment parameter candidate ∉ bounded.relation := by
      dsimp only [complementFamilyFormula]
      rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_not,
        Formula.realize_relabel]
      have hdomainValues :
          Sum.elim (fun _ : Fin 1 => candidate) (fun _ : Fin 1 => parameter) ∘
              Sum.inl =
            (fun _ : Fin 1 => candidate) := by
        funext index
        rfl
      have hrelationValues :
          Sum.elim (fun _ : Fin 1 => candidate) (fun _ : Fin 1 => parameter) ∘
              finTwoToReverseUnarySum =
            binaryAssignment parameter candidate := by
        funext index
        refine Fin.cases ?_ (fun tail => Fin.cases ?_ finZeroElim tail) index <;> rfl
      rw [hdomainValues, hrelationValues]
      have hdomainMembership := Set.ext_iff.mp hdomainFormula
        (fun _ : Fin 1 => candidate)
      have hrelationMembership := Set.ext_iff.mp hrelationFormula
        (binaryAssignment parameter candidate)
      exact and_congr hdomainMembership.symm (not_congr hrelationMembership.symm)
    let goodFormula : (L[[baseParameters]]).Formula (Fin 1) :=
      ∼(atLeastSolutionsFormulaFor (badCount + 1) complementFamilyFormula)
    let goodSet : Set target :=
      {element | goodFormula.Realize (fun _ : Fin 1 => element)}
    have goodFormula_semantics (parameter : target) :
        parameter ∈ goodSet ↔
          ¬∃ selected : Fin (badCount + 1) → target,
            Function.Injective selected ∧
              ∀ index, selected index ∈ domain ∧
                binaryAssignment parameter (selected index) ∉ bounded.relation := by
      change goodFormula.Realize (fun _ : Fin 1 => parameter) ↔ _
      dsimp only [goodFormula]
      rw [Formula.realize_not,
        realize_atLeastSolutionsFormulaFor (badCount + 1) complementFamilyFormula]
      exact not_congr (exists_congr fun selected => and_congr_right fun _ =>
        forall_congr' fun index => complementFamilyFormula_semantics (selected index) parameter)
    have hgoodDefinable : baseParameters.Definable₁ L goodSet := by
      change baseParameters.Definable L
        {values : Fin 1 → target | values 0 ∈ goodSet}
      refine ⟨goodFormula, ?_⟩
      ext values
      change goodFormula.Realize (fun _ : Fin 1 => values 0) ↔ goodFormula.Realize values
      have hvalues : (fun _ : Fin 1 => values 0) = values := by
        funext index
        have hindex : index = 0 := Subsingleton.elim _ _
        subst index
        rfl
      rw [hvalues]
    have hfirstGood : first.1 ∈ goodSet := by
      rw [goodFormula_semantics]
      rintro ⟨selected, hselectedInjective, hselected⟩
      let selectedBad : Fin (badCount + 1) → badAtFirst := fun index =>
        ⟨selected index, hselected index⟩
      have hselectedBadInjective : Function.Injective selectedBad := by
        intro left right hequal
        exact hselectedInjective (congrArg Subtype.val hequal)
      have hcard := Fintype.card_le_of_injective selectedBad hselectedBadInjective
      have : badCount + 1 ≤ badCount := by
        simpa only [Fintype.card_fin, badCount] using hcard
      omega
    let goodDomain : Set target := domain ∩ goodSet
    have hgoodDomainDefinable : baseParameters.Definable₁ L goodDomain := by
      change baseParameters.Definable L
        {values : Fin 1 → target | values 0 ∈ domain ∩ goodSet}
      have hdomainAgain := witness.domainSet_definable embedding baseParameters
        (Set.subset_union_left)
      change baseParameters.Definable L
        {values : Fin 1 → target | values 0 ∈ domain} at hdomainAgain
      have hintersection := hdomainAgain.inter hgoodDefinable
      apply (congrArg (baseParameters.Definable L) ?_).mp hintersection
      ext values
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    have hgoodDomainInfinite : goodDomain.Infinite := by
      intro hfinite
      apply hfirstNot
      exact ⟨goodDomain, hgoodDomainDefinable, hfinite, ⟨first.2, hfirstGood⟩⟩
    letI : Infinite goodDomain := hgoodDomainInfinite.to_subtype
    let selected : Fin (bounded.bound + 1) ↪ goodDomain :=
      Fin.valEmbedding.trans (Infinite.natEmbedding _)
    let badSet (index : Fin (bounded.bound + 1)) : Set target :=
      domain \ {element | binaryAssignment (selected index).1 element ∈ bounded.relation}
    have badSet_finite (index : Fin (bounded.bound + 1)) : (badSet index).Finite := by
      apply Set.not_infinite.mp
      intro hinfinite
      letI : Infinite (badSet index) := hinfinite.to_subtype
      let badSelected : Fin (badCount + 1) ↪ badSet index :=
        Fin.valEmbedding.trans (Infinite.natEmbedding _)
      apply (goodFormula_semantics (selected index).1).mp (selected index).2.2
      exact ⟨fun position => (badSelected position).1,
        fun left right hequal => badSelected.injective (Subtype.ext hequal),
        fun position => (badSelected position).2⟩
    let badUnion : Set target := ⋃ index, badSet index
    have hbadUnionFinite : badUnion.Finite :=
      Set.finite_iUnion badSet_finite
    have hexistsOutside : ∃ point : witness.Point target embedding, point.1 ∉ badUnion := by
      by_contra hnone
      push Not at hnone
      let pointMap : witness.Point target embedding → badUnion := fun point =>
        ⟨point.1, hnone point⟩
      have hpointMapInjective : Function.Injective pointMap := by
        intro left right hequal
        apply Subtype.ext
        exact congrArg (fun value : badUnion => value.1) hequal
      haveI : Finite badUnion := Set.finite_coe_iff.mpr hbadUnionFinite
      have hfinitePoint : Finite (witness.Point target embedding) :=
        Finite.of_injective pointMap hpointMapInjective
      let presentation := unaryFormulaPresentation witness.base witness.namedFormula
      let baseToTarget := DefinableChain.formulaSolutionEmbedding embedding presentation.formula
        presentation.parameters
      have hbaseInfinite : Infinite
          (FormulaSolution witness.base presentation.formula presentation.parameters) :=
        witness.stronglyMinimal.1
      letI : Infinite
          (FormulaSolution witness.base presentation.formula presentation.parameters) :=
        hbaseInfinite
      have hpointInfinite : Infinite (witness.Point target embedding) :=
        Infinite.of_injective baseToTarget baseToTarget.injective
      exact hpointInfinite.not_finite hfinitePoint
    obtain ⟨outside, houtside⟩ := hexistsOutside
    apply bounded.fiber_bounded outside.1
    refine ⟨fun index => (selected index).1, ?_, ?_⟩
    · intro left right hequal
      apply selected.injective
      apply Subtype.ext
      exact hequal
    · intro index
      by_contra hnotRelation
      apply houtside
      apply Set.mem_iUnion_of_mem index
      exact ⟨outside.2, hnotRelation⟩

def StronglyMinimalWitness.SMIndependent (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (base elements : Set (witness.Point target embedding)) : Prop :=
  ∀ element ∈ elements,
    element ∉ witness.smClosure embedding (base ∪ (elements \ {element}))

theorem StronglyMinimalWitness.smIndependent_empty
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (base : Set (witness.Point target embedding)) :
    witness.SMIndependent embedding base ∅ := by
  intro element helement
  exact False.elim helement

theorem StronglyMinimalWitness.SMIndependent.subset
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} {embedding : witness.base ↪ₑ[L] target}
    {base first second : Set (witness.Point target embedding)}
    (hsecond : witness.SMIndependent embedding base second)
    (hsubset : first ⊆ second) :
    witness.SMIndependent embedding base first := by
  intro element helement hclosure
  apply hsecond element (hsubset helement)
  apply witness.smClosure_mono embedding ?_ hclosure
  exact Set.union_subset_union_right base (Set.sdiff_subset_sdiff_left hsubset)

theorem StronglyMinimalWitness.SMIndependent.insert
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} {embedding : witness.base ↪ₑ[L] target}
    {base elements : Set (witness.Point target embedding)}
    (hindependent : witness.SMIndependent embedding base elements)
    {element : witness.Point target embedding}
    (helement : element ∉ witness.smClosure embedding (base ∪ elements)) :
    witness.SMIndependent embedding base (insert element elements) := by
  have helementNot : element ∉ elements := by
    intro hmem
    exact helement (witness.smClosure_mono embedding
      (fun _ hvalue => Set.mem_union_right _ hvalue)
      (witness.subset_smClosure embedding elements hmem))
  intro candidate hcandidate
  rcases hcandidate with rfl | hcandidate
  · intro hclosure
    apply helement
    apply witness.smClosure_mono embedding ?_ hclosure
    intro value hvalue
    rcases hvalue with hbase | hrest
    · exact Set.mem_union_left _ hbase
    · rcases hrest with ⟨hinsert, hne⟩
      rcases hinsert with rfl | hinsert
      · exact False.elim (hne rfl)
      · exact Set.mem_union_right _ hinsert
  · intro hcandidateClosure
    have hcandidateIndependent := hindependent candidate hcandidate
    let smallerBase := base ∪ (elements \ {candidate})
    have hcandidateNot : candidate ∉ witness.smClosure embedding smallerBase :=
      hcandidateIndependent
    have hclosureLarger : candidate ∈
        witness.smClosure embedding (Set.insert element smallerBase) := by
      apply witness.smClosure_mono embedding ?_ hcandidateClosure
      intro value hvalue
      rcases hvalue with hbase | hrest
      · exact Set.mem_insert_of_mem _ (Set.mem_union_left _ hbase)
      · rcases hrest with ⟨hinsert, hneCandidate⟩
        rcases hinsert with rfl | hvalue
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_union_right _
            (⟨hvalue, hneCandidate⟩ : value ∈ elements \ {candidate}))
    have helementExchange := witness.smClosure_exchange embedding smallerBase candidate element
      hclosureLarger hcandidateNot
    apply helement
    apply witness.smClosure_mono embedding ?_ helementExchange
    intro value hvalue
    rcases hvalue with rfl | hvalue
    · exact Set.mem_union_right _ hcandidate
    · rcases hvalue with hbase | hrest
      · exact Set.mem_union_left _ hbase
      · exact Set.mem_union_right _ hrest.1

def StronglyMinimalWitness.SMSpans (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (base basis set : Set (witness.Point target embedding)) : Prop :=
  set ⊆ witness.smClosure embedding (base ∪ basis)

structure StronglyMinimalWitness.SMBasis (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (base set : Set (witness.Point target embedding)) where
  carrier : Set (witness.Point target embedding)
  independent : witness.SMIndependent embedding base carrier
  subset : carrier ⊆ set
  spans : witness.SMSpans embedding base carrier set

private theorem finite_subset_sUnion_chain {α : Type}
    (chain : Set (Set α)) (hchain : IsChain (· ⊆ ·) chain)
    (hnonempty : chain.Nonempty) (finiteSet : Set α) (hfinite : finiteSet.Finite)
    (hsubset : finiteSet ⊆ ⋃₀ chain) :
    ∃ member ∈ chain, finiteSet ⊆ member := by
  induction finiteSet, hfinite using Set.Finite.induction_on with
  | empty =>
      obtain ⟨member, hmember⟩ := hnonempty
      exact ⟨member, hmember, Set.empty_subset member⟩
  | @insert element finiteSet helement hfinite ih =>
      have helementUnion : element ∈ ⋃₀ chain := hsubset (Set.mem_insert element finiteSet)
      obtain ⟨elementMember, helementMemberChain, helementMember⟩ :=
        Set.mem_sUnion.mp helementUnion
      obtain ⟨finiteMember, hfiniteMemberChain, hfiniteMember⟩ := ih
        (fun value hvalue => hsubset (Set.mem_insert_of_mem element hvalue))
      rcases hchain.total helementMemberChain hfiniteMemberChain with hle | hge
      · exact ⟨finiteMember, hfiniteMemberChain,
          Set.insert_subset (hle helementMember) hfiniteMember⟩
      · exact ⟨elementMember, helementMemberChain,
          Set.insert_subset helementMember (hfiniteMember.trans hge)⟩

theorem StronglyMinimalWitness.smIndependent_sUnion
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} {embedding : witness.base ↪ₑ[L] target}
    (base : Set (witness.Point target embedding))
    (chain : Set (Set (witness.Point target embedding)))
    (hchain : IsChain (· ⊆ ·) chain)
    (hindependent : ∀ member ∈ chain, witness.SMIndependent embedding base member) :
    witness.SMIndependent embedding base (⋃₀ chain) := by
  intro element helement hclosure
  obtain ⟨elementMember, helementMemberChain, helementMember⟩ :=
    Set.mem_sUnion.mp helement
  obtain ⟨finiteSet, hfiniteSet, hfiniteSubset, hfiniteClosure⟩ :=
    (witness.smClosure_finiteCharacter embedding
      (base ∪ (⋃₀ chain \ {element})) element).mp hclosure
  let movingSet := finiteSet \ base
  have hmovingFinite : movingSet.Finite := hfiniteSet.sdiff
  have hinsertFinite : (Set.insert element movingSet).Finite := hmovingFinite.insert element
  have hinsertSubset : Set.insert element movingSet ⊆ ⋃₀ chain := by
    intro value hvalue
    rcases hvalue with rfl | hvalue
    · exact helement
    · have hfiniteValue := hfiniteSubset hvalue.1
      rcases hfiniteValue with hbase | hrest
      · exact False.elim (hvalue.2 hbase)
      · exact hrest.1
  obtain ⟨member, hmemberChain, hmember⟩ := finite_subset_sUnion_chain chain hchain
    ⟨elementMember, helementMemberChain⟩ (Set.insert element movingSet)
    hinsertFinite hinsertSubset
  apply hindependent member hmemberChain element (hmember (Set.mem_insert _ _))
  apply witness.smClosure_mono embedding ?_ hfiniteClosure
  intro value hvalue
  by_cases hvalueBase : value ∈ base
  · exact Set.mem_union_left _ hvalueBase
  · exact Set.mem_union_right _ ⟨hmember (Set.mem_insert_of_mem _ ⟨hvalue, hvalueBase⟩), by
      intro hvalueElement
      subst value
      exact hvalueBase (hfiniteSubset hvalue |>.resolve_right (fun hrest => hrest.2 rfl))⟩

noncomputable def StronglyMinimalWitness.basis
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (base set : Set (witness.Point target embedding)) :
    witness.SMBasis embedding base set := by
  classical
  let predicate : Set (witness.Point target embedding) → Prop := fun elements =>
    witness.SMIndependent embedding base elements ∧ elements ⊆ set
  have hchainBound : ∀ chain : Set (Set (witness.Point target embedding)),
      (∀ member ∈ chain, predicate member) → IsChain (· ⊆ ·) chain → chain.Nonempty →
        ∃ upper, predicate upper ∧ ∀ member ∈ chain, member ⊆ upper := by
    intro chain hpredicate hchain _
    refine ⟨⋃₀ chain, ?_, fun member hmember => Set.subset_sUnion_of_mem hmember⟩
    exact ⟨witness.smIndependent_sUnion base chain hchain (fun member hmember =>
      (hpredicate member hmember).1), Set.sUnion_subset (fun member hmember =>
        (hpredicate member hmember).2)⟩
  let existence := zorn_subset_nonempty {elements | predicate elements}
    (fun chain hchainSet hchain hnonempty => hchainBound chain
      (fun member hmember => hchainSet hmember) hchain hnonempty)
    ∅ ⟨witness.smIndependent_empty embedding base, Set.empty_subset set⟩
  let carrier := Classical.choose existence
  have hcarrier := Classical.choose_spec existence
  have hindependent : witness.SMIndependent embedding base carrier := hcarrier.2.1.1
  have hsubset : carrier ⊆ set := hcarrier.2.1.2
  have hspans : witness.SMSpans embedding base carrier set := by
    intro element helement
    by_contra hnotClosure
    have hinsert := hindependent.insert witness hnotClosure
    have hinsertSubset : Set.insert element carrier ⊆ set :=
      Set.insert_subset helement hsubset
    have hmaximalSubset := hcarrier.2.2 ⟨hinsert, hinsertSubset⟩
      (Set.subset_insert element carrier)
    exact hnotClosure (witness.subset_smClosure embedding (base ∪ carrier)
      (Set.mem_union_right _ (hmaximalSubset (Set.mem_insert _ _))))
  exact {
    carrier := carrier
    independent := hindependent
    subset := hsubset
    spans := hspans
  }

noncomputable def StronglyMinimalWitness.SMBasis.replace
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} {embedding : witness.base ↪ₑ[L] target}
    {base set : Set (witness.Point target embedding)}
    (basis : witness.SMBasis embedding base set)
    {removed added : witness.Point target embedding}
    (_hremoved : removed ∈ basis.carrier) (hadded : added ∈ set)
    (hminimal : added ∉ witness.smClosure embedding
      (base ∪ (basis.carrier \ {removed}))) :
    witness.SMBasis embedding base set := by
  let smaller := basis.carrier \ {removed}
  let replacement := Set.insert added smaller
  have hsmallerIndependent : witness.SMIndependent embedding base smaller :=
    basis.independent.subset witness Set.sdiff_subset
  have hreplacementIndependent : witness.SMIndependent embedding base replacement :=
    hsmallerIndependent.insert witness hminimal
  have haddedClosure : added ∈ witness.smClosure embedding
      (Set.insert removed (base ∪ smaller)) := by
    apply witness.smClosure_mono embedding ?_
      (basis.spans hadded)
    intro value hvalue
    rcases hvalue with hbase | hbasis
    · exact Set.mem_insert_of_mem _ (Set.mem_union_left _ hbase)
    · by_cases hequal : value = removed
      · subst value
        exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_union_right _ ⟨hbasis, by
          simpa only [Set.mem_singleton_iff] using hequal⟩)
  have hremovedClosure : removed ∈ witness.smClosure embedding
      (Set.insert added (base ∪ smaller)) :=
    witness.smClosure_exchange embedding (base ∪ smaller) added removed
      haddedClosure hminimal
  refine {
    carrier := replacement
    independent := hreplacementIndependent
    subset := Set.insert_subset hadded (Set.sdiff_subset.trans basis.subset)
    spans := ?_
  }
  intro element helement
  have horiginal := basis.spans helement
  rw [← witness.smClosure_idempotent embedding (base ∪ replacement)]
  apply witness.smClosure_mono embedding ?_ horiginal
  intro value hvalue
  rcases hvalue with hbase | hbasis
  · exact witness.subset_smClosure embedding (base ∪ replacement)
      (Set.mem_union_left _ hbase)
  · by_cases hequal : value = removed
    · subst value
      apply witness.smClosure_mono embedding ?_ hremovedClosure
      intro point hpoint
      rcases hpoint with rfl | hpoint
      · exact Set.mem_union_right _ (Set.mem_insert _ _)
      · rcases hpoint with hbase | hsmaller
        · exact Set.mem_union_left _ hbase
        · exact Set.mem_union_right _ (Set.mem_insert_of_mem _ hsmaller)
    · exact witness.subset_smClosure embedding (base ∪ replacement)
        (Set.mem_union_right _ (Set.mem_insert_of_mem _ ⟨hbasis, by
          simpa only [Set.mem_singleton_iff] using hequal⟩))

private theorem finite_independent_ncard_le_of_subset_smClosure
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    {base independentSet support : Set (witness.Point target embedding)}
    (hindependent : witness.SMIndependent embedding base independentSet)
    (hfiniteIndependent : independentSet.Finite) (hfiniteSupport : support.Finite)
    (hspan : independentSet ⊆ witness.smClosure embedding (base ∪ support)) :
    independentSet.ncard ≤ support.ncard := by
  classical
  induction independentSet, hfiniteIndependent using Set.Finite.induction_on generalizing base support with
  | empty => simp only [Set.ncard_empty, Nat.zero_le]
  | @insert element independentSet helement hfiniteSet inductionHypothesis =>
      have helementNotBase : element ∉ witness.smClosure embedding base := by
        intro helementClosure
        apply hindependent element (Set.mem_insert element independentSet)
        apply witness.smClosure_mono embedding Set.subset_union_left helementClosure
      let candidates : Set (Set (witness.Point target embedding)) :=
        {candidate | candidate ⊆ support ∧
          element ∈ witness.smClosure embedding (base ∪ candidate)}
      have hcandidatesFinite : candidates.Finite := by
        apply hfiniteSupport.powerset.subset
        intro candidate hcandidate
        exact hcandidate.1
      have hcandidatesNonempty : candidates.Nonempty := by
        exact ⟨support, Set.Subset.rfl, hspan (Set.mem_insert element independentSet)⟩
      obtain ⟨minimalSupport, hminimalSupport⟩ :=
        hcandidatesFinite.exists_minimal hcandidatesNonempty
      have hminimalSupportSpec : minimalSupport ⊆ support ∧
          element ∈ witness.smClosure embedding (base ∪ minimalSupport) :=
        hminimalSupport.1
      have hminimalSupportNonempty : minimalSupport.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty.mp hempty, Set.union_empty] at hminimalSupportSpec
        exact helementNotBase hminimalSupportSpec.2
      obtain ⟨removed, hremovedMinimal⟩ := hminimalSupportNonempty
      have helementNotSmaller : element ∉ witness.smClosure embedding
          (base ∪ (minimalSupport \ {removed})) := by
        intro helementSmaller
        have hsmallerCandidate : minimalSupport \ {removed} ∈ candidates :=
          ⟨Set.sdiff_subset.trans hminimalSupportSpec.1, helementSmaller⟩
        have hreverse : minimalSupport ⊆ minimalSupport \ {removed} :=
          hminimalSupport.2 hsmallerCandidate Set.sdiff_subset
        exact (hreverse hremovedMinimal).2 rfl
      have helementWithRemoved : element ∈ witness.smClosure embedding
          (Set.insert removed (base ∪ (minimalSupport \ {removed}))) := by
        apply witness.smClosure_mono embedding ?_ hminimalSupportSpec.2
        intro value hvalue
        rcases hvalue with hbase | hminimal
        · exact Set.mem_insert_of_mem _ (Set.mem_union_left _ hbase)
        · by_cases hequal : value = removed
          · subst value
            exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (Set.mem_union_right _ ⟨hminimal, by
              simpa only [Set.mem_singleton_iff] using hequal⟩)
      have hremovedClosure : removed ∈ witness.smClosure embedding
          (Set.insert element (base ∪ (minimalSupport \ {removed}))) :=
        witness.smClosure_exchange embedding (base ∪ (minimalSupport \ {removed}))
          element removed helementWithRemoved helementNotSmaller
      let smallerSupport := support \ {removed}
      let enlargedBase := base ∪ {element}
      have hremainingIndependent :
          witness.SMIndependent embedding enlargedBase independentSet := by
        intro candidate hcandidate hcandidateClosure
        apply hindependent candidate (Set.mem_insert_of_mem element hcandidate)
        apply witness.smClosure_mono embedding ?_ hcandidateClosure
        intro value hvalue
        rcases hvalue with hbaseOrElement | hrest
        · rcases hbaseOrElement with hbase | helementValue
          · exact Set.mem_union_left _ hbase
          · have hvalueElement : value = element := by
              simpa only [Set.mem_singleton_iff] using helementValue
            subst value
            exact Set.mem_union_right _ ⟨Set.mem_insert _ _, by
              intro hequal
              subst candidate
              exact helement hcandidate⟩
        · exact Set.mem_union_right _ ⟨Set.mem_insert_of_mem _ hrest.1, hrest.2⟩
      have hremainingSpan : independentSet ⊆
          witness.smClosure embedding (enlargedBase ∪ smallerSupport) := by
        intro candidate hcandidate
        rw [← witness.smClosure_idempotent embedding (enlargedBase ∪ smallerSupport)]
        apply witness.smClosure_mono embedding ?_
          (hspan (Set.mem_insert_of_mem element hcandidate))
        intro value hvalue
        rcases hvalue with hbase | hsupport
        · exact witness.subset_smClosure embedding (enlargedBase ∪ smallerSupport)
            (Set.mem_union_left _ (Set.mem_union_left _ hbase))
        · by_cases hequal : value = removed
          · subst value
            apply witness.smClosure_mono embedding ?_ hremovedClosure
            intro point hpoint
            rcases hpoint with rfl | hpoint
            · exact Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_singleton _))
            · rcases hpoint with hbase | hminimal
              · exact Set.mem_union_left _ (Set.mem_union_left _ hbase)
              · exact Set.mem_union_right _
                  ⟨hminimalSupportSpec.1 hminimal.1, hminimal.2⟩
          · exact witness.subset_smClosure embedding (enlargedBase ∪ smallerSupport)
              (Set.mem_union_right _ ⟨hsupport, by
                simpa only [Set.mem_singleton_iff] using hequal⟩)
      have hremainingCard := inductionHypothesis hremainingIndependent
        hfiniteSupport.sdiff hremainingSpan
      rw [Set.ncard_insert_of_notMem helement hfiniteSet,
        ← Set.ncard_sdiff_singleton_add_one (hminimalSupportSpec.1 hremovedMinimal)
          hfiniteSupport]
      exact Nat.add_le_add_right hremainingCard 1

noncomputable def StronglyMinimalWitness.SMBasis.injection
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} {embedding : witness.base ↪ₑ[L] target}
    {base set : Set (witness.Point target embedding)}
    (source targetBasis : witness.SMBasis embedding base set) :
    source.carrier ↪ targetBasis.carrier := by
  classical
  have existsSupport (element : source.carrier) :
      ∃ support : Finset targetBasis.carrier,
        element.1 ∈ witness.smClosure embedding
          (base ∪ (Subtype.val '' (support : Set targetBasis.carrier))) := by
    have helementClosure := targetBasis.spans (source.subset element.2)
    obtain ⟨finiteSet, hfiniteSet, hfiniteSubset, hfiniteClosure⟩ :=
      (witness.smClosure_finiteCharacter embedding (base ∪ targetBasis.carrier) element.1).mp
        helementClosure
    let outsideBase := finiteSet \ base
    have houtsideFinite : outsideBase.Finite := hfiniteSet.sdiff
    let support : Finset targetBasis.carrier :=
      houtsideFinite.toFinset.subtype (· ∈ targetBasis.carrier)
    refine ⟨support, ?_⟩
    apply witness.smClosure_mono embedding ?_ hfiniteClosure
    intro point hpoint
    by_cases hpointBase : point ∈ base
    · exact Set.mem_union_left _ hpointBase
    · have hpointTarget : point ∈ targetBasis.carrier :=
        (hfiniteSubset hpoint).resolve_left hpointBase
      have hpointSupport : (⟨point, hpointTarget⟩ : targetBasis.carrier) ∈ support := by
        simp only [support, Finset.mem_subtype, Set.Finite.mem_toFinset]
        exact ⟨hpoint, hpointBase⟩
      exact Set.mem_union_right _ ⟨⟨point, hpointTarget⟩, hpointSupport, rfl⟩
  let supports : source.carrier → Finset targetBasis.carrier := fun element =>
    Classical.choose (existsSupport element)
  have supports_span (element : source.carrier) : element.1 ∈
      witness.smClosure embedding
        (base ∪ (Subtype.val '' (supports element : Set targetBasis.carrier))) :=
    Classical.choose_spec (existsSupport element)
  have hallCondition : ∀ selected : Finset source.carrier,
      selected.card ≤ (selected.biUnion supports).card := by
    intro selected
    let selectedPoints : Set (witness.Point target embedding) :=
      Subtype.val '' (selected : Set source.carrier)
    let supportPoints : Set (witness.Point target embedding) :=
      Subtype.val '' ((selected.biUnion supports : Finset targetBasis.carrier) :
        Set targetBasis.carrier)
    have hselectedFinite : selectedPoints.Finite :=
      selected.finite_toSet.image Subtype.val
    have hsupportFinite : supportPoints.Finite :=
      (selected.biUnion supports).finite_toSet.image Subtype.val
    have hselectedIndependent : witness.SMIndependent embedding base selectedPoints := by
      apply source.independent.subset witness
      intro point hpoint
      rcases hpoint with ⟨element, _, rfl⟩
      exact element.2
    have hselectedSpan : selectedPoints ⊆
        witness.smClosure embedding (base ∪ supportPoints) := by
      intro point hpoint
      rcases hpoint with ⟨element, helementSelected, rfl⟩
      apply witness.smClosure_mono embedding ?_ (supports_span element)
      intro value hvalue
      rcases hvalue with hbase | ⟨supportElement, hsupportElement, rfl⟩
      · exact Set.mem_union_left _ hbase
      · apply Set.mem_union_right
        exact ⟨supportElement,
          Finset.mem_biUnion.mpr ⟨element, helementSelected, hsupportElement⟩, rfl⟩
    have hcardinality := finite_independent_ncard_le_of_subset_smClosure witness embedding
      hselectedIndependent hselectedFinite hsupportFinite hselectedSpan
    calc
      selected.card = selectedPoints.ncard := by
        dsimp only [selectedPoints]
        rw [Set.ncard_image_of_injective _ Subtype.val_injective,
          Set.ncard_coe_finset]
      _ ≤ supportPoints.ncard := hcardinality
      _ = (selected.biUnion supports).card := by
        dsimp only [supportPoints]
        rw [Set.ncard_image_of_injective _ Subtype.val_injective,
          Set.ncard_coe_finset]
  let matching := Classical.choose
    ((Finset.all_card_le_biUnion_card_iff_exists_injective supports).mp hallCondition)
  have hmatching := Classical.choose_spec
    ((Finset.all_card_le_biUnion_card_iff_exists_injective supports).mp hallCondition)
  exact ⟨matching, hmatching.1⟩

theorem StronglyMinimalWitness.SMBasis.cardinal_eq
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} {embedding : witness.base ↪ₑ[L] target}
    {base set : Set (witness.Point target embedding)}
    (first second : witness.SMBasis embedding base set) :
    #first.carrier = #second.carrier := by
  apply le_antisymm
  · exact Cardinal.mk_le_of_injective (first.injection witness second).injective
  · exact Cardinal.mk_le_of_injective (second.injection witness first).injective

instance StronglyMinimalWitness.pointInfinite (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target) :
    Infinite (witness.Point target embedding) := by
  let presentation := unaryFormulaPresentation witness.base witness.namedFormula
  let pointEmbedding := DefinableChain.formulaSolutionEmbedding embedding presentation.formula
    presentation.parameters
  letI : Infinite
      (FormulaSolution witness.base presentation.formula presentation.parameters) :=
    witness.stronglyMinimal.1
  exact Infinite.of_injective pointEmbedding pointEmbedding.injective

private def StronglyMinimalWitness.sentenceSolution (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding))
    (sentence : L[[(witness.parameterSet embedding elements)]][[Fin 1]].Sentence) : Set target :=
  {element | sentence ∈ typeOverOf (L := L) (witness.parameterSet embedding elements)
    (fun _ : Fin 1 => element)}

private theorem StronglyMinimalWitness.sentenceSolution_definable
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding))
    (sentence : L[[(witness.parameterSet embedding elements)]][[Fin 1]].Sentence) :
    (witness.parameterSet embedding elements).Definable₁ L
      (witness.sentenceSolution embedding elements sentence) := by
  change (witness.parameterSet embedding elements).Definable L
    {values : Fin 1 → target | values 0 ∈ witness.sentenceSolution embedding elements sentence}
  refine ⟨Formula.equivSentence.symm sentence, ?_⟩
  ext values
  change sentence ∈ typeOverOf (L := L) (witness.parameterSet embedding elements)
      (fun _ : Fin 1 => values 0) ↔
    (Formula.equivSentence.symm sentence).Realize values
  unfold typeOverOf
  rw [Theory.CompleteType.mem_typeOf]
  have hvalues : (fun _ : Fin 1 => values 0) = values := by
    funext index
    exact congrArg values (Subsingleton.elim 0 index)
  rw [hvalues]

private def StronglyMinimalWitness.genericTheory (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding)) :
    L[[(witness.parameterSet embedding elements)]][[Fin 1]].Theory :=
  {sentence | {point : witness.Point target embedding |
    point.1 ∉ witness.sentenceSolution embedding elements sentence}.Finite}

private theorem StronglyMinimalWitness.genericTheory_decides
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding))
    (sentence : L[[(witness.parameterSet embedding elements)]][[Fin 1]].Sentence) :
    sentence ∈ witness.genericTheory embedding elements ∨
      sentence.not ∈ witness.genericTheory embedding elements := by
  let solution := witness.sentenceSolution embedding elements sentence
  have hdefinable := witness.sentenceSolution_definable embedding elements sentence
  rcases witness.definable_dichotomy embedding (witness.parameterSet embedding elements)
      solution hdefinable with hfinite | hcofinite
  · right
    change {point : witness.Point target embedding |
      point.1 ∉ witness.sentenceSolution embedding elements sentence.not}.Finite
    have hequality : {point : witness.Point target embedding |
        point.1 ∉ witness.sentenceSolution embedding elements sentence.not} =
        {point : witness.Point target embedding |
          point.1 ∈ witness.sentenceSolution embedding elements sentence} := by
      ext point
      simp only [Set.mem_setOf_eq, StronglyMinimalWitness.sentenceSolution,
        Theory.CompleteType.not_mem_iff]
      tauto
    rw [hequality]
    exact hfinite
  · exact Or.inl hcofinite

private theorem StronglyMinimalWitness.genericTheory_isSatisfiable
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding)) :
    (witness.genericTheory embedding elements).IsSatisfiable := by
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro finiteTheory hfiniteTheory
  let forbidden : Set (witness.Point target embedding) :=
    ⋃ sentence ∈ (finiteTheory : Set
      L[[(witness.parameterSet embedding elements)]][[Fin 1]].Sentence),
      {point : witness.Point target embedding |
        point.1 ∉ witness.sentenceSolution embedding elements sentence}
  have hforbiddenFinite : forbidden.Finite := by
    apply finiteTheory.finite_toSet.biUnion
    intro sentence hsentence
    exact hfiniteTheory hsentence
  obtain ⟨point, hpoint⟩ := hforbiddenFinite.infinite_compl.nonempty
  letI : (constantsOn (witness.parameterSet embedding elements)).Structure target :=
    constantsOn.structure Subtype.val
  letI : (constantsOn (Fin 1)).Structure target :=
    constantsOn.structure (fun _ : Fin 1 => point.1)
  have hmodel : target ⊨ (finiteTheory :
      L[[(witness.parameterSet embedding elements)]][[Fin 1]].Theory) := by
    refine ⟨fun sentence hsentence => ?_⟩
    have hgood : point.1 ∈ witness.sentenceSolution embedding elements sentence := by
      by_contra hbad
      exact hpoint (Set.mem_iUnion_of_mem sentence
        (Set.mem_iUnion_of_mem hsentence hbad))
    have hformula : (Formula.equivSentence.symm sentence).Realize
        (fun _ : Fin 1 => point.1) := by
      change sentence ∈ (TheoryOver (L := L)
        (witness.parameterSet embedding elements)).typeOf
          (fun _ : Fin 1 => point.1) at hgood
      exact Theory.CompleteType.mem_typeOf.mp hgood
    exact (Formula.realize_equivSentence_symm
      (L := L[[(witness.parameterSet embedding elements)]]) target sentence
      (fun _ : Fin 1 => point.1)).mp hformula
  exact ⟨hmodel.bundled⟩

noncomputable def StronglyMinimalWitness.genericType
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding)) :
    TypeOver (L := L) (witness.parameterSet embedding elements) (Fin 1) where
  toTheory := witness.genericTheory embedding elements
  subset' := by
    intro sentence hsentence
    change {point : witness.Point target embedding |
      point.1 ∉ witness.sentenceSolution embedding elements sentence}.Finite
    rw [show {point : witness.Point target embedding |
        point.1 ∉ witness.sentenceSolution embedding elements sentence} = ∅ by
      ext point
      constructor
      · intro hpoint
        exact False.elim (hpoint ((typeOverOf (L := L)
          (witness.parameterSet embedding elements)
          (fun _ : Fin 1 => point.1)).subset hsentence))
      · intro hpoint
        exact False.elim hpoint]
    exact Set.finite_empty
  isMaximal' := ⟨witness.genericTheory_isSatisfiable embedding elements,
    witness.genericTheory_decides embedding elements⟩

def StronglyMinimalWitness.SMNonalgebraic
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding))
    (type : TypeOver (L := L) (witness.parameterSet embedding elements) (Fin 1)) : Prop :=
  ∀ sentence ∈ type,
    {point : witness.Point target embedding |
      point.1 ∈ witness.sentenceSolution embedding elements sentence}.Infinite

theorem StronglyMinimalWitness.genericType_nonAlgebraic
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding)) :
    witness.SMNonalgebraic embedding elements (witness.genericType embedding elements) := by
  intro sentence hsentence
  have hcomplement : {point : witness.Point target embedding |
      point.1 ∉ witness.sentenceSolution embedding elements sentence}.Finite :=
    hsentence
  have hinfinite := hcomplement.infinite_compl
  have hequality : {point : witness.Point target embedding |
      point.1 ∉ witness.sentenceSolution embedding elements sentence}ᶜ =
      {point : witness.Point target embedding |
        point.1 ∈ witness.sentenceSolution embedding elements sentence} := by
    ext point
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not]
  rw [hequality] at hinfinite
  exact hinfinite

theorem StronglyMinimalWitness.eq_genericType_of_nonAlgebraic
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding))
    (type : TypeOver (L := L) (witness.parameterSet embedding elements) (Fin 1))
    (hnonalgebraic : witness.SMNonalgebraic embedding elements type) :
    type = witness.genericType embedding elements := by
  apply SetLike.ext
  intro sentence
  constructor
  · intro hsentence
    rcases witness.genericTheory_decides embedding elements sentence with hgeneric | hnotGeneric
    · exact hgeneric
    · have hinfinite := hnonalgebraic sentence hsentence
      have hfinite : {point : witness.Point target embedding |
          point.1 ∈ witness.sentenceSolution embedding elements sentence}.Finite := by
        have hnotFinite : {point : witness.Point target embedding |
          point.1 ∉ witness.sentenceSolution embedding elements sentence.not}.Finite :=
          hnotGeneric
        have hequality : {point : witness.Point target embedding |
            point.1 ∉ witness.sentenceSolution embedding elements sentence.not} =
            {point : witness.Point target embedding |
              point.1 ∈ witness.sentenceSolution embedding elements sentence} := by
          ext point
          simp only [Set.mem_setOf_eq, StronglyMinimalWitness.sentenceSolution,
            Theory.CompleteType.not_mem_iff]
          tauto
        rw [hequality] at hnotFinite
        exact hnotFinite
      exact False.elim (hinfinite.not_finite hfinite)
  · intro hgeneric
    by_contra hnotType
    have hnotSentence : sentence.not ∈ type := (type.not_mem_iff sentence).mpr hnotType
    have hinfinite := hnonalgebraic sentence.not hnotSentence
    have hfinite : {point : witness.Point target embedding |
        point.1 ∈ witness.sentenceSolution embedding elements sentence.not}.Finite := by
      have hgenericFinite : {point : witness.Point target embedding |
          point.1 ∉ witness.sentenceSolution embedding elements sentence}.Finite :=
        hgeneric
      have hequality : {point : witness.Point target embedding |
          point.1 ∉ witness.sentenceSolution embedding elements sentence} =
          {point : witness.Point target embedding |
            point.1 ∈ witness.sentenceSolution embedding elements sentence.not} := by
        ext point
        simp only [Set.mem_setOf_eq, StronglyMinimalWitness.sentenceSolution,
          Theory.CompleteType.not_mem_iff]
      rw [hequality] at hgenericFinite
      exact hgenericFinite
    exact hinfinite.not_finite hfinite

theorem StronglyMinimalWitness.typeOf_eq_genericType_of_not_mem_smClosure
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0, 0, 0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding))
    (point : witness.Point target embedding)
    (hpoint : point ∉ witness.smClosure embedding elements) :
    typeOverOf (L := L) (witness.parameterSet embedding elements)
        (fun _ : Fin 1 => point.1) =
      witness.genericType embedding elements := by
  apply witness.eq_genericType_of_nonAlgebraic embedding elements
  intro sentence hsentence
  by_contra hnotInfinite
  have hpointSetFinite : {candidate : witness.Point target embedding |
      candidate.1 ∈ witness.sentenceSolution embedding elements sentence}.Finite :=
    Set.not_infinite.mp hnotInfinite
  let solution := witness.domainSet target embedding ∩
    witness.sentenceSolution embedding elements sentence
  have hsolutionFinite : solution.Finite := by
    have himageFinite := hpointSetFinite.image
      (fun candidate : witness.Point target embedding => candidate.1)
    apply himageFinite.subset
    intro element helement
    exact ⟨⟨element, helement.1⟩, helement.2, rfl⟩
  have hsolutionDefinable : (witness.parameterSet embedding elements).Definable₁ L solution := by
    have h := (witness.domainSet_definable embedding (witness.parameterSet embedding elements)
      Set.subset_union_left).inter
      (witness.sentenceSolution_definable embedding elements sentence)
    unfold Set.Definable₁
    convert h using 1
    all_goals
      ext x
      simp [solution, Set.mem_inter_iff]
  apply hpoint
  exact ⟨solution, hsolutionDefinable, hsolutionFinite, ⟨point.2, hsentence⟩⟩


theorem elementaryEmbedding_range_algebraicallyClosed
    {source target : Theory.ModelType.{0, 0, 0} T}
    (embedding : source ↪ₑ[L] target) (element : target)
    (halgebraic : IsAlgebraicOver target (Set.range embedding) element) :
    ∃ preimage, embedding preimage = element := by
  classical
  obtain ⟨solution, hdefinable, hfinite, helement⟩ := halgebraic
  obtain ⟨support, hsupport, hsupportDefinable⟩ :=
    Set.definable_iff_finitely_definable.mp hdefinable
  let Support := ↥(support : Set target)
  let sourceParameter (parameter : Support) : source :=
    Classical.choose (hsupport parameter.2)
  have sourceParameter_spec (parameter : Support) :
      embedding (sourceParameter parameter) = parameter.1 :=
    Classical.choose_spec (hsupport parameter.2)
  change (support : Set target).Definable L
    {values : Fin 1 → target | values 0 ∈ solution} at hsupportDefinable
  obtain ⟨supportFormula, hsupportFormula⟩ :=
    Set.definable_iff_exists_formula_sum.mp hsupportDefinable
  let supportEquiv := Fintype.equivFin Support
  let formula : L.Formula (Fin 1 ⊕ Fin (Fintype.card Support)) :=
    supportFormula.relabel
      (Sum.elim (fun parameter => Sum.inr (supportEquiv parameter))
        (fun freeVariable => Sum.inl freeVariable))
  let parameters : Fin (Fintype.card Support) → source :=
    sourceParameter ∘ supportEquiv.symm
  have formula_semantics (candidate : target) :
      formula.Realize
          (Sum.elim (fun _ : Fin 1 => candidate) (embedding ∘ parameters)) ↔
        candidate ∈ solution := by
    dsimp only [formula]
    rw [Formula.realize_relabel]
    have hvalues :
        Sum.elim (fun _ : Fin 1 => candidate) (embedding ∘ parameters) ∘
            Sum.elim (fun parameter => Sum.inr (supportEquiv parameter))
              (fun freeVariable => Sum.inl freeVariable) =
          Sum.elim (Subtype.val : Support → target) (fun _ : Fin 1 => candidate) := by
      funext index
      rcases index with index | index
      · change embedding (sourceParameter (supportEquiv.symm (supportEquiv index))) = index.1
        rw [supportEquiv.symm_apply_apply, sourceParameter_spec]
      · rfl
    rw [hvalues]
    exact (Set.ext_iff.mp hsupportFormula (fun _ : Fin 1 => candidate)).symm
  have htargetFinite : Finite
      (FormulaSolution target formula (embedding ∘ parameters)) := by
    let injection : FormulaSolution target formula (embedding ∘ parameters) ↪ solution := {
      toFun := fun candidate => ⟨candidate.1, (formula_semantics candidate.1).mp candidate.2⟩
      inj' := by
        intro first second hequal
        apply Subtype.ext
        exact congrArg (fun output : solution => output.1) hequal
    }
    haveI : Finite solution := Set.finite_coe_iff.mpr hfinite
    exact Finite.of_injective injection injection.injective
  let solutionEmbedding :=
    DefinableChain.formulaSolutionEmbedding embedding formula parameters
  have hsourceFinite : Finite (FormulaSolution source formula parameters) :=
    Finite.of_injective solutionEmbedding solutionEmbedding.injective
  letI : Finite (FormulaSolution source formula parameters) := hsourceFinite
  obtain ⟨sourceSolution, hsourceSolution⟩ :=
    formulaSolutionEmbedding_surjective_of_finite embedding formula parameters
      ⟨element, (formula_semantics element).mpr helement⟩
  exact ⟨sourceSolution.1, congrArg Subtype.val hsourceSolution⟩

theorem exists_vaughtianPair_of_countable_solution
    (hL : L.card ≤ ℵ₀) (model : Theory.ModelType.{0, 0, 0} T)
    (hmodel : ℵ₀ < #model) (arity : ℕ)
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → model)
    (hinfinite : Infinite (FormulaSolution model formula parameters))
    (hsolutions : (solutionSet model arity formula parameters).Countable) :
    Nonempty (Vaughtian.VaughtianPair T) := by
  let seed := definableSeed model arity formula parameters
  let existence := exists_elementarySubstructure_card_eq
    (L := L) (M := model) seed (ℵ₀ : Cardinal.{0}) le_rfl
    (by simpa only [Cardinal.lift_id] using
      (definableSeed_countable model arity formula parameters hsolutions).le_aleph0)
    (by simpa only [Cardinal.lift_id] using hL)
    (by simpa only [Cardinal.lift_id] using hmodel.le)
  let submodel := Classical.choose existence
  have hseed : seed ⊆ submodel := (Classical.choose_spec existence).1
  have hsubmodelCard : #submodel = ℵ₀ := by
    simpa only [submodel, Cardinal.lift_id] using (Classical.choose_spec existence).2
  let small : Theory.ModelType.{0, 0, 0} T := submodel.toModel T
  let embedding : small ↪ₑ[L] model := submodel.subtype
  let smallParameters : Fin arity → small := fun index =>
    ⟨parameters index, hseed (Set.mem_union_left _ (Set.mem_range_self index))⟩
  have hparameters : embedding ∘ smallParameters = parameters := rfl
  have hproper : ¬Function.Surjective embedding := by
    intro hsurjective
    have hequiv : #small = #model := Cardinal.mk_congr
      (Equiv.ofBijective embedding ⟨embedding.injective, hsurjective⟩)
    have hsmallCard : #small = ℵ₀ := hsubmodelCard
    have : #model = ℵ₀ := hequiv.symm.trans hsmallCard
    rw [this] at hmodel
    exact (lt_irrefl ℵ₀) hmodel
  have hsmallInfinite : Infinite (FormulaSolution small formula smallParameters) := by
    let liftSolution : FormulaSolution model formula parameters →
        FormulaSolution small formula smallParameters := fun solution =>
      ⟨⟨solution.1, hseed (Set.mem_union_right _ solution.2)⟩, by
        apply (embedding.map_formula formula
          (Sum.elim (fun _ : Fin 1 =>
            (⟨solution.1, hseed (Set.mem_union_right _ solution.2)⟩ : small))
            smallParameters)).mp
        have hvalues : embedding ∘
            Sum.elim (fun _ : Fin 1 =>
              (⟨solution.1, hseed (Set.mem_union_right _ solution.2)⟩ : small))
              smallParameters =
            Sum.elim (fun _ : Fin 1 => solution.1) parameters := by
          funext index
          cases index <;> rfl
        rw [hvalues]
        exact solution.2⟩
    have hinjective : Function.Injective liftSolution := by
      intro first second hequal
      apply Subtype.ext
      exact congrArg (fun solution : FormulaSolution small formula smallParameters =>
        solution.1.1) hequal
    exact Infinite.of_injective liftSolution hinjective
  refine ⟨{
    small := small
    large := model
    embedding := embedding
    proper := hproper
    arity := arity
    formula := formula
    parameters := smallParameters
    infinite := hsmallInfinite
    noNewSolutions := ?_
  }⟩
  intro element hrealize
  have hrealizeOriginal : formula.Realize
      (Sum.elim (fun _ : Fin 1 => element) parameters) := by
    simpa only [hparameters] using hrealize
  let solution : solutionSet model arity formula parameters := ⟨element, hrealizeOriginal⟩
  exact ⟨⟨element, hseed (Set.mem_union_right _ solution.2)⟩, rfl⟩

theorem HasNoVaughtianPair.not_countable_infinite_solution
    (hnoPair : Vaughtian.HasNoVaughtianPair T)
    (hL : L.card ≤ ℵ₀) (model : Theory.ModelType.{0, 0, 0} T)
    (hmodel : ℵ₀ < #model) (arity : ℕ)
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → model)
    (hinfinite : Infinite (FormulaSolution model formula parameters)) :
    ¬(solutionSet model arity formula parameters).Countable := by
  intro hcountable
  exact hnoPair (exists_vaughtianPair_of_countable_solution hL model hmodel arity formula
    parameters hinfinite hcountable)

theorem HasNoVaughtianPair.solution_uncountable
    (hnoPair : Vaughtian.HasNoVaughtianPair T)
    (hL : L.card ≤ ℵ₀) (model : Theory.ModelType.{0, 0, 0} T)
    (hmodel : ℵ₀ < #model) (arity : ℕ)
    (formula : L.Formula (Fin 1 ⊕ Fin arity)) (parameters : Fin arity → model)
    (hinfinite : Infinite (FormulaSolution model formula parameters)) :
    ℵ₁ ≤ #(FormulaSolution model formula parameters) := by
  apply Cardinal.aleph_one_le_iff.mpr
  by_contra hnot
  have hcountable : #(FormulaSolution model formula parameters) ≤ ℵ₀ := le_of_not_gt hnot
  apply HasNoVaughtianPair.not_countable_infinite_solution hnoPair hL model hmodel arity formula
    parameters hinfinite
  rw [← Cardinal.le_aleph0_iff_set_countable]
  calc
    #(solutionSet model arity formula parameters) =
        #(FormulaSolution model formula parameters) :=
      Cardinal.mk_congr (solutionSetEquiv model arity formula parameters).symm
    _ ≤ ℵ₀ := hcountable

end StronglyMinimal

end

end Submission.ModelTheory
namespace Submission.ModelTheory
open FirstOrder FirstOrder.Language
noncomputable section
variable {K : Language.{0, 0}} {M : Type} [K.Structure M] [Nonempty M]

private def sentenceAtLeast (solutionCount : ℕ) (sentence : K[[Fin 1]].Sentence) : K.Sentence :=
  (DefinableChain.atLeastSolutionsFormula (solutionCount := solutionCount)
    ((Formula.equivSentence.symm sentence).relabel (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 0))).exClosure

private theorem realize_sentenceAtLeast (solutionCount : ℕ)
    (sentence : K[[Fin 1]].Sentence) :
    M ⊨ sentenceAtLeast solutionCount sentence ↔
      ∃ solutions : Fin solutionCount → M, Function.Injective solutions ∧
        ∀ solution, sentence ∈ (K.completeTheory M).typeOf
          (fun _ : Fin 1 => solutions solution) := by
  let formula := (Formula.equivSentence.symm sentence).relabel
    (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 0)
  have hexClosure : M ⊨
      (DefinableChain.atLeastSolutionsFormula (solutionCount := solutionCount) formula).exClosure ↔
      (DefinableChain.atLeastSolutionsFormula (solutionCount := solutionCount) formula).Realize
        (default : Fin 0 → M) := by
    rw [Formula.realize_exClosure]
    constructor
    · rintro ⟨values, hvalues⟩
      exact (BoundedFormula.realize_restrictFreeVar
        (φ := DefinableChain.atLeastSolutionsFormula (solutionCount := solutionCount) formula)
        (f := id) (v := values) (default : Fin 0 → M)
        (fun parameter => Fin.elim0 parameter.1)).mp hvalues
    · intro hvalues
      refine ⟨fun parameter => Fin.elim0 parameter.1, ?_⟩
      apply (BoundedFormula.realize_restrictFreeVar
        (φ := DefinableChain.atLeastSolutionsFormula (solutionCount := solutionCount) formula)
        (f := id) (v := fun parameter => Fin.elim0 parameter.1)
        (default : Fin 0 → M) (fun parameter => Fin.elim0 parameter.1)).mpr
      exact hvalues
  rw [sentenceAtLeast, hexClosure,
    DefinableChain.realize_atLeastSolutionsFormula]
  constructor
  · rintro ⟨solutions, hinjective, hsolutions⟩
    refine ⟨solutions, hinjective, fun solution => ?_⟩
    rw [Theory.CompleteType.mem_typeOf]
    have hsolution := (Formula.realize_relabel).mp (hsolutions solution)
    convert hsolution using 1
    funext index
    rfl
  · rintro ⟨solutions, hinjective, hsolutions⟩
    refine ⟨solutions, hinjective, fun solution => ?_⟩
    apply (Formula.realize_relabel).mpr
    have hsolution := Theory.CompleteType.mem_typeOf.mp (hsolutions solution)
    convert hsolution using 1
    funext index
    rfl

variable {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nonempty M]

private def ambientSentenceSolution (A : Set M)
    (sentence : L[[A]][[Fin 1]].Sentence) : Set M :=
  {element | sentence ∈ typeOverOf (L := L) A (fun _ : Fin 1 => element)}

private def modelSentenceSolution (A : Set M)
    (model : Theory.ModelType.{0, 0, 0} (TheoryOver (L := L) A))
    (sentence : L[[A]][[Fin 1]].Sentence) : Set model :=
  {element | sentence ∈ (TheoryOver (L := L) A).typeOf (fun _ : Fin 1 => element)}

private theorem modelSentenceSolution_finite_of_ambient_finite
    (A : Set M) (model : Theory.ModelType.{0, 0, 0} (TheoryOver (L := L) A))
    (sentence : L[[A]][[Fin 1]].Sentence)
    (hfinite : (ambientSentenceSolution A sentence).Finite) :
    (modelSentenceSolution A model sentence).Finite := by
  by_contra hnotFinite
  have hinfinite : (modelSentenceSolution A model sentence).Infinite :=
    Set.not_finite.mp hnotFinite
  let solutionCount := (ambientSentenceSolution A sentence).ncard + 1
  obtain ⟨selected, hselectedSubset, hselectedCard⟩ :=
    hinfinite.exists_subset_card_eq solutionCount
  let selectedEquiv : Fin solutionCount ≃ selected :=
    (selected.equivFinOfCardEq hselectedCard).symm
  let solutions : Fin solutionCount → model := fun index => (selectedEquiv index).1
  have hsolutionsInjective : Function.Injective solutions := by
    intro first second hequal
    apply selectedEquiv.injective
    apply Subtype.ext
    exact hequal
  have hsolutionsRealize (index : Fin solutionCount) :
      sentence ∈ (TheoryOver (L := L) A).typeOf
        (fun _ : Fin 1 => solutions index) :=
    hselectedSubset (selectedEquiv index).2
  have hmodelAtLeast : model ⊨ sentenceAtLeast solutionCount sentence :=
    (realize_sentenceAtLeast solutionCount sentence).mpr
      ⟨solutions, hsolutionsInjective, hsolutionsRealize⟩
  have hambientAtLeast : M ⊨ sentenceAtLeast solutionCount sentence :=
    (theoryOver_realize_iff A model (sentenceAtLeast solutionCount sentence)).mp hmodelAtLeast
  obtain ⟨ambientSolutions, hambientInjective, hambientRealize⟩ :=
    (realize_sentenceAtLeast solutionCount sentence).mp hambientAtLeast
  let ambientInjection : Fin solutionCount ↪ ambientSentenceSolution A sentence := {
    toFun := fun index => ⟨ambientSolutions index, hambientRealize index⟩
    inj' := fun _ _ hequal => hambientInjective (congrArg Subtype.val hequal)
  }
  letI : Fintype (ambientSentenceSolution A sentence) := hfinite.fintype
  have hcard := Fintype.card_le_of_injective ambientInjection ambientInjection.injective
  have himpossible : solutionCount ≤ (ambientSentenceSolution A sentence).ncard := by
    simpa only [Fintype.card_fin, Set.fintypeCard_eq_ncard] using hcard
  exact (Nat.not_succ_le_self _ himpossible)

variable {N : Type} [L.Structure N] [Nonempty N]

private theorem ParameterEquiv.ambientSentenceSolution_finite
    {A : Set M} {B : Set N} (equiv : ParameterEquiv (L := L) A B)
    (sentence : L[[A]][[Fin 1]].Sentence)
    (hfinite : (ambientSentenceSolution A sentence).Finite) :
    (ambientSentenceSolution B (equiv.formulaEquiv (Fin 1) sentence)).Finite := by
  let targetModel : Theory.ModelType.{0, 0, 0} (TheoryOver (L := L) B) :=
    (inferInstance : N ⊨ TheoryOver (L := L) B).bundled
  let relabeledModel := equiv.comapModel targetModel
  have hrelabeledFinite := modelSentenceSolution_finite_of_ambient_finite A relabeledModel
    sentence hfinite
  have hequality : ambientSentenceSolution B (equiv.formulaEquiv (Fin 1) sentence) =
      modelSentenceSolution A relabeledModel sentence := by
    ext element
    have htype := equiv.typeEquiv_typeOf_comapModel targetModel
      (show Fin 1 → targetModel from fun _ : Fin 1 => element)
    calc
      equiv.formulaEquiv (Fin 1) sentence ∈
          typeOverOf (L := L) B (fun _ : Fin 1 => element) ↔
        equiv.formulaEquiv (Fin 1) sentence ∈
          (TheoryOver (L := L) B).typeOf
            (show Fin 1 → targetModel from fun _ : Fin 1 => element) := Iff.rfl
      _ ↔ equiv.formulaEquiv (Fin 1) sentence ∈ equiv.typeEquiv (Fin 1)
          ((TheoryOver (L := L) A).typeOf
            (show Fin 1 → relabeledModel from fun _ : Fin 1 => element)) := by
        rw [htype]
      _ ↔ sentence ∈ (TheoryOver (L := L) A).typeOf
          (show Fin 1 → relabeledModel from fun _ : Fin 1 => element) :=
        equiv.mem_typeEquiv _ sentence
  rw [hequality]
  exact hrelabeledFinite

end
end Submission.ModelTheory

namespace Submission.ModelTheory
open Cardinal FirstOrder FirstOrder.Language
noncomputable section
variable {L : Language.{0,0}} {T : L.Theory}
namespace StronglyMinimal
open Lachlan Vaughtian

private def StronglyMinimalWitness.domainParameterFormula
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0,0,0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding)) :
    L[[(witness.parameterSet embedding elements)]].Formula (Fin 1) :=
  let presentation := unaryFormulaPresentation witness.base witness.namedFormula
  let relabel : Fin 1 ⊕ Fin presentation.arity →
      witness.parameterSet embedding elements ⊕ Fin 1 :=
    Sum.elim Sum.inr (fun index => Sum.inl
      ⟨embedding (presentation.parameters index),
        Set.mem_union_left _ ⟨presentation.parameters index, rfl⟩⟩)
  BoundedFormula.constantsVarsEquiv.symm (presentation.formula.relabel relabel)

private def StronglyMinimalWitness.domainParameterSentence
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0,0,0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding)) :
    L[[(witness.parameterSet embedding elements)]][[Fin 1]].Sentence :=
  Formula.equivSentence (witness.domainParameterFormula embedding elements)

private theorem StronglyMinimalWitness.mem_domainParameterSentence_iff
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0,0,0} T} (embedding : witness.base ↪ₑ[L] target)
    (elements : Set (witness.Point target embedding)) (element : target) :
    witness.domainParameterSentence embedding elements ∈
        typeOverOf (L := L) (witness.parameterSet embedding elements)
          (fun _ : Fin 1 => element) ↔
      element ∈ witness.domainSet target embedding := by
  unfold domainParameterSentence typeOverOf
  rw [Theory.CompleteType.mem_typeOf]
  simp only [Equiv.symm_apply_apply]
  let presentation := unaryFormulaPresentation witness.base witness.namedFormula
  let relabel : Fin 1 ⊕ Fin presentation.arity →
      witness.parameterSet embedding elements ⊕ Fin 1 :=
    Sum.elim Sum.inr (fun index => Sum.inl
      ⟨embedding (presentation.parameters index),
        Set.mem_union_left _ ⟨presentation.parameters index, rfl⟩⟩)
  let rawFormula := presentation.formula.relabel relabel
  change @BoundedFormula.Realize L[[(witness.parameterSet embedding elements)]] target
      (inferInstance : L[[(witness.parameterSet embedding elements)]].Structure target)
      (Fin 1) 0 (BoundedFormula.constantsVarsEquiv.symm rawFormula)
      (fun _ : Fin 1 => element) default ↔ element ∈ witness.domainSet target embedding
  rw [← @BoundedFormula.realize_constantsVarsEquiv L target _
    (witness.parameterSet embedding elements) (Fin 1) _ _ 0
    (BoundedFormula.constantsVarsEquiv.symm rawFormula)
    (fun _ : Fin 1 => element) default]
  rw [Equiv.apply_symm_apply]
  change rawFormula.Realize
      (Sum.elim (fun parameter : witness.parameterSet embedding elements => parameter.1)
        (fun _ : Fin 1 => element)) ↔ element ∈ witness.domainSet target embedding
  dsimp only [rawFormula]
  rw [Formula.realize_relabel]
  rw [witness.mem_domainSet_iff]
  have hvalues :
      Sum.elim (fun parameter : witness.parameterSet embedding elements => parameter.1)
          (fun _ : Fin 1 => element) ∘ relabel =
        Sum.elim (fun _ : Fin 1 => element) (embedding ∘ presentation.parameters) := by
    funext index
    rcases index with index | index
    · rfl
    · rfl
  rw [hvalues]

structure StronglyMinimalWitness.AlignedParameterEquiv
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    (sourceEmbedding : witness.base ↪ₑ[L] source)
    (targetEmbedding : witness.base ↪ₑ[L] target)
    (sourceElements : Set (witness.Point source sourceEmbedding))
    (targetElements : Set (witness.Point target targetEmbedding)) where
  toParameterEquiv : ParameterEquiv (L := L)
    (witness.parameterSet sourceEmbedding sourceElements)
    (witness.parameterSet targetEmbedding targetElements)
  map_base : ∀ element : witness.base,
    (toParameterEquiv.toEquiv
      ⟨sourceEmbedding element, Set.mem_union_left _ ⟨element, rfl⟩⟩ : target) =
      targetEmbedding element

private theorem StronglyMinimalWitness.mapped_domainParameterSentence_mem_iff
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    {sourceElements : Set (witness.Point source sourceEmbedding)}
    {targetElements : Set (witness.Point target targetEmbedding)}
    (equiv : witness.AlignedParameterEquiv sourceEmbedding targetEmbedding
      sourceElements targetElements) (element : target) :
    equiv.toParameterEquiv.formulaEquiv (Fin 1)
        (witness.domainParameterSentence sourceEmbedding sourceElements) ∈
        typeOverOf (L := L) (witness.parameterSet targetEmbedding targetElements)
          (fun _ : Fin 1 => element) ↔
      element ∈ witness.domainSet target targetEmbedding := by
  let targetModel : Theory.ModelType.{0, 0, 0}
      (TheoryOver (L := L) (witness.parameterSet targetEmbedding targetElements)) :=
    (inferInstance : target ⊨ TheoryOver (L := L)
      (witness.parameterSet targetEmbedding targetElements)).bundled
  let relabeledModel := equiv.toParameterEquiv.comapModel targetModel
  have htype := equiv.toParameterEquiv.typeEquiv_typeOf_comapModel targetModel
    (show Fin 1 → targetModel from fun _ : Fin 1 => element)
  have htransport :
      equiv.toParameterEquiv.formulaEquiv (Fin 1)
          (witness.domainParameterSentence sourceEmbedding sourceElements) ∈
          typeOverOf (L := L) (witness.parameterSet targetEmbedding targetElements)
            (fun _ : Fin 1 => element) ↔
        witness.domainParameterSentence sourceEmbedding sourceElements ∈
          (TheoryOver (L := L) (witness.parameterSet sourceEmbedding sourceElements)).typeOf
            (show Fin 1 → relabeledModel from fun _ : Fin 1 => element) := by
    calc
      _ ↔ equiv.toParameterEquiv.formulaEquiv (Fin 1)
          (witness.domainParameterSentence sourceEmbedding sourceElements) ∈
          (TheoryOver (L := L)
            (witness.parameterSet targetEmbedding targetElements)).typeOf
              (show Fin 1 → targetModel from fun _ : Fin 1 => element) := Iff.rfl
      _ ↔ equiv.toParameterEquiv.formulaEquiv (Fin 1)
          (witness.domainParameterSentence sourceEmbedding sourceElements) ∈
          equiv.toParameterEquiv.typeEquiv (Fin 1)
            ((TheoryOver (L := L)
              (witness.parameterSet sourceEmbedding sourceElements)).typeOf
                (show Fin 1 → relabeledModel from fun _ : Fin 1 => element)) := by
        rw [htype]
      _ ↔ _ := equiv.toParameterEquiv.mem_typeEquiv _ _
  rw [htransport]
  let sourceReduct : L.Structure relabeledModel :=
    (L.lhomWithConstants (witness.parameterSet sourceEmbedding sourceElements)).reduct
      relabeledModel
  letI : L.Structure relabeledModel := sourceReduct
  unfold StronglyMinimalWitness.domainParameterSentence
  rw [Theory.CompleteType.mem_typeOf]
  simp only [Equiv.symm_apply_apply]
  let presentation := unaryFormulaPresentation witness.base witness.namedFormula
  let sourceRelabel : Fin 1 ⊕ Fin presentation.arity →
      witness.parameterSet sourceEmbedding sourceElements ⊕ Fin 1 :=
    Sum.elim Sum.inr (fun index => Sum.inl
      ⟨sourceEmbedding (presentation.parameters index),
        Set.mem_union_left _ ⟨presentation.parameters index, rfl⟩⟩)
  let rawFormula := presentation.formula.relabel sourceRelabel
  change @BoundedFormula.Realize L[[(witness.parameterSet sourceEmbedding sourceElements)]]
      relabeledModel relabeledModel.struc (Fin 1)
      0 (BoundedFormula.constantsVarsEquiv.symm rawFormula)
      (fun _ : Fin 1 => (show relabeledModel from element)) default ↔
        element ∈ witness.domainSet target targetEmbedding
  rw [← @BoundedFormula.realize_constantsVarsEquiv L relabeledModel _
    (witness.parameterSet sourceEmbedding sourceElements) (Fin 1) _ _ 0
    (BoundedFormula.constantsVarsEquiv.symm rawFormula)
    (fun _ : Fin 1 => (show relabeledModel from element)) default]
  rw [Equiv.apply_symm_apply]
  change rawFormula.Realize
      (Sum.elim
        (fun parameter : witness.parameterSet sourceEmbedding sourceElements =>
          parameterValue (L := L) (P := relabeledModel) parameter)
        (fun _ : Fin 1 => (show relabeledModel from element))) ↔
      element ∈ witness.domainSet target targetEmbedding
  dsimp only [rawFormula]
  rw [Formula.realize_relabel]
  rw [witness.mem_domainSet_iff]
  have hvalues :
      Sum.elim
          (fun parameter : witness.parameterSet sourceEmbedding sourceElements =>
            parameterValue (L := L) (P := relabeledModel) parameter)
          (fun _ : Fin 1 => (show relabeledModel from element)) ∘ sourceRelabel =
        Sum.elim (fun _ : Fin 1 => (show relabeledModel from element))
          (targetEmbedding ∘ presentation.parameters) := by
    funext index
    rcases index with index | index
    · rfl
    · change parameterValue (L := L) (P := relabeledModel)
          ⟨sourceEmbedding (presentation.parameters index), _⟩ =
        targetEmbedding (presentation.parameters index)
      rw [equiv.toParameterEquiv.comapModel_parameterValue targetModel]
      change (equiv.toParameterEquiv.toEquiv
          ⟨sourceEmbedding (presentation.parameters index), _⟩ : target) =
        targetEmbedding (presentation.parameters index)
      exact equiv.map_base (presentation.parameters index)
  rw [hvalues]
  have hreduct := equiv.toParameterEquiv.comapModel_reduct_struc targetModel
  change @Formula.Realize L relabeledModel
      (@LHom.reduct L L[[(witness.parameterSet sourceEmbedding sourceElements)]]
        (L.lhomWithConstants (witness.parameterSet sourceEmbedding sourceElements))
        relabeledModel relabeledModel.struc)
      _ presentation.formula
      (Sum.elim (fun _ : Fin 1 => element)
        (targetEmbedding ∘ presentation.parameters)) ↔ _
  rw [hreduct]
  rfl

end StronglyMinimal
end
end Submission.ModelTheory

namespace Submission.ModelTheory
open Cardinal FirstOrder FirstOrder.Language
noncomputable section
variable {L : Language.{0,0}} {T : L.Theory}
namespace StronglyMinimal
open Lachlan Vaughtian

private theorem mem_inf_typeOverOf {M : Type} [L.Structure M] [Nonempty M]
    (parameters : Set M) (left right : L[[parameters]][[Fin 1]].Sentence)
    (element : M) :
    left ⊓ right ∈ typeOverOf (L := L) parameters (fun _ : Fin 1 => element) ↔
      left ∈ typeOverOf (L := L) parameters (fun _ : Fin 1 => element) ∧
      right ∈ typeOverOf (L := L) parameters (fun _ : Fin 1 => element) := by
  unfold typeOverOf
  simp only [Theory.CompleteType.mem_typeOf]
  have hequality : Formula.equivSentence.symm (left ⊓ right) =
      Formula.equivSentence.symm left ⊓ Formula.equivSentence.symm right := by
    apply Formula.equivSentence.injective
    rw [Equiv.apply_symm_apply, Formula.equivSentence_inf,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hequality, Formula.realize_inf]

noncomputable def StronglyMinimalWitness.AlignedParameterEquiv.symm
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    {sourceElements : Set (witness.Point source sourceEmbedding)}
    {targetElements : Set (witness.Point target targetEmbedding)}
    (equiv : witness.AlignedParameterEquiv sourceEmbedding targetEmbedding
      sourceElements targetElements) :
    witness.AlignedParameterEquiv targetEmbedding sourceEmbedding
      targetElements sourceElements where
  toParameterEquiv := equiv.toParameterEquiv.symm
  map_base := by
    intro element
    let sourceParameter : witness.parameterSet sourceEmbedding sourceElements :=
      ⟨sourceEmbedding element, Set.mem_union_left _ ⟨element, rfl⟩⟩
    let targetParameter : witness.parameterSet targetEmbedding targetElements :=
      ⟨targetEmbedding element, Set.mem_union_left _ ⟨element, rfl⟩⟩
    have hforward : equiv.toParameterEquiv.toEquiv sourceParameter = targetParameter := by
      apply Subtype.ext
      exact equiv.map_base element
    exact congrArg Subtype.val
      (equiv.toParameterEquiv.toEquiv.symm_apply_eq.mpr hforward.symm)

private theorem StronglyMinimalWitness.AlignedParameterEquiv.map_generic_member
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    {sourceElements : Set (witness.Point source sourceEmbedding)}
    {targetElements : Set (witness.Point target targetEmbedding)}
    (equiv : witness.AlignedParameterEquiv sourceEmbedding targetEmbedding
      sourceElements targetElements)
    (sentence : L[[(witness.parameterSet sourceEmbedding sourceElements)]][[Fin 1]].Sentence)
    (hgeneric : sentence ∈ witness.genericType sourceEmbedding sourceElements) :
    equiv.toParameterEquiv.formulaEquiv (Fin 1) sentence ∈
      witness.genericType targetEmbedding targetElements := by
  let sourceDomain := witness.domainParameterSentence sourceEmbedding sourceElements
  let sourceBad := sentence.not ⊓ sourceDomain
  have hpointBad : {point : witness.Point source sourceEmbedding |
      point.1 ∉ witness.sentenceSolution sourceEmbedding sourceElements sentence}.Finite :=
    hgeneric
  have hsourceBadFinite : (ambientSentenceSolution
      (witness.parameterSet sourceEmbedding sourceElements) sourceBad).Finite := by
    have himageFinite := hpointBad.image
      (fun point : witness.Point source sourceEmbedding => point.1)
    apply himageFinite.subset
    intro element helement
    have hparts := (mem_inf_typeOverOf
      (witness.parameterSet sourceEmbedding sourceElements) sentence.not sourceDomain element).mp
      helement
    have hdomain : element ∈ witness.domainSet source sourceEmbedding :=
      (witness.mem_domainParameterSentence_iff sourceEmbedding sourceElements element).mp hparts.2
    let point : witness.Point source sourceEmbedding := ⟨element, hdomain⟩
    have hnotSentence : sentence ∉ typeOverOf (L := L)
        (witness.parameterSet sourceEmbedding sourceElements)
        (fun _ : Fin 1 => element) :=
      (Theory.CompleteType.not_mem_iff _ sentence).mp hparts.1
    exact ⟨point, hnotSentence, rfl⟩
  have hmappedBadFinite := equiv.toParameterEquiv.ambientSentenceSolution_finite sourceBad
    hsourceBadFinite
  let targetBadSentence := equiv.toParameterEquiv.formulaEquiv (Fin 1) sourceBad
  have htargetPreimageFinite :
      ((Subtype.val : witness.Point target targetEmbedding → target) ⁻¹'
        ambientSentenceSolution (witness.parameterSet targetEmbedding targetElements)
          targetBadSentence).Finite :=
    hmappedBadFinite.preimage Subtype.val_injective.injOn
  apply htargetPreimageFinite.subset
  intro point hpoint
  have hnotSentence :
      (equiv.toParameterEquiv.formulaEquiv (Fin 1) sentence).not ∈
        typeOverOf (L := L) (witness.parameterSet targetEmbedding targetElements)
          (fun _ : Fin 1 => point.1) :=
    (Theory.CompleteType.not_mem_iff _
      (equiv.toParameterEquiv.formulaEquiv (Fin 1) sentence)).mpr hpoint
  have hdomain : equiv.toParameterEquiv.formulaEquiv (Fin 1) sourceDomain ∈
      typeOverOf (L := L) (witness.parameterSet targetEmbedding targetElements)
        (fun _ : Fin 1 => point.1) :=
    (witness.mapped_domainParameterSentence_mem_iff equiv point.1).mpr point.2
  have hmappedBad : targetBadSentence =
      (equiv.toParameterEquiv.formulaEquiv (Fin 1) sentence).not ⊓
        equiv.toParameterEquiv.formulaEquiv (Fin 1) sourceDomain := by
    rfl
  change targetBadSentence ∈ typeOverOf (L := L)
    (witness.parameterSet targetEmbedding targetElements)
      (fun _ : Fin 1 => point.1)
  rw [hmappedBad, mem_inf_typeOverOf]
  exact ⟨hnotSentence, hdomain⟩

theorem StronglyMinimalWitness.AlignedParameterEquiv.map_genericType
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    {sourceElements : Set (witness.Point source sourceEmbedding)}
    {targetElements : Set (witness.Point target targetEmbedding)}
    (equiv : witness.AlignedParameterEquiv sourceEmbedding targetEmbedding
      sourceElements targetElements) :
    equiv.toParameterEquiv.typeEquiv (Fin 1)
        (witness.genericType sourceEmbedding sourceElements) =
      witness.genericType targetEmbedding targetElements := by
  apply SetLike.ext
  intro targetSentence
  let sourceSentence := (equiv.toParameterEquiv.formulaEquiv (Fin 1)).symm targetSentence
  have hmapped : equiv.toParameterEquiv.formulaEquiv (Fin 1) sourceSentence =
      targetSentence := Equiv.apply_symm_apply _ _
  rw [← hmapped, equiv.toParameterEquiv.mem_typeEquiv]
  constructor
  · exact equiv.map_generic_member witness sourceSentence
  · intro htarget
    have htarget' : targetSentence ∈ witness.genericType targetEmbedding targetElements := by
      rw [← hmapped]
      exact htarget
    have hsource := equiv.symm witness |>.map_generic_member witness targetSentence htarget'
    have hback : (equiv.symm witness).toParameterEquiv.formulaEquiv (Fin 1)
        targetSentence = sourceSentence := by
      change equiv.toParameterEquiv.symm.formulaEquiv (Fin 1) targetSentence = sourceSentence
      rw [ParameterEquiv.symm_formulaEquiv]
    rw [hback] at hsource
    exact hsource

end StronglyMinimal
end
end Submission.ModelTheory

namespace Submission.ModelTheory
open Cardinal FirstOrder FirstOrder.Language
noncomputable section
variable {L : Language.{0,0}} {T : L.Theory}
namespace StronglyMinimal
open Lachlan Vaughtian

theorem StronglyMinimalWitness.AlignedParameterEquiv.typeOverOf_eq
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    {sourceElements : Set (witness.Point source sourceEmbedding)}
    {targetElements : Set (witness.Point target targetEmbedding)}
    (equiv : witness.AlignedParameterEquiv sourceEmbedding targetEmbedding
      sourceElements targetElements)
    (sourcePoint : witness.Point source sourceEmbedding)
    (targetPoint : witness.Point target targetEmbedding)
    (hsource : sourcePoint ∉ witness.smClosure sourceEmbedding sourceElements)
    (htarget : targetPoint ∉ witness.smClosure targetEmbedding targetElements) :
    equiv.toParameterEquiv.typeEquiv (Fin 1)
        (typeOverOf (L := L) (witness.parameterSet sourceEmbedding sourceElements)
          (fun _ : Fin 1 => sourcePoint.1)) =
      typeOverOf (L := L) (witness.parameterSet targetEmbedding targetElements)
        (fun _ : Fin 1 => targetPoint.1) := by
  rw [witness.typeOf_eq_genericType_of_not_mem_smClosure sourceEmbedding sourceElements
    sourcePoint hsource]
  rw [equiv.map_genericType witness]
  rw [witness.typeOf_eq_genericType_of_not_mem_smClosure targetEmbedding targetElements
    targetPoint htarget]

structure StronglyMinimalWitness.PointExtension
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    {sourceElements : Set (witness.Point source sourceEmbedding)}
    {targetElements : Set (witness.Point target targetEmbedding)}
    (equiv : witness.AlignedParameterEquiv sourceEmbedding targetEmbedding
      sourceElements targetElements)
    (sourcePoint : witness.Point source sourceEmbedding)
    (targetPoint : witness.Point target targetEmbedding) where
  aligned : witness.AlignedParameterEquiv sourceEmbedding targetEmbedding
    (insert sourcePoint sourceElements) (insert targetPoint targetElements)
  map_old : ∀ parameter : witness.parameterSet sourceEmbedding sourceElements,
    (aligned.toParameterEquiv.toEquiv
      ⟨parameter.1, by
        rw [witness.parameterSet_insert]
        exact Set.mem_union_left _ parameter.2⟩ : target) =
      (equiv.toParameterEquiv.toEquiv parameter : target)
  map_point :
    (aligned.toParameterEquiv.toEquiv
      ⟨sourcePoint.1, by
        rw [witness.parameterSet_insert]
        exact Set.mem_union_right _ (Set.mem_singleton sourcePoint.1)⟩ : target) =
      targetPoint.1

noncomputable def StronglyMinimalWitness.AlignedParameterEquiv.extendPoint
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    {sourceElements : Set (witness.Point source sourceEmbedding)}
    {targetElements : Set (witness.Point target targetEmbedding)}
    (equiv : witness.AlignedParameterEquiv sourceEmbedding targetEmbedding
      sourceElements targetElements)
    (sourcePoint : witness.Point source sourceEmbedding)
    (targetPoint : witness.Point target targetEmbedding)
    (hsource : sourcePoint ∉ witness.smClosure sourceEmbedding sourceElements)
    (htarget : targetPoint ∉ witness.smClosure targetEmbedding targetElements) :
    witness.PointExtension equiv sourcePoint targetPoint := by
  let sourceTuple : Fin 1 → source := fun _ => sourcePoint.1
  let targetTuple : Fin 1 → target := fun _ => targetPoint.1
  have htype := equiv.typeOverOf_eq witness sourcePoint targetPoint hsource htarget
  let extensionExistence :=
    equiv.toParameterEquiv.exists_adjoinTuple sourceTuple targetTuple htype.symm
  let targetSet := Classical.choose extensionExistence
  let extension := Classical.choose (Classical.choose_spec extensionExistence)
  have extensionSpec := Classical.choose_spec (Classical.choose_spec extensionExistence)
  have hagrees := extensionSpec.1
  have hpoint := extensionSpec.2
  have hsourceSet : adjoinTuple (witness.parameterSet sourceEmbedding sourceElements)
      sourceTuple = witness.parameterSet sourceEmbedding (Insert.insert sourcePoint sourceElements) := by
    rw [witness.parameterSet_insert]
    ext element
    simp only [adjoinTuple, Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro (hparameter | ⟨index, rfl⟩)
      · exact Or.inl hparameter
      · exact Or.inr rfl
    · rintro (hparameter | rfl)
      · exact Or.inl hparameter
      · exact Or.inr ⟨0, rfl⟩
  have htargetSet : targetSet =
      witness.parameterSet targetEmbedding (Insert.insert targetPoint targetElements) := by
    rw [witness.parameterSet_insert]
    ext element
    constructor
    · intro helement
      let targetParameter : targetSet := ⟨element, helement⟩
      let sourceParameter := extension.toEquiv.symm targetParameter
      have hvalue : (extension.toEquiv sourceParameter : target) = element :=
        congrArg Subtype.val (extension.toEquiv.apply_symm_apply targetParameter)
      rcases sourceParameter.2 with hbase | htuple
      · let baseParameter : witness.parameterSet sourceEmbedding sourceElements :=
          ⟨sourceParameter.1, hbase⟩
        have hsourceEq : sourceParameter =
            adjoinTupleBase (witness.parameterSet sourceEmbedding sourceElements)
              sourceTuple baseParameter := Subtype.ext rfl
        rw [hsourceEq, hagrees] at hvalue
        rw [← hvalue]
        exact Set.mem_union_left _ (equiv.toParameterEquiv.toEquiv baseParameter).2
      · obtain ⟨index, hindex⟩ := htuple
        have hsourceEq : sourceParameter =
            adjoinTupleEntry (witness.parameterSet sourceEmbedding sourceElements)
              sourceTuple index := Subtype.ext hindex.symm
        rw [hsourceEq, hpoint] at hvalue
        exact Set.mem_union_right _ (Set.mem_singleton_iff.mpr hvalue.symm)
    · intro helement
      rcases helement with hbase | hpointValue
      · let targetBase : witness.parameterSet targetEmbedding targetElements :=
          ⟨element, hbase⟩
        let sourceBase := equiv.toParameterEquiv.toEquiv.symm targetBase
        let sourceJoined := adjoinTupleBase
          (witness.parameterSet sourceEmbedding sourceElements) sourceTuple sourceBase
        have himage : (extension.toEquiv sourceJoined : target) = element := by
          rw [hagrees]
          exact congrArg Subtype.val
            (equiv.toParameterEquiv.toEquiv.apply_symm_apply targetBase)
        rw [← himage]
        exact (extension.toEquiv sourceJoined).2
      · have helementPoint : element = targetPoint.1 := Set.mem_singleton_iff.mp hpointValue
        subst element
        let sourceJoined := adjoinTupleEntry
          (witness.parameterSet sourceEmbedding sourceElements) sourceTuple 0
        have himage : (extension.toEquiv sourceJoined : target) = targetPoint.1 := hpoint 0
        rw [← himage]
        exact (extension.toEquiv sourceJoined).2
  let sourceCast : ParameterEquiv (L := L)
      (witness.parameterSet sourceEmbedding (Insert.insert sourcePoint sourceElements)) targetSet :=
    hsourceSet ▸ extension
  let finalEquiv := ParameterEquiv.castTarget htargetSet sourceCast
  let alignment : witness.AlignedParameterEquiv sourceEmbedding targetEmbedding
      (insert sourcePoint sourceElements) (insert targetPoint targetElements) := {
    toParameterEquiv := finalEquiv
    map_base := by
      intro element
      let oldParameter : witness.parameterSet sourceEmbedding sourceElements :=
        ⟨sourceEmbedding element, Set.mem_union_left _ ⟨element, rfl⟩⟩
      have holdParameter : sourceEmbedding element ∈
          witness.parameterSet sourceEmbedding sourceElements := oldParameter.2
      have hnewParameter : sourceEmbedding element ∈
          witness.parameterSet sourceEmbedding (Insert.insert sourcePoint sourceElements) := by
        rw [witness.parameterSet_insert]
        exact Set.mem_union_left _ holdParameter
      change (finalEquiv.toEquiv ⟨sourceEmbedding element, hnewParameter⟩ : target) =
        targetEmbedding element
      rw [ParameterEquiv.castTarget_apply]
      have hjoinedParameter : sourceEmbedding element ∈
          adjoinTuple (witness.parameterSet sourceEmbedding sourceElements) sourceTuple := by
        change sourceEmbedding element ∈
          witness.parameterSet sourceEmbedding sourceElements ∪ Set.range sourceTuple
        exact Set.mem_union_left _ holdParameter
      calc
        (sourceCast.toEquiv ⟨sourceEmbedding element, hnewParameter⟩ : target) =
            (extension.toEquiv ⟨sourceEmbedding element, hjoinedParameter⟩ : target) := by
          simpa only using ParameterEquiv.castSource_apply hsourceSet extension
            (sourceEmbedding element) hjoinedParameter
        _ = (equiv.toParameterEquiv.toEquiv oldParameter : target) := by
          rw [show (⟨sourceEmbedding element, hjoinedParameter⟩ :
            adjoinTuple (witness.parameterSet sourceEmbedding sourceElements) sourceTuple) =
              adjoinTupleBase (witness.parameterSet sourceEmbedding sourceElements)
                sourceTuple oldParameter by apply Subtype.ext; rfl]
          exact hagrees oldParameter
        _ = targetEmbedding element := equiv.map_base element
  }
  refine {
    aligned := alignment
    map_old := ?_
    map_point := ?_
  }
  · intro parameter
    have hnewParameter : parameter.1 ∈
        witness.parameterSet sourceEmbedding (Insert.insert sourcePoint sourceElements) := by
      rw [witness.parameterSet_insert]
      exact Set.mem_union_left _ parameter.2
    change (finalEquiv.toEquiv ⟨parameter.1, hnewParameter⟩ : target) =
      (equiv.toParameterEquiv.toEquiv parameter : target)
    rw [ParameterEquiv.castTarget_apply]
    have hjoinedParameter : parameter.1 ∈
        adjoinTuple (witness.parameterSet sourceEmbedding sourceElements) sourceTuple := by
      exact Set.mem_union_left _ parameter.2
    calc
      (sourceCast.toEquiv ⟨parameter.1, hnewParameter⟩ : target) =
          (extension.toEquiv ⟨parameter.1, hjoinedParameter⟩ : target) := by
        simpa only using ParameterEquiv.castSource_apply hsourceSet extension
          parameter.1 hjoinedParameter
      _ = (equiv.toParameterEquiv.toEquiv parameter : target) := by
        rw [show (⟨parameter.1, hjoinedParameter⟩ :
          adjoinTuple (witness.parameterSet sourceEmbedding sourceElements) sourceTuple) =
            adjoinTupleBase (witness.parameterSet sourceEmbedding sourceElements)
              sourceTuple parameter by apply Subtype.ext; rfl]
        exact hagrees parameter
  · have hnewPoint : sourcePoint.1 ∈
        witness.parameterSet sourceEmbedding (Insert.insert sourcePoint sourceElements) := by
      rw [witness.parameterSet_insert]
      exact Set.mem_union_right _ (Set.mem_singleton sourcePoint.1)
    change (finalEquiv.toEquiv ⟨sourcePoint.1, hnewPoint⟩ : target) = targetPoint.1
    rw [ParameterEquiv.castTarget_apply]
    have hjoinedPoint : sourcePoint.1 ∈
        adjoinTuple (witness.parameterSet sourceEmbedding sourceElements) sourceTuple := by
      exact Set.mem_union_right _ ⟨0, rfl⟩
    calc
      (sourceCast.toEquiv ⟨sourcePoint.1, hnewPoint⟩ : target) =
          (extension.toEquiv ⟨sourcePoint.1, hjoinedPoint⟩ : target) := by
        simpa only using ParameterEquiv.castSource_apply hsourceSet extension
          sourcePoint.1 hjoinedPoint
      _ = targetPoint.1 := by
        rw [show (⟨sourcePoint.1, hjoinedPoint⟩ :
          adjoinTuple (witness.parameterSet sourceEmbedding sourceElements) sourceTuple) =
            adjoinTupleEntry (witness.parameterSet sourceEmbedding sourceElements)
              sourceTuple 0 by apply Subtype.ext; rfl]
        exact hpoint 0

noncomputable def StronglyMinimalWitness.AlignedParameterEquiv.insert
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    {sourceElements : Set (witness.Point source sourceEmbedding)}
    {targetElements : Set (witness.Point target targetEmbedding)}
    (equiv : witness.AlignedParameterEquiv sourceEmbedding targetEmbedding
      sourceElements targetElements)
    (sourcePoint : witness.Point source sourceEmbedding)
    (targetPoint : witness.Point target targetEmbedding)
    (hsource : sourcePoint ∉ witness.smClosure sourceEmbedding sourceElements)
    (htarget : targetPoint ∉ witness.smClosure targetEmbedding targetElements) :
    witness.AlignedParameterEquiv sourceEmbedding targetEmbedding
      (insert sourcePoint sourceElements) (insert targetPoint targetElements) :=
  (equiv.extendPoint witness sourcePoint targetPoint hsource htarget).aligned

end StronglyMinimal
end
end Submission.ModelTheory

namespace Submission.ModelTheory
open Cardinal FirstOrder FirstOrder.Language
noncomputable section
variable {L : Language.{0,0}} {T : L.Theory}
namespace StronglyMinimal
open Lachlan Vaughtian

noncomputable def StronglyMinimalWitness.baseAlignedParameterEquiv
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    (sourceEmbedding : witness.base ↪ₑ[L] source)
    (targetEmbedding : witness.base ↪ₑ[L] target) :
    witness.AlignedParameterEquiv sourceEmbedding targetEmbedding ∅ ∅ := by
  let sourceBase := ElementaryEmbedding.parameterEquiv sourceEmbedding (Set.univ : Set witness.base)
  let targetBase := ElementaryEmbedding.parameterEquiv targetEmbedding (Set.univ : Set witness.base)
  let raw := sourceBase.symm.trans targetBase
  have hsourceEmpty : witness.parameterSet sourceEmbedding ∅ = Set.range sourceEmbedding := by
    apply Set.Subset.antisymm
    · intro element helement
      rcases helement with hbase | ⟨point, hpoint, _⟩
      · exact hbase
      · exact False.elim hpoint
    · exact Set.subset_union_left
  have hsource : sourceEmbedding '' (Set.univ : Set witness.base) =
      witness.parameterSet sourceEmbedding ∅ :=
    Set.image_univ.trans hsourceEmpty.symm
  have htargetEmpty : witness.parameterSet targetEmbedding ∅ = Set.range targetEmbedding := by
    apply Set.Subset.antisymm
    · intro element helement
      rcases helement with hbase | ⟨point, hpoint, _⟩
      · exact hbase
      · exact False.elim hpoint
    · exact Set.subset_union_left
  have htarget : targetEmbedding '' (Set.univ : Set witness.base) =
      witness.parameterSet targetEmbedding ∅ :=
    Set.image_univ.trans htargetEmpty.symm
  let sourceCast : ParameterEquiv (L := L)
      (witness.parameterSet sourceEmbedding ∅)
      (targetEmbedding '' (Set.univ : Set witness.base)) := hsource ▸ raw
  let finalEquiv := ParameterEquiv.castTarget htarget sourceCast
  refine {
    toParameterEquiv := finalEquiv
    map_base := ?_
  }
  intro element
  have hsourceImage : sourceEmbedding element ∈
      sourceEmbedding '' (Set.univ : Set witness.base) := ⟨element, Set.mem_univ _, rfl⟩
  have hsourceParameter : sourceEmbedding element ∈
      witness.parameterSet sourceEmbedding ∅ :=
    hsource ▸ hsourceImage
  change (finalEquiv.toEquiv ⟨sourceEmbedding element, hsourceParameter⟩ : target) =
    targetEmbedding element
  rw [ParameterEquiv.castTarget_apply]
  calc
    (sourceCast.toEquiv ⟨sourceEmbedding element, hsourceParameter⟩ : target) =
        (raw.toEquiv ⟨sourceEmbedding element, hsourceImage⟩ : target) := by
      simpa only using ParameterEquiv.castSource_apply hsource raw
        (sourceEmbedding element) hsourceImage
    _ = targetEmbedding element := by
      let baseParameter : (Set.univ : Set witness.base) := ⟨element, Set.mem_univ _⟩
      have hsourceMap : sourceBase.toEquiv baseParameter =
          (⟨sourceEmbedding element, hsourceImage⟩ :
            sourceEmbedding '' (Set.univ : Set witness.base)) := by
        apply Subtype.ext
        rfl
      have hinverse : sourceBase.toEquiv.symm
          (⟨sourceEmbedding element, hsourceImage⟩ :
            sourceEmbedding '' (Set.univ : Set witness.base)) = baseParameter := by
        rw [← hsourceMap, sourceBase.toEquiv.symm_apply_apply]
      change (targetBase.toEquiv (sourceBase.toEquiv.symm
        ⟨sourceEmbedding element, hsourceImage⟩) : target) = targetEmbedding element
      rw [hinverse]
      rfl

end StronglyMinimal
end
end Submission.ModelTheory
namespace Submission.ModelTheory
open Cardinal FirstOrder FirstOrder.Language
noncomputable section
variable {L : Language.{0,0}} {T : L.Theory}
namespace StronglyMinimal
open Lachlan Vaughtian

noncomputable def StronglyMinimalWitness.AlignedParameterEquiv.castElements
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    {sourceElements sourceElements' : Set (witness.Point source sourceEmbedding)}
    {targetElements targetElements' : Set (witness.Point target targetEmbedding)}
    (equiv : witness.AlignedParameterEquiv sourceEmbedding targetEmbedding
      sourceElements targetElements)
    (hsource : sourceElements = sourceElements')
    (htarget : targetElements = targetElements') :
    witness.AlignedParameterEquiv sourceEmbedding targetEmbedding
      sourceElements' targetElements' := by
  subst sourceElements'
  subst targetElements'
  exact equiv

theorem StronglyMinimalWitness.AlignedParameterEquiv.castElements_apply
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    {sourceElements sourceElements' : Set (witness.Point source sourceEmbedding)}
    {targetElements targetElements' : Set (witness.Point target targetEmbedding)}
    (equiv : witness.AlignedParameterEquiv sourceEmbedding targetEmbedding
      sourceElements targetElements)
    (hsource : sourceElements = sourceElements')
    (htarget : targetElements = targetElements')
    (element : source)
    (hold : element ∈ witness.parameterSet sourceEmbedding sourceElements)
    (hnew : element ∈ witness.parameterSet sourceEmbedding sourceElements') :
    (((equiv.castElements witness hsource htarget).toParameterEquiv.toEquiv
      ⟨element, hnew⟩ : witness.parameterSet targetEmbedding targetElements') : target) =
      (equiv.toParameterEquiv.toEquiv ⟨element, hold⟩ : target) := by
  subst sourceElements'
  subst targetElements'
  rfl

private def basisStageSource
    (witness : StronglyMinimalWitness T)
    {source : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    (sourceBasis : witness.SMBasis sourceEmbedding ∅ Set.univ)
    (stage : Finset sourceBasis.carrier) : Set (witness.Point source sourceEmbedding) :=
  Subtype.val '' (stage : Set sourceBasis.carrier)

private def basisStageTarget
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    (sourceBasis : witness.SMBasis sourceEmbedding ∅ Set.univ)
    (targetBasis : witness.SMBasis targetEmbedding ∅ Set.univ)
    (basisEquiv : sourceBasis.carrier ≃ targetBasis.carrier)
    (stage : Finset sourceBasis.carrier) : Set (witness.Point target targetEmbedding) :=
  Subtype.val '' (basisEquiv '' (stage : Set sourceBasis.carrier))

private theorem basisStageSource_mono
    (witness : StronglyMinimalWitness T)
    {source : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    (sourceBasis : witness.SMBasis sourceEmbedding ∅ Set.univ) :
    Monotone (basisStageSource witness sourceBasis) := by
  intro first second hsubset point hpoint
  rcases hpoint with ⟨element, helement, rfl⟩
  exact ⟨element, hsubset helement, rfl⟩

private theorem basisStageTarget_mono
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    (sourceBasis : witness.SMBasis sourceEmbedding ∅ Set.univ)
    (targetBasis : witness.SMBasis targetEmbedding ∅ Set.univ)
    (basisEquiv : sourceBasis.carrier ≃ targetBasis.carrier) :
    Monotone (basisStageTarget witness sourceBasis targetBasis basisEquiv) := by
  intro first second hsubset point hpoint
  rcases hpoint with ⟨targetPoint, ⟨sourcePoint, hsourcePoint, rfl⟩, rfl⟩
  exact ⟨basisEquiv sourcePoint, ⟨sourcePoint, hsubset hsourcePoint, rfl⟩, rfl⟩

private theorem basisStageSource_mem
    (witness : StronglyMinimalWitness T)
    {source : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    (sourceBasis : witness.SMBasis sourceEmbedding ∅ Set.univ)
    (stage : Finset sourceBasis.carrier) (element : sourceBasis.carrier)
    (helement : element ∈ stage) :
    element.1 ∈ basisStageSource witness sourceBasis stage :=
  ⟨element, helement, rfl⟩

private theorem basisStageTarget_mem
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    (sourceBasis : witness.SMBasis sourceEmbedding ∅ Set.univ)
    (targetBasis : witness.SMBasis targetEmbedding ∅ Set.univ)
    (basisEquiv : sourceBasis.carrier ≃ targetBasis.carrier)
    (stage : Finset sourceBasis.carrier) (element : sourceBasis.carrier)
    (helement : element ∈ stage) :
    (basisEquiv element).1 ∈
      basisStageTarget witness sourceBasis targetBasis basisEquiv stage :=
  ⟨basisEquiv element, ⟨element, helement, rfl⟩, rfl⟩

structure StronglyMinimalWitness.FiniteBasisExtension
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    (sourceBasis : witness.SMBasis sourceEmbedding ∅ Set.univ)
    (targetBasis : witness.SMBasis targetEmbedding ∅ Set.univ)
    (basisEquiv : sourceBasis.carrier ≃ targetBasis.carrier)
    (stage : Finset sourceBasis.carrier) where
  aligned : witness.AlignedParameterEquiv sourceEmbedding targetEmbedding
    (basisStageSource witness sourceBasis stage)
    (basisStageTarget witness sourceBasis targetBasis basisEquiv stage)
  map_basis : ∀ (element : sourceBasis.carrier) (helement : element ∈ stage),
    (aligned.toParameterEquiv.toEquiv
      ⟨element.1.1, Set.mem_union_right _
        ⟨element.1, basisStageSource_mem witness sourceBasis stage element helement, rfl⟩⟩ : target) =
      (basisEquiv element).1.1

private theorem sourceBasis_not_mem_stageClosure
    (witness : StronglyMinimalWitness T)
    {source : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    (sourceBasis : witness.SMBasis sourceEmbedding ∅ Set.univ)
    (stage : Finset sourceBasis.carrier) (element : sourceBasis.carrier)
    (helement : element ∉ stage) :
    element.1 ∉ witness.smClosure sourceEmbedding (basisStageSource witness sourceBasis stage) := by
  intro hclosure
  apply sourceBasis.independent element.1 element.2
  apply witness.smClosure_mono sourceEmbedding ?_ hclosure
  intro point hpoint
  rcases hpoint with ⟨stageElement, hstageElement, rfl⟩
  rw [Set.empty_union]
  exact ⟨stageElement.2, by
    intro hequal
    apply helement
    have hsubtype : stageElement = element := Subtype.ext hequal
    exact Finset.mem_coe.mp (hsubtype ▸ hstageElement)⟩

private theorem targetBasis_not_mem_stageClosure
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    (sourceBasis : witness.SMBasis sourceEmbedding ∅ Set.univ)
    (targetBasis : witness.SMBasis targetEmbedding ∅ Set.univ)
    (basisEquiv : sourceBasis.carrier ≃ targetBasis.carrier)
    (stage : Finset sourceBasis.carrier) (element : sourceBasis.carrier)
    (helement : element ∉ stage) :
    (basisEquiv element).1 ∉ witness.smClosure targetEmbedding
      (basisStageTarget witness sourceBasis targetBasis basisEquiv stage) := by
  intro hclosure
  apply targetBasis.independent (basisEquiv element).1 (basisEquiv element).2
  apply witness.smClosure_mono targetEmbedding ?_ hclosure
  intro point hpoint
  rcases hpoint with ⟨targetElement, ⟨stageElement, hstageElement, hequal⟩, rfl⟩
  rw [Set.empty_union]
  subst targetElement
  exact ⟨(basisEquiv stageElement).2, by
    intro hpointEqual
    apply helement
    have hsubtype : stageElement = element :=
      basisEquiv.injective (Subtype.ext hpointEqual)
    exact Finset.mem_coe.mp (hsubtype ▸ hstageElement)⟩

private theorem StronglyMinimalWitness.exists_finiteBasisExtension
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    (sourceBasis : witness.SMBasis sourceEmbedding ∅ Set.univ)
    (targetBasis : witness.SMBasis targetEmbedding ∅ Set.univ)
    (basisEquiv : sourceBasis.carrier ≃ targetBasis.carrier) :
    ∀ stage : Finset sourceBasis.carrier,
      Nonempty (witness.FiniteBasisExtension sourceBasis targetBasis basisEquiv stage) := by
  classical
  intro stage
  induction stage using Finset.induction with
  | empty =>
      refine ⟨{
        aligned := ?_
        map_basis := ?_
      }⟩
      · simpa only [basisStageSource, basisStageTarget, Finset.coe_empty, Set.image_empty] using
          witness.baseAlignedParameterEquiv sourceEmbedding targetEmbedding
      · intro element helement
        exact False.elim (Finset.notMem_empty element helement)
  | @insert element stage helement ih =>
      let previous := Classical.choice ih
      let extension := previous.aligned.extendPoint witness element.1 (basisEquiv element).1
        (sourceBasis_not_mem_stageClosure witness sourceBasis stage element helement)
        (targetBasis_not_mem_stageClosure witness sourceBasis targetBasis basisEquiv stage element
          helement)
      have hsourceStage : insert element.1 (basisStageSource witness sourceBasis stage) =
          basisStageSource witness sourceBasis (insert element stage) := by
        simp only [basisStageSource, Finset.coe_insert, Set.image_insert_eq]
      have htargetStage : insert (basisEquiv element).1
          (basisStageTarget witness sourceBasis targetBasis basisEquiv stage) =
          basisStageTarget witness sourceBasis targetBasis basisEquiv (insert element stage) := by
        simp only [basisStageTarget, Finset.coe_insert, Set.image_insert_eq]
      let alignment := extension.aligned.castElements witness hsourceStage htargetStage
      refine ⟨{
        aligned := alignment
        map_basis := ?_
      }⟩
      intro selected hselected
      rcases Finset.mem_insert.mp hselected with hselectedEqual | hselectedOld
      · subst selected
        apply (extension.aligned.castElements_apply witness hsourceStage htargetStage
          element.1.1 _ _).trans
        exact extension.map_point
      · apply (extension.aligned.castElements_apply witness hsourceStage htargetStage
          selected.1.1 _ _).trans
        let oldParameter : witness.parameterSet sourceEmbedding
            (basisStageSource witness sourceBasis stage) :=
          ⟨selected.1.1, Set.mem_union_right _
            ⟨selected.1, basisStageSource_mem witness sourceBasis stage selected hselectedOld, rfl⟩⟩
        calc
          (extension.aligned.toParameterEquiv.toEquiv
              ⟨selected.1.1, (witness.parameterSet_insert sourceEmbedding element.1
                (basisStageSource witness sourceBasis stage)).symm ▸
                  Set.mem_union_left _ oldParameter.2⟩ : target) =
              (previous.aligned.toParameterEquiv.toEquiv oldParameter : target) :=
            extension.map_old oldParameter
          _ = (basisEquiv selected).1.1 := previous.map_basis selected hselectedOld

noncomputable def StronglyMinimalWitness.finiteBasisExtension
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    (sourceBasis : witness.SMBasis sourceEmbedding ∅ Set.univ)
    (targetBasis : witness.SMBasis targetEmbedding ∅ Set.univ)
    (basisEquiv : sourceBasis.carrier ≃ targetBasis.carrier)
    (stage : Finset sourceBasis.carrier) :
    witness.FiniteBasisExtension sourceBasis targetBasis basisEquiv stage :=
  Classical.choice (witness.exists_finiteBasisExtension sourceBasis targetBasis basisEquiv stage)

private noncomputable def StronglyMinimalWitness.basisParameterFamily
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    (sourceBasis : witness.SMBasis sourceEmbedding ∅ Set.univ)
    (targetBasis : witness.SMBasis targetEmbedding ∅ Set.univ)
    (basisEquiv : sourceBasis.carrier ≃ targetBasis.carrier) :
    DirectedParameterEquivFamily (L := L) (Finset sourceBasis.carrier) source target where
  source stage := witness.parameterSet sourceEmbedding
    (basisStageSource witness sourceBasis stage)
  target stage := witness.parameterSet targetEmbedding
    (basisStageTarget witness sourceBasis targetBasis basisEquiv stage)
  equiv stage := (witness.finiteBasisExtension sourceBasis targetBasis basisEquiv stage).aligned
    |>.toParameterEquiv
  source_mono := by
    intro first second hsubset element helement
    rcases helement with hbase | ⟨point, hpoint, rfl⟩
    · exact Set.mem_union_left _ hbase
    · exact Set.mem_union_right _
        ⟨point, basisStageSource_mono witness sourceBasis hsubset hpoint, rfl⟩
  target_mono := by
    intro first second hsubset element helement
    rcases helement with hbase | ⟨point, hpoint, rfl⟩
    · exact Set.mem_union_left _ hbase
    · exact Set.mem_union_right _
        ⟨point, basisStageTarget_mono witness sourceBasis targetBasis basisEquiv hsubset hpoint,
          rfl⟩
  coherent := by
    intro first second hsubset parameter
    let firstExtension := witness.finiteBasisExtension sourceBasis targetBasis basisEquiv first
    let secondExtension := witness.finiteBasisExtension sourceBasis targetBasis basisEquiv second
    rcases parameter with ⟨parameter, hparameter⟩
    rcases hparameter with hbase | ⟨point, hpoint, hvalue⟩
    · obtain ⟨baseElement, rfl⟩ := hbase
      exact (secondExtension.aligned.map_base baseElement).trans
        (firstExtension.aligned.map_base baseElement).symm
    · subst parameter
      rcases hpoint with ⟨basisElement, hbasisElement, rfl⟩
      have hbasisFirst : basisElement ∈ first := Finset.mem_coe.mp hbasisElement
      have hbasisSecond : basisElement ∈ second := hsubset hbasisFirst
      exact (secondExtension.map_basis basisElement hbasisSecond).trans
        (firstExtension.map_basis basisElement hbasisFirst).symm

private theorem StronglyMinimalWitness.basisParameterFamily_sourceUnion
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    (sourceBasis : witness.SMBasis sourceEmbedding ∅ Set.univ)
    (targetBasis : witness.SMBasis targetEmbedding ∅ Set.univ)
    (basisEquiv : sourceBasis.carrier ≃ targetBasis.carrier) :
    (witness.basisParameterFamily sourceBasis targetBasis basisEquiv).sourceUnion =
      witness.parameterSet sourceEmbedding sourceBasis.carrier := by
  apply Set.Subset.antisymm
  · intro element helement
    obtain ⟨stage, hstage⟩ := Set.mem_iUnion.mp helement
    rcases hstage with hbase | ⟨point, ⟨basisElement, _, rfl⟩, rfl⟩
    · exact Set.mem_union_left _ hbase
    · exact Set.mem_union_right _ ⟨basisElement.1, basisElement.2, rfl⟩
  · intro element helement
    rcases helement with hbase | ⟨point, hpoint, rfl⟩
    · apply Set.mem_iUnion.mpr
      exact ⟨∅, Set.mem_union_left _ hbase⟩
    · let basisElement : sourceBasis.carrier := ⟨point, hpoint⟩
      apply Set.mem_iUnion.mpr
      refine ⟨{basisElement}, Set.mem_union_right _ ?_⟩
      exact ⟨point, ⟨basisElement,
        Finset.mem_coe.mpr (Finset.mem_singleton_self basisElement), rfl⟩, rfl⟩

private theorem StronglyMinimalWitness.basisParameterFamily_targetUnion
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    (sourceBasis : witness.SMBasis sourceEmbedding ∅ Set.univ)
    (targetBasis : witness.SMBasis targetEmbedding ∅ Set.univ)
    (basisEquiv : sourceBasis.carrier ≃ targetBasis.carrier) :
    (witness.basisParameterFamily sourceBasis targetBasis basisEquiv).targetUnion =
      witness.parameterSet targetEmbedding targetBasis.carrier := by
  apply Set.Subset.antisymm
  · intro element helement
    obtain ⟨stage, hstage⟩ := Set.mem_iUnion.mp helement
    rcases hstage with hbase | ⟨point, ⟨targetElement, _, rfl⟩, rfl⟩
    · exact Set.mem_union_left _ hbase
    · exact Set.mem_union_right _ ⟨targetElement.1, targetElement.2, rfl⟩
  · intro element helement
    rcases helement with hbase | ⟨point, hpoint, rfl⟩
    · apply Set.mem_iUnion.mpr
      exact ⟨∅, Set.mem_union_left _ hbase⟩
    · let targetElement : targetBasis.carrier := ⟨point, hpoint⟩
      let sourceElement := basisEquiv.symm targetElement
      apply Set.mem_iUnion.mpr
      refine ⟨{sourceElement}, Set.mem_union_right _ ?_⟩
      exact ⟨point, ⟨targetElement, ⟨sourceElement,
        Finset.mem_coe.mpr (Finset.mem_singleton_self sourceElement),
        basisEquiv.apply_symm_apply targetElement⟩, rfl⟩, rfl⟩

noncomputable def StronglyMinimalWitness.basisParameterEquiv
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    (sourceBasis : witness.SMBasis sourceEmbedding ∅ Set.univ)
    (targetBasis : witness.SMBasis targetEmbedding ∅ Set.univ)
    (basisEquiv : sourceBasis.carrier ≃ targetBasis.carrier) :
    ParameterEquiv (L := L)
      (witness.parameterSet sourceEmbedding sourceBasis.carrier)
      (witness.parameterSet targetEmbedding targetBasis.carrier) := by
  let family := witness.basisParameterFamily sourceBasis targetBasis basisEquiv
  let unionEquiv := family.unionParameterEquiv
  have hsource := witness.basisParameterFamily_sourceUnion sourceBasis targetBasis basisEquiv
  have htarget := witness.basisParameterFamily_targetUnion sourceBasis targetBasis basisEquiv
  let sourceCast : ParameterEquiv (L := L)
      (witness.parameterSet sourceEmbedding sourceBasis.carrier) family.targetUnion :=
    hsource ▸ unionEquiv
  exact ParameterEquiv.castTarget htarget sourceCast

theorem StronglyMinimalWitness.basisParameterEquiv_map_base
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    (sourceBasis : witness.SMBasis sourceEmbedding ∅ Set.univ)
    (targetBasis : witness.SMBasis targetEmbedding ∅ Set.univ)
    (basisEquiv : sourceBasis.carrier ≃ targetBasis.carrier)
    (element : witness.base) :
    ((witness.basisParameterEquiv sourceBasis targetBasis basisEquiv).toEquiv
      ⟨sourceEmbedding element, Set.mem_union_left _ ⟨element, rfl⟩⟩ : target) =
      targetEmbedding element := by
  let family := witness.basisParameterFamily sourceBasis targetBasis basisEquiv
  let unionEquiv := family.unionParameterEquiv
  have hsource := witness.basisParameterFamily_sourceUnion sourceBasis targetBasis basisEquiv
  have htarget := witness.basisParameterFamily_targetUnion sourceBasis targetBasis basisEquiv
  let sourceCast : ParameterEquiv (L := L)
      (witness.parameterSet sourceEmbedding sourceBasis.carrier) family.targetUnion :=
    hsource ▸ unionEquiv
  have hunion : sourceEmbedding element ∈ family.sourceUnion := by
    apply Set.mem_iUnion.mpr
    exact ⟨∅, Set.mem_union_left _ ⟨element, rfl⟩⟩
  have hstage : sourceEmbedding element ∈ family.source ∅ :=
    Set.mem_union_left _ ⟨element, rfl⟩
  change ((ParameterEquiv.castTarget htarget sourceCast).toEquiv _ : target) = _
  rw [ParameterEquiv.castTarget_apply]
  calc
    (sourceCast.toEquiv _ : target) =
        (unionEquiv.toEquiv ⟨sourceEmbedding element, hunion⟩ : target) := by
      simpa only using ParameterEquiv.castSource_apply hsource unionEquiv
        (sourceEmbedding element) hunion
    _ = family.unionFun ⟨sourceEmbedding element, hunion⟩ := rfl
    _ = ((family.equiv ∅).toEquiv ⟨sourceEmbedding element, hstage⟩ : target) :=
      family.unionFun_eq_stage _ ∅ hstage
    _ = targetEmbedding element :=
      (witness.finiteBasisExtension sourceBasis targetBasis basisEquiv ∅).aligned.map_base element

theorem StronglyMinimalWitness.basisParameterEquiv_map_basis
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    {sourceEmbedding : witness.base ↪ₑ[L] source}
    {targetEmbedding : witness.base ↪ₑ[L] target}
    (sourceBasis : witness.SMBasis sourceEmbedding ∅ Set.univ)
    (targetBasis : witness.SMBasis targetEmbedding ∅ Set.univ)
    (basisEquiv : sourceBasis.carrier ≃ targetBasis.carrier)
    (element : sourceBasis.carrier) :
    ((witness.basisParameterEquiv sourceBasis targetBasis basisEquiv).toEquiv
      ⟨element.1.1, Set.mem_union_right _ ⟨element.1, element.2, rfl⟩⟩ : target) =
      (basisEquiv element).1.1 := by
  let family := witness.basisParameterFamily sourceBasis targetBasis basisEquiv
  let unionEquiv := family.unionParameterEquiv
  have hsource := witness.basisParameterFamily_sourceUnion sourceBasis targetBasis basisEquiv
  have htarget := witness.basisParameterFamily_targetUnion sourceBasis targetBasis basisEquiv
  let sourceCast : ParameterEquiv (L := L)
      (witness.parameterSet sourceEmbedding sourceBasis.carrier) family.targetUnion :=
    hsource ▸ unionEquiv
  let stage : Finset sourceBasis.carrier := {element}
  have helementStage : element ∈ stage := Finset.mem_singleton_self element
  have hstagePoint : element.1 ∈ basisStageSource witness sourceBasis stage :=
    basisStageSource_mem witness sourceBasis stage element helementStage
  have hstage : element.1.1 ∈ family.source stage :=
    Set.mem_union_right _ ⟨element.1, hstagePoint, rfl⟩
  have hunion : element.1.1 ∈ family.sourceUnion :=
    Set.mem_iUnion.mpr ⟨stage, hstage⟩
  change ((ParameterEquiv.castTarget htarget sourceCast).toEquiv _ : target) = _
  rw [ParameterEquiv.castTarget_apply]
  calc
    (sourceCast.toEquiv _ : target) =
        (unionEquiv.toEquiv ⟨element.1.1, hunion⟩ : target) := by
      simpa only using ParameterEquiv.castSource_apply hsource unionEquiv element.1.1 hunion
    _ = family.unionFun ⟨element.1.1, hunion⟩ := rfl
    _ = ((family.equiv stage).toEquiv ⟨element.1.1, hstage⟩ : target) :=
      family.unionFun_eq_stage _ stage hstage
    _ = (basisEquiv element).1.1 :=
      (witness.finiteBasisExtension sourceBasis targetBasis basisEquiv stage).map_basis element
        helementStage

end StronglyMinimal
end
end Submission.ModelTheory
