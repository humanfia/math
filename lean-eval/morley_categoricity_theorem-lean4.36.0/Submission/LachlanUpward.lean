import Submission.LachlanTransfer

namespace Submission.ModelTheory

open Cardinal FirstOrder FirstOrder.Language

noncomputable section

namespace Lachlan

variable {L : Language.{0, 0}} {T : L.Theory}

abbrev UnaryParameterFormula (model : Theory.ModelType.{0, 0, 0} T) :=
  L[[(Set.univ : Set model)]][[Fin 1]].Sentence

def UnaryParameterFormula.Realization
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model) :=
  { element : model // formula ∈
    typeOverOf (L := L) (Set.univ : Set model) (fun _ : Fin 1 => element) }

def UnaryParameterFormula.IsUncountable
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model) : Prop :=
  ℵ₁ ≤ #(formula.Realization model)

theorem UnaryParameterFormula.realization_nonempty
    (model : Theory.ModelType.{0, 0, 0} T)
    {formula : UnaryParameterFormula model}
    (hformula : formula.IsUncountable model) :
    Nonempty (formula.Realization model) := by
  by_contra hempty
  haveI : IsEmpty (formula.Realization model) := not_nonempty_iff.mp hempty
  have hzero : #(formula.Realization model) = 0 := Cardinal.mk_eq_zero_iff.mpr inferInstance
  unfold UnaryParameterFormula.IsUncountable at hformula
  rw [hzero] at hformula
  exact (not_le_of_gt (Cardinal.aleph_pos 1)) hformula

theorem UnaryParameterFormula.top_uncountable
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : ℵ₁ ≤ #model) :
    (⊤ : UnaryParameterFormula model).IsUncountable model := by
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
  exact hmodel.trans (Cardinal.mk_le_of_injective embedding.injective)

structure LargeSplittingNode (model : Theory.ModelType.{0, 0, 0} T) where
  sentence : UnaryParameterFormula model
  uncountable : sentence.IsUncountable model

noncomputable def largeSplittingSeparator
    (model : Theory.ModelType.{0, 0, 0} T)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsUncountable model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsUncountable model ∧
          (formula ⊓ ∼separator).IsUncountable model)
    (node : LargeSplittingNode model) : UnaryParameterFormula model :=
  Classical.choose (split node.sentence node.uncountable)

theorem largeSplittingSeparator_spec
    (model : Theory.ModelType.{0, 0, 0} T)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsUncountable model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsUncountable model ∧
          (formula ⊓ ∼separator).IsUncountable model)
    (node : LargeSplittingNode model) :
    (node.sentence ⊓ largeSplittingSeparator model split node).IsUncountable model ∧
      (node.sentence ⊓ ∼(largeSplittingSeparator model split node)).IsUncountable model :=
  Classical.choose_spec (split node.sentence node.uncountable)

noncomputable def largeSplittingChild
    (model : Theory.ModelType.{0, 0, 0} T)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsUncountable model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsUncountable model ∧
          (formula ⊓ ∼separator).IsUncountable model)
    (node : LargeSplittingNode model) (bit : Bool) : LargeSplittingNode model where
  sentence := if bit then
    node.sentence ⊓ ∼(largeSplittingSeparator model split node)
  else
    node.sentence ⊓ largeSplittingSeparator model split node
  uncountable := by
    cases bit
    · exact (largeSplittingSeparator_spec model split node).1
    · exact (largeSplittingSeparator_spec model split node).2

noncomputable def largeSplittingTreeNode
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : ℵ₁ ≤ #model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsUncountable model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsUncountable model ∧
          (formula ⊓ ∼separator).IsUncountable model) :
    List Bool → LargeSplittingNode model
  | [] => ⟨⊤, UnaryParameterFormula.top_uncountable model hmodel⟩
  | bit :: path => largeSplittingChild model split
      (largeSplittingTreeNode model hmodel split path) bit

noncomputable def largeSplittingTreeParameterSet
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : ℵ₁ ≤ #model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsUncountable model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsUncountable model ∧
          (formula ⊓ ∼separator).IsUncountable model) : Set model :=
  ⋃ path : List Bool, sentencePresentationParameterSet
    (largeSplittingSeparator model split (largeSplittingTreeNode model hmodel split path))

theorem largeSplittingTreeParameterSet_countable
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : ℵ₁ ≤ #model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsUncountable model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsUncountable model ∧
          (formula ⊓ ∼separator).IsUncountable model) :
    Countable (largeSplittingTreeParameterSet model hmodel split) := by
  have hcount : Set.Countable (largeSplittingTreeParameterSet model hmodel split) :=
    Set.countable_iUnion fun path =>
      (sentencePresentationParameterSet_finite
        (largeSplittingSeparator model split
          (largeSplittingTreeNode model hmodel split path))).countable
  letI : Encodable (largeSplittingTreeParameterSet model hmodel split) := hcount.toEncodable
  infer_instance

theorem largeSplittingSeparator_support
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : ℵ₁ ≤ #model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsUncountable model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsUncountable model ∧
          (formula ⊓ ∼separator).IsUncountable model)
    (path : List Bool) :
    sentencePresentationParameterSet
        (largeSplittingSeparator model split
          (largeSplittingTreeNode model hmodel split path)) ⊆
      largeSplittingTreeParameterSet model hmodel split := by
  intro parameter hparameter
  exact Set.mem_iUnion.2 ⟨path, hparameter⟩

noncomputable def largeSplittingSeparatorSentence
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : ℵ₁ ≤ #model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsUncountable model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsUncountable model ∧
          (formula ⊓ ∼separator).IsUncountable model)
    (path : List Bool) :
    L[[largeSplittingTreeParameterSet model hmodel split]][[Fin 1]].Sentence :=
  sentencePresentationImageSentenceTo
    (largeSplittingSeparator model split
      (largeSplittingTreeNode model hmodel split path))
    (largeSplittingSeparator_support model hmodel split path)

noncomputable def largeSplittingTreeSentence
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : ℵ₁ ≤ #model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsUncountable model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsUncountable model ∧
          (formula ⊓ ∼separator).IsUncountable model) :
    List Bool → L[[largeSplittingTreeParameterSet model hmodel split]][[Fin 1]].Sentence
  | [] => ⊤
  | bit :: path => if bit then
      largeSplittingTreeSentence model hmodel split path ⊓
        ∼(largeSplittingSeparatorSentence model hmodel split path)
    else
      largeSplittingTreeSentence model hmodel split path ⊓
        largeSplittingSeparatorSentence model hmodel split path

theorem largeSplittingTreeSentence_map
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : ℵ₁ ≤ #model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsUncountable model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsUncountable model ∧
          (formula ⊓ ∼separator).IsUncountable model)
    (path : List Bool) :
    (parameterInclusionVariablesLHom (L := L) (Set.subset_univ _) (Fin 1)).onSentence
        (largeSplittingTreeSentence model hmodel split path) =
      (largeSplittingTreeNode model hmodel split path).sentence := by
  induction path with
  | nil =>
      rfl
  | cons bit path ih =>
      cases bit
      · change (parameterInclusionVariablesLHom (L := L)
            (Set.subset_univ _) (Fin 1)).onSentence
            (largeSplittingTreeSentence model hmodel split path) ⊓
          (parameterInclusionVariablesLHom (L := L)
            (Set.subset_univ _) (Fin 1)).onSentence
            (largeSplittingSeparatorSentence model hmodel split path) =
        (largeSplittingTreeNode model hmodel split path).sentence ⊓
          largeSplittingSeparator model split
            (largeSplittingTreeNode model hmodel split path)
        rw [ih]
        exact congrArg
          ((largeSplittingTreeNode model hmodel split path).sentence ⊓ ·)
          (sentencePresentationImageSentenceTo_map
            (largeSplittingSeparator model split
              (largeSplittingTreeNode model hmodel split path))
            (largeSplittingSeparator_support model hmodel split path)
            (Set.subset_univ _))
      · change (parameterInclusionVariablesLHom (L := L)
            (Set.subset_univ _) (Fin 1)).onSentence
            (largeSplittingTreeSentence model hmodel split path) ⊓
          ∼((parameterInclusionVariablesLHom (L := L)
            (Set.subset_univ _) (Fin 1)).onSentence
              (largeSplittingSeparatorSentence model hmodel split path)) =
        (largeSplittingTreeNode model hmodel split path).sentence ⊓
          ∼(largeSplittingSeparator model split
            (largeSplittingTreeNode model hmodel split path))
        rw [ih]
        exact congrArg
          (fun sentence =>
            (largeSplittingTreeNode model hmodel split path).sentence ⊓ ∼sentence)
          (sentencePresentationImageSentenceTo_map
            (largeSplittingSeparator model split
              (largeSplittingTreeNode model hmodel split path))
            (largeSplittingSeparator_support model hmodel split path)
            (Set.subset_univ _))

theorem largeSplittingTreeSentence_nonempty
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : ℵ₁ ≤ #model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsUncountable model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsUncountable model ∧
          (formula ⊓ ∼separator).IsUncountable model)
    (path : List Bool) :
    ((TheoryOver (L := L) (largeSplittingTreeParameterSet model hmodel split)).typesWith
      (largeSplittingTreeSentence model hmodel split path)).Nonempty := by
  let node := largeSplittingTreeNode model hmodel split path
  let realization := Classical.choice
    (UnaryParameterFormula.realization_nonempty model node.uncountable)
  let fullType := typeOverOf (L := L) (Set.univ : Set model)
    (fun _ : Fin 1 => realization.1)
  let restrictedType :
      TypeOver (L := L) (largeSplittingTreeParameterSet model hmodel split) (Fin 1) :=
    restrictType (B := largeSplittingTreeParameterSet model hmodel split)
      (A := Set.univ) (Set.subset_univ _) fullType
  refine ⟨restrictedType, ?_⟩
  change largeSplittingTreeSentence model hmodel split path ∈ restrictedType
  rw [mem_restrictType_iff, largeSplittingTreeSentence_map]
  exact realization.2

theorem largeSplittingChild_subset_parent
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : ℵ₁ ≤ #model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsUncountable model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsUncountable model ∧
          (formula ⊓ ∼separator).IsUncountable model)
    (path : List Bool) (bit : Bool) :
    (TheoryOver (L := L) (largeSplittingTreeParameterSet model hmodel split)).typesWith
        (largeSplittingTreeSentence model hmodel split (bit :: path)) ⊆
      (TheoryOver (L := L) (largeSplittingTreeParameterSet model hmodel split)).typesWith
        (largeSplittingTreeSentence model hmodel split path) := by
  intro type htype
  cases bit <;>
    simp only [largeSplittingTreeSentence, Bool.false_eq_true, if_false, if_true] at htype <;>
    rw [Theory.CompleteType.typesWith_inf] at htype <;>
    exact htype.1

theorem largeSplittingBranch_iInter_nonempty
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : ℵ₁ ≤ #model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsUncountable model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsUncountable model ∧
          (formula ⊓ ∼separator).IsUncountable model)
    (branch : ℕ → Bool) :
    (⋂ n : ℕ,
      (TheoryOver (L := L) (largeSplittingTreeParameterSet model hmodel split)).typesWith
        (largeSplittingTreeSentence model hmodel split
          (nonisolatedSplittingBranchPath branch n))).Nonempty := by
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
  · intro n
    exact largeSplittingChild_subset_parent model hmodel split
      (nonisolatedSplittingBranchPath branch n) (branch n)
  · intro n
    exact largeSplittingTreeSentence_nonempty model hmodel split _
  · exact (CompleteType.isClosed_typesWith _).isCompact
  · intro n
    exact CompleteType.isClosed_typesWith _

noncomputable def largeSplittingBranchType
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : ℵ₁ ≤ #model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsUncountable model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsUncountable model ∧
          (formula ⊓ ∼separator).IsUncountable model)
    (branch : ℕ → Bool) :
    TypeOver (L := L) (largeSplittingTreeParameterSet model hmodel split) (Fin 1) :=
  Classical.choose (largeSplittingBranch_iInter_nonempty model hmodel split branch)

theorem largeSplittingBranchType_mem
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : ℵ₁ ≤ #model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsUncountable model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsUncountable model ∧
          (formula ⊓ ∼separator).IsUncountable model)
    (branch : ℕ → Bool) (n : ℕ) :
    largeSplittingTreeSentence model hmodel split
        (nonisolatedSplittingBranchPath branch n) ∈
      largeSplittingBranchType model hmodel split branch :=
  Set.mem_iInter.mp
    (Classical.choose_spec
      (largeSplittingBranch_iInter_nonempty model hmodel split branch)) n

theorem largeSplittingBranchType_injective
    (model : Theory.ModelType.{0, 0, 0} T) (hmodel : ℵ₁ ≤ #model)
    (split : ∀ formula : UnaryParameterFormula model,
      formula.IsUncountable model →
      ∃ separator : UnaryParameterFormula model,
        (formula ⊓ separator).IsUncountable model ∧
          (formula ⊓ ∼separator).IsUncountable model) :
    Function.Injective (largeSplittingBranchType model hmodel split) := by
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
  have hleft := largeSplittingBranchType_mem model hmodel split left (n + 1)
  have hright := largeSplittingBranchType_mem model hmodel split right (n + 1)
  change largeSplittingTreeSentence model hmodel split
      (left n :: nonisolatedSplittingBranchPath left n) ∈
    largeSplittingBranchType model hmodel split left at hleft
  change largeSplittingTreeSentence model hmodel split
      (right n :: nonisolatedSplittingBranchPath right n) ∈
    largeSplittingBranchType model hmodel split right at hright
  rw [← hpath] at hright
  cases hl : left n <;> cases hr : right n
  · exact hdiff (hl.trans hr.symm)
  · simp only [largeSplittingTreeSentence, hl, hr, Bool.false_eq_true,
      if_false, if_true] at hleft hright
    have hseparator := CompleteType.right_mem_of_inf_mem hleft
    have hnotRight := CompleteType.right_mem_of_inf_mem hright
    have hnotLeft :
        ∼(largeSplittingSeparatorSentence model hmodel split
          (nonisolatedSplittingBranchPath left n)) ∈
        largeSplittingBranchType model hmodel split left := by
      rw [hequal]
      exact hnotRight
    exact (Theory.CompleteType.not_mem_iff _ _).mp hnotLeft hseparator
  · simp only [largeSplittingTreeSentence, hl, hr, Bool.false_eq_true,
      if_false, if_true] at hleft hright
    have hnotLeft := CompleteType.right_mem_of_inf_mem hleft
    have hseparatorRight := CompleteType.right_mem_of_inf_mem hright
    have hseparatorLeft :
        largeSplittingSeparatorSentence model hmodel split
          (nonisolatedSplittingBranchPath left n) ∈
        largeSplittingBranchType model hmodel split left := by
      rw [hequal]
      exact hseparatorRight
    exact (Theory.CompleteType.not_mem_iff _ _).mp hnotLeft hseparatorLeft
  · exact hdiff (hl.trans hr.symm)

theorem OmegaStable.exists_quasiminimalFormula
    (hω : OmegaStable T) (model : Theory.ModelType.{0, 0, 0} T)
    (hmodel : ℵ₁ ≤ #model) :
    ∃ formula : UnaryParameterFormula model,
      formula.IsUncountable model ∧
        ∀ separator : UnaryParameterFormula model,
          ¬(formula ⊓ separator).IsUncountable model ∨
            ¬(formula ⊓ ∼separator).IsUncountable model := by
  by_contra hresult
  push Not at hresult
  let parameters := largeSplittingTreeParameterSet model hmodel hresult
  letI : Countable parameters :=
    largeSplittingTreeParameterSet_countable model hmodel hresult
  have hbranches : #(ℕ → Bool) ≤
      #(TypeOver (L := L) parameters (Fin 1)) :=
    Cardinal.mk_le_of_injective
      (largeSplittingBranchType_injective model hmodel hresult)
  have hcountable : #(ℕ → Bool) ≤ ℵ₀ :=
    hbranches.trans (hω model parameters Cardinal.mk_le_aleph0)
  rw [mk_nat_bool_eq_continuum] at hcountable
  exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hcountable

def UnaryParameterFormula.realizationSet
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model) : Set model :=
  { element | formula ∈
    typeOverOf (L := L) (Set.univ : Set model) (fun _ : Fin 1 => element) }

theorem UnaryParameterFormula.isUncountable_iff_not_countable
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model) :
    formula.IsUncountable model ↔ ¬(formula.realizationSet model).Countable := by
  change ℵ₁ ≤ #(formula.realizationSet model) ↔
    ¬(formula.realizationSet model).Countable
  rw [Cardinal.aleph_one_le_iff, ← Cardinal.le_aleph0_iff_set_countable, not_le]

theorem UnaryParameterFormula.not_isUncountable_iff_countable
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model) :
    ¬formula.IsUncountable model ↔ (formula.realizationSet model).Countable := by
  simpa only [Classical.not_not] using
    not_congr (UnaryParameterFormula.isUncountable_iff_not_countable model formula)

theorem CompleteType.not_not_mem_iff {K : Language} {S : K.Theory} {β : Type}
    (type : S.CompleteType β) (formula : K[[β]].Sentence) :
    ∼∼formula ∈ type ↔ formula ∈ type := by
  constructor
  · intro hnotNot
    by_contra hformula
    have hnot : ∼formula ∈ type := (type.not_mem_iff formula).mpr hformula
    exact (type.not_mem_iff (∼formula)).mp hnotNot hnot
  · intro hformula
    apply (type.not_mem_iff (∼formula)).mpr
    intro hnot
    exact (type.not_mem_iff formula).mp hnot hformula

noncomputable def UnaryParameterFormula.realizationEquiv
    (model : Theory.ModelType.{0, 0, 0} T)
    {first second : UnaryParameterFormula model}
    (hequivalent : ∀ element : model,
      first ∈ typeOverOf (L := L) (Set.univ : Set model) (fun _ : Fin 1 => element) ↔
        second ∈ typeOverOf (L := L) (Set.univ : Set model)
          (fun _ : Fin 1 => element)) :
    first.Realization model ≃ second.Realization model where
  toFun element := ⟨element.1, (hequivalent element.1).mp element.2⟩
  invFun element := ⟨element.1, (hequivalent element.1).mpr element.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem UnaryParameterFormula.inf_not_not_uncountable_iff
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula separator : UnaryParameterFormula model) :
    (formula ⊓ ∼∼separator).IsUncountable model ↔
      (formula ⊓ separator).IsUncountable model := by
  have hequivalent (element : model) :
      formula ⊓ ∼∼separator ∈
          typeOverOf (L := L) (Set.univ : Set model) (fun _ : Fin 1 => element) ↔
        formula ⊓ separator ∈
          typeOverOf (L := L) (Set.univ : Set model) (fun _ : Fin 1 => element) := by
    let type := typeOverOf (L := L) (Set.univ : Set model)
      (fun _ : Fin 1 => element)
    change type ∈ (TheoryOver (L := L) (Set.univ : Set model)).typesWith
        (formula ⊓ ∼∼separator) ↔
      type ∈ (TheoryOver (L := L) (Set.univ : Set model)).typesWith
        (formula ⊓ separator)
    rw [Theory.CompleteType.typesWith_inf, Theory.CompleteType.typesWith_inf]
    exact and_congr_right fun _ => CompleteType.not_not_mem_iff type separator
  unfold UnaryParameterFormula.IsUncountable
  rw [Cardinal.mk_congr
    (UnaryParameterFormula.realizationEquiv model hequivalent)]

def coCountableTypeTheory
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model) :
    L[[(Set.univ : Set model)]][[Fin 1]].Theory :=
  { sentence | ¬(formula ⊓ ∼sentence).IsUncountable model }

theorem coCountableTypeTheory_isSatisfiable
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model) :
    (coCountableTypeTheory model formula).IsSatisfiable := by
  classical
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro fragment hfragment
  have hsmall (sentence : fragment) :
      ((formula ⊓ ∼sentence.1).realizationSet model).Countable := by
    exact (UnaryParameterFormula.not_isUncountable_iff_countable model _).mp
      (hfragment sentence.2)
  let bad : Set model := ⋃ sentence : fragment,
    (formula ⊓ ∼sentence.1).realizationSet model
  have hbad : bad.Countable := Set.countable_iUnion hsmall
  have hlarge : ¬(formula.realizationSet model).Countable :=
    (UnaryParameterFormula.isUncountable_iff_not_countable model formula).mp hformula
  have hnsubset : ¬formula.realizationSet model ⊆ bad :=
    fun hsubset => hlarge (hbad.mono hsubset)
  obtain ⟨element, helementFormula, helementBad⟩ := Set.not_subset.mp hnsubset
  let values : Fin 1 → model := fun _ => element
  letI : (constantsOn (Fin 1)).Structure model := constantsOn.structure values
  have hmodel : model ⊨ (fragment : L[[(Set.univ : Set model)]][[Fin 1]].Theory) := by
    rw [Theory.model_iff]
    intro sentence hsentence
    let indexed : fragment := ⟨sentence, hsentence⟩
    have hnotBad : element ∉
        (formula ⊓ ∼sentence).realizationSet model := by
      intro hbadSentence
      exact helementBad (Set.mem_iUnion.2 ⟨indexed, hbadSentence⟩)
    let type := typeOverOf (L := L) (Set.univ : Set model) values
    have hsentenceType : sentence ∈ type := by
      rcases type.mem_or_not_mem sentence with hsentenceType | hnotSentence
      · exact hsentenceType
      · exfalso
        apply hnotBad
        change type ∈ (TheoryOver (L := L) (Set.univ : Set model)).typesWith
          (formula ⊓ ∼sentence)
        rw [Theory.CompleteType.typesWith_inf]
        exact ⟨helementFormula, hnotSentence⟩
    exact (mem_typeOf_iff_realize_sentence values sentence).mp hsentenceType
  letI : model ⊨ (fragment : L[[(Set.univ : Set model)]][[Fin 1]].Theory) := hmodel
  exact Theory.Model.isSatisfiable model

theorem coCountableTypeTheory_base_subset
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model) :
    (L[[(Set.univ : Set model)]].lhomWithConstants (Fin 1)).onTheory
        (TheoryOver (L := L) (Set.univ : Set model)) ⊆
      coCountableTypeTheory model formula := by
  intro sentence hsentence huncountable
  obtain ⟨realization⟩ :=
    UnaryParameterFormula.realization_nonempty model huncountable
  have hparts :
      formula ∈ typeOverOf (L := L) (Set.univ : Set model)
          (fun _ : Fin 1 => realization.1) ∧
        ∼sentence ∈ typeOverOf (L := L) (Set.univ : Set model)
          (fun _ : Fin 1 => realization.1) := by
    have hparts := realization.2
    change typeOverOf (L := L) (Set.univ : Set model)
        (fun _ : Fin 1 => realization.1) ∈
      (TheoryOver (L := L) (Set.univ : Set model)).typesWith
        (formula ⊓ ∼sentence) at hparts
    rwa [Theory.CompleteType.typesWith_inf] at hparts
  have hbase : sentence ∈ typeOverOf (L := L) (Set.univ : Set model)
      (fun _ : Fin 1 => realization.1) :=
    (typeOverOf (L := L) (Set.univ : Set model)
      (fun _ : Fin 1 => realization.1)).subset hsentence
  exact (Theory.CompleteType.not_mem_iff _ _).mp hparts.2 hbase

noncomputable def coCountableType
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model) :
    TypeOver (L := L) (Set.univ : Set model) (Fin 1) where
  toTheory := coCountableTypeTheory model formula
  subset' := coCountableTypeTheory_base_subset model formula
  isMaximal' := by
    refine ⟨coCountableTypeTheory_isSatisfiable model formula hformula, ?_⟩
    intro sentence
    rcases hquasiminimal sentence with hsmall | hsmall
    · right
      change ¬(formula ⊓ ∼∼sentence).IsUncountable model
      rwa [UnaryParameterFormula.inf_not_not_uncountable_iff]
    · exact Or.inl hsmall

theorem coCountableType_countable_realized
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model)
    (sentences : Set L[[(Set.univ : Set model)]][[Fin 1]].Sentence)
    (hcountable : sentences.Countable)
    (hsub : sentences ⊆ coCountableType model formula hformula hquasiminimal) :
    ∃ element : model,
      ∀ sentence ∈ sentences,
        sentence ∈ typeOverOf (L := L) (Set.univ : Set model)
          (fun _ : Fin 1 => element) := by
  let bad : Set model := ⋃ sentence : sentences,
    (formula ⊓ ∼sentence.1).realizationSet model
  letI : Encodable sentences := hcountable.toEncodable
  have hsmall (sentence : sentences) :
      ((formula ⊓ ∼sentence.1).realizationSet model).Countable := by
    exact (UnaryParameterFormula.not_isUncountable_iff_countable model _).mp
      (hsub sentence.2)
  have hbad : bad.Countable := Set.countable_iUnion hsmall
  have hlarge : ¬(formula.realizationSet model).Countable :=
    (UnaryParameterFormula.isUncountable_iff_not_countable model formula).mp hformula
  have hnsubset : ¬formula.realizationSet model ⊆ bad :=
    fun hsubset => hlarge (hbad.mono hsubset)
  obtain ⟨element, helementFormula, helementBad⟩ := Set.not_subset.mp hnsubset
  refine ⟨element, ?_⟩
  intro sentence hsentence
  let type := typeOverOf (L := L) (Set.univ : Set model) (fun _ : Fin 1 => element)
  rcases type.mem_or_not_mem sentence with hsentenceType | hnotSentence
  · exact hsentenceType
  · exfalso
    apply helementBad
    apply Set.mem_iUnion.2
    refine ⟨⟨sentence, hsentence⟩, ?_⟩
    change type ∈ (TheoryOver (L := L) (Set.univ : Set model)).typesWith
      (formula ⊓ ∼sentence)
    rw [Theory.CompleteType.typesWith_inf]
    exact ⟨helementFormula, hnotSentence⟩

def equalParameterSentence
    (model : Theory.ModelType.{0, 0, 0} T) (element : model) :
    UnaryParameterFormula model :=
  Formula.equivSentence
    ((Term.var (0 : Fin 1)).equal
      ((L.con ⟨element, Set.mem_univ element⟩).term :
        L[[(Set.univ : Set model)]].Term (Fin 1)))

theorem equalParameterSentence_mem_typeOverOf_iff
    (model : Theory.ModelType.{0, 0, 0} T) (element candidate : model) :
    equalParameterSentence model element ∈
        typeOverOf (L := L) (Set.univ : Set model) (fun _ : Fin 1 => candidate) ↔
      candidate = element := by
  unfold equalParameterSentence
  unfold typeOverOf
  rw [Theory.CompleteType.formula_mem_typeOf]
  simp

theorem equalParameterSentence_realizationSet_countable
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model) (element : model) :
    ((formula ⊓ equalParameterSentence model element).realizationSet model).Countable := by
  apply Set.countable_singleton element |>.mono
  intro candidate hcandidate
  have hright : equalParameterSentence model element ∈
      typeOverOf (L := L) (Set.univ : Set model) (fun _ : Fin 1 => candidate) := by
    let type := typeOverOf (L := L) (Set.univ : Set model)
      (fun _ : Fin 1 => candidate)
    change type ∈ (TheoryOver (L := L) (Set.univ : Set model)).typesWith
      (formula ⊓ equalParameterSentence model element) at hcandidate
    rw [Theory.CompleteType.typesWith_inf] at hcandidate
    exact hcandidate.2
  simpa [equalParameterSentence_mem_typeOverOf_iff] using
    (equalParameterSentence_mem_typeOverOf_iff model element candidate).mp hright

theorem coCountableType_not_equalParameter
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model)
    (element : model) :
    ∼(equalParameterSentence model element) ∈
      coCountableType model formula hformula hquasiminimal := by
  change ¬(formula ⊓ ∼∼(equalParameterSentence model element)).IsUncountable model
  rw [UnaryParameterFormula.inf_not_not_uncountable_iff]
  exact (UnaryParameterFormula.not_isUncountable_iff_countable model _).mpr
    (equalParameterSentence_realizationSet_countable model formula element)

noncomputable def coCountableParameterModel
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model) :
    Theory.ModelType.{0, 0, 0} (TheoryOver (L := L) (Set.univ : Set model)) :=
  realizingModel (coCountableType model formula hformula hquasiminimal)

noncomputable def coCountablePoint
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model) :
    coCountableParameterModel model formula hformula hquasiminimal :=
  realizingTuple (coCountableType model formula hformula hquasiminimal) 0

theorem coCountablePoint_type
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model) :
    (TheoryOver (L := L) (Set.univ : Set model)).typeOf
        (fun _ : Fin 1 => coCountablePoint model formula hformula hquasiminimal) =
      coCountableType model formula hformula hquasiminimal := by
  let type := coCountableType model formula hformula hquasiminimal
  have htype := typeOf_realizingTuple type
  have htuple : realizingTuple type =
      fun _ : Fin 1 => coCountablePoint model formula hformula hquasiminimal := by
    funext index
    exact congrArg (realizingTuple type) (Subsingleton.elim index 0)
  rwa [htuple] at htype

noncomputable def parameterTheoryReduct
    {source : Theory.ModelType.{0, 0, 0} T}
    (model : Theory.ModelType.{0, 0, 0}
      (TheoryOver (L := L) (Set.univ : Set source))) :
    Theory.ModelType.{0, 0, 0} T :=
  let theoryImageModel : Theory.ModelType.{0, 0, 0}
      ((L.lhomWithConstants (Set.univ : Set source)).onTheory T) :=
    (model.is_model.mono (Rich.theory_image_subset_theoryOver Set.univ)).bundled
  theoryImageModel.reduct (L.lhomWithConstants (Set.univ : Set source))

noncomputable def parameterSetTheoryReduct
    {source : Theory.ModelType.{0, 0, 0} T} {parameters : Set source}
    (model : Theory.ModelType.{0, 0, 0} (TheoryOver (L := L) parameters)) :
    Theory.ModelType.{0, 0, 0} T :=
  let theoryImageModel : Theory.ModelType.{0, 0, 0}
      ((L.lhomWithConstants parameters).onTheory T) :=
    (model.is_model.mono (Rich.theory_image_subset_theoryOver parameters)).bundled
  theoryImageModel.reduct (L.lhomWithConstants parameters)

noncomputable def coCountableAmbientModel
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model) :
    Theory.ModelType.{0, 0, 0} T :=
  parameterTheoryReduct
    (coCountableParameterModel model formula hformula hquasiminimal)

set_option backward.isDefEq.respectTransparency false in
noncomputable def coCountableSourceEmbedding
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model) :
    model ↪ₑ[L] coCountableAmbientModel model formula hformula hquasiminimal :=
  (ModelType.parameterEquiv
    (coCountableParameterModel model formula hformula hquasiminimal)).elementaryEmbeddingOfSourceUniv

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem coCountableSourceEmbedding_apply
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model)
    (element : model) :
    coCountableSourceEmbedding model formula hformula hquasiminimal element =
      parameterValue (L := L)
        (P := coCountableParameterModel model formula hformula hquasiminimal)
        ⟨element, Set.mem_univ element⟩ := by
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem coCountablePoint_not_mem_source
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model) :
    coCountablePoint model formula hformula hquasiminimal ∉
      Set.range (coCountableSourceEmbedding model formula hformula hquasiminimal) := by
  rintro ⟨element, helement⟩
  let parameterModel := coCountableParameterModel model formula hformula hquasiminimal
  let point := coCountablePoint model formula hformula hquasiminimal
  let tuple : Fin 1 → parameterModel := fun _ => point
  have hnotEqual : ∼(equalParameterSentence model element) ∈
      (TheoryOver (L := L) (Set.univ : Set model)).typeOf tuple := by
    rw [coCountablePoint_type]
    exact coCountableType_not_equalParameter model formula hformula hquasiminimal element
  have hequal : equalParameterSentence model element ∈
      (TheoryOver (L := L) (Set.univ : Set model)).typeOf tuple := by
    rw [mem_typeOf_iff_realize_sentence]
    simp [equalParameterSentence]
    change point = parameterValue (L := L) (P := parameterModel)
      ⟨element, Set.mem_univ element⟩
    exact helement.symm
  exact (Theory.CompleteType.not_mem_iff _ _).mp hnotEqual hequal

noncomputable def restrictedCoCountableType
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model)
    (parameters : Set model) : TypeOver (L := L) parameters (Fin 1) :=
  restrictType (B := parameters) (A := Set.univ) (Set.subset_univ _)
    (coCountableType model formula hformula hquasiminimal)

def restrictedCoCountableSentences
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model)
    (parameters : Set model) :
    Set L[[(Set.univ : Set model)]][[Fin 1]].Sentence :=
  (parameterInclusionVariablesLHom (L := L) (Set.subset_univ parameters)
      (Fin 1)).onTheory
    (restrictedCoCountableType model formula hformula hquasiminimal parameters)

theorem restrictedCoCountableSentences_countable
    (hL : L.card ≤ ℵ₀)
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model)
    (parameters : Set model) [Countable parameters] :
    (restrictedCoCountableSentences model formula hformula hquasiminimal parameters).Countable := by
  letI : Countable L.Symbols := countable_symbols_of_card_le hL
  have hsource :
      (restrictedCoCountableType model formula hformula hquasiminimal parameters :
        Set L[[parameters]][[Fin 1]].Sentence).Countable :=
    Set.to_countable _
  exact hsource.image
    (parameterInclusionVariablesLHom (L := L) (Set.subset_univ parameters)
      (Fin 1)).onSentence

theorem restrictedCoCountableSentences_subset
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model)
    (parameters : Set model) :
    restrictedCoCountableSentences model formula hformula hquasiminimal parameters ⊆
      coCountableType model formula hformula hquasiminimal := by
  intro sentence hsentence
  rw [restrictedCoCountableSentences, LHom.mem_onTheory] at hsentence
  obtain ⟨sourceSentence, hsourceSentence, rfl⟩ := hsentence
  exact (mem_restrictType_iff (Set.subset_univ parameters)
    (coCountableType model formula hformula hquasiminimal) sourceSentence).mp
      hsourceSentence

theorem exists_coCountableClone
    (hL : L.card ≤ ℵ₀)
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model)
    (parameters : Set model) [Countable parameters] :
    ∃ element : model,
      typeOverOf (L := L) parameters (fun _ : Fin 1 => element) =
        restrictedCoCountableType model formula hformula hquasiminimal parameters := by
  let sentences :=
    restrictedCoCountableSentences model formula hformula hquasiminimal parameters
  obtain ⟨element, helement⟩ := coCountableType_countable_realized model formula hformula
    hquasiminimal sentences
    (restrictedCoCountableSentences_countable hL model formula hformula hquasiminimal parameters)
    (restrictedCoCountableSentences_subset model formula hformula hquasiminimal parameters)
  refine ⟨element, ?_⟩
  apply SetLike.ext
  intro sentence
  let targetType := typeOverOf (L := L) parameters (fun _ : Fin 1 => element)
  let sourceType := restrictedCoCountableType model formula hformula hquasiminimal parameters
  constructor
  · intro htarget
    by_contra hsource
    have hsourceNot : ∼sentence ∈ sourceType :=
      (sourceType.not_mem_iff sentence).mpr hsource
    have hmappedNot :
        (parameterInclusionVariablesLHom (L := L) (Set.subset_univ parameters)
          (Fin 1)).onSentence (∼sentence) ∈ sentences := by
      dsimp only [sentences]
      rw [restrictedCoCountableSentences, LHom.mem_onTheory]
      exact ⟨∼sentence, hsourceNot, rfl⟩
    have hfullNot := helement _ hmappedNot
    have hnot : ∼sentence ∈ targetType := by
      dsimp only [targetType]
      unfold typeOverOf
      rw [mem_typeOf_iff_realize_sentence]
      apply (realize_parameterInclusionVariables_base
        (Set.subset_univ parameters) (fun _ : Fin 1 => element) (∼sentence)).mp
      exact (mem_typeOf_iff_realize_sentence
        (fun _ : Fin 1 => element) _).mp hfullNot
    exact (targetType.not_mem_iff sentence).mp hnot htarget
  · intro hsource
    have hmapped :
        (parameterInclusionVariablesLHom (L := L) (Set.subset_univ parameters)
          (Fin 1)).onSentence sentence ∈ sentences := by
      dsimp only [sentences]
      rw [restrictedCoCountableSentences, LHom.mem_onTheory]
      exact ⟨sentence, hsource, rfl⟩
    have hfull := helement _ hmapped
    unfold typeOverOf
    rw [mem_typeOf_iff_realize_sentence]
    apply (realize_parameterInclusionVariables_base
      (Set.subset_univ parameters) (fun _ : Fin 1 => element) sentence).mp
    exact (mem_typeOf_iff_realize_sentence
      (fun _ : Fin 1 => element) _).mp hfull

def reductParameterElementaryEmbedding
    {source target : Type} {parameters : Set target}
    [L[[parameters]].Structure source] [L[[parameters]].Structure target]
    (embedding : source ↪ₑ[L[[parameters]]] target) :
    letI : L.Structure source := (L.lhomWithConstants parameters).reduct source
    letI : L.Structure target := (L.lhomWithConstants parameters).reduct target
    source ↪ₑ[L] target := by
  letI : L.Structure source := (L.lhomWithConstants parameters).reduct source
  letI : L.Structure target := (L.lhomWithConstants parameters).reduct target
  exact {
    toFun := embedding
    map_formula' := by
      intro arity formula tuple
      rw [← (L.lhomWithConstants parameters).realize_onFormula formula,
        ← (L.lhomWithConstants parameters).realize_onFormula formula]
      exact embedding.map_formula _ _
  }

noncomputable def coCountableImage
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model) :
    Set (coCountableAmbientModel model formula hformula hquasiminimal) :=
  Set.range (coCountableSourceEmbedding model formula hformula hquasiminimal)

noncomputable def coCountableAtomicBase
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model) :
    Set (coCountableAmbientModel model formula hformula hquasiminimal) :=
  adjoinTuple (coCountableImage model formula hformula hquasiminimal)
    (fun _ : Fin 1 => coCountablePoint model formula hformula hquasiminimal)

noncomputable def coCountableAtomicParameterModel
    (hω : OmegaStable T)
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model) :
    Theory.ModelType.{0, 0, 0}
      (TheoryOver (L := L) (coCountableAtomicBase model formula hformula hquasiminimal)) :=
  atomicModelOver hω (coCountableAmbientModel model formula hformula hquasiminimal)
    (coCountableAtomicBase model formula hformula hquasiminimal)

noncomputable def coCountableAtomicModel
    (hω : OmegaStable T)
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model) :
    Theory.ModelType.{0, 0, 0} T :=
  (atomicSelectedElementarySubstructure hω
    (coCountableAmbientModel model formula hformula hquasiminimal)
    (coCountableAtomicBase model formula hformula hquasiminimal)).toModel T

noncomputable def coCountableAtomicToAmbient
    (hω : OmegaStable T)
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model) :
    coCountableAtomicModel hω model formula hformula hquasiminimal ↪ₑ[L]
      coCountableAmbientModel model formula hformula hquasiminimal :=
  (atomicSelectedElementarySubstructure hω
    (coCountableAmbientModel model formula hformula hquasiminimal)
    (coCountableAtomicBase model formula hformula hquasiminimal)).subtype

@[simp]
theorem coCountableAtomicToAmbient_apply
    (hω : OmegaStable T)
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model)
    (element : coCountableAtomicModel hω model formula hformula hquasiminimal) :
    coCountableAtomicToAmbient hω model formula hformula hquasiminimal element =
      element.1 := by
  rfl

noncomputable def coCountableAtomicSourceValue
    (hω : OmegaStable T)
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model)
    (element : model) :
    coCountableAtomicModel hω model formula hformula hquasiminimal :=
  ⟨coCountableSourceEmbedding model formula hformula hquasiminimal element,
    subset_atomicSelectedSet hω
      (coCountableAmbientModel model formula hformula hquasiminimal)
      (coCountableAtomicBase model formula hformula hquasiminimal)
      (Set.mem_union_left _ ⟨element, rfl⟩)⟩

noncomputable def coCountableAtomicEmbedding
    (hω : OmegaStable T)
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model) :
    model ↪ₑ[L] coCountableAtomicModel hω model formula hformula hquasiminimal where
  toFun := coCountableAtomicSourceValue hω model formula hformula hquasiminimal
  map_formula' := by
    intro arity sourceFormula tuple
    let sourceEmbedding := coCountableSourceEmbedding model formula hformula hquasiminimal
    let atomicEmbedding := coCountableAtomicToAmbient hω model formula hformula hquasiminimal
    have hsource := sourceEmbedding.map_formula sourceFormula tuple
    have hatomic := atomicEmbedding.map_formula sourceFormula
      (coCountableAtomicSourceValue hω model formula hformula hquasiminimal ∘ tuple)
    have hvalues :
        atomicEmbedding ∘
            (coCountableAtomicSourceValue hω model formula hformula hquasiminimal ∘ tuple) =
          sourceEmbedding ∘ tuple := by
      funext index
      rfl
    rw [hvalues] at hatomic
    exact hatomic.symm.trans hsource

@[simp]
theorem coCountableAtomicEmbedding_apply
    (hω : OmegaStable T)
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model)
    (element : model) :
    coCountableAtomicToAmbient hω model formula hformula hquasiminimal
        (coCountableAtomicEmbedding hω model formula hformula hquasiminimal element) =
      coCountableSourceEmbedding model formula hformula hquasiminimal element := by
  exact coCountableAtomicToAmbient_apply hω model formula hformula hquasiminimal _

noncomputable def coCountableAtomicNewPoint
    (hω : OmegaStable T)
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model) :
    coCountableAtomicModel hω model formula hformula hquasiminimal :=
  ⟨coCountablePoint model formula hformula hquasiminimal,
    subset_atomicSelectedSet hω
      (coCountableAmbientModel model formula hformula hquasiminimal)
      (coCountableAtomicBase model formula hformula hquasiminimal)
      (Set.mem_union_right _ (Set.mem_range_self 0))⟩

theorem coCountableAtomicEmbedding_not_surjective
    (hω : OmegaStable T)
    (model : Theory.ModelType.{0, 0, 0} T)
    (formula : UnaryParameterFormula model)
    (hformula : formula.IsUncountable model)
    (hquasiminimal : ∀ separator : UnaryParameterFormula model,
      ¬(formula ⊓ separator).IsUncountable model ∨
        ¬(formula ⊓ ∼separator).IsUncountable model) :
    ¬Function.Surjective
      (coCountableAtomicEmbedding hω model formula hformula hquasiminimal) := by
  intro hsurjective
  obtain ⟨element, helement⟩ := hsurjective
    (coCountableAtomicNewPoint hω model formula hformula hquasiminimal)
  apply coCountablePoint_not_mem_source model formula hformula hquasiminimal
  refine ⟨element, ?_⟩
  have happly := congrArg
    (coCountableAtomicToAmbient hω model formula hformula hquasiminimal) helement
  change coCountableSourceEmbedding model formula hformula hquasiminimal element =
    coCountablePoint model formula hformula hquasiminimal at happly
  exact happly

structure SolutionPreservingExtension
    (source : Theory.ModelType.{0, 0, 0} T)
    (arity : ℕ) (distinguishedFormula : L.Formula (Fin 1 ⊕ Fin arity))
    (parameters : Fin arity → source) where
  target : Theory.ModelType.{0, 0, 0} T
  embedding : source ↪ₑ[L] target
  proper : ¬Function.Surjective embedding
  reflects : ∀ element : target,
    distinguishedFormula.Realize
        (Sum.elim (fun _ : Fin 1 => element) (embedding ∘ parameters)) →
      ∃ sourceElement : source,
        distinguishedFormula.Realize
          (Sum.elim (fun _ : Fin 1 => sourceElement) parameters) ∧
        embedding sourceElement = element

namespace SolutionPreservingExtension

variable {source : Theory.ModelType.{0, 0, 0} T}
  {arity : ℕ} {distinguishedFormula : L.Formula (Fin 1 ⊕ Fin arity)}
  {parameters : Fin arity → source}

def solutionEquiv
    (extension : SolutionPreservingExtension source arity distinguishedFormula parameters) :
    FormulaSolution source distinguishedFormula parameters ≃
      FormulaSolution extension.target distinguishedFormula
        (extension.embedding ∘ parameters) where
  toFun solution := ⟨extension.embedding solution.1, by
    have hmapped := extension.embedding.map_formula distinguishedFormula
      (Sum.elim (fun _ : Fin 1 => solution.1) parameters)
    have hvalues : extension.embedding ∘
        Sum.elim (fun _ : Fin 1 => solution.1) parameters =
          Sum.elim (fun _ : Fin 1 => extension.embedding solution.1)
            (extension.embedding ∘ parameters) := by
      funext index
      rcases index with index | index <;> rfl
    rw [hvalues] at hmapped
    exact hmapped.mpr solution.2⟩
  invFun solution :=
    ⟨Classical.choose (extension.reflects solution.1 solution.2),
      (Classical.choose_spec (extension.reflects solution.1 solution.2)).1⟩
  left_inv solution := by
    apply Subtype.ext
    exact extension.embedding.injective
      (Classical.choose_spec (extension.reflects
        (extension.embedding solution.1) (by
          have hmapped := extension.embedding.map_formula distinguishedFormula
            (Sum.elim (fun _ : Fin 1 => solution.1) parameters)
          have hvalues : extension.embedding ∘
              Sum.elim (fun _ : Fin 1 => solution.1) parameters =
                Sum.elim (fun _ : Fin 1 => extension.embedding solution.1)
                  (extension.embedding ∘ parameters) := by
            funext index
            rcases index with index | index <;> rfl
          rw [hvalues] at hmapped
          exact hmapped.mpr solution.2))).2
  right_inv solution := by
    apply Subtype.ext
    exact (Classical.choose_spec
      (extension.reflects solution.1 solution.2)).2

theorem solution_card
    (extension : SolutionPreservingExtension source arity distinguishedFormula parameters) :
    #(FormulaSolution extension.target distinguishedFormula
        (extension.embedding ∘ parameters)) =
      #(FormulaSolution source distinguishedFormula parameters) :=
  Cardinal.mk_congr extension.solutionEquiv |>.symm

end SolutionPreservingExtension

set_option backward.isDefEq.respectTransparency false in
theorem exists_solutionPreservingExtension
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
    (source : Theory.ModelType.{0, 0, 0} T) (hsource : ℵ₁ ≤ #source)
    (arity : ℕ) (distinguishedFormula : L.Formula (Fin 1 ⊕ Fin arity))
    (parameters : Fin arity → source)
    (hsolutions : Set.Countable { element : source |
      distinguishedFormula.Realize
        (Sum.elim (fun _ : Fin 1 => element) parameters) }) :
    Nonempty (SolutionPreservingExtension source arity distinguishedFormula parameters) := by
  classical
  obtain ⟨genericFormula, hgeneric, hquasiminimal⟩ :=
    OmegaStable.exists_quasiminimalFormula hω source hsource
  let ambient := coCountableAmbientModel source genericFormula hgeneric hquasiminimal
  let sourceEmbedding := coCountableSourceEmbedding source genericFormula hgeneric hquasiminimal
  let point : ambient := coCountablePoint source genericFormula hgeneric hquasiminimal
  let atomicBase := coCountableAtomicBase source genericFormula hgeneric hquasiminimal
  let target := coCountableAtomicModel hω source genericFormula hgeneric hquasiminimal
  let embedding := coCountableAtomicEmbedding hω source genericFormula hgeneric hquasiminimal
  let targetEmbedding := coCountableAtomicToAmbient hω source genericFormula hgeneric hquasiminimal
  refine ⟨{
    target := target
    embedding := embedding
    proper := coCountableAtomicEmbedding_not_surjective hω source genericFormula
      hgeneric hquasiminimal
    reflects := ?_
  }⟩
  intro element helement
  let atomicElement : atomicModelOver hω ambient atomicBase := element
  let atomicExpandedEmbedding := atomicModelElementaryEmbedding hω ambient atomicBase
  have hatomic := OmegaStable.atomicModelOver_isAtomic hω ambient atomicBase
  have hisolatedAtomic : IsIsolated
      ((TheoryOver (L := L) atomicBase).typeOf
        (fun _ : Fin 1 => atomicElement)) :=
    hatomic.isIsolated_typeOf (fun _ : Fin 1 => atomicElement)
  have htypeAmbient :
      (TheoryOver (L := L) atomicBase).typeOf
          (atomicExpandedEmbedding ∘ fun _ : Fin 1 => atomicElement) =
        (TheoryOver (L := L) atomicBase).typeOf
          (fun _ : Fin 1 => atomicElement) :=
    by
      apply SetLike.ext
      intro sentence
      rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
      exact atomicExpandedEmbedding.map_formula
        (Formula.equivSentence.symm sentence) (fun _ : Fin 1 => atomicElement)
  have hisolatedAmbient : IsIsolated
      (typeOverOf (L := L) atomicBase
        (fun _ : Fin 1 => targetEmbedding element)) := by
    have hvalues : atomicExpandedEmbedding ∘ (fun _ : Fin 1 => atomicElement) =
        fun _ : Fin 1 => targetEmbedding element := by
      funext index
      exact atomicModelElementaryEmbedding_apply hω ambient atomicBase atomicElement
    rw [hvalues] at htypeAmbient
    unfold typeOverOf
    rw [htypeAmbient]
    exact hisolatedAtomic
  rcases hisolatedAmbient with ⟨isolator, hisolator, hisolatorUnique⟩
  let support : Set ambient := sentencePresentationParameterSet isolator
  let supportSource : Set source := sourceEmbedding ⁻¹' support
  let solutionSet : Set source := { sourceElement |
    distinguishedFormula.Realize
      (Sum.elim (fun _ : Fin 1 => sourceElement) parameters) }
  let baseParameters : Set source :=
    supportSource ∪ Set.range parameters ∪ solutionSet
  have hsupportFinite : support.Finite := sentencePresentationParameterSet_finite isolator
  have hsupportSourceFinite : supportSource.Finite := by
    exact hsupportFinite.preimage sourceEmbedding.injective.injOn
  have hbaseCountableSet : baseParameters.Countable := by
    exact hsupportSourceFinite.countable.union
      (Set.finite_range parameters).countable |>.union hsolutions
  letI : Encodable baseParameters := hbaseCountableSet.toEncodable
  letI : Countable baseParameters := inferInstance
  obtain ⟨clone, hclone⟩ := exists_coCountableClone hL source genericFormula hgeneric
    hquasiminimal baseParameters
  let parameterModel := coCountableParameterModel source genericFormula hgeneric hquasiminimal
  let restrictedModel := restrictModel (Set.subset_univ baseParameters) parameterModel
  let restrictedPoint : restrictedModel :=
    coCountablePoint source genericFormula hgeneric hquasiminimal
  letI : L[[(Set.univ : Set source)]].Structure restrictedModel := parameterModel.struc
  letI : restrictedModel ⊨ TheoryOver (L := L) (Set.univ : Set source) :=
    parameterModel.is_model
  letI : L[[baseParameters]].Structure restrictedModel := restrictedModel.struc
  letI : restrictedModel ⊨ TheoryOver (L := L) baseParameters := restrictedModel.is_model
  letI : L.Structure restrictedModel := ambient.struc
  letI : restrictedModel ⊨ T := ambient.is_model
  let baseEquiv := ModelType.parameterEquiv restrictedModel
  have hpointRestricted :
      (TheoryOver (L := L) baseParameters).typeOf
          (fun _ : Fin 1 => restrictedPoint) =
        restrictedCoCountableType source genericFormula hgeneric hquasiminimal
          baseParameters := by
    apply SetLike.ext
    intro sentence
    let tuple : Fin 1 → restrictedModel := fun _ => restrictedPoint
    calc
      sentence ∈ (TheoryOver (L := L) baseParameters).typeOf
          (fun _ : Fin 1 => restrictedPoint) ↔
          @Sentence.Realize L[[baseParameters]][[Fin 1]] restrictedModel
            (@Language.withConstantsStructure L[[baseParameters]] restrictedModel
              restrictedModel.struc (Fin 1) (constantsOn.structure tuple)) sentence :=
        mem_typeOf_iff_realize_sentence tuple sentence
      _ ↔ @Sentence.Realize L[[(Set.univ : Set source)]][[Fin 1]] restrictedModel
            (@Language.withConstantsStructure L[[(Set.univ : Set source)]] restrictedModel
              parameterModel.struc (Fin 1) (constantsOn.structure tuple))
            ((parameterInclusionVariablesLHom (L := L)
              (Set.subset_univ baseParameters) (Fin 1)).onSentence sentence) :=
        (realize_parameterInclusionVariables
          (Set.subset_univ baseParameters) tuple sentence).symm
      _ ↔ (parameterInclusionVariablesLHom (L := L)
              (Set.subset_univ baseParameters) (Fin 1)).onSentence sentence ∈
            (TheoryOver (L := L) (Set.univ : Set source)).typeOf tuple :=
        (mem_typeOf_iff_realize_sentence tuple _).symm
      _ ↔ (parameterInclusionVariablesLHom (L := L)
              (Set.subset_univ baseParameters) (Fin 1)).onSentence sentence ∈
            coCountableType source genericFormula hgeneric hquasiminimal := by
        change (parameterInclusionVariablesLHom (L := L)
              (Set.subset_univ baseParameters) (Fin 1)).onSentence sentence ∈
              (TheoryOver (L := L) (Set.univ : Set source)).typeOf
                (fun _ : Fin 1 => (coCountablePoint source genericFormula hgeneric
                  hquasiminimal : parameterModel)) ↔ _
        rw [coCountablePoint_type]
      _ ↔ sentence ∈ restrictedCoCountableType source genericFormula hgeneric
            hquasiminimal baseParameters := by
        unfold restrictedCoCountableType
        rw [mem_restrictType_iff]
  have hadjoinType :
      typeOverOf (L := L) (Set.range
          (parameterValue (L := L) : baseParameters → restrictedModel))
          (fun _ : Fin 1 => restrictedPoint) =
        baseEquiv.typeEquiv (Fin 1)
          (typeOverOf (L := L) baseParameters (fun _ : Fin 1 => clone)) := by
    rw [hclone, ← hpointRestricted]
    exact (AlephOneTypeExtension.parameterEquiv_typeOf_eq_typeOverOf
      restrictedModel (fun _ : Fin 1 => point)).symm
  obtain ⟨targetParameters, parameterExtension, hparameterExtension, hpointExtension⟩ :=
    baseEquiv.exists_adjoinTuple (fun _ : Fin 1 => clone)
      (fun _ : Fin 1 => restrictedPoint) hadjoinType
  have hsupportTarget : support ⊆ targetParameters := by
    intro supported hsupported
    have hsupportedBase : supported ∈ atomicBase :=
      sentencePresentationParameterSet_subset isolator hsupported
    rcases hsupportedBase with hsource | hpoint
    · obtain ⟨sourceElement, hsourceElement⟩ := hsource
      have hsourceSupport : sourceElement ∈ supportSource := by
        change sourceEmbedding sourceElement ∈ support
        rwa [hsourceElement]
      have hsourceBase : sourceElement ∈ baseParameters :=
        Set.mem_union_left _ (Set.mem_union_left _ hsourceSupport)
      let baseElement : baseParameters := ⟨sourceElement, hsourceBase⟩
      have hmapped := hparameterExtension baseElement
      have hbaseValue : (baseEquiv.toEquiv baseElement : restrictedModel) =
          sourceEmbedding sourceElement := by
        rfl
      have hequal :
          (parameterExtension.toEquiv
            (adjoinTupleBase baseParameters (fun _ : Fin 1 => clone) baseElement) :
              restrictedModel) = supported := by
        rw [hmapped, hbaseValue, hsourceElement]
      rw [← hequal]
      exact (parameterExtension.toEquiv
        (adjoinTupleBase baseParameters (fun _ : Fin 1 => clone) baseElement)).2
    · obtain ⟨index, hindex⟩ := hpoint
      have hindexZero : index = 0 := Subsingleton.elim _ _
      subst index
      have hmapped := hpointExtension 0
      have hequal :
          (parameterExtension.toEquiv
            (adjoinTupleEntry baseParameters (fun _ : Fin 1 => clone) 0) :
              restrictedModel) =
              supported := by
        rw [hmapped, ← hindex]
      rw [← hequal]
      exact (parameterExtension.toEquiv
        (adjoinTupleEntry baseParameters (fun _ : Fin 1 => clone) 0)).2
  have htargetParametersBase : targetParameters ⊆ atomicBase := by
    intro targetParameter htargetParameter
    let sourceParameter := parameterExtension.toEquiv.symm
      ⟨targetParameter, htargetParameter⟩
    have hrecover :
        (parameterExtension.toEquiv sourceParameter : restrictedModel) = targetParameter :=
      congrArg Subtype.val (parameterExtension.toEquiv.apply_symm_apply _)
    rcases sourceParameter.2 with hbase | hcloneEntry
    · let base : baseParameters := ⟨sourceParameter, hbase⟩
      have hmapped := hparameterExtension base
      have hsourceParameter : sourceParameter =
          adjoinTupleBase baseParameters (fun _ : Fin 1 => clone) base := by
        apply Subtype.ext
        rfl
      rw [← hrecover, hsourceParameter, hmapped]
      exact Set.mem_union_left _ ⟨base.1, rfl⟩
    · obtain ⟨index, hindex⟩ := hcloneEntry
      have hindexZero : index = 0 := Subsingleton.elim _ _
      subst index
      have hmapped := hpointExtension 0
      have hsourceParameter : sourceParameter =
          adjoinTupleEntry baseParameters (fun _ : Fin 1 => clone) 0 := by
        apply Subtype.ext
        exact hindex.symm
      rw [← hrecover, hsourceParameter, hmapped]
      exact Set.mem_union_right _ (Set.mem_range_self 0)
  have hisolatedTarget : IsIsolated
      (typeOverOf (L := L) targetParameters
        (fun _ : Fin 1 => targetEmbedding element)) :=
    IsIsolated.restrict_parameters (L := L)
      (fun _ : Fin 1 => targetEmbedding element) isolator hisolator hisolatorUnique
      hsupportTarget htargetParametersBase
  obtain ⟨reflected, hreflected⟩ :=
    hisolatedTarget.exists_target_element parameterExtension.symm
  obtain ⟨pointParameters, pointEquiv, hpointBase, hpointValue⟩ :=
    parameterExtension.symm.exists_adjoinTuple
      (fun _ : Fin 1 => targetEmbedding element)
      (fun _ : Fin 1 => reflected) hreflected
  let parameterTarget (index : Fin arity) : targetParameters := by
    have hparameterBase : parameters index ∈ baseParameters :=
      Set.mem_union_left solutionSet
        (Set.mem_union_right supportSource (Set.mem_range_self index))
    let baseElement : baseParameters := ⟨parameters index, hparameterBase⟩
    exact parameterExtension.toEquiv
      (adjoinTupleBase baseParameters (fun _ : Fin 1 => clone) baseElement)
  let sourceTuple : Fin 1 ⊕ Fin arity →
      adjoinTuple targetParameters (fun _ : Fin 1 => targetEmbedding element) :=
    Sum.elim
      (fun _ => adjoinTupleEntry targetParameters
        (fun _ : Fin 1 => targetEmbedding element) 0)
      (fun index => adjoinTupleBase targetParameters
        (fun _ : Fin 1 => targetEmbedding element) (parameterTarget index))
  have htupleType := FiniteMapRange.parameterEquiv_typeOf_tuple (T := T)
    (M := (inferInstance : restrictedModel ⊨ T).bundled) (N := source)
    pointEquiv sourceTuple
  have hsourceTupleValues :
      (fun index => (sourceTuple index).1) =
        Sum.elim (fun _ : Fin 1 => (targetEmbedding element : restrictedModel))
          (fun index => (sourceEmbedding (parameters index) : restrictedModel)) := by
    funext index
    rcases index with index | index
    · rfl
    · change (parameterTarget index).1 = sourceEmbedding (parameters index)
      dsimp only [parameterTarget]
      rw [hparameterExtension]
      rfl
  have htargetTupleValues :
      (fun index => (pointEquiv.toEquiv (sourceTuple index) : source)) =
        Sum.elim (fun _ : Fin 1 => reflected) parameters := by
    funext index
    rcases index with index | index
    · change (pointEquiv.toEquiv
          (adjoinTupleEntry targetParameters
            (fun _ : Fin 1 => targetEmbedding element) 0) : source) = reflected
      exact hpointValue 0
    · change (pointEquiv.toEquiv
          (adjoinTupleBase targetParameters
            (fun _ : Fin 1 => targetEmbedding element) (parameterTarget index)) :
          source) = parameters index
      rw [hpointBase]
      dsimp only [parameterTarget]
      have hinverse := congrArg Subtype.val
        (parameterExtension.toEquiv.symm_apply_apply
          (adjoinTupleBase baseParameters (fun _ : Fin 1 => clone)
            ⟨parameters index, Set.mem_union_left solutionSet
              (Set.mem_union_right supportSource (Set.mem_range_self index))⟩))
      exact hinverse
  have hsourceType := congrArg
    (fun tuple => T.typeOf
      (M := (inferInstance : restrictedModel ⊨ T).bundled) tuple)
    hsourceTupleValues
  have htargetType := congrArg (fun tuple => T.typeOf (M := source) tuple)
    htargetTupleValues
  have htransportedTupleType := hsourceType.symm.trans (htupleType.trans htargetType)
  have hambientRealize : distinguishedFormula.Realize
      (Sum.elim (fun _ : Fin 1 => targetEmbedding element)
        (sourceEmbedding ∘ parameters)) := by
    have hmapped := targetEmbedding.map_formula distinguishedFormula
      (Sum.elim (fun _ : Fin 1 => element) (embedding ∘ parameters))
    have hvalues : targetEmbedding ∘
        Sum.elim (fun _ : Fin 1 => element) (embedding ∘ parameters) =
          Sum.elim (fun _ : Fin 1 => targetEmbedding element)
            (sourceEmbedding ∘ parameters) := by
      funext index
      rcases index with index | index
      · rfl
      · exact coCountableAtomicEmbedding_apply hω source genericFormula hgeneric
          hquasiminimal (parameters index)
    rw [hvalues] at hmapped
    exact hmapped.mpr helement
  have hreflectedSolution : distinguishedFormula.Realize
      (Sum.elim (fun _ : Fin 1 => reflected) parameters) :=
    (Vaughtian.PairBackAndForth.realize_iff_of_typeOf_eq htransportedTupleType
      distinguishedFormula).mp hambientRealize
  have hreflectedBase : reflected ∈ baseParameters :=
    Set.mem_union_right (supportSource ∪ Set.range parameters) hreflectedSolution
  let reflectedTarget : targetParameters :=
    parameterExtension.toEquiv
      (adjoinTupleBase baseParameters (fun _ : Fin 1 => clone)
        ⟨reflected, hreflectedBase⟩)
  have hpointMap :
      pointEquiv.toEquiv
          (adjoinTupleEntry targetParameters
            (fun _ : Fin 1 => targetEmbedding element) 0) =
        pointEquiv.toEquiv
          (adjoinTupleBase targetParameters
            (fun _ : Fin 1 => targetEmbedding element) reflectedTarget) := by
    apply Subtype.ext
    rw [hpointValue, hpointBase]
    dsimp only [reflectedTarget]
    exact congrArg Subtype.val
      (parameterExtension.toEquiv.symm_apply_apply
        (adjoinTupleBase baseParameters (fun _ : Fin 1 => clone)
          ⟨reflected, hreflectedBase⟩)).symm
  have hrestrictedEqual :
      (targetEmbedding element : restrictedModel) =
        (sourceEmbedding reflected : restrictedModel) := by
    have hsourceEqual := pointEquiv.toEquiv.injective hpointMap
    have hvalues := congrArg Subtype.val hsourceEqual
    change targetEmbedding element = (reflectedTarget : restrictedModel) at hvalues
    rw [hvalues]
    dsimp only [reflectedTarget]
    rw [hparameterExtension]
    rfl
  have hambientEqual : targetEmbedding element = sourceEmbedding reflected :=
    hrestrictedEqual
  refine ⟨reflected, hreflectedSolution, ?_⟩
  apply targetEmbedding.injective
  rw [coCountableAtomicEmbedding_apply]
  exact hambientEqual.symm

namespace AlephOneSolutionCell

def preservingExtension (cell : Vaughtian.AlephOneVaughtianCell T) :
    SolutionPreservingExtension cell.pair.small cell.pair.arity
      cell.pair.formula cell.pair.parameters where
  target := cell.pair.large
  embedding := cell.pair.embedding
  proper := cell.pair.proper
  reflects := by
    intro element helement
    obtain ⟨source, hequal⟩ := cell.pair.noNewSolutions element helement
    refine ⟨source, ?_, hequal⟩
    have hmapped := cell.pair.embedding.map_formula cell.pair.formula
      (Sum.elim (fun _ : Fin 1 => source) cell.pair.parameters)
    have hvalues : cell.pair.embedding ∘
        Sum.elim (fun _ : Fin 1 => source) cell.pair.parameters =
          Sum.elim (fun _ : Fin 1 => element)
            (cell.pair.embedding ∘ cell.pair.parameters) := by
      funext index
      rcases index with index | index
      · exact hequal
      · rfl
    rw [hvalues] at hmapped
    exact hmapped.mp helement

def sourceTwoCardinalModel (cell : Vaughtian.AlephOneVaughtianCell T) :
    Vaughtian.TwoCardinalModel T ℵ₁ ℵ₁ where
  model := cell.pair.small
  arity := cell.pair.arity
  formula := cell.pair.formula
  parameters := cell.pair.parameters
  infinite := cell.pair.infinite
  model_card := cell.small_card
  solution_card := cell.solution_card

theorem target_solution_card (cell : Vaughtian.AlephOneVaughtianCell T) :
    #(FormulaSolution cell.pair.large cell.pair.formula
        (cell.pair.embedding ∘ cell.pair.parameters)) = ℵ₁ := by
  exact (SolutionPreservingExtension.solution_card (preservingExtension cell)).trans
    cell.solution_card

end AlephOneSolutionCell

theorem exists_alephOneSolutionCell
    (seed : Vaughtian.TwoCardinalModel T ℵ₁ ℵ₀)
    (hL : L.card ≤ ℵ₀) : Nonempty (Vaughtian.AlephOneVaughtianCell T) := by
  obtain ⟨vaughtianSeed⟩ := seed.exists_vaughtianSeed hL
  exact vaughtianSeed.exists_alephOneCell hL

namespace AlephOneBackAndForth

structure CountablePartialElementaryMap
    (source target : Theory.ModelType.{0, 0, 0} T) where
  index : Type
  index_countable : #index ≤ ℵ₀
  sourceTuple : index → source
  targetTuple : index → target
  source_injective : Function.Injective sourceTuple
  target_injective : Function.Injective targetTuple
  type_eq : T.typeOf sourceTuple = T.typeOf targetTuple

theorem typeOf_elementaryEmbedding
    {source target : Theory.ModelType.{0, 0, 0} T} {index : Type}
    (embedding : source ↪ₑ[L] target) (tuple : index → source) :
    T.typeOf (embedding ∘ tuple) = T.typeOf tuple := by
  apply SetLike.ext
  intro sentence
  rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
  exact embedding.map_formula (Formula.equivSentence.symm sentence) tuple

theorem exists_realize_typeExtension_finiteFragment
    {model : Theory.ModelType.{0, 0, 0} T} {index : Type}
    (source target : index → model) (element : model)
    (hbase : T.typeOf source = T.typeOf target)
    (formulas : Finset L[[index ⊕ Fin 1]].Sentence)
    (hformulas : (formulas : Set L[[index ⊕ Fin 1]].Sentence) ⊆
      T.typeOf (Sum.elim source (fun _ : Fin 1 => element))) :
    ∃ witness : model, ∀ sentence ∈ formulas,
      (Formula.equivSentence.symm sentence).Realize
        (Sum.elim target (fun _ : Fin 1 => witness)) := by
  classical
  let conjunction := formulas.toList.foldr (· ⊓ ·) ⊤
  have hconjunctionMem : conjunction ∈
      T.typeOf (Sum.elim source (fun _ : Fin 1 => element)) :=
    Theory.CompleteType.toList_foldr_inf_mem.mpr hformulas
  have hsourceConjunction :
      (Formula.equivSentence.symm conjunction).Realize
        (Sum.elim source (fun _ : Fin 1 => element)) :=
    Theory.CompleteType.mem_typeOf.mp hconjunctionMem
  let existentialFormula : L.Formula index :=
    (Formula.equivSentence.symm conjunction).iExs (Fin 1)
  have hsourceExists : existentialFormula.Realize source := by
    simp only [existentialFormula, Formula.realize_iExs]
    exact ⟨fun _ => element, hsourceConjunction⟩
  have htargetExists : existentialFormula.Realize target :=
    (Vaughtian.PairBackAndForth.realize_iff_of_typeOf_eq hbase
      existentialFormula).mp hsourceExists
  simp only [existentialFormula, Formula.realize_iExs] at htargetExists
  obtain ⟨witnessTuple, hwitnessTuple⟩ := htargetExists
  refine ⟨witnessTuple 0, ?_⟩
  let targetValues : index ⊕ Fin 1 → model :=
    Sum.elim target (fun _ => witnessTuple 0)
  have htargetValues :
      Sum.elim target witnessTuple = targetValues := by
    funext coordinate
    rcases coordinate with coordinate | coordinate
    · rfl
    · exact congrArg witnessTuple (Fin.eq_zero coordinate)
  rw [htargetValues] at hwitnessTuple
  letI : (constantsOn (index ⊕ Fin 1)).Structure model :=
    constantsOn.structure targetValues
  have htargetSentence : model ⊨ conjunction :=
    (Formula.realize_equivSentence_symm model conjunction targetValues).mp
      hwitnessTuple
  have hsentences : ∀ sentence ∈ formulas, model ⊨ sentence := by
    simpa [conjunction, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_foldr_inf] using htargetSentence
  intro sentence hsentence
  exact (Formula.realize_equivSentence_symm model sentence targetValues).mpr
    (hsentences sentence hsentence)

theorem exists_ambientWitness_finiteFragment
    (pair : Vaughtian.VaughtianPair T)
    (partialMap : CountablePartialElementaryMap pair.small pair.large)
    (sourceElement : pair.small)
    (formulas : Finset L[[partialMap.index ⊕ Fin 1]].Sentence)
    (hformulas : (formulas : Set L[[partialMap.index ⊕ Fin 1]].Sentence) ⊆
      T.typeOf (Sum.elim partialMap.sourceTuple
        (fun _ : Fin 1 => sourceElement))) :
    ∃ targetElement : pair.large, ∀ sentence ∈ formulas,
      (Formula.equivSentence.symm sentence).Realize
        (Sum.elim partialMap.targetTuple (fun _ : Fin 1 => targetElement)) := by
  have hsourceType :
      T.typeOf (pair.embedding ∘ partialMap.sourceTuple) =
        T.typeOf partialMap.sourceTuple :=
    typeOf_elementaryEmbedding pair.embedding partialMap.sourceTuple
  have hbase : T.typeOf (pair.embedding ∘ partialMap.sourceTuple) =
      T.typeOf partialMap.targetTuple := hsourceType.trans partialMap.type_eq
  have hfragment : (formulas : Set L[[partialMap.index ⊕ Fin 1]].Sentence) ⊆
      T.typeOf (Sum.elim (pair.embedding ∘ partialMap.sourceTuple)
        (fun _ : Fin 1 => pair.embedding sourceElement)) := by
    intro sentence hsentence
    have hsource := Theory.CompleteType.mem_typeOf.mp (hformulas hsentence)
    have hmapped := pair.embedding.map_formula
      (Formula.equivSentence.symm sentence)
      (Sum.elim partialMap.sourceTuple (fun _ : Fin 1 => sourceElement))
    have hvalues : pair.embedding ∘
        Sum.elim partialMap.sourceTuple (fun _ : Fin 1 => sourceElement) =
          Sum.elim (pair.embedding ∘ partialMap.sourceTuple)
            (fun _ : Fin 1 => pair.embedding sourceElement) := by
      funext coordinate
      rcases coordinate with coordinate | coordinate <;> rfl
    rw [hvalues] at hmapped
    exact Theory.CompleteType.mem_typeOf.mpr (hmapped.mpr hsource)
  exact exists_realize_typeExtension_finiteFragment
    (pair.embedding ∘ partialMap.sourceTuple) partialMap.targetTuple
    (pair.embedding sourceElement) hbase formulas hfragment

theorem exists_predicateWitness_finiteFragment
    (pair : Vaughtian.VaughtianPair T)
    (partialMap : CountablePartialElementaryMap pair.small pair.large)
    (targetElement : pair.large)
    (formulas : Finset L[[partialMap.index ⊕ Fin 1]].Sentence)
    (hformulas : (formulas : Set L[[partialMap.index ⊕ Fin 1]].Sentence) ⊆
      T.typeOf (Sum.elim partialMap.targetTuple
        (fun _ : Fin 1 => targetElement))) :
    ∃ sourceElement : pair.small, ∀ sentence ∈ formulas,
      (Formula.equivSentence.symm sentence).Realize
        (Sum.elim partialMap.sourceTuple (fun _ : Fin 1 => sourceElement)) := by
  classical
  let conjunction := formulas.toList.foldr (· ⊓ ·) ⊤
  have hconjunctionMem : conjunction ∈
      T.typeOf (Sum.elim partialMap.targetTuple
        (fun _ : Fin 1 => targetElement)) :=
    Theory.CompleteType.toList_foldr_inf_mem.mpr hformulas
  have htargetConjunction :
      (Formula.equivSentence.symm conjunction).Realize
        (Sum.elim partialMap.targetTuple
          (fun _ : Fin 1 => targetElement)) :=
    Theory.CompleteType.mem_typeOf.mp hconjunctionMem
  let existentialFormula : L.Formula partialMap.index :=
    (Formula.equivSentence.symm conjunction).iExs (Fin 1)
  have htargetExists : existentialFormula.Realize partialMap.targetTuple := by
    simp only [existentialFormula, Formula.realize_iExs]
    exact ⟨fun _ => targetElement, htargetConjunction⟩
  have hsourceType :
      T.typeOf (pair.embedding ∘ partialMap.sourceTuple) =
        T.typeOf partialMap.sourceTuple :=
    typeOf_elementaryEmbedding pair.embedding partialMap.sourceTuple
  have hbase : T.typeOf partialMap.targetTuple =
      T.typeOf (pair.embedding ∘ partialMap.sourceTuple) :=
    partialMap.type_eq.symm.trans hsourceType.symm
  have hembeddedExists : existentialFormula.Realize
      (pair.embedding ∘ partialMap.sourceTuple) :=
    (Vaughtian.PairBackAndForth.realize_iff_of_typeOf_eq hbase
      existentialFormula).mp htargetExists
  have hsourceExists : existentialFormula.Realize partialMap.sourceTuple :=
    (pair.embedding.map_formula existentialFormula partialMap.sourceTuple).mp
      hembeddedExists
  simp only [existentialFormula, Formula.realize_iExs] at hsourceExists
  obtain ⟨witnessTuple, hwitnessTuple⟩ := hsourceExists
  refine ⟨witnessTuple 0, ?_⟩
  let sourceValues : partialMap.index ⊕ Fin 1 → pair.small :=
    Sum.elim partialMap.sourceTuple (fun _ => witnessTuple 0)
  have hsourceValues :
      Sum.elim partialMap.sourceTuple witnessTuple = sourceValues := by
    funext coordinate
    rcases coordinate with coordinate | coordinate
    · rfl
    · exact congrArg witnessTuple (Fin.eq_zero coordinate)
  rw [hsourceValues] at hwitnessTuple
  letI : (constantsOn (partialMap.index ⊕ Fin 1)).Structure pair.small :=
    constantsOn.structure sourceValues
  have hsourceSentence : pair.small ⊨ conjunction :=
    (Formula.realize_equivSentence_symm pair.small conjunction sourceValues).mp
      hwitnessTuple
  have hsentences : ∀ sentence ∈ formulas, pair.small ⊨ sentence := by
    simpa [conjunction, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_foldr_inf] using hsourceSentence
  intro sentence hsentence
  exact (Formula.realize_equivSentence_symm pair.small sentence sourceValues).mpr
    (hsentences sentence hsentence)

end AlephOneBackAndForth

namespace UpwardIteration

open CategoryTheory Vaughtian Vaughtian.TwoCardinal
  Vaughtian.TwoCardinal.PointedElementaryModel

variable (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
  (seed : TwoCardinalModel T ℵ₁ ℵ₀)

abbrev Point := PointedElementaryModel T (Fin seed.arity)

def initialPoint : Point seed where
  model := seed.model
  parameters := seed.parameters

def Ready (current : Point seed) : Prop :=
  ℵ₁ ≤ #current.model ∧
    Countable (FormulaSolution current.model seed.formula current.parameters)

theorem initialPoint_ready : Ready seed (initialPoint seed) := by
  constructor
  · rw [initialPoint, seed.model_card]
  · exact Cardinal.mk_le_aleph0_iff.mp seed.solution_card.le

noncomputable def activeExtension (current : Point seed) (hready : Ready seed current) :
    SolutionPreservingExtension current.model seed.arity seed.formula current.parameters :=
  Classical.choice (exists_solutionPreservingExtension hω hL current.model hready.1
    seed.arity seed.formula current.parameters
    (Countable.to_set (s := {element : current.model |
      seed.formula.Realize (Sum.elim (fun _ : Fin 1 => element) current.parameters)}) hready.2))

noncomputable def activeSuccessor (current : Point seed) (hready : Ready seed current) :
    Point seed where
  model := (activeExtension hω hL seed current hready).target
  parameters := (activeExtension hω hL seed current hready).embedding ∘ current.parameters

noncomputable def toActiveSuccessor (current : Point seed) (hready : Ready seed current) :
    PointedElementaryEmbedding current (activeSuccessor hω hL seed current hready) where
  embedding := (activeExtension hω hL seed current hready).embedding
  map_parameters := fun _ => rfl

noncomputable def successorPoint (current : Point seed) : Point seed := by
  classical
  exact if hready : Ready seed current then
    activeSuccessor hω hL seed current hready
  else
    current

noncomputable def toSuccessor (current : Point seed) :
    current ⟶ successorPoint hω hL seed current := by
  classical
  rw [successorPoint]
  split_ifs with hready
  · exact toActiveSuccessor hω hL seed current hready
  · exact 𝟙 current

theorem activeSuccessor_noNewSolutions (current : Point seed)
    (hready : Ready seed current)
    (element : (activeSuccessor hω hL seed current hready).model)
    (hrealize : seed.formula.Realize
      (Sum.elim (fun _ : Fin 1 => element)
        (activeSuccessor hω hL seed current hready).parameters)) :
    ∃ source : current.model,
      seed.formula.Realize
        (Sum.elim (fun _ : Fin 1 => source) current.parameters) ∧
      (toActiveSuccessor hω hL seed current hready).embedding source = element := by
  exact (activeExtension hω hL seed current hready).reflects element hrealize

set_option backward.isDefEq.respectTransparency false in
theorem toSuccessor_noNewSolutions (current : Point seed)
    (hready : Ready seed current)
    (element : (successorPoint hω hL seed current).model)
    (hrealize : seed.formula.Realize
      (Sum.elim (fun _ : Fin 1 => element)
        (successorPoint hω hL seed current).parameters)) :
    ∃ source : current.model,
      seed.formula.Realize
        (Sum.elim (fun _ : Fin 1 => source) current.parameters) ∧
      (toPointedEmbedding (toSuccessor hω hL seed current)).embedding source = element := by
  classical
  have hmodel : successorPoint hω hL seed current =
      activeSuccessor hω hL seed current hready := by
    rw [successorPoint, dif_pos hready]
  let hcarrier : (successorPoint hω hL seed current).model.Carrier =
      (activeSuccessor hω hL seed current hready).model.Carrier :=
    congrArg (fun pointed => pointed.model.Carrier) hmodel
  let htarget : activeSuccessor hω hL seed current hready =
      successorPoint hω hL seed current := hmodel.symm
  have hmap : toSuccessor hω hL seed current =
      cast (congrArg (PointedElementaryEmbedding current) htarget)
        (toActiveSuccessor hω hL seed current hready) := by
    simp [toSuccessor, successorPoint, hready]
  have hpoint (source : current.model) :
      cast hcarrier
          ((toPointedEmbedding (toSuccessor hω hL seed current)).embedding source) =
        (toActiveSuccessor hω hL seed current hready).embedding source := by
    rw [hmap]
    simp [htarget]
  have hrealizeActive : seed.formula.Realize
      (Sum.elim (fun _ : Fin 1 => cast hcarrier element)
        (activeSuccessor hω hL seed current hready).parameters) :=
    realize_cast_pointed hmodel seed.formula element hrealize
  obtain ⟨source, hsourceRealize, hsource⟩ :=
    activeSuccessor_noNewSolutions hω hL seed current hready
      (cast hcarrier element) hrealizeActive
  refine ⟨source, hsourceRealize, ?_⟩
  have hcast : cast hcarrier
      ((toPointedEmbedding (toSuccessor hω hL seed current)).embedding source) =
        cast hcarrier element := (hpoint source).trans hsource
  have huncast := congrArg (cast hcarrier.symm) hcast
  simpa using huncast

set_option backward.isDefEq.respectTransparency false in
theorem toSuccessor_not_surjective (current : Point seed) (hready : Ready seed current) :
    ¬Function.Surjective
      (toPointedEmbedding (toSuccessor hω hL seed current)).embedding := by
  classical
  have hmodel : successorPoint hω hL seed current =
      activeSuccessor hω hL seed current hready := by
    rw [successorPoint, dif_pos hready]
  let hcarrier : (successorPoint hω hL seed current).model.Carrier =
      (activeSuccessor hω hL seed current hready).model.Carrier :=
    congrArg (fun pointed => pointed.model.Carrier) hmodel
  let htarget : activeSuccessor hω hL seed current hready =
      successorPoint hω hL seed current := hmodel.symm
  have hmap : toSuccessor hω hL seed current =
      cast (congrArg (PointedElementaryEmbedding current) htarget)
        (toActiveSuccessor hω hL seed current hready) := by
    simp [toSuccessor, successorPoint, hready]
  have hpoint (element : current.model) :
      cast hcarrier ((toPointedEmbedding (toSuccessor hω hL seed current)).embedding element) =
        (toActiveSuccessor hω hL seed current hready).embedding element := by
    rw [hmap]
    simp [htarget]
  intro hsurjective
  apply (activeExtension hω hL seed current hready).proper
  intro target
  obtain ⟨source, hsource⟩ := hsurjective (cast hcarrier.symm target)
  refine ⟨source, ?_⟩
  calc
    (activeExtension hω hL seed current hready).embedding source =
        (toActiveSuccessor hω hL seed current hready).embedding source := rfl
    _ = cast hcarrier
        ((toPointedEmbedding (toSuccessor hω hL seed current)).embedding source) :=
      (hpoint source).symm
    _ = cast hcarrier (cast hcarrier.symm target) := congrArg (cast hcarrier) hsource
    _ = target := by simp

noncomputable def successorStructure :
    CategoryTheory.SmallObject.SuccStruct (Point seed) where
  X₀ := initialPoint seed
  succ := successorPoint hω hL seed
  toSucc := toSuccessor hω hL seed

abbrev Index (κ : Cardinal.{0}) := κ.ord.ToType

noncomputable instance indexNonempty {κ : Cardinal.{0}} [Fact (κ ≠ 0)] :
    Nonempty (Index κ) :=
  Cardinal.nonempty_ord_toType Fact.out

noncomputable instance indexOrderBot {κ : Cardinal.{0}} [Fact (κ ≠ 0)] :
    OrderBot (Index κ) :=
  WellFoundedLT.toOrderBot (Index κ)

noncomputable instance indexNoMax {κ : Cardinal.{0}} [Fact (ℵ₀ ≤ κ)] :
    NoMaxOrder (Index κ) :=
  Cardinal.noMaxOrder Fact.out

noncomputable instance hasIteration {κ : Cardinal.{0}} [Fact (κ ≠ 0)] :
    Limits.HasIterationOfShape (Index κ) (Point seed) where
  hasColimitsOfShape_of_isSuccLimit stage hstage := by
    letI : Nonempty (Set.Iio stage) := hstage.nonempty_Iio.to_subtype
    infer_instance
  hasColimitsOfShape := by infer_instance

include hω hL

noncomputable def chainFunctor {κ : Cardinal.{0}} [Fact (κ ≠ 0)] :
    Index κ ⥤ Point seed :=
  (successorStructure hω hL seed).iterationFunctor (Index κ)

noncomputable def chainSystem {κ : Cardinal.{0}} [Fact (κ ≠ 0)] :
    ElementarySystem (T := T) (Index κ) :=
  PointedElementaryModel.diagramSystem (chainFunctor hω hL seed)

noncomputable def chainParameters {κ : Cardinal.{0}} [Fact (κ ≠ 0)]
    (stage : Index κ) : Fin seed.arity → (chainSystem hω hL seed).model stage :=
  ((chainFunctor hω hL seed).obj stage).parameters

theorem chainSystem_transition_parameters {κ : Cardinal.{0}} [Fact (κ ≠ 0)]
    {first last : Index κ} (hfirstLast : first ≤ last) (index : Fin seed.arity) :
    (chainSystem hω hL seed).transition first last hfirstLast
        (chainParameters hω hL seed first index) =
      chainParameters hω hL seed last index :=
  (toPointedEmbedding
    ((chainFunctor hω hL seed).map (homOfLE hfirstLast))).map_parameters index

theorem chainTransition_realize_iff {κ : Cardinal.{0}} [Fact (κ ≠ 0)]
    {first last : Index κ} (hfirstLast : first ≤ last)
    (element : (chainSystem hω hL seed).model first) :
    seed.formula.Realize
        (Sum.elim (fun _ : Fin 1 => element) (chainParameters hω hL seed first)) ↔
      seed.formula.Realize
        (Sum.elim
          (fun _ : Fin 1 =>
            (chainSystem hω hL seed).transition first last hfirstLast element)
          (chainParameters hω hL seed last)) := by
  let embedding := (chainSystem hω hL seed).transition first last hfirstLast
  have htuple : embedding ∘
        Sum.elim (fun _ : Fin 1 => element) (chainParameters hω hL seed first) =
      Sum.elim (fun _ : Fin 1 => embedding element)
        (chainParameters hω hL seed last) := by
    funext index
    cases index with
    | inl index => rfl
    | inr index => exact chainSystem_transition_parameters hω hL seed hfirstLast index
  rw [← htuple]
  exact (embedding.map_formula seed.formula _).symm

noncomputable def bottomEquiv {κ : Cardinal.{0}} [Fact (κ ≠ 0)] :
    PointedModelEquiv (initialPoint seed)
      ((chainFunctor hω hL seed).obj (⊥ : Index κ)) :=
  PointedModelEquiv.symm (pointedEquivOfIso
    ((successorStructure hω hL seed).iterationFunctorObjBotIso (Index κ)))

theorem chainSystem_transition_succ {κ : Cardinal.{0}} [Fact (κ ≠ 0)]
    (stage : Index κ) (hstage : ¬ IsMax stage) :
    (chainSystem hω hL seed).transition stage (Order.succ stage) (Order.le_succ stage) =
      (toPointedEmbedding
        ((successorStructure hω hL seed).iterationFunctorObjSuccIso stage hstage).inv).embedding.comp
        (toPointedEmbedding
          (toSuccessor hω hL seed ((chainFunctor hω hL seed).obj stage))).embedding := by
  change (toPointedEmbedding
      ((chainFunctor hω hL seed).map (homOfLE (Order.le_succ stage)))).embedding = _
  exact congrArg PointedElementaryEmbedding.embedding
    ((successorStructure hω hL seed).iterationFunctor_map_succ stage hstage)

theorem chainSystem_transition_succ_not_surjective
    {κ : Cardinal.{0}} [Fact (κ ≠ 0)]
    (stage : Index κ) (hstage : ¬ IsMax stage)
    (hready : Ready seed ((chainFunctor hω hL seed).obj stage)) :
    ¬Function.Surjective
      ((chainSystem hω hL seed).transition stage (Order.succ stage)
        (Order.le_succ stage)) := by
  intro hsurjective
  apply toSuccessor_not_surjective hω hL seed
    ((chainFunctor hω hL seed).obj stage) hready
  intro target
  let comparison := toPointedEmbedding
    ((successorStructure hω hL seed).iterationFunctorObjSuccIso stage hstage).inv
  obtain ⟨source, hsource⟩ := hsurjective (comparison.embedding target)
  refine ⟨source, comparison.embedding.injective ?_⟩
  rw [chainSystem_transition_succ hω hL seed stage hstage] at hsource
  exact hsource

set_option backward.isDefEq.respectTransparency false in
theorem chainSystem_transition_succ_noNewSolutions
    {κ : Cardinal.{0}} [Fact (κ ≠ 0)]
    (stage : Index κ) (hstage : ¬ IsMax stage)
    (hready : Ready seed ((chainFunctor hω hL seed).obj stage))
    (element : (chainSystem hω hL seed).model (Order.succ stage))
    (hrealize : seed.formula.Realize
      (Sum.elim (fun _ : Fin 1 => element)
        (chainParameters hω hL seed (Order.succ stage)))) :
    ∃ source : (chainSystem hω hL seed).model stage,
      seed.formula.Realize
        (Sum.elim (fun _ : Fin 1 => source) (chainParameters hω hL seed stage)) ∧
      (chainSystem hω hL seed).transition stage (Order.succ stage)
        (Order.le_succ stage) source = element := by
  let comparison := pointedEquivOfIso
    ((successorStructure hω hL seed).iterationFunctorObjSuccIso stage hstage).symm
  let predecessorElement := comparison.equiv.symm element
  have htuple : comparison.equiv.symm ∘
        Sum.elim (fun _ : Fin 1 => element)
          (chainParameters hω hL seed (Order.succ stage)) =
      Sum.elim (fun _ : Fin 1 => predecessorElement)
        (successorPoint hω hL seed ((chainFunctor hω hL seed).obj stage)).parameters := by
    funext index
    cases index with
    | inl index => rfl
    | inr index =>
        change comparison.equiv.symm
            (((chainFunctor hω hL seed).obj (Order.succ stage)).parameters index) =
          (successorPoint hω hL seed
            ((chainFunctor hω hL seed).obj stage)).parameters index
        calc
          comparison.equiv.symm
              (((chainFunctor hω hL seed).obj (Order.succ stage)).parameters index) =
              comparison.equiv.symm
                (comparison.equiv
                  ((successorPoint hω hL seed
                    ((chainFunctor hω hL seed).obj stage)).parameters index)) :=
            congrArg comparison.equiv.symm (comparison.map_parameters index).symm
          _ = (successorPoint hω hL seed
                ((chainFunctor hω hL seed).obj stage)).parameters index :=
            Language.Equiv.symm_apply_apply _ _
  have hpredecessorRealize : seed.formula.Realize
      (Sum.elim (fun _ : Fin 1 => predecessorElement)
        (successorPoint hω hL seed
          ((chainFunctor hω hL seed).obj stage)).parameters) := by
    rw [← htuple]
    exact (StrongHomClass.realize_formula comparison.equiv.symm seed.formula).mpr hrealize
  obtain ⟨source, hsourceRealize, hsource⟩ :=
    toSuccessor_noNewSolutions hω hL seed ((chainFunctor hω hL seed).obj stage)
      hready predecessorElement hpredecessorRealize
  refine ⟨source, hsourceRealize, ?_⟩
  rw [chainSystem_transition_succ hω hL seed stage hstage]
  change comparison.equiv
      ((toPointedEmbedding
        (toSuccessor hω hL seed ((chainFunctor hω hL seed).obj stage))).embedding source) =
    element
  rw [hsource]
  exact Language.Equiv.apply_symm_apply _ _

theorem chainStage_exists_predecessor {κ : Cardinal.{0}} [Fact (κ ≠ 0)]
    (stage : Index κ) (hstage : Order.IsSuccLimit stage)
    (element : (chainSystem hω hL seed).model stage) :
    ∃ current : Set.Iio stage,
      ∃ source : (chainSystem hω hL seed).model current.1,
        (chainSystem hω hL seed).transition current.1 stage current.2.le source = element := by
  letI : (chainFunctor (κ := κ) hω hL seed).IsWellOrderContinuous := by
    dsimp only [chainFunctor]
    infer_instance
  letI : Nonempty (Set.Iio stage) := hstage.nonempty_Iio.to_subtype
  let diagram : Set.Iio stage ⥤ Point seed :=
    (Set.principalSegIio stage).monotone.functor ⋙
      chainFunctor (κ := κ) hω hL seed
  let stageCocone := (Set.principalSegIio stage).cocone
    (chainFunctor (κ := κ) hω hL seed)
  let directToStage : (PointedElementaryModel.colimitCocone diagram).pt ≅ stageCocone.pt :=
    (PointedElementaryModel.colimitIsColimit diagram).coconePointUniqueUpToIso
      ((chainFunctor (κ := κ) hω hL seed).isColimitOfIsWellOrderContinuous stage hstage)
  let directEquiv := pointedEquivOfIso directToStage
  let limitElement := directEquiv.equiv.symm element
  have helement : directEquiv.equiv limitElement = element :=
    Language.Equiv.apply_symm_apply _ _
  rw [← helement]
  change (PointedElementaryModel.diagramSystem diagram).Limit at limitElement
  refine FirstOrder.Language.DirectLimit.inductionOn limitElement ?_
  intro current source
  refine ⟨current, source, ?_⟩
  have hleg := (PointedElementaryModel.colimitIsColimit diagram).comp_coconePointUniqueUpToIso_hom
    ((chainFunctor (κ := κ) hω hL seed).isColimitOfIsWellOrderContinuous stage hstage)
      current
  have hlegApply := congrArg
    (fun map : (diagram.obj current) ⟶ stageCocone.pt =>
      (toPointedEmbedding map).embedding source) hleg
  exact hlegApply.symm

def NoNewAt {κ : Cardinal.{0}} [Fact (κ ≠ 0)] (stage : Index κ) : Prop :=
  ∀ (element : (chainSystem hω hL seed).model stage),
    seed.formula.Realize
      (Sum.elim (fun _ : Fin 1 => element) (chainParameters hω hL seed stage)) →
    ∃ source : (chainSystem hω hL seed).model (⊥ : Index κ),
      seed.formula.Realize
        (Sum.elim (fun _ : Fin 1 => source)
          (chainParameters hω hL seed (⊥ : Index κ))) ∧
      (chainSystem hω hL seed).transition (⊥ : Index κ) stage bot_le source = element

theorem ready_of_noNewAt {κ : Cardinal.{0}} [Fact (κ ≠ 0)]
    (stage : Index κ) (hnoNew : NoNewAt hω hL seed stage) :
    Ready seed ((chainFunctor hω hL seed).obj stage) := by
  constructor
  · calc
      ℵ₁ = #seed.model := seed.model_card.symm
      _ = #(initialPoint seed).model := rfl
      _ = #((chainSystem hω hL seed).model (⊥ : Index κ)) :=
        Cardinal.mk_congr (bottomEquiv hω hL seed).equiv.toEquiv
      _ ≤ #((chainSystem hω hL seed).model stage) :=
        Cardinal.mk_le_of_injective
          ((chainSystem hω hL seed).transition (⊥ : Index κ) stage bot_le).injective
  · letI : Countable
        (FormulaSolution (initialPoint seed).model seed.formula
          (initialPoint seed).parameters) :=
      Cardinal.mk_le_aleph0_iff.mp seed.solution_card.le
    let bottomSolutionEquiv :=
      PointedElementaryModel.PointedModelEquiv.solutionEquiv
        (bottomEquiv (κ := κ) hω hL seed) seed.formula
    letI : Countable
        (FormulaSolution ((chainFunctor hω hL seed).obj (⊥ : Index κ)).model
          seed.formula ((chainFunctor hω hL seed).obj (⊥ : Index κ)).parameters) :=
      Countable.of_equiv _ bottomSolutionEquiv
    let solutionMap :
        FormulaSolution ((chainFunctor hω hL seed).obj (⊥ : Index κ)).model
            seed.formula ((chainFunctor hω hL seed).obj (⊥ : Index κ)).parameters →
          FormulaSolution ((chainFunctor hω hL seed).obj stage).model
            seed.formula ((chainFunctor hω hL seed).obj stage).parameters :=
      fun solution =>
        ⟨(chainSystem hω hL seed).transition (⊥ : Index κ) stage bot_le solution.1,
          (chainTransition_realize_iff hω hL seed bot_le solution.1).mp solution.2⟩
    apply (show Function.Surjective solutionMap from ?_).countable
    intro solution
    obtain ⟨source, hsourceRealize, hsource⟩ := hnoNew solution.1 solution.2
    refine ⟨⟨source, hsourceRealize⟩, ?_⟩
    exact Subtype.ext hsource

structure StageInvariant {κ : Cardinal.{0}} [Fact (κ ≠ 0)] (stage : Index κ) : Prop where
  ready : Ready seed ((chainFunctor hω hL seed).obj stage)
  noNew : NoNewAt hω hL seed stage

theorem stageInvariant {κ : Cardinal.{0}} [Fact (κ ≠ 0)] (stage : Index κ) :
    StageInvariant hω hL seed stage := by
  letI : (chainFunctor (κ := κ) hω hL seed).IsWellOrderContinuous := by
    dsimp only [chainFunctor]
    infer_instance
  induction stage using SuccOrder.limitRecOn with
  | isMin stage hstage =>
      obtain rfl : stage = ⊥ := hstage.eq_bot
      have hnoNew : NoNewAt hω hL seed (⊥ : Index κ) := by
        intro element hrealize
        refine ⟨element, hrealize, ?_⟩
        exact (chainSystem hω hL seed).map_self (⊥ : Index κ) element
      exact ⟨ready_of_noNewAt hω hL seed (⊥ : Index κ) hnoNew, hnoNew⟩
  | succ stage hstage ih =>
      have hnoNew : NoNewAt hω hL seed (Order.succ stage) := by
        intro element hrealize
        obtain ⟨predecessor, hpredecessorRealize, hpredecessor⟩ :=
          chainSystem_transition_succ_noNewSolutions hω hL seed stage hstage ih.ready
            element hrealize
        obtain ⟨source, hsourceRealize, hsource⟩ :=
          ih.noNew predecessor hpredecessorRealize
        refine ⟨source, hsourceRealize, ?_⟩
        calc
          (chainSystem hω hL seed).transition (⊥ : Index κ) (Order.succ stage)
              bot_le source =
              (chainSystem hω hL seed).transition stage (Order.succ stage)
                (Order.le_succ stage)
                ((chainSystem hω hL seed).transition (⊥ : Index κ) stage bot_le source) := by
            symm
            exact (chainSystem hω hL seed).map_map bot_le (Order.le_succ stage) source
          _ = (chainSystem hω hL seed).transition stage (Order.succ stage)
                (Order.le_succ stage) predecessor := congrArg _ hsource
          _ = element := hpredecessor
      exact ⟨ready_of_noNewAt hω hL seed (Order.succ stage) hnoNew, hnoNew⟩
  | isSuccLimit stage hstage ih =>
      have hnoNew : NoNewAt hω hL seed stage := by
        intro element hrealize
        obtain ⟨current, predecessor, hpredecessor⟩ :=
          chainStage_exists_predecessor hω hL seed stage hstage element
        have hpredecessorRealize : seed.formula.Realize
            (Sum.elim (fun _ : Fin 1 => predecessor)
              (chainParameters hω hL seed current.1)) :=
          (chainTransition_realize_iff hω hL seed current.2.le predecessor).mpr
            (hpredecessor ▸ hrealize)
        obtain ⟨source, hsourceRealize, hsource⟩ :=
          (ih current.1 current.2).noNew predecessor hpredecessorRealize
        refine ⟨source, hsourceRealize, ?_⟩
        calc
          (chainSystem hω hL seed).transition (⊥ : Index κ) stage bot_le source =
              (chainSystem hω hL seed).transition current.1 stage current.2.le
                ((chainSystem hω hL seed).transition (⊥ : Index κ) current.1 bot_le
                  source) := by
            symm
            exact (chainSystem hω hL seed).map_map bot_le current.2.le source
          _ = (chainSystem hω hL seed).transition current.1 stage current.2.le
                predecessor := congrArg _ hsource
          _ = element := hpredecessor
      exact ⟨ready_of_noNewAt hω hL seed stage hnoNew, hnoNew⟩

theorem chainStage_ready {κ : Cardinal.{0}} [Fact (κ ≠ 0)] (stage : Index κ) :
    Ready seed ((chainFunctor hω hL seed).obj stage) :=
  (stageInvariant hω hL seed stage).ready

theorem chainStage_noNewSolutions {κ : Cardinal.{0}} [Fact (κ ≠ 0)]
    (stage : Index κ) : NoNewAt hω hL seed stage :=
  (stageInvariant hω hL seed stage).noNew

include hω hL seed

noncomputable def finalPoint {κ : Cardinal.{0}} [Fact (κ ≠ 0)] : Point seed :=
  PointedElementaryModel.colimitPoint (chainFunctor (κ := κ) hω hL seed)

noncomputable def finalLeg {κ : Cardinal.{0}} [Fact (κ ≠ 0)] (stage : Index κ) :
  PointedElementaryEmbedding ((chainFunctor (κ := κ) hω hL seed).obj stage)
      (finalPoint (κ := κ) hω hL seed) :=
  PointedElementaryModel.colimitLeg (chainFunctor (κ := κ) hω hL seed) stage

theorem finalPoint_noNewSolutions {κ : Cardinal.{0}} [Fact (κ ≠ 0)]
    (element : (finalPoint (κ := κ) hω hL seed).model)
    (hrealize : seed.formula.Realize
      (Sum.elim (fun _ : Fin 1 => element)
        (finalPoint (κ := κ) hω hL seed).parameters)) :
    ∃ source : (chainSystem hω hL seed).model (⊥ : Index κ),
      seed.formula.Realize
        (Sum.elim (fun _ : Fin 1 => source)
          (chainParameters hω hL seed (⊥ : Index κ))) ∧
      (finalLeg (κ := κ) hω hL seed (⊥ : Index κ)).embedding source = element := by
  change (chainSystem hω hL seed).Limit at element
  revert hrealize
  refine FirstOrder.Language.DirectLimit.inductionOn element ?_
  intro stage stageElement hrealize
  have hstageRealize : seed.formula.Realize
      (Sum.elim (fun _ : Fin 1 => stageElement) (chainParameters hω hL seed stage)) :=
    (pointedEmbedding_realize_iff (finalLeg (κ := κ) hω hL seed stage) seed.formula
      stageElement).mpr hrealize
  obtain ⟨source, hsourceRealize, hsource⟩ :=
    chainStage_noNewSolutions hω hL seed stage stageElement hstageRealize
  refine ⟨source, hsourceRealize, ?_⟩
  change (chainSystem hω hL seed).limitModelEmbedding (⊥ : Index κ) source =
    (chainSystem hω hL seed).limitModelEmbedding stage stageElement
  calc
    (chainSystem hω hL seed).limitModelEmbedding (⊥ : Index κ) source =
        (chainSystem hω hL seed).limitModelEmbedding stage
          ((chainSystem hω hL seed).transition (⊥ : Index κ) stage bot_le source) :=
      ((chainSystem hω hL seed).limitEmbedding_transition bot_le source).symm
    _ = (chainSystem hω hL seed).limitModelEmbedding stage stageElement :=
      congrArg _ hsource

noncomputable def chainNewElement {κ : Cardinal.{0}} [Fact (κ ≠ 0)] [Fact (ℵ₀ ≤ κ)]
    (stage : Index κ) : (chainSystem hω hL seed).model (Order.succ stage) :=
  Classical.choose (not_forall.mp
    (chainSystem_transition_succ_not_surjective hω hL seed stage (not_isMax stage)
      (chainStage_ready hω hL seed stage)))

theorem chainNewElement_not_mem {κ : Cardinal.{0}} [Fact (κ ≠ 0)] [Fact (ℵ₀ ≤ κ)]
    (stage : Index κ) :
    chainNewElement hω hL seed stage ∉ Set.range
      ((chainSystem hω hL seed).transition stage (Order.succ stage)
        (Order.le_succ stage)) :=
  Classical.choose_spec (not_forall.mp
    (chainSystem_transition_succ_not_surjective hω hL seed stage (not_isMax stage)
      (chainStage_ready hω hL seed stage)))

noncomputable def finalNewElement {κ : Cardinal.{0}} [Fact (κ ≠ 0)] [Fact (ℵ₀ ≤ κ)]
    (stage : Index κ) : (finalPoint (κ := κ) hω hL seed).model :=
  (finalLeg (κ := κ) hω hL seed (Order.succ stage)).embedding
    (chainNewElement (κ := κ) hω hL seed stage)

theorem finalNewElement_ne_of_lt {κ : Cardinal.{0}} [Fact (κ ≠ 0)] [Fact (ℵ₀ ≤ κ)]
    {first second : Index κ} (hfirstSecond : first < second) :
    finalNewElement (κ := κ) hω hL seed first ≠
      finalNewElement (κ := κ) hω hL seed second := by
  intro hequal
  have hsuccFirstSecond : Order.succ first ≤ second := Order.succ_le_of_lt hfirstSecond
  have hsuccFirstSuccSecond : Order.succ first ≤ Order.succ second :=
    hsuccFirstSecond.trans (Order.le_succ second)
  have hmove : (chainSystem hω hL seed).transition (Order.succ first)
        (Order.succ second) hsuccFirstSuccSecond
        (chainNewElement (κ := κ) hω hL seed first) =
          chainNewElement (κ := κ) hω hL seed second := by
    apply (finalLeg (κ := κ) hω hL seed (Order.succ second)).embedding.injective
    calc
      (finalLeg (κ := κ) hω hL seed (Order.succ second)).embedding
          ((chainSystem hω hL seed).transition (Order.succ first) (Order.succ second)
            hsuccFirstSuccSecond (chainNewElement (κ := κ) hω hL seed first)) =
          (finalLeg (κ := κ) hω hL seed (Order.succ first)).embedding
            (chainNewElement (κ := κ) hω hL seed first) :=
        (chainSystem hω hL seed).limitEmbedding_transition hsuccFirstSuccSecond _
      _ = (finalLeg (κ := κ) hω hL seed (Order.succ second)).embedding
            (chainNewElement (κ := κ) hω hL seed second) := hequal
  apply chainNewElement_not_mem (κ := κ) hω hL seed second
  refine ⟨(chainSystem hω hL seed).transition (Order.succ first) second
    hsuccFirstSecond (chainNewElement (κ := κ) hω hL seed first), ?_⟩
  calc
    (chainSystem hω hL seed).transition second (Order.succ second)
        (Order.le_succ second)
        ((chainSystem hω hL seed).transition (Order.succ first) second hsuccFirstSecond
          (chainNewElement (κ := κ) hω hL seed first)) =
        (chainSystem hω hL seed).transition (Order.succ first) (Order.succ second)
          hsuccFirstSuccSecond (chainNewElement (κ := κ) hω hL seed first) :=
      (chainSystem hω hL seed).map_map hsuccFirstSecond (Order.le_succ second) _
    _ = chainNewElement (κ := κ) hω hL seed second := hmove

theorem finalNewElement_injective {κ : Cardinal.{0}} [Fact (κ ≠ 0)] [Fact (ℵ₀ ≤ κ)] :
    Function.Injective (finalNewElement (κ := κ) hω hL seed) := by
  intro first second hequal
  by_contra hne
  rcases lt_or_gt_of_ne hne with hfirstSecond | hsecondFirst
  · exact finalNewElement_ne_of_lt (κ := κ) hω hL seed hfirstSecond hequal
  · exact finalNewElement_ne_of_lt (κ := κ) hω hL seed hsecondFirst hequal.symm

theorem finalPoint_card_lower {κ : Cardinal.{0}} [Fact (κ ≠ 0)] [Fact (ℵ₀ ≤ κ)] :
    κ ≤ #((finalPoint (κ := κ) hω hL seed).model) := by
  calc
    κ = #(Index κ) := (Cardinal.mk_ord_toType κ).symm
    _ ≤ #((finalPoint (κ := κ) hω hL seed).model) :=
      Cardinal.mk_le_of_injective
        (finalNewElement_injective (κ := κ) hω hL seed)

def cardinalSeed {κ : Cardinal.{0}} [Fact (κ ≠ 0)] [Fact (ℵ₀ ≤ κ)] :
    Set ((finalPoint (κ := κ) hω hL seed).model) :=
  Set.range (finalNewElement (κ := κ) hω hL seed) ∪
    Set.range (finalLeg (κ := κ) hω hL seed (⊥ : Index κ)).embedding

theorem cardinalSeed_card_le {κ : Cardinal.{0}} [Fact (κ ≠ 0)] [Fact (ℵ₀ ≤ κ)]
    (halephOne : ℵ₁ ≤ κ) : #(cardinalSeed (κ := κ) hω hL seed) ≤ κ := by
  calc
    #(cardinalSeed (κ := κ) hω hL seed) ≤
        #(Set.range (finalNewElement (κ := κ) hω hL seed)) +
          #(Set.range (finalLeg (κ := κ) hω hL seed (⊥ : Index κ)).embedding) :=
      Cardinal.mk_union_le _ _
    _ ≤ κ + κ := add_le_add
      (by
        rw [Cardinal.mk_range_eq _
          (finalNewElement_injective (κ := κ) hω hL seed),
          Cardinal.mk_ord_toType])
      (Cardinal.mk_range_le.trans (by
        calc
          #((chainSystem hω hL seed).model (⊥ : Index κ)) =
              #(initialPoint seed).model :=
            (Cardinal.mk_congr (bottomEquiv (κ := κ) hω hL seed).equiv.toEquiv).symm
          _ = ℵ₁ := seed.model_card
          _ ≤ κ := halephOne))
    _ = κ := Cardinal.add_eq_left Fact.out le_rfl

theorem exists_countableTransfer {κ : Cardinal.{0}} [Fact (κ ≠ 0)] [Fact (ℵ₀ ≤ κ)]
    (halephOne : ℵ₁ ≤ κ) : Nonempty (TwoCardinalModel T κ ℵ₀) := by
  classical
  let final := finalPoint (κ := κ) hω hL seed
  let selected := cardinalSeed (κ := κ) hω hL seed
  obtain ⟨submodel, hselected, hsubmodelCard⟩ :=
    exists_elementarySubstructure_card_eq (L := L) selected κ Fact.out
      (by simpa only [Cardinal.lift_id] using
        cardinalSeed_card_le (κ := κ) hω hL seed halephOne)
      (by simpa only [Cardinal.lift_id] using hL.trans Fact.out)
      (by simpa only [Cardinal.lift_id] using
        finalPoint_card_lower (κ := κ) hω hL seed)
  let model : Theory.ModelType.{0, 0, 0} T := submodel.toModel T
  let embedding : model ↪ₑ[L] final.model := submodel.subtype
  have hfinalParameter (index : Fin seed.arity) : final.parameters index ∈ selected := by
    apply Set.mem_union_right
    refine ⟨chainParameters hω hL seed (⊥ : Index κ) index, ?_⟩
    exact (finalLeg (κ := κ) hω hL seed (⊥ : Index κ)).map_parameters index
  let parameters : Fin seed.arity → model := fun index =>
    ⟨final.parameters index, hselected (hfinalParameter index)⟩
  have hparameters : embedding ∘ parameters = final.parameters := by
    rfl
  let pointedModel : Point seed := {
    model := model
    parameters := parameters
  }
  let pointedEmbedding : PointedElementaryEmbedding pointedModel final := {
    embedding := embedding
    map_parameters := fun _ => rfl
  }
  let bottomSolutions := FormulaSolution
    ((chainFunctor hω hL seed).obj (⊥ : Index κ)).model seed.formula
      ((chainFunctor hω hL seed).obj (⊥ : Index κ)).parameters
  let targetSolutions := FormulaSolution model seed.formula parameters
  let forward : bottomSolutions → targetSolutions := fun solution =>
    ⟨⟨(finalLeg (κ := κ) hω hL seed (⊥ : Index κ)).embedding solution.1,
        hselected (Set.mem_union_right _ ⟨solution.1, rfl⟩)⟩, by
      apply (pointedEmbedding_realize_iff pointedEmbedding seed.formula _).mpr
      exact (pointedEmbedding_realize_iff
        (finalLeg (κ := κ) hω hL seed (⊥ : Index κ)) seed.formula solution.1).mp
          solution.2⟩
  have hforwardInjective : Function.Injective forward := by
    intro left right hequal
    apply Subtype.ext
    apply (finalLeg (κ := κ) hω hL seed (⊥ : Index κ)).embedding.injective
    exact congrArg (fun solution : targetSolutions => solution.1.1) hequal
  have hforwardSurjective : Function.Surjective forward := by
    intro solution
    have hfinalRealize : seed.formula.Realize
        (Sum.elim (fun _ : Fin 1 => embedding solution.1) final.parameters) :=
      (pointedEmbedding_realize_iff pointedEmbedding seed.formula solution.1).mp solution.2
    obtain ⟨source, hsourceRealize, hsource⟩ :=
      finalPoint_noNewSolutions (κ := κ) hω hL seed (embedding solution.1) hfinalRealize
    refine ⟨⟨source, hsourceRealize⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hsource
  let solutionEquiv : bottomSolutions ≃ targetSolutions :=
    Equiv.ofBijective forward ⟨hforwardInjective, hforwardSurjective⟩
  let initialBottomEquiv :=
    PointedElementaryModel.PointedModelEquiv.solutionEquiv
      (bottomEquiv (κ := κ) hω hL seed) seed.formula
  have hsolutionCard : #targetSolutions = ℵ₀ := by
    calc
      #targetSolutions = #bottomSolutions := (Cardinal.mk_congr solutionEquiv).symm
      _ = #(FormulaSolution seed.model seed.formula seed.parameters) :=
        (Cardinal.mk_congr initialBottomEquiv).symm
      _ = ℵ₀ := seed.solution_card
  have hinfinite : Infinite targetSolutions :=
    Cardinal.infinite_iff.mpr (by rw [hsolutionCard])
  refine ⟨{
    model := model
    arity := seed.arity
    formula := seed.formula
    parameters := parameters
    infinite := hinfinite
    model_card := by
      change #submodel = κ
      simpa only [Cardinal.lift_id] using hsubmodelCard
    solution_card := hsolutionCard
  }⟩

end UpwardIteration

end Lachlan

namespace Vaughtian

variable {L : Language.{0, 0}} {T : L.Theory}

/-- Ramsey's omega-stable upward transfer preserving the original countable definable set. -/
theorem OmegaStable.twoCardinal_upward_countable
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
    {κ : Cardinal.{0}} (hκ : ℵ₁ < κ)
    (hseed : Nonempty (TwoCardinalModel T ℵ₁ ℵ₀)) :
    Nonempty (TwoCardinalModel T κ ℵ₀) := by
  obtain ⟨seed⟩ := hseed
  letI : Fact (κ ≠ 0) := ⟨(Cardinal.aleph0_pos.trans
    (Cardinal.aleph0_lt_aleph_one.trans hκ)).ne'⟩
  letI : Fact (ℵ₀ ≤ κ) := ⟨(Cardinal.aleph0_lt_aleph_one.trans hκ).le⟩
  exact Lachlan.UpwardIteration.exists_countableTransfer hω hL seed hκ.le

/-- A Vaughtian pair yields a strict small definable set in every uncountable cardinal. -/
theorem OmegaStable.vaughtianPair_twoCardinal
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀) (pair : VaughtianPair T)
    {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) :
    Nonempty (SmallDefinableModel T κ) := by
  have halephOne : ℵ₁ ≤ κ := Cardinal.aleph_one_le_iff.mpr hκ
  rcases eq_or_lt_of_le halephOne with hequal | hstrict
  · subst κ
    exact vaughtianPair_smallDefinable_alephOne hL pair
  · obtain ⟨transferred⟩ := OmegaStable.twoCardinal_upward_countable hω hL hstrict
      (vaughtianPair_twoCardinalModel_alephOne hL pair)
    exact ⟨transferred.toSmallDefinable hκ⟩

/-- Uncountable categoricity of an omega-stable theory rules out Vaughtian pairs. -/
theorem categorical_noVaughtianPair
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀) (hSat : T.IsSatisfiable)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model)
    {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) (hcategorical : κ.Categorical T) :
    HasNoVaughtianPair T := by
  rintro ⟨pair⟩
  obtain ⟨witness⟩ := OmegaStable.vaughtianPair_twoCardinal hω hL pair hκ
  exact witness.not_categorical hL hSat hInf hκ.le hcategorical

end Vaughtian

end

end Submission.ModelTheory
