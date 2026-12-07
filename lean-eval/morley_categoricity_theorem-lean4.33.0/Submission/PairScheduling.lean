import Submission.PairRequestExtensions

namespace Submission.ModelTheory.Vaughtian

open Cardinal FirstOrder FirstOrder.Language

noncomputable section

variable {L : Language.{0, 0}} {T : L.Theory}

namespace PairExtension

def refl (pair : VaughtianPair T) : PairExtension pair pair where
  smallEmbedding := ElementaryEmbedding.refl L pair.small
  largeEmbedding := ElementaryEmbedding.refl L pair.large
  commutes := by intro element; rfl

def comp {first second third : VaughtianPair T}
    (later : PairExtension second third) (earlier : PairExtension first second) :
    PairExtension first third where
  smallEmbedding := later.smallEmbedding.comp earlier.smallEmbedding
  largeEmbedding := later.largeEmbedding.comp earlier.largeEmbedding
  commutes := by
    intro element
    change third.embedding (later.smallEmbedding (earlier.smallEmbedding element)) =
      later.largeEmbedding (earlier.largeEmbedding (first.embedding element))
    rw [later.commutes, earlier.commutes]

def ReflectsPredicate {source target : VaughtianPair T}
    (extension : PairExtension source target) : Prop :=
  ∀ (element : source.large) (targetElement : target.small),
    target.embedding targetElement = extension.largeEmbedding element →
      ∃ sourceElement : source.small, source.embedding sourceElement = element

theorem reflectsPredicate_refl (pair : VaughtianPair T) : (refl pair).ReflectsPredicate := by
  intro element targetElement hequal
  exact ⟨targetElement, hequal⟩

theorem ReflectsPredicate.comp {first second third : VaughtianPair T}
    {earlier : PairExtension first second} {later : PairExtension second third}
    (hlater : later.ReflectsPredicate) (hearlier : earlier.ReflectsPredicate) :
    (later.comp earlier).ReflectsPredicate := by
  intro element targetElement hequal
  obtain ⟨middleElement, hmiddleElement⟩ :=
    hlater (earlier.largeEmbedding element) targetElement hequal
  exact hearlier element middleElement hmiddleElement

end PairExtension

theorem PairTheoryElementaryExtension.decoded_reflectsPredicate
    {pair : VaughtianPair T} (extension : PairTheoryElementaryExtension pair) :
    (decodedPairExtension pair extension).ReflectsPredicate := by
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  intro element targetElement hequal
  have hvalue : ((targetElement.1 : extension.target)) =
      extension.embedding element := by
    exact hequal
  have htargetRelation : Structure.RelMap (predicateRelation (L := L))
      ![extension.embedding element] := by
    have htargetMember := targetElement.2
    change Structure.RelMap (predicateRelation (L := L))
      ![(targetElement.1 : extension.target)] at htargetMember
    rw [hvalue] at htargetMember
    exact htargetMember
  have hsourceRelation := (extension.embedding.map_rel
    (predicateRelation (L := L)) ![element]).mp (by
      have htuple : extension.embedding ∘ ![element] =
          ![extension.embedding element] := by
        funext position
        fin_cases position
        rfl
      rw [htuple]
      exact htargetRelation)
  exact hsourceRelation

namespace FinitePartialElementaryMap

def map {sourceSmall targetSmall sourceLarge targetLarge : Theory.ModelType.{0, 0, 0} T}
    (sourceEmbedding : sourceSmall ↪ₑ[L] targetSmall)
    (targetEmbedding : sourceLarge ↪ₑ[L] targetLarge)
    (finiteMap : FinitePartialElementaryMap sourceSmall sourceLarge) :
    FinitePartialElementaryMap targetSmall targetLarge where
  arity := finiteMap.arity
  source := sourceEmbedding ∘ finiteMap.source
  target := targetEmbedding ∘ finiteMap.target
  type_eq := by
    calc
      T.typeOf (sourceEmbedding ∘ finiteMap.source) = T.typeOf finiteMap.source :=
        PairExtensionRequest.typeOf_elementaryEmbedding sourceEmbedding finiteMap.source
      _ = T.typeOf finiteMap.target := finiteMap.type_eq
      _ = T.typeOf (targetEmbedding ∘ finiteMap.target) :=
        (PairExtensionRequest.typeOf_elementaryEmbedding
          targetEmbedding finiteMap.target).symm

end FinitePartialElementaryMap

namespace PairExtensionRequest

def map {source target : VaughtianPair T} (extension : PairExtension source target) :
    PairExtensionRequest source → PairExtensionRequest target
  | .predicatePoint finiteMap direction element =>
      .predicatePoint
        (finiteMap.map extension.smallEmbedding extension.smallEmbedding)
        direction (extension.smallEmbedding element)
  | .ambientPoint finiteMap direction element =>
      .ambientPoint
        (finiteMap.map extension.largeEmbedding extension.largeEmbedding)
        direction (extension.largeEmbedding element)
  | .copyAmbientType arity tuple =>
      .copyAmbientType arity (extension.largeEmbedding ∘ tuple)

theorem isSatisfiedBy_comp_of_map {first second third : VaughtianPair T}
    (earlier : PairExtension first second) (later : PairExtension second third)
    (request : PairExtensionRequest first)
    (hsatisfied : (request.map earlier).IsSatisfiedBy later) :
    request.IsSatisfiedBy (later.comp earlier) := by
  have hsmall : (later.smallEmbedding.comp earlier.smallEmbedding :
      first.small → third.small) =
      later.smallEmbedding ∘ earlier.smallEmbedding := rfl
  have hlarge : (later.largeEmbedding.comp earlier.largeEmbedding :
      first.large → third.large) =
      later.largeEmbedding ∘ earlier.largeEmbedding := rfl
  cases request with
  | predicatePoint finiteMap direction element =>
      cases direction <;>
        simpa [map, IsSatisfiedBy, PairExtension.comp, FinitePartialElementaryMap.map,
          Function.comp_assoc, hsmall] using hsatisfied
  | ambientPoint finiteMap direction element =>
      cases direction <;>
        simpa [map, IsSatisfiedBy, PairExtension.comp, FinitePartialElementaryMap.map,
          Function.comp_assoc, hlarge] using hsatisfied
  | copyAmbientType arity tuple =>
      simpa [map, IsSatisfiedBy, PairExtension.comp, FinitePartialElementaryMap.map,
        Function.comp_assoc, hlarge] using hsatisfied

theorem typeOf_comp_eq {M N : Theory.ModelType.{0, 0, 0} T}
    (embedding : M ↪ₑ[L] N) {arity : ℕ} {left right : Fin arity → M}
    (hequal : T.typeOf left = T.typeOf right) :
    T.typeOf (embedding ∘ left) = T.typeOf (embedding ∘ right) := by
  calc
    T.typeOf (embedding ∘ left) = T.typeOf left :=
      typeOf_elementaryEmbedding embedding left
    _ = T.typeOf right := hequal
    _ = T.typeOf (embedding ∘ right) :=
      (typeOf_elementaryEmbedding embedding right).symm

theorem IsSatisfiedBy.postcomp {first second third : VaughtianPair T}
    {request : PairExtensionRequest first} {earlier : PairExtension first second}
    (hsatisfied : request.IsSatisfiedBy earlier) (later : PairExtension second third) :
    request.IsSatisfiedBy (later.comp earlier) := by
  cases request with
  | predicatePoint finiteMap direction element =>
      cases direction with
      | false =>
        obtain ⟨witness, hwitness⟩ := hsatisfied
        refine ⟨later.smallEmbedding witness, ?_⟩
        have hmapped := typeOf_comp_eq later.smallEmbedding hwitness
        have hsource : later.smallEmbedding ∘ earlier.smallEmbedding ∘ finiteMap.source =
            (later.smallEmbedding.comp earlier.smallEmbedding) ∘ finiteMap.source := by
          funext index
          rfl
        have htarget : later.smallEmbedding ∘ earlier.smallEmbedding ∘ finiteMap.target =
            (later.smallEmbedding.comp earlier.smallEmbedding) ∘ finiteMap.target := by
          funext index
          rfl
        rw [Fin.comp_snoc, Fin.comp_snoc] at hmapped
        rw [hsource, htarget] at hmapped
        simpa [PairExtension.comp] using hmapped
      | true =>
        obtain ⟨witness, hwitness⟩ := hsatisfied
        refine ⟨later.smallEmbedding witness, ?_⟩
        have hmapped := typeOf_comp_eq later.smallEmbedding hwitness
        have hsource : later.smallEmbedding ∘ earlier.smallEmbedding ∘ finiteMap.source =
            (later.smallEmbedding.comp earlier.smallEmbedding) ∘ finiteMap.source := by
          funext index
          rfl
        have htarget : later.smallEmbedding ∘ earlier.smallEmbedding ∘ finiteMap.target =
            (later.smallEmbedding.comp earlier.smallEmbedding) ∘ finiteMap.target := by
          funext index
          rfl
        rw [Fin.comp_snoc, Fin.comp_snoc] at hmapped
        rw [hsource, htarget] at hmapped
        simpa [PairExtension.comp] using hmapped
  | ambientPoint finiteMap direction element =>
      cases direction with
      | false =>
        obtain ⟨witness, hwitness⟩ := hsatisfied
        refine ⟨later.largeEmbedding witness, ?_⟩
        have hmapped := typeOf_comp_eq later.largeEmbedding hwitness
        have hsource : later.largeEmbedding ∘ earlier.largeEmbedding ∘ finiteMap.source =
            (later.largeEmbedding.comp earlier.largeEmbedding) ∘ finiteMap.source := by
          funext index
          rfl
        have htarget : later.largeEmbedding ∘ earlier.largeEmbedding ∘ finiteMap.target =
            (later.largeEmbedding.comp earlier.largeEmbedding) ∘ finiteMap.target := by
          funext index
          rfl
        rw [Fin.comp_snoc, Fin.comp_snoc] at hmapped
        rw [hsource, htarget] at hmapped
        simpa [PairExtension.comp] using hmapped
      | true =>
        obtain ⟨witness, hwitness⟩ := hsatisfied
        refine ⟨later.largeEmbedding witness, ?_⟩
        have hmapped := typeOf_comp_eq later.largeEmbedding hwitness
        have hsource : later.largeEmbedding ∘ earlier.largeEmbedding ∘ finiteMap.source =
            (later.largeEmbedding.comp earlier.largeEmbedding) ∘ finiteMap.source := by
          funext index
          rfl
        have htarget : later.largeEmbedding ∘ earlier.largeEmbedding ∘ finiteMap.target =
            (later.largeEmbedding.comp earlier.largeEmbedding) ∘ finiteMap.target := by
          funext index
          rfl
        rw [Fin.comp_snoc, Fin.comp_snoc] at hmapped
        rw [hsource, htarget] at hmapped
        simpa [PairExtension.comp] using hmapped
  | copyAmbientType arity tuple =>
      obtain ⟨predicateTuple, hpredicateTuple⟩ := hsatisfied
      refine ⟨later.smallEmbedding ∘ predicateTuple, ?_⟩
      have hleft := typeOf_elementaryEmbedding later.smallEmbedding predicateTuple
      have hright := typeOf_elementaryEmbedding later.largeEmbedding
        (earlier.largeEmbedding ∘ tuple)
      calc
        T.typeOf (later.smallEmbedding ∘ predicateTuple) = T.typeOf predicateTuple := hleft
        _ = T.typeOf (earlier.largeEmbedding ∘ tuple) := hpredicateTuple
        _ = T.typeOf (later.largeEmbedding ∘ earlier.largeEmbedding ∘ tuple) := hright.symm

theorem RequestRealization.reflectsPredicate {pair : VaughtianPair T}
    {request : PairExtensionRequest pair}
    (realization : RequestRealization pair request) :
    (decodedPairExtension pair realization.extension).ReflectsPredicate := by
  exact realization.extension.decoded_reflectsPredicate

end PairExtensionRequest

namespace PairScheduling

theorem small_infinite (pair : VaughtianPair T) : Infinite pair.small := by
  letI := pair.infinite
  exact Infinite.of_injective
    (fun solution : FormulaSolution pair.small pair.formula pair.parameters => solution.1)
    Subtype.val_injective

theorem large_infinite (pair : VaughtianPair T) : Infinite pair.large := by
  letI : Infinite pair.small := small_infinite pair
  exact Infinite.of_injective pair.embedding pair.embedding.injective

structure CountablePairOver (initial : VaughtianPair T) where
  pair : VaughtianPair T
  extension : PairExtension initial pair
  reflects : extension.ReflectsPredicate
  small_card : #pair.small = ℵ₀
  large_card : #pair.large = ℵ₀

def initialStage (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] : CountablePairOver initial where
  pair := initial
  extension := PairExtension.refl initial
  reflects := PairExtension.reflectsPredicate_refl initial
  small_card := by
    letI : Infinite initial.small := small_infinite initial
    apply le_antisymm
    · exact Cardinal.mk_le_aleph0_iff.mpr inferInstance
    · exact aleph0_le_mk _
  large_card := by
    letI : Infinite initial.large := large_infinite initial
    apply le_antisymm
    · exact Cardinal.mk_le_aleph0_iff.mpr inferInstance
    · exact aleph0_le_mk _

instance requestNonempty (pair : VaughtianPair T) : Nonempty (PairExtensionRequest pair) :=
  ⟨.copyAmbientType 0 Fin.elim0⟩

def requestEnumeration (pair : VaughtianPair T) [Countable pair.small]
    [Countable pair.large] : ℕ → PairExtensionRequest pair :=
  Classical.choose (exists_surjective_nat (PairExtensionRequest pair))

theorem requestEnumeration_surjective (pair : VaughtianPair T) [Countable pair.small]
    [Countable pair.large] : Function.Surjective (requestEnumeration pair) :=
  Classical.choose_spec (exists_surjective_nat (PairExtensionRequest pair))

structure Advance (initial : VaughtianPair T) (stage : CountablePairOver initial)
    (request : PairExtensionRequest initial) where
  target : VaughtianPair T
  step : PairExtension stage.pair target
  reflects : step.ReflectsPredicate
  small_card : #target.small = ℵ₀
  large_card : #target.large = ℵ₀
  mapped_satisfied : (request.map stage.extension).IsSatisfiedBy step
  arity_eq : target.arity = stage.pair.arity
  formula_heq : HEq target.formula stage.pair.formula
  parameters_heq : HEq target.parameters (step.smallEmbedding ∘ stage.pair.parameters)

theorem exists_advance (initial : VaughtianPair T) (hL : L.card ≤ ℵ₀)
    (stage : CountablePairOver initial) (request : PairExtensionRequest initial) :
    Nonempty (Advance initial stage request) := by
  letI : Countable stage.pair.large :=
    Cardinal.mk_le_aleph0_iff.mp stage.large_card.le
  obtain ⟨realization⟩ := PairExtensionRequest.exists_countableRequestRealization
    stage.pair hL (request.map stage.extension)
  exact ⟨{
    target := decodedExtensionPair stage.pair realization.extension
    step := decodedPairExtension stage.pair realization.extension
    reflects := realization.toRequestRealization.reflectsPredicate
    small_card := realization.decoded_small_card
    large_card := realization.decoded_large_card
    mapped_satisfied := realization.toRequestRealization.isSatisfiedBy
    arity_eq := rfl
    formula_heq := HEq.rfl
    parameters_heq := HEq.rfl
    }⟩

def advance (initial : VaughtianPair T) (hL : L.card ≤ ℵ₀)
    (stage : CountablePairOver initial) (request : PairExtensionRequest initial) :
    Advance initial stage request := by
  letI : Countable stage.pair.large :=
    Cardinal.mk_le_aleph0_iff.mp stage.large_card.le
  let realization := Classical.choice
    (PairExtensionRequest.exists_countableRequestRealization
      stage.pair hL (request.map stage.extension))
  exact {
    target := decodedExtensionPair stage.pair realization.extension
    step := decodedPairExtension stage.pair realization.extension
    reflects := realization.toRequestRealization.reflectsPredicate
    small_card := realization.decoded_small_card
    large_card := realization.decoded_large_card
    mapped_satisfied := realization.toRequestRealization.isSatisfiedBy
    arity_eq := rfl
    formula_heq := HEq.rfl
    parameters_heq := HEq.rfl
    }

def advanceOver (initial : VaughtianPair T) (hL : L.card ≤ ℵ₀)
    (stage : CountablePairOver initial) (request : PairExtensionRequest initial) :
    CountablePairOver initial where
  pair := (advance initial hL stage request).target
  extension := (advance initial hL stage request).step.comp stage.extension
  reflects := (advance initial hL stage request).reflects.comp stage.reflects
  small_card := (advance initial hL stage request).small_card
  large_card := (advance initial hL stage request).large_card

def stages (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) : ℕ → CountablePairOver initial
  | 0 => initialStage initial
  | stage + 1 => advanceOver initial hL (stages initial hL stage)
      (requestEnumeration initial stage)

def stepExtension (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (stage : ℕ) :
    PairExtension (stages initial hL stage).pair (stages initial hL (stage + 1)).pair :=
  (advance initial hL (stages initial hL stage)
    (requestEnumeration initial stage)).step

theorem step_satisfies (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (stage : ℕ) :
    ((requestEnumeration initial stage).map (stages initial hL stage).extension).IsSatisfiedBy
      (stepExtension initial hL stage) :=
  (advance initial hL (stages initial hL stage)
    (requestEnumeration initial stage)).mapped_satisfied

def smallTransition (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (first last : ℕ)
    (hfirstLast : first ≤ last) :
    (stages initial hL first).pair.small ↪ₑ[L] (stages initial hL last).pair.small :=
  Nat.leRecOn hfirstLast
    (@fun stage embedding => (stepExtension initial hL stage).smallEmbedding.comp embedding)
    (ElementaryEmbedding.refl L _)

def largeTransition (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (first last : ℕ)
    (hfirstLast : first ≤ last) :
    (stages initial hL first).pair.large ↪ₑ[L] (stages initial hL last).pair.large :=
  Nat.leRecOn hfirstLast
    (@fun stage embedding => (stepExtension initial hL stage).largeEmbedding.comp embedding)
    (ElementaryEmbedding.refl L _)

@[simp]
theorem coe_smallTransition (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (first last : ℕ)
    (hfirstLast : first ≤ last) :
    (smallTransition initial hL first last hfirstLast :
      (stages initial hL first).pair.small → (stages initial hL last).pair.small) =
      Nat.leRecOn hfirstLast (@fun stage => (stepExtension initial hL stage).smallEmbedding) := by
  obtain ⟨offset, rfl⟩ := Nat.exists_eq_add_of_le hfirstLast
  ext element
  induction offset with
  | zero => simp [smallTransition, Nat.leRecOn_self]
  | succ offset ih =>
      rw [Nat.leRecOn_succ le_self_add, smallTransition,
        Nat.leRecOn_succ le_self_add, ← smallTransition,
        ElementaryEmbedding.comp_apply, ih]

@[simp]
theorem coe_largeTransition (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (first last : ℕ)
    (hfirstLast : first ≤ last) :
    (largeTransition initial hL first last hfirstLast :
      (stages initial hL first).pair.large → (stages initial hL last).pair.large) =
      Nat.leRecOn hfirstLast (@fun stage => (stepExtension initial hL stage).largeEmbedding) := by
  obtain ⟨offset, rfl⟩ := Nat.exists_eq_add_of_le hfirstLast
  ext element
  induction offset with
  | zero => simp [largeTransition, Nat.leRecOn_self]
  | succ offset ih =>
      rw [Nat.leRecOn_succ le_self_add, largeTransition,
        Nat.leRecOn_succ le_self_add, ← largeTransition,
        ElementaryEmbedding.comp_apply, ih]

abbrev smallSystemMap (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) :=
  DirectedSystem.natLERec
    (fun stage => (stepExtension initial hL stage).smallEmbedding.toEmbedding)

abbrev largeSystemMap (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) :=
  DirectedSystem.natLERec
    (fun stage => (stepExtension initial hL stage).largeEmbedding.toEmbedding)

theorem smallTransition_toEmbedding_eq_systemMap (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀)
    (first last : ℕ) (hfirstLast : first ≤ last) :
    (smallTransition initial hL first last hfirstLast).toEmbedding =
      smallSystemMap initial hL first last hfirstLast := by
  ext element
  rw [show (smallTransition initial hL first last hfirstLast).toEmbedding element =
      smallTransition initial hL first last hfirstLast element from rfl,
    congrFun (coe_smallTransition initial hL first last hfirstLast) element,
    DirectedSystem.coe_natLERec]
  rfl

theorem largeTransition_toEmbedding_eq_systemMap (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀)
    (first last : ℕ) (hfirstLast : first ≤ last) :
    (largeTransition initial hL first last hfirstLast).toEmbedding =
      largeSystemMap initial hL first last hfirstLast := by
  ext element
  rw [show (largeTransition initial hL first last hfirstLast).toEmbedding element =
      largeTransition initial hL first last hfirstLast element from rfl,
    congrFun (coe_largeTransition initial hL first last hfirstLast) element,
    DirectedSystem.coe_natLERec]
  rfl

abbrev SmallLimit (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) :=
  L.DirectLimit (fun stage => (stages initial hL stage).pair.small)
    (smallSystemMap initial hL)

abbrev LargeLimit (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) :=
  L.DirectLimit (fun stage => (stages initial hL stage).pair.large)
    (largeSystemMap initial hL)

def smallStageEmbedding (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (stage : ℕ) :
    (stages initial hL stage).pair.small ↪ₑ[L] SmallLimit initial hL :=
  Submission.ModelTheory.DefinableChain.directLimitElementaryEmbedding
    (smallSystemMap initial hL) (smallTransition initial hL)
    (smallTransition_toEmbedding_eq_systemMap initial hL) stage

def largeStageEmbedding (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (stage : ℕ) :
    (stages initial hL stage).pair.large ↪ₑ[L] LargeLimit initial hL :=
  Submission.ModelTheory.DefinableChain.directLimitElementaryEmbedding
    (largeSystemMap initial hL) (largeTransition initial hL)
    (largeTransition_toEmbedding_eq_systemMap initial hL) stage

theorem transition_commutes (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (first last : ℕ)
    (hfirstLast : first ≤ last) (element : (stages initial hL first).pair.small) :
    (stages initial hL last).pair.embedding
        (smallTransition initial hL first last hfirstLast element) =
      largeTransition initial hL first last hfirstLast
        ((stages initial hL first).pair.embedding element) := by
  induction last, hfirstLast using Nat.le_induction with
  | base => simp [smallTransition, largeTransition, Nat.leRecOn_self]
  | succ last hfirstLast ih =>
      rw [smallTransition, largeTransition, Nat.leRecOn_succ hfirstLast,
        Nat.leRecOn_succ hfirstLast, ← smallTransition, ← largeTransition,
        ElementaryEmbedding.comp_apply, ElementaryEmbedding.comp_apply]
      rw [(stepExtension initial hL last).commutes, ih]

def stageToLargeLimit (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (stage : ℕ) :
    (stages initial hL stage).pair.small ↪[L] LargeLimit initial hL :=
  (largeStageEmbedding initial hL stage).toEmbedding.comp
    (stages initial hL stage).pair.embedding.toEmbedding

theorem stageToLargeLimit_compatible (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀)
    (first last : ℕ) (hfirstLast : first ≤ last)
    (element : (stages initial hL first).pair.small) :
    stageToLargeLimit initial hL last
        (smallSystemMap initial hL first last hfirstLast element) =
      stageToLargeLimit initial hL first element := by
  have hsmall := congrArg (fun embedding => embedding element)
    (smallTransition_toEmbedding_eq_systemMap initial hL first last hfirstLast)
  have hlarge := congrArg
    (fun embedding => embedding ((stages initial hL first).pair.embedding element))
    (largeTransition_toEmbedding_eq_systemMap initial hL first last hfirstLast)
  change largeTransition initial hL first last hfirstLast
      ((stages initial hL first).pair.embedding element) =
    largeSystemMap initial hL first last hfirstLast
      ((stages initial hL first).pair.embedding element) at hlarge
  change largeStageEmbedding initial hL last
      ((stages initial hL last).pair.embedding
        (smallSystemMap initial hL first last hfirstLast element)) =
    largeStageEmbedding initial hL first
      ((stages initial hL first).pair.embedding element)
  rw [← hsmall]
  change largeStageEmbedding initial hL last
      ((stages initial hL last).pair.embedding
        (smallTransition initial hL first last hfirstLast element)) = _
  rw [transition_commutes initial hL first last hfirstLast]
  change DirectLimit.of L ℕ
      (fun stage => (stages initial hL stage).pair.large)
      (largeSystemMap initial hL) last
        (largeTransition initial hL first last hfirstLast
          ((stages initial hL first).pair.embedding element)) = _
  rw [hlarge]
  exact DirectLimit.of_f

def limitEmbeddingHom (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) :
    SmallLimit initial hL ↪[L] LargeLimit initial hL :=
  FirstOrder.Language.DirectLimit.lift L ℕ
    (fun stage => (stages initial hL stage).pair.small)
    (smallSystemMap initial hL) (stageToLargeLimit initial hL)
    (stageToLargeLimit_compatible initial hL)

@[simp]
theorem limitEmbeddingHom_stage (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (stage : ℕ)
    (element : (stages initial hL stage).pair.small) :
    limitEmbeddingHom initial hL (smallStageEmbedding initial hL stage element) =
      largeStageEmbedding initial hL stage
        ((stages initial hL stage).pair.embedding element) := by
  exact FirstOrder.Language.DirectLimit.lift_of
    (stageToLargeLimit initial hL) (stageToLargeLimit_compatible initial hL) element

def limitElementaryEmbedding (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) :
    SmallLimit initial hL ↪ₑ[L] LargeLimit initial hL where
  toFun := limitEmbeddingHom initial hL
  map_formula' arity formula tuple := by
    obtain ⟨stage, stageTuple, htuple⟩ :=
      DirectLimit.exists_quotient_mk'_sigma_mk'_eq
        (fun stage => (stages initial hL stage).pair.small)
        (smallSystemMap initial hL) tuple
    rw [htuple]
    change formula.Realize
        (limitEmbeddingHom initial hL ∘ smallStageEmbedding initial hL stage ∘ stageTuple) ↔
      formula.Realize (smallStageEmbedding initial hL stage ∘ stageTuple)
    have hmappedTuple :
        limitEmbeddingHom initial hL ∘ smallStageEmbedding initial hL stage ∘ stageTuple =
          largeStageEmbedding initial hL stage ∘
            (stages initial hL stage).pair.embedding ∘ stageTuple := by
      funext index
      exact limitEmbeddingHom_stage initial hL stage (stageTuple index)
    rw [hmappedTuple]
    have hlargeFormula := (largeStageEmbedding initial hL stage).map_formula formula
      ((stages initial hL stage).pair.embedding ∘ stageTuple)
    have hpairFormula :=
      (stages initial hL stage).pair.embedding.map_formula formula stageTuple
    have hsmallFormula :=
      (smallStageEmbedding initial hL stage).map_formula formula stageTuple
    exact hlargeFormula.trans (hpairFormula.trans hsmallFormula.symm)

theorem smallStageEmbedding_transition (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀)
    (first last : ℕ) (hfirstLast : first ≤ last)
    (element : (stages initial hL first).pair.small) :
    smallStageEmbedding initial hL last
        (smallTransition initial hL first last hfirstLast element) =
      smallStageEmbedding initial hL first element := by
  have hsystem := congrArg (fun embedding => embedding element)
    (smallTransition_toEmbedding_eq_systemMap initial hL first last hfirstLast)
  change DirectLimit.of L ℕ
      (fun stage => (stages initial hL stage).pair.small)
      (smallSystemMap initial hL) last
        (smallTransition initial hL first last hfirstLast element) = _
  change smallTransition initial hL first last hfirstLast element =
      smallSystemMap initial hL first last hfirstLast element at hsystem
  rw [hsystem]
  exact DirectLimit.of_f

theorem largeStageEmbedding_transition (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀)
    (first last : ℕ) (hfirstLast : first ≤ last)
    (element : (stages initial hL first).pair.large) :
    largeStageEmbedding initial hL last
        (largeTransition initial hL first last hfirstLast element) =
      largeStageEmbedding initial hL first element := by
  have hsystem := congrArg (fun embedding => embedding element)
    (largeTransition_toEmbedding_eq_systemMap initial hL first last hfirstLast)
  change DirectLimit.of L ℕ
      (fun stage => (stages initial hL stage).pair.large)
      (largeSystemMap initial hL) last
        (largeTransition initial hL first last hfirstLast element) = _
  change largeTransition initial hL first last hfirstLast element =
      largeSystemMap initial hL first last hfirstLast element at hsystem
  rw [hsystem]
  exact DirectLimit.of_f

theorem smallStageEmbedding_step (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (stage : ℕ)
    (element : (stages initial hL stage).pair.small) :
    smallStageEmbedding initial hL (stage + 1)
        ((stepExtension initial hL stage).smallEmbedding element) =
      smallStageEmbedding initial hL stage element := by
  have hsystem : smallSystemMap initial hL stage (stage + 1) (Nat.le_succ stage) element =
      (stepExtension initial hL stage).smallEmbedding element := by
    rw [smallSystemMap, DirectedSystem.coe_natLERec]
    simp [Nat.leRecOn_succ, Nat.leRecOn_self]
  change DirectLimit.of L ℕ
      (fun stage => (stages initial hL stage).pair.small)
      (smallSystemMap initial hL) (stage + 1)
        ((stepExtension initial hL stage).smallEmbedding element) = _
  rw [← hsystem]
  exact DirectLimit.of_f

theorem largeStageEmbedding_step (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (stage : ℕ)
    (element : (stages initial hL stage).pair.large) :
    largeStageEmbedding initial hL (stage + 1)
        ((stepExtension initial hL stage).largeEmbedding element) =
      largeStageEmbedding initial hL stage element := by
  have hsystem : largeSystemMap initial hL stage (stage + 1) (Nat.le_succ stage) element =
      (stepExtension initial hL stage).largeEmbedding element := by
    rw [largeSystemMap, DirectedSystem.coe_natLERec]
    simp [Nat.leRecOn_succ, Nat.leRecOn_self]
  change DirectLimit.of L ℕ
      (fun stage => (stages initial hL stage).pair.large)
      (largeSystemMap initial hL) (stage + 1)
        ((stepExtension initial hL stage).largeEmbedding element) = _
  rw [← hsystem]
  exact DirectLimit.of_f

theorem smallStageEmbedding_extension (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀)
    (stage : ℕ) (element : initial.small) :
    smallStageEmbedding initial hL stage
        ((stages initial hL stage).extension.smallEmbedding element) =
      smallStageEmbedding initial hL 0 element := by
  induction stage with
  | zero => rfl
  | succ stage ih =>
      change smallStageEmbedding initial hL (stage + 1)
          ((stepExtension initial hL stage).smallEmbedding
            ((stages initial hL stage).extension.smallEmbedding element)) = _
      rw [smallStageEmbedding_step, ih]

theorem largeStageEmbedding_extension (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀)
    (stage : ℕ) (element : initial.large) :
    largeStageEmbedding initial hL stage
        ((stages initial hL stage).extension.largeEmbedding element) =
      largeStageEmbedding initial hL 0 element := by
  induction stage with
  | zero => rfl
  | succ stage ih =>
      change largeStageEmbedding initial hL (stage + 1)
          ((stepExtension initial hL stage).largeEmbedding
            ((stages initial hL stage).extension.largeEmbedding element)) = _
      rw [largeStageEmbedding_step, ih]

theorem stage_arity_eq (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (stage : ℕ) :
    (stages initial hL stage).pair.arity = initial.arity := by
  induction stage with
  | zero => rfl
  | succ stage ih =>
      exact (advance initial hL (stages initial hL stage)
        (requestEnumeration initial stage)).arity_eq.trans ih

theorem stage_formula_heq (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (stage : ℕ) :
    HEq (stages initial hL stage).pair.formula initial.formula := by
  induction stage with
  | zero => rfl
  | succ stage ih =>
      exact (advance initial hL (stages initial hL stage)
        (requestEnumeration initial stage)).formula_heq.trans ih

theorem elementaryEmbedding_comp_heq {M N : Type} [L.Structure M] [L.Structure N]
    (embedding : M ↪ₑ[L] N) {firstIndex secondIndex : Type}
    {firstTuple : firstIndex → M} {secondTuple : secondIndex → M}
    (hindex : firstIndex = secondIndex)
    (htuple : HEq firstTuple secondTuple) :
    HEq (embedding ∘ firstTuple) (embedding ∘ secondTuple) := by
  cases hindex
  exact heq_of_eq (congrArg (fun tuple => embedding ∘ tuple) (eq_of_heq htuple))

theorem stage_parameters_heq (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (stage : ℕ) :
    HEq (stages initial hL stage).pair.parameters
      ((stages initial hL stage).extension.smallEmbedding ∘ initial.parameters) := by
  induction stage with
  | zero => rfl
  | succ stage ih =>
      have hstep := (advance initial hL (stages initial hL stage)
        (requestEnumeration initial stage)).parameters_heq
      exact hstep.trans
        (elementaryEmbedding_comp_heq (stepExtension initial hL stage).smallEmbedding
          (congrArg Fin (stage_arity_eq initial hL stage)) ih)

def smallLimitModel (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) : Theory.ModelType.{0, 0, 0} T where
  Carrier := SmallLimit initial hL
  struc := inferInstance
  nonempty' := ⟨smallStageEmbedding initial hL 0
    (Classical.choice (inferInstance : Nonempty initial.small))⟩
  is_model := ((smallStageEmbedding initial hL 0).theory_model_iff T).mp initial.small.is_model

def largeLimitModel (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) : Theory.ModelType.{0, 0, 0} T where
  Carrier := LargeLimit initial hL
  struc := inferInstance
  nonempty' := ⟨largeStageEmbedding initial hL 0
    (Classical.choice (inferInstance : Nonempty initial.large))⟩
  is_model := ((largeStageEmbedding initial hL 0).theory_model_iff T).mp initial.large.is_model

def limitPairEmbedding (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) :
    smallLimitModel initial hL ↪ₑ[L] largeLimitModel initial hL :=
  limitElementaryEmbedding initial hL

theorem limitPairEmbedding_not_surjective (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀) :
    ¬Function.Surjective (limitPairEmbedding initial hL) := by
  intro hsurjective
  obtain ⟨preimage, hpreimage⟩ :=
    hsurjective (largeStageEmbedding initial hL 0 (outsidePoint initial))
  change limitPairEmbedding initial hL preimage =
    largeStageEmbedding initial hL 0 (outsidePoint initial) at hpreimage
  obtain ⟨stage, stageElement, hstageElement⟩ := DirectLimit.exists_of preimage
  have hstageElement' : smallStageEmbedding initial hL stage stageElement = preimage :=
    hstageElement
  have hmappedStage :
      limitPairEmbedding initial hL
          (smallStageEmbedding initial hL stage stageElement) =
        largeStageEmbedding initial hL 0 (outsidePoint initial) := by
    rw [hstageElement']
    exact hpreimage
  have hlimitEquality :
      largeStageEmbedding initial hL stage
          ((stages initial hL stage).pair.embedding stageElement) =
        largeStageEmbedding initial hL 0 (outsidePoint initial) := by
    exact (limitEmbeddingHom_stage initial hL stage stageElement).symm.trans hmappedStage
  have hstageEquality :
      (stages initial hL stage).pair.embedding stageElement =
        (stages initial hL stage).extension.largeEmbedding (outsidePoint initial) := by
    apply (largeStageEmbedding initial hL stage).injective
    rw [hlimitEquality, largeStageEmbedding_extension]
  obtain ⟨sourceElement, hsourceElement⟩ :=
    (stages initial hL stage).reflects (outsidePoint initial) stageElement hstageEquality
  exact outsidePoint_not_mem initial ⟨sourceElement, hsourceElement⟩

theorem smallLimit_card_eq (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) :
    #(smallLimitModel initial hL) = ℵ₀ := by
  apply le_antisymm
  · calc
      #(smallLimitModel initial hL) ≤
          #(Σ stage, (stages initial hL stage).pair.small) := Cardinal.mk_quotient_le
      _ = Cardinal.sum (fun stage => #((stages initial hL stage).pair.small)) :=
        Cardinal.mk_sigma _
      _ = Cardinal.sum (fun _ : ℕ => ℵ₀) := by
        congr 1
        funext stage
        exact (stages initial hL stage).small_card
      _ = #ℕ * ℵ₀ := Cardinal.sum_const' ℕ ℵ₀
      _ = ℵ₀ := by
        rw [Cardinal.mk_nat, Cardinal.mul_eq_right le_rfl le_rfl aleph0_pos.ne']
  · letI : Infinite initial.small := small_infinite initial
    letI : Infinite (smallLimitModel initial hL) := Infinite.of_injective
      (fun element : initial.small => smallStageEmbedding initial hL 0 element)
      (fun _ _ hequal => (smallStageEmbedding initial hL 0).injective hequal)
    exact aleph0_le_mk _

theorem largeLimit_card_eq (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) :
    #(largeLimitModel initial hL) = ℵ₀ := by
  apply le_antisymm
  · calc
      #(largeLimitModel initial hL) ≤
          #(Σ stage, (stages initial hL stage).pair.large) := Cardinal.mk_quotient_le
      _ = Cardinal.sum (fun stage => #((stages initial hL stage).pair.large)) :=
        Cardinal.mk_sigma _
      _ = Cardinal.sum (fun _ : ℕ => ℵ₀) := by
        congr 1
        funext stage
        exact (stages initial hL stage).large_card
      _ = #ℕ * ℵ₀ := Cardinal.sum_const' ℕ ℵ₀
      _ = ℵ₀ := by
        rw [Cardinal.mk_nat, Cardinal.mul_eq_right le_rfl le_rfl aleph0_pos.ne']
  · letI : Infinite initial.large := large_infinite initial
    letI : Infinite (largeLimitModel initial hL) := Infinite.of_injective
      (fun element : initial.large => largeStageEmbedding initial hL 0 element)
      (fun _ _ hequal => (largeStageEmbedding initial hL 0).injective hequal)
    exact aleph0_le_mk _

structure DistinguishedData (L : Language.{0, 0}) (model : Type) [L.Structure model] where
  arity : ℕ
  formula : L.Formula (Fin 1 ⊕ Fin arity)
  parameters : Fin arity → model

namespace DistinguishedData

theorem eq_of_fields {model : Type} [L.Structure model]
    {first second : DistinguishedData L model}
    (harity : first.arity = second.arity)
    (hformula : HEq first.formula second.formula)
    (hparameters : HEq first.parameters second.parameters) : first = second := by
  cases first with
  | mk firstArity firstFormula firstParameters =>
      cases second with
      | mk secondArity secondFormula secondParameters =>
          cases harity
          cases eq_of_heq hformula
          cases eq_of_heq hparameters
          rfl

def NoNewSolutions {small large : Type} [L.Structure small] [L.Structure large]
    (data : DistinguishedData L small) (embedding : small ↪ₑ[L] large) : Prop :=
  ∀ element : large,
    data.formula.Realize
      (Sum.elim (fun _ : Fin 1 => element) (embedding ∘ data.parameters)) →
    ∃ source : small, embedding source = element

end DistinguishedData

def pairDistinguishedData (pair : VaughtianPair T) : DistinguishedData L pair.small where
  arity := pair.arity
  formula := pair.formula
  parameters := pair.parameters

def transportedDistinguishedData (initial : VaughtianPair T)
    (stage : CountablePairOver initial) : DistinguishedData L stage.pair.small where
  arity := initial.arity
  formula := initial.formula
  parameters := stage.extension.smallEmbedding ∘ initial.parameters

theorem stage_distinguishedData_eq (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (stage : ℕ) :
    pairDistinguishedData (stages initial hL stage).pair =
      transportedDistinguishedData initial (stages initial hL stage) := by
  apply DistinguishedData.eq_of_fields
  · exact stage_arity_eq initial hL stage
  · exact stage_formula_heq initial hL stage
  · exact stage_parameters_heq initial hL stage

theorem pair_noNewSolutions (pair : VaughtianPair T) :
    (pairDistinguishedData pair).NoNewSolutions pair.embedding :=
  pair.noNewSolutions

def limitParameters (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) :
    Fin initial.arity → smallLimitModel initial hL :=
  smallStageEmbedding initial hL 0 ∘ initial.parameters

set_option backward.isDefEq.respectTransparency false in
theorem limit_noNewSolutions (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀)
    (element : largeLimitModel initial hL)
    (hrealize : initial.formula.Realize
      (Sum.elim (fun _ : Fin 1 => element)
        (limitPairEmbedding initial hL ∘ limitParameters initial hL))) :
    ∃ source : smallLimitModel initial hL,
      limitPairEmbedding initial hL source = element := by
  obtain ⟨stage, stageElement, hstageElement⟩ := DirectLimit.exists_of element
  have hstageElement' : largeStageEmbedding initial hL stage stageElement = element :=
    hstageElement
  let stageParameters : Fin initial.arity → (stages initial hL stage).pair.small :=
    (stages initial hL stage).extension.smallEmbedding ∘ initial.parameters
  let stageTuple : Fin 1 ⊕ Fin initial.arity → (stages initial hL stage).pair.large :=
    Sum.elim (fun _ : Fin 1 => stageElement)
      ((stages initial hL stage).pair.embedding ∘ stageParameters)
  have htuple : largeStageEmbedding initial hL stage ∘ stageTuple =
      Sum.elim (fun _ : Fin 1 => element)
        (limitPairEmbedding initial hL ∘ limitParameters initial hL) := by
    funext index
    cases index with
    | inl position =>
        change largeStageEmbedding initial hL stage stageElement = element
        exact hstageElement'
    | inr parameter =>
        change largeStageEmbedding initial hL stage
            ((stages initial hL stage).pair.embedding
              ((stages initial hL stage).extension.smallEmbedding
                (initial.parameters parameter))) =
          limitPairEmbedding initial hL
            (smallStageEmbedding initial hL 0 (initial.parameters parameter))
        rw [(stages initial hL stage).extension.commutes,
          largeStageEmbedding_extension]
        exact (limitEmbeddingHom_stage initial hL 0 (initial.parameters parameter)).symm
  have htargetRealize : initial.formula.Realize
      (largeStageEmbedding initial hL stage ∘ stageTuple) := by
    rw [htuple]
    exact hrealize
  have hstageRealize : initial.formula.Realize stageTuple :=
    ((largeStageEmbedding initial hL stage).map_formula
      initial.formula stageTuple).mp htargetRealize
  have hstageNoNew := pair_noNewSolutions (stages initial hL stage).pair
  rw [stage_distinguishedData_eq initial hL stage] at hstageNoNew
  obtain ⟨stageSource, hstageSource⟩ := hstageNoNew stageElement hstageRealize
  refine ⟨smallStageEmbedding initial hL stage stageSource, ?_⟩
  have hmappedSource :
      limitPairEmbedding initial hL (smallStageEmbedding initial hL stage stageSource) =
        largeStageEmbedding initial hL stage stageElement := by
    calc
      limitPairEmbedding initial hL (smallStageEmbedding initial hL stage stageSource) =
        largeStageEmbedding initial hL stage
          ((stages initial hL stage).pair.embedding stageSource) :=
        limitEmbeddingHom_stage initial hL stage stageSource
      _ = largeStageEmbedding initial hL stage stageElement := congrArg _ hstageSource
  exact hmappedSource.trans hstageElement'

theorem limit_formulaSolutions_infinite (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀) :
    Infinite (FormulaSolution (smallLimitModel initial hL)
      initial.formula (limitParameters initial hL)) := by
  letI : Infinite (FormulaSolution initial.small initial.formula initial.parameters) :=
    initial.infinite
  let initialEmbedding : initial.small ↪ₑ[L] smallLimitModel initial hL :=
    smallStageEmbedding initial hL 0
  let solutionMap := Submission.ModelTheory.DefinableChain.formulaSolutionEmbedding
    initialEmbedding initial.formula initial.parameters
  exact Infinite.of_injective solutionMap solutionMap.injective

def limitPair (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) : VaughtianPair T where
  small := smallLimitModel initial hL
  large := largeLimitModel initial hL
  embedding := limitPairEmbedding initial hL
  proper := limitPairEmbedding_not_surjective initial hL
  arity := initial.arity
  formula := initial.formula
  parameters := limitParameters initial hL
  infinite := limit_formulaSolutions_infinite initial hL
  noNewSolutions := limit_noNewSolutions initial hL

def stageToLimitExtension (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (stage : ℕ) :
    PairExtension (stages initial hL stage).pair (limitPair initial hL) where
  smallEmbedding := smallStageEmbedding initial hL stage
  largeEmbedding := largeStageEmbedding initial hL stage
  commutes := limitEmbeddingHom_stage initial hL stage

def limitExtension (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) :
    PairExtension initial (limitPair initial hL) where
  smallEmbedding := smallStageEmbedding initial hL 0
  largeEmbedding := largeStageEmbedding initial hL 0
  commutes := limitEmbeddingHom_stage initial hL 0

theorem limitExtension_reflectsPredicate (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀) :
    (limitExtension initial hL).ReflectsPredicate := by
  intro element targetElement hequal
  obtain ⟨stage, stageElement, hstageElement⟩ := DirectLimit.exists_of targetElement
  have hstageElement' : smallStageEmbedding initial hL stage stageElement = targetElement :=
    hstageElement
  have hmappedStage :
      limitPairEmbedding initial hL
          (smallStageEmbedding initial hL stage stageElement) =
        largeStageEmbedding initial hL 0 element := by
    rw [hstageElement']
    exact hequal
  have hlimitEquality :
      largeStageEmbedding initial hL stage
          ((stages initial hL stage).pair.embedding stageElement) =
        largeStageEmbedding initial hL 0 element := by
    exact (limitEmbeddingHom_stage initial hL stage stageElement).symm.trans hmappedStage
  have hstageEquality :
      (stages initial hL stage).pair.embedding stageElement =
        (stages initial hL stage).extension.largeEmbedding element := by
    apply (largeStageEmbedding initial hL stage).injective
    rw [hlimitEquality, largeStageEmbedding_extension]
  exact (stages initial hL stage).reflects element stageElement hstageEquality

theorem stageToLimitExtension_comp_stageExtension (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀)
    (stage : ℕ) :
    (stageToLimitExtension initial hL stage).comp
        (stages initial hL stage).extension = limitExtension initial hL := by
  rw [PairExtension.mk.injEq]
  constructor
  · apply ElementaryEmbedding.ext
    intro element
    exact smallStageEmbedding_extension initial hL stage element
  · apply ElementaryEmbedding.ext
    intro element
    exact largeStageEmbedding_extension initial hL stage element

theorem limitExtension_satisfies_all (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀)
    (request : PairExtensionRequest initial) :
    request.IsSatisfiedBy (limitExtension initial hL) := by
  obtain ⟨stage, hstage⟩ := requestEnumeration_surjective initial request
  have hstep := step_satisfies initial hL stage
  have hnext := PairExtensionRequest.isSatisfiedBy_comp_of_map
    (stages initial hL stage).extension (stepExtension initial hL stage)
    (requestEnumeration initial stage) hstep
  change (requestEnumeration initial stage).IsSatisfiedBy
    (stages initial hL (stage + 1)).extension at hnext
  have hlimit := hnext.postcomp (stageToLimitExtension initial hL (stage + 1))
  rw [stageToLimitExtension_comp_stageExtension] at hlimit
  rw [hstage] at hlimit
  exact hlimit

theorem exists_countablePairExtension_satisfying_all (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀) :
    ∃ (target : VaughtianPair T) (extension : PairExtension initial target),
      #target.small = ℵ₀ ∧ #target.large = ℵ₀ ∧
        ∀ request : PairExtensionRequest initial, request.IsSatisfiedBy extension := by
  exact ⟨limitPair initial hL, limitExtension initial hL,
    smallLimit_card_eq initial hL, largeLimit_card_eq initial hL,
    limitExtension_satisfies_all initial hL⟩

end PairScheduling

end

end Submission.ModelTheory.Vaughtian
