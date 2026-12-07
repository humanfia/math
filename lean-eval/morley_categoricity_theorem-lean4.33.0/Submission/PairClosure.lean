import Submission.PairScheduling

namespace Submission.ModelTheory.Vaughtian

open Cardinal FirstOrder FirstOrder.Language

noncomputable section

variable {L : Language.{0, 0}} {T : L.Theory}

namespace PairClosure

theorem smallCountable {initial : VaughtianPair T}
    (stage : PairScheduling.CountablePairOver initial) : Countable stage.pair.small :=
  Cardinal.mk_le_aleph0_iff.mp stage.small_card.le

theorem largeCountable {initial : VaughtianPair T}
    (stage : PairScheduling.CountablePairOver initial) : Countable stage.pair.large :=
  Cardinal.mk_le_aleph0_iff.mp stage.large_card.le

def closeOver (initial : VaughtianPair T) (hL : L.card ≤ ℵ₀)
    (stage : PairScheduling.CountablePairOver initial) :
    PairScheduling.CountablePairOver initial := by
  letI : Countable stage.pair.small := smallCountable stage
  letI : Countable stage.pair.large := largeCountable stage
  exact {
    pair := PairScheduling.limitPair stage.pair hL
    extension := (PairScheduling.limitExtension stage.pair hL).comp stage.extension
    reflects := (PairScheduling.limitExtension_reflectsPredicate stage.pair hL).comp
      stage.reflects
    small_card := PairScheduling.smallLimit_card_eq stage.pair hL
    large_card := PairScheduling.largeLimit_card_eq stage.pair hL
    }

def stages (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) :
    ℕ → PairScheduling.CountablePairOver initial
  | 0 => PairScheduling.initialStage initial
  | stage + 1 => closeOver initial hL (stages initial hL stage)

def stepExtension (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (stage : ℕ) :
    PairExtension (stages initial hL stage).pair (stages initial hL (stage + 1)).pair := by
  letI : Countable (stages initial hL stage).pair.small :=
    smallCountable (stages initial hL stage)
  letI : Countable (stages initial hL stage).pair.large :=
    largeCountable (stages initial hL stage)
  exact PairScheduling.limitExtension (stages initial hL stage).pair hL

theorem step_reflectsPredicate (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (stage : ℕ) :
    (stepExtension initial hL stage).ReflectsPredicate := by
  letI : Countable (stages initial hL stage).pair.small :=
    smallCountable (stages initial hL stage)
  letI : Countable (stages initial hL stage).pair.large :=
    largeCountable (stages initial hL stage)
  exact PairScheduling.limitExtension_reflectsPredicate
    (stages initial hL stage).pair hL

theorem step_satisfies_all (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (stage : ℕ)
    (request : PairExtensionRequest (stages initial hL stage).pair) :
    request.IsSatisfiedBy (stepExtension initial hL stage) := by
  letI : Countable (stages initial hL stage).pair.small :=
    smallCountable (stages initial hL stage)
  letI : Countable (stages initial hL stage).pair.large :=
    largeCountable (stages initial hL stage)
  exact PairScheduling.limitExtension_satisfies_all
    (stages initial hL stage).pair hL request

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
  | succ stage ih => exact ih

theorem stage_formula_heq (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (stage : ℕ) :
    HEq (stages initial hL stage).pair.formula initial.formula := by
  induction stage with
  | zero => rfl
  | succ stage ih => exact ih

theorem stage_parameters_heq (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (stage : ℕ) :
    HEq (stages initial hL stage).pair.parameters
      ((stages initial hL stage).extension.smallEmbedding ∘ initial.parameters) := by
  induction stage with
  | zero => rfl
  | succ stage ih =>
      exact PairScheduling.elementaryEmbedding_comp_heq
        (stepExtension initial hL stage).smallEmbedding
        (congrArg Fin (stage_arity_eq initial hL stage)) ih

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
        largeStageEmbedding initial hL 0 (outsidePoint initial) :=
    (limitEmbeddingHom_stage initial hL stage stageElement).symm.trans hmappedStage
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
  · letI : Infinite initial.small := PairScheduling.small_infinite initial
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
  · letI : Infinite initial.large := PairScheduling.large_infinite initial
    letI : Infinite (largeLimitModel initial hL) := Infinite.of_injective
      (fun element : initial.large => largeStageEmbedding initial hL 0 element)
      (fun _ _ hequal => (largeStageEmbedding initial hL 0).injective hequal)
    exact aleph0_le_mk _

theorem stage_distinguishedData_eq (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (stage : ℕ) :
    PairScheduling.pairDistinguishedData (stages initial hL stage).pair =
      PairScheduling.transportedDistinguishedData initial (stages initial hL stage) := by
  apply PairScheduling.DistinguishedData.eq_of_fields
  · exact stage_arity_eq initial hL stage
  · exact stage_formula_heq initial hL stage
  · exact stage_parameters_heq initial hL stage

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
  have hstageNoNew := PairScheduling.pair_noNewSolutions (stages initial hL stage).pair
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

theorem stageToLimitExtension_step (initial : VaughtianPair T)
    [Countable initial.small] [Countable initial.large] (hL : L.card ≤ ℵ₀)
    (stage : ℕ) :
    (stageToLimitExtension initial hL (stage + 1)).comp
        (stepExtension initial hL stage) = stageToLimitExtension initial hL stage := by
  rw [PairExtension.mk.injEq]
  constructor
  · apply ElementaryEmbedding.ext
    intro element
    exact smallStageEmbedding_step initial hL stage element
  · apply ElementaryEmbedding.ext
    intro element
    exact largeStageEmbedding_step initial hL stage element

theorem stage_request_satisfied (initial : VaughtianPair T) [Countable initial.small]
    [Countable initial.large] (hL : L.card ≤ ℵ₀) (stage : ℕ)
    (request : PairExtensionRequest (stages initial hL stage).pair) :
    request.IsSatisfiedBy (stageToLimitExtension initial hL stage) := by
  have hstep := step_satisfies_all initial hL stage request
  have hlimit := hstep.postcomp (stageToLimitExtension initial hL (stage + 1))
  rw [stageToLimitExtension_step] at hlimit
  exact hlimit

theorem exists_countablePairExtension_eventually_satisfying
    (initial : VaughtianPair T) [Countable initial.small] [Countable initial.large]
    (hL : L.card ≤ ℵ₀) :
    ∃ (target : VaughtianPair T) (extension : PairExtension initial target)
        (stageExtension : ∀ stage : ℕ,
          PairExtension (stages initial hL stage).pair target),
      #target.small = ℵ₀ ∧ #target.large = ℵ₀ ∧ extension = stageExtension 0 ∧
        ∀ (stage : ℕ) (request : PairExtensionRequest (stages initial hL stage).pair),
          request.IsSatisfiedBy (stageExtension stage) := by
  exact ⟨limitPair initial hL, limitExtension initial hL,
    stageToLimitExtension initial hL, smallLimit_card_eq initial hL,
    largeLimit_card_eq initial hL, rfl, stage_request_satisfied initial hL⟩

end PairClosure

end

end Submission.ModelTheory.Vaughtian
