import Submission.DualProductExpansion

open scoped BigOperators

namespace Submission.CollisionAwareCS

open Finset
open Submission.DualProductExpansion
open Submission.FiniteAverage
open Submission.LinearForms

def affineLinearPartMod {arity modulus : ℕ} (form : AffineForm arity) :
    (Fin arity → ZMod modulus) →ₗ[ZMod modulus] ZMod modulus where
  toFun point := ∑ index, form.coefficient index * point index
  map_add' left right := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' scalar point := by
    simp only [Pi.smul_apply, smul_eq_mul]
    simp only [RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro index hIndex
    ring

@[simp] lemma affineLinearPartMod_apply {arity modulus : ℕ} (form : AffineForm arity)
    (point : Fin arity → ZMod modulus) :
    affineLinearPartMod form point = ∑ index, form.coefficient index * point index := rfl

lemma affineLinearPartMod_eq_evalMod {arity modulus : ℕ} (form : AffineForm arity)
    (hConstant : form.constant = 0) (point : Fin arity → ZMod modulus) :
    affineLinearPartMod form point = form.evalMod point := by
  simp [AffineForm.evalMod, hConstant]

noncomputable def configuration {modulus : ℕ}
    {point centralIndex weightIndex factor copy : Type*}
    [Fintype centralIndex] [Fintype weightIndex] [Fintype factor] [Fintype copy]
    [AddCommGroup point] [Module (ZMod modulus) point]
    (centralForms : centralIndex → point →ₗ[ZMod modulus] ZMod modulus)
    (centralValues : centralIndex → ZMod modulus → ℝ)
    (weightForms : weightIndex → point →ₗ[ZMod modulus] ZMod modulus)
    (majorant : ZMod modulus → ℝ)
    (factorForms : factor → copy → point →ₗ[ZMod modulus] ZMod modulus)
    (factorValues : factor → ZMod modulus → ℝ) (active : Finset factor)
    (pointValue : point) : ℝ :=
  (∏ index, centralValues index (centralForms index pointValue)) *
    (∏ index, (majorant (weightForms index pointValue) + 1)) *
      ∏ factorIndex ∈ active, ∏ address,
        factorValues factorIndex (factorForms factorIndex address pointValue)

def initialCentralForm {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length) (_index : Unit) :
    (Fin (terms + 1) → ZMod modulus) →ₗ[ZMod modulus] ZMod modulus :=
  affineLinearPartMod (mixedDualForm coordinates none)

def initialFactorForm {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (factor : MixedDualFactorIndex length terms coordinates) (_address : Unit) :
    (Fin (terms + 1) → ZMod modulus) →ₗ[ZMod modulus] ZMod modulus :=
  affineLinearPartMod (mixedDualForm coordinates (some factor))

lemma configuration_initial {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central : ZMod modulus → ℝ) :
    configuration (initialCentralForm coordinates) (fun _ => central)
        (fun index : Empty => nomatch index) (fun _ => 0)
        (initialFactorForm coordinates)
        (fun factor => functions factor.1 factor.2) Finset.univ =
      mixedDualConfiguration coordinates functions central := by
  funext point
  simp [configuration, initialCentralForm, initialFactorForm, affineLinearPartMod,
    mixedDualConfiguration, mixedDualForm, AffineForm.evalMod, Fintype.prod_sigma]

section ImageSplit

variable {modulus : ℕ} [Fact (Nat.Prime modulus)]
variable {point copy : Type*} [AddCommGroup point] [Module (ZMod modulus) point]

def selectedEvaluation
    (forms : copy → point →ₗ[ZMod modulus] ZMod modulus) :
    point →ₗ[ZMod modulus] (copy → ZMod modulus) :=
  LinearMap.pi forms

noncomputable def evaluationComplement
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus)) :
    Submodule (ZMod modulus) point :=
  Classical.choose (Submodule.exists_isCompl evaluation.ker)

lemma evaluationComplement_isCompl
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus)) :
    IsCompl evaluation.ker (evaluationComplement evaluation) :=
  Classical.choose_spec (Submodule.exists_isCompl evaluation.ker)

noncomputable def complementRangeMap
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus)) :
    evaluationComplement evaluation →ₗ[ZMod modulus] evaluation.range :=
  evaluation.rangeRestrict.domRestrict (evaluationComplement evaluation)

lemma complementRangeMap_injective
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus)) :
    Function.Injective (complementRangeMap evaluation) := by
  intro left right hEqual
  apply Subtype.ext
  have hEvaluation : evaluation (left - right : point) = 0 := by
    rw [evaluation.map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val hEqual)
  have hKernel : (left - right : point) ∈ evaluation.ker :=
    LinearMap.mem_ker.mpr hEvaluation
  have hComplement : (left - right : point) ∈ evaluationComplement evaluation :=
    Submodule.sub_mem _ left.property right.property
  have hInf : (left - right : point) ∈
      evaluation.ker ⊓ evaluationComplement evaluation := ⟨hKernel, hComplement⟩
  have hZero : (left - right : point) = 0 := by
    have hBottom := (evaluationComplement_isCompl evaluation).disjoint.eq_bot
    rw [hBottom] at hInf
    exact hInf
  exact sub_eq_zero.mp hZero

lemma complementRangeMap_surjective
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus)) :
    Function.Surjective (complementRangeMap evaluation) := by
  intro target
  rcases target.property with ⟨source, hSource⟩
  let split := (evaluation.ker.prodEquivOfIsCompl (evaluationComplement evaluation)
    (evaluationComplement_isCompl evaluation)).symm source
  refine ⟨split.2, ?_⟩
  apply Subtype.ext
  have hReconstruct := (evaluation.ker.prodEquivOfIsCompl
    (evaluationComplement evaluation) (evaluationComplement_isCompl evaluation)).apply_symm_apply
      source
  change (split.1 : point) + (split.2 : point) = source at hReconstruct
  have hKernel : evaluation (split.1 : point) = 0 :=
    LinearMap.mem_ker.mp split.1.property
  rw [show (target : copy → ZMod modulus) = evaluation source by exact hSource.symm,
    ← hReconstruct, evaluation.map_add, hKernel, zero_add]
  rfl

lemma complementRangeMap_bijective
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus)) :
    Function.Bijective (complementRangeMap evaluation) :=
  ⟨complementRangeMap_injective evaluation, complementRangeMap_surjective evaluation⟩

noncomputable def complementRangeEquiv
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus)) :
    evaluationComplement evaluation ≃ₗ[ZMod modulus] evaluation.range :=
  LinearEquiv.ofBijective (complementRangeMap evaluation)
    (complementRangeMap_bijective evaluation)

noncomputable def imageKernelEquiv
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus)) :
    point ≃ₗ[ZMod modulus] evaluation.range × evaluation.ker :=
  (evaluationComplement evaluation).prodEquivOfIsCompl evaluation.ker
      (evaluationComplement_isCompl evaluation).symm |>.symm.trans
    (LinearEquiv.prodCongr (complementRangeEquiv evaluation) (LinearEquiv.refl _ _))

lemma imageKernelEquiv_fst_apply
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus)) (value : point) :
    ((imageKernelEquiv evaluation value).1 : copy → ZMod modulus) = evaluation value := by
  let split := ((evaluationComplement evaluation).prodEquivOfIsCompl evaluation.ker
    (evaluationComplement_isCompl evaluation).symm).symm value
  have hReconstruct := ((evaluationComplement evaluation).prodEquivOfIsCompl evaluation.ker
    (evaluationComplement_isCompl evaluation).symm).apply_symm_apply value
  change (split.1 : point) + (split.2 : point) = value at hReconstruct
  change evaluation (split.1 : point) = evaluation value
  rw [← hReconstruct, evaluation.map_add, LinearMap.mem_ker.mp split.2.property, add_zero]

end ImageSplit

section Successor

variable {modulus : ℕ} [Fact (Nat.Prime modulus)]
variable {point copy factor centralIndex weightIndex : Type*}
variable [AddCommGroup point] [Module (ZMod modulus) point]

abbrev SuccessorPoint
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus)) :=
  evaluation.range × (evaluation.ker × evaluation.ker)

def imageKernelSide (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus))
    (side : Bool) :
    SuccessorPoint evaluation →ₗ[ZMod modulus] evaluation.range × evaluation.ker where
  toFun value := (value.1, if side then value.2.2 else value.2.1)
  map_add' left right := by
    cases side <;> ext <;> simp
  map_smul' scalar value := by
    cases side <;> ext <;> simp

noncomputable def oldPointMap
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus)) (side : Bool) :
    SuccessorPoint evaluation →ₗ[ZMod modulus] point :=
  (imageKernelEquiv evaluation).symm.toLinearMap.comp (imageKernelSide evaluation side)

@[simp] lemma oldPointMap_apply
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus)) (side : Bool)
    (value : SuccessorPoint evaluation) :
    oldPointMap evaluation side value =
      (imageKernelEquiv evaluation).symm
        (value.1, if side then value.2.2 else value.2.1) := rfl

noncomputable def successorCentralForm
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus))
    (forms : centralIndex → point →ₗ[ZMod modulus] ZMod modulus)
    (index : Bool × centralIndex) :
    SuccessorPoint evaluation →ₗ[ZMod modulus] ZMod modulus :=
  (forms index.2).comp (oldPointMap evaluation index.1)

noncomputable def successorOldWeightForm
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus))
    (forms : weightIndex → point →ₗ[ZMod modulus] ZMod modulus)
    (index : Bool × weightIndex) :
    SuccessorPoint evaluation →ₗ[ZMod modulus] ZMod modulus :=
  (forms index.2).comp (oldPointMap evaluation index.1)

def successorSelectedWeightForm
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus)) (address : copy) :
    SuccessorPoint evaluation →ₗ[ZMod modulus] ZMod modulus where
  toFun value := value.1.1 address
  map_add' _left _right := rfl
  map_smul' _scalar _value := rfl

@[simp] lemma successorSelectedWeightForm_apply
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus)) (address : copy)
    (value : SuccessorPoint evaluation) :
    successorSelectedWeightForm evaluation address value = value.1.1 address := rfl

noncomputable def successorWeightForm
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus))
    (forms : weightIndex → point →ₗ[ZMod modulus] ZMod modulus) :
    (Bool × weightIndex) ⊕ copy →
      SuccessorPoint evaluation →ₗ[ZMod modulus] ZMod modulus
  | Sum.inl index => successorOldWeightForm evaluation forms index
  | Sum.inr address => successorSelectedWeightForm evaluation address

noncomputable def successorFactorForm
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus))
    (forms : factor → copy → point →ₗ[ZMod modulus] ZMod modulus)
    (factorIndex : factor) (address : Bool × copy) :
    SuccessorPoint evaluation →ₗ[ZMod modulus] ZMod modulus :=
  (forms factorIndex address.2).comp (oldPointMap evaluation address.1)

abbrev SuccessorFormIndex (centralIndex weightIndex factor copy : Type*) :=
  (Bool × centralIndex) ⊕ (((Bool × weightIndex) ⊕ copy) ⊕ (factor × (Bool × copy)))

noncomputable def successorForm
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus))
    (centralForms : centralIndex → point →ₗ[ZMod modulus] ZMod modulus)
    (weightForms : weightIndex → point →ₗ[ZMod modulus] ZMod modulus)
    (factorForms : factor → copy → point →ₗ[ZMod modulus] ZMod modulus) :
    SuccessorFormIndex centralIndex weightIndex factor copy →
      SuccessorPoint evaluation →ₗ[ZMod modulus] ZMod modulus
  | Sum.inl central => successorCentralForm evaluation centralForms central
  | Sum.inr (Sum.inl weight) => successorWeightForm evaluation weightForms weight
  | Sum.inr (Sum.inr factorAddress) =>
      successorFactorForm evaluation factorForms factorAddress.1 factorAddress.2

def FormsCollide {index domain : Type*} [AddCommGroup domain]
    [Module (ZMod modulus) domain]
    (forms : index → domain →ₗ[ZMod modulus] ZMod modulus) (first second : index) : Prop :=
  forms first = forms second

def formCollisionSetoid {index domain : Type*} [AddCommGroup domain]
    [Module (ZMod modulus) domain]
    (forms : index → domain →ₗ[ZMod modulus] ZMod modulus) : Setoid index where
  r := FormsCollide forms
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

abbrev FormCollisionClass {index domain : Type*} [AddCommGroup domain]
    [Module (ZMod modulus) domain]
    (forms : index → domain →ₗ[ZMod modulus] ZMod modulus) :=
  Quotient (formCollisionSetoid forms)

def formCollisionClass {index domain : Type*} [AddCommGroup domain]
    [Module (ZMod modulus) domain]
    (forms : index → domain →ₗ[ZMod modulus] ZMod modulus) (indexValue : index) :
    FormCollisionClass forms :=
  Quotient.mk (formCollisionSetoid forms) indexValue

lemma formCollisionClass_eq_iff {index domain : Type*} [AddCommGroup domain]
    [Module (ZMod modulus) domain]
    (forms : index → domain →ₗ[ZMod modulus] ZMod modulus) (first second : index) :
    formCollisionClass forms first = formCollisionClass forms second ↔
      FormsCollide forms first second :=
  Quotient.eq

def SelectedCopiesCollide
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus))
    (first second : copy) : Prop :=
  ∀ center : evaluation.range, center.1 first = center.1 second

lemma selectedCopiesCollide_refl
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus)) (address : copy) :
    SelectedCopiesCollide evaluation address address := fun _ => rfl

lemma selectedCopiesCollide_symm
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus))
    {first second : copy} (h : SelectedCopiesCollide evaluation first second) :
    SelectedCopiesCollide evaluation second first := fun center => (h center).symm

lemma selectedCopiesCollide_trans
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus))
    {first second third : copy} (hFirst : SelectedCopiesCollide evaluation first second)
    (hSecond : SelectedCopiesCollide evaluation second third) :
    SelectedCopiesCollide evaluation first third :=
  fun center => (hFirst center).trans (hSecond center)

def selectedCollisionSetoid
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus)) : Setoid copy where
  r := SelectedCopiesCollide evaluation
  iseqv := {
    refl := selectedCopiesCollide_refl evaluation
    symm := selectedCopiesCollide_symm evaluation
    trans := selectedCopiesCollide_trans evaluation }

abbrev SelectedCollisionClass
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus)) :=
  Quotient (selectedCollisionSetoid evaluation)

def selectedCollisionClass
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus)) (address : copy) :
    SelectedCollisionClass evaluation :=
  Quotient.mk (selectedCollisionSetoid evaluation) address

lemma selectedCollisionClass_eq_iff
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus))
    (first second : copy) :
    selectedCollisionClass evaluation first = selectedCollisionClass evaluation second ↔
      SelectedCopiesCollide evaluation first second :=
  Quotient.eq

lemma successorSelectedWeightForm_eq_iff
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus))
    (first second : copy) :
    successorSelectedWeightForm evaluation first =
      successorSelectedWeightForm evaluation second ↔
        SelectedCopiesCollide evaluation first second := by
  constructor
  · intro hEqual center
    have hApply := LinearMap.congr_fun hEqual
      (center, ((0 : evaluation.ker), (0 : evaluation.ker)))
    simpa [successorSelectedWeightForm] using hApply
  · intro hCollision
    apply LinearMap.ext
    intro value
    exact hCollision value.1

noncomputable def selectedWeight
    [Fintype copy]
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus))
    (majorant : ZMod modulus → ℝ) (center : evaluation.range) : ℝ :=
  ∏ address, (majorant (center.1 address) + 1)

noncomputable def selectedFactor
    [Fintype copy]
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus))
    (value : ZMod modulus → ℝ) (center : evaluation.range) : ℝ :=
  ∏ address, value (center.1 address)

noncomputable def residualBody
    [Fintype centralIndex] [Fintype weightIndex] [Fintype factor] [Fintype copy]
    [DecidableEq factor]
    (centralForms : centralIndex → point →ₗ[ZMod modulus] ZMod modulus)
    (centralValues : centralIndex → ZMod modulus → ℝ)
    (weightForms : weightIndex → point →ₗ[ZMod modulus] ZMod modulus)
    (majorant : ZMod modulus → ℝ)
    (factorForms : factor → copy → point →ₗ[ZMod modulus] ZMod modulus)
    (factorValues : factor → ZMod modulus → ℝ) (active : Finset factor)
    (selected : factor) (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus))
    (center : evaluation.range) (fiber : evaluation.ker) : ℝ :=
  let oldPoint := (imageKernelEquiv evaluation).symm (center, fiber)
  (∏ index, centralValues index (centralForms index oldPoint)) *
    (∏ index, (majorant (weightForms index oldPoint) + 1)) *
      ∏ factorIndex ∈ active.erase selected, ∏ address,
        factorValues factorIndex (factorForms factorIndex address oldPoint)

lemma successor_configuration_eval
    [Fintype centralIndex] [Fintype weightIndex] [Fintype factor] [Fintype copy]
    [DecidableEq factor]
    (centralForms : centralIndex → point →ₗ[ZMod modulus] ZMod modulus)
    (centralValues : centralIndex → ZMod modulus → ℝ)
    (weightForms : weightIndex → point →ₗ[ZMod modulus] ZMod modulus)
    (majorant : ZMod modulus → ℝ)
    (factorForms : factor → copy → point →ₗ[ZMod modulus] ZMod modulus)
    (factorValues : factor → ZMod modulus → ℝ) (active : Finset factor)
    (selected : factor)
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus))
    (value : SuccessorPoint evaluation) :
    configuration (successorCentralForm evaluation centralForms)
        (fun index => centralValues index.2)
        (successorWeightForm evaluation weightForms) majorant
        (successorFactorForm evaluation factorForms) factorValues
        (active.erase selected) value =
      selectedWeight evaluation majorant value.1 *
        residualBody centralForms centralValues weightForms majorant factorForms factorValues
          active selected evaluation value.1 value.2.1 *
        residualBody centralForms centralValues weightForms majorant factorForms factorValues
          active selected evaluation value.1 value.2.2 := by
  classical
  simp only [configuration, successorCentralForm, successorWeightForm,
    successorOldWeightForm, successorSelectedWeightForm_apply, successorFactorForm,
    selectedWeight, residualBody, LinearMap.comp_apply, oldPointMap_apply,
    Bool.false_eq_true, ↓reduceIte, Fintype.prod_prod_type, Fintype.prod_bool,
    Fintype.prod_sum_type]
  rw [Finset.prod_mul_distrib]
  ring_nf

noncomputable def moduleAverage {ring module : Type*} [Semiring ring]
    [AddCommMonoid module] [Module ring module] [Finite module]
    (function : module → ℝ) : ℝ :=
  (Nat.card module : ℝ)⁻¹ *
    ∑ value ∈ (Set.toFinite (Set.univ : Set module)).toFinset, function value

lemma moduleAverage_eq_typeAverage {ring module : Type*} [Semiring ring]
    [AddCommMonoid module] [Module ring module] [Finite module] [Fintype module]
    (function : module → ℝ) :
    moduleAverage (ring := ring) function = typeAverage Fintype.card_pos function := by
  simp [moduleAverage, typeAverage, Nat.card_eq_fintype_card]

lemma moduleAverage_equiv {ring first second : Type*} [Semiring ring]
    [AddCommMonoid first] [Module ring first] [Finite first]
    [AddCommMonoid second] [Module ring second] [Finite second]
    (equivalence : first ≃ second) (function : first → ℝ) :
    moduleAverage (ring := ring) function =
      moduleAverage (ring := ring) (fun value => function (equivalence.symm value)) := by
  classical
  letI := Fintype.ofFinite first
  letI := Fintype.ofFinite second
  rw [moduleAverage_eq_typeAverage, moduleAverage_eq_typeAverage]
  simpa only [Equiv.symm_apply_apply] using typeAverage_equiv
    (Fintype.card_pos : 0 < Fintype.card first)
    (Fintype.card_pos : 0 < Fintype.card second) equivalence
    (fun value => function (equivalence.symm value))

lemma moduleAverage_product {ring first second : Type*} [Semiring ring]
    [AddCommMonoid first] [Module ring first] [Finite first]
    [AddCommMonoid second] [Module ring second] [Finite second]
    (function : first → second → ℝ) :
    moduleAverage (ring := ring) (fun value : first × second => function value.1 value.2) =
      moduleAverage (ring := ring) (fun firstValue =>
        moduleAverage (ring := ring) (function firstValue)) := by
  classical
  letI := Fintype.ofFinite first
  letI := Fintype.ofFinite second
  rw [moduleAverage_eq_typeAverage, moduleAverage_eq_typeAverage]
  calc
    _ = typeAverage (Fintype.card_pos : 0 < Fintype.card first) (fun firstValue =>
        typeAverage (Fintype.card_pos : 0 < Fintype.card second)
          (function firstValue)) := by
      simpa only [] using typeAverage_product
        (Fintype.card_pos : 0 < Fintype.card first)
        (Fintype.card_pos : 0 < Fintype.card second) function
    _ = _ := by
      apply congrArg (typeAverage (Fintype.card_pos : 0 < Fintype.card first))
      funext firstValue
      rw [moduleAverage_eq_typeAverage]

lemma moduleAverage_smul {ring module : Type*} [Semiring ring]
    [AddCommMonoid module] [Module ring module] [Finite module]
    (scalar : ℝ) (function : module → ℝ) :
    moduleAverage (ring := ring) (fun value => scalar * function value) =
      scalar * moduleAverage (ring := ring) function := by
  classical
  letI := Fintype.ofFinite module
  rw [moduleAverage_eq_typeAverage, moduleAverage_eq_typeAverage]
  exact typeAverage_smul _ _ _

lemma moduleAverage_weighted_fiber_cauchy {ring first second : Type*} [Semiring ring]
    [AddCommMonoid first] [Module ring first] [Finite first]
    [AddCommMonoid second] [Module ring second] [Finite second]
    (weight factor : first → ℝ) (body : first → second → ℝ)
    (hWeight : ∀ value, 0 ≤ weight value) (hFactor : ∀ value, |factor value| ≤ weight value) :
    (moduleAverage (ring := ring) (fun firstValue => factor firstValue *
      moduleAverage (ring := ring) (body firstValue))) ^ 2 ≤
      moduleAverage (ring := ring) weight *
        moduleAverage (ring := ring) (fun firstValue => weight firstValue *
          moduleAverage (ring := ring) (fun pair : second × second =>
            body firstValue pair.1 * body firstValue pair.2)) := by
  classical
  letI := Fintype.ofFinite first
  letI := Fintype.ofFinite second
  rw [moduleAverage_eq_typeAverage, moduleAverage_eq_typeAverage,
    moduleAverage_eq_typeAverage]
  simp_rw [moduleAverage_eq_typeAverage (ring := ring)]
  convert typeAverage_weighted_fiber_cauchy
    (Fintype.card_pos : 0 < Fintype.card first)
    (Fintype.card_pos : 0 < Fintype.card second)
    weight factor body hWeight hFactor using 1

lemma configuration_split
    [Fintype centralIndex] [Fintype weightIndex] [Fintype factor] [Fintype copy]
    [DecidableEq factor]
    (centralForms : centralIndex → point →ₗ[ZMod modulus] ZMod modulus)
    (centralValues : centralIndex → ZMod modulus → ℝ)
    (weightForms : weightIndex → point →ₗ[ZMod modulus] ZMod modulus)
    (majorant : ZMod modulus → ℝ)
    (factorForms : factor → copy → point →ₗ[ZMod modulus] ZMod modulus)
    (factorValues : factor → ZMod modulus → ℝ) (active : Finset factor)
    (selected : factor) (hSelected : selected ∈ active) (value : point) :
    let evaluation := selectedEvaluation (factorForms selected)
    configuration centralForms centralValues weightForms majorant factorForms factorValues
        active value =
      selectedFactor evaluation (factorValues selected) (imageKernelEquiv evaluation value).1 *
        residualBody centralForms centralValues weightForms majorant factorForms factorValues
          active selected evaluation (imageKernelEquiv evaluation value).1
            (imageKernelEquiv evaluation value).2 := by
  classical
  dsimp only
  let evaluation := selectedEvaluation (factorForms selected)
  let split := imageKernelEquiv evaluation value
  have hSelectedValues :
      (∏ address, factorValues selected (factorForms selected address value)) =
        selectedFactor evaluation (factorValues selected) split.1 := by
    apply Fintype.prod_congr
    intro address
    apply congrArg (factorValues selected)
    have hEvaluation := imageKernelEquiv_fst_apply evaluation value
    exact congrFun hEvaluation address |>.symm
  rw [configuration, ← Finset.mul_prod_erase active _ hSelected, hSelectedValues]
  change _ = selectedFactor evaluation (factorValues selected) split.1 * _
  dsimp only [residualBody]
  rw [show (imageKernelEquiv evaluation).symm (split.1, split.2) = value by
    exact (imageKernelEquiv evaluation).symm_apply_apply value]
  ring

lemma configuration_average_split
    [Finite point] [Fintype centralIndex] [Fintype weightIndex]
    [Fintype factor] [Fintype copy] [DecidableEq factor]
    (centralForms : centralIndex → point →ₗ[ZMod modulus] ZMod modulus)
    (centralValues : centralIndex → ZMod modulus → ℝ)
    (weightForms : weightIndex → point →ₗ[ZMod modulus] ZMod modulus)
    (majorant : ZMod modulus → ℝ)
    (factorForms : factor → copy → point →ₗ[ZMod modulus] ZMod modulus)
    (factorValues : factor → ZMod modulus → ℝ) (active : Finset factor)
    (selected : factor) (hSelected : selected ∈ active) :
    let evaluation := selectedEvaluation (factorForms selected)
    moduleAverage (ring := ZMod modulus)
        (configuration centralForms centralValues weightForms majorant factorForms factorValues
          active) =
      moduleAverage (ring := ZMod modulus) (fun center : evaluation.range =>
        selectedFactor evaluation (factorValues selected) center *
          moduleAverage (ring := ZMod modulus) (fun fiber : evaluation.ker =>
            residualBody centralForms centralValues weightForms majorant factorForms factorValues
              active selected evaluation center fiber)) := by
  classical
  dsimp only
  let evaluation := selectedEvaluation (factorForms selected)
  rw [moduleAverage_equiv (ring := ZMod modulus) (imageKernelEquiv evaluation).toEquiv]
  calc
    _ = moduleAverage (ring := ZMod modulus) (fun split : evaluation.range × evaluation.ker =>
        selectedFactor evaluation (factorValues selected) split.1 *
          residualBody centralForms centralValues weightForms majorant factorForms factorValues
            active selected evaluation split.1 split.2) := by
      apply congrArg (moduleAverage (ring := ZMod modulus))
      funext split
      change configuration centralForms centralValues weightForms majorant factorForms
        factorValues active ((imageKernelEquiv evaluation).symm split) = _
      simpa only [evaluation, LinearEquiv.apply_symm_apply] using configuration_split centralForms
        centralValues weightForms majorant factorForms factorValues active selected hSelected
        ((imageKernelEquiv evaluation).symm split)
    _ = moduleAverage (ring := ZMod modulus) (fun center : evaluation.range =>
        moduleAverage (ring := ZMod modulus) (fun fiber : evaluation.ker =>
          selectedFactor evaluation (factorValues selected) center *
            residualBody centralForms centralValues weightForms majorant factorForms factorValues
              active selected evaluation center fiber)) := by
      exact moduleAverage_product (ring := ZMod modulus) (fun center fiber =>
        selectedFactor evaluation (factorValues selected) center *
          residualBody centralForms centralValues weightForms majorant factorForms factorValues
            active selected evaluation center fiber)
    _ = _ := by
      apply congrArg (moduleAverage (ring := ZMod modulus))
      funext center
      exact moduleAverage_smul (ring := ZMod modulus)
        (selectedFactor evaluation (factorValues selected) center)
        (residualBody centralForms centralValues weightForms majorant factorForms factorValues
          active selected evaluation center)

lemma successor_configuration_average
    [Fintype centralIndex] [Fintype weightIndex] [Fintype factor] [Fintype copy]
    [DecidableEq factor] [Finite point]
    (centralForms : centralIndex → point →ₗ[ZMod modulus] ZMod modulus)
    (centralValues : centralIndex → ZMod modulus → ℝ)
    (weightForms : weightIndex → point →ₗ[ZMod modulus] ZMod modulus)
    (majorant : ZMod modulus → ℝ)
    (factorForms : factor → copy → point →ₗ[ZMod modulus] ZMod modulus)
    (factorValues : factor → ZMod modulus → ℝ) (active : Finset factor)
    (selected : factor)
    (evaluation : point →ₗ[ZMod modulus] (copy → ZMod modulus)) :
    moduleAverage (ring := ZMod modulus)
        (configuration (successorCentralForm evaluation centralForms)
          (fun index => centralValues index.2)
          (successorWeightForm evaluation weightForms) majorant
          (successorFactorForm evaluation factorForms) factorValues
          (active.erase selected)) =
      moduleAverage (ring := ZMod modulus) (fun center : evaluation.range =>
        selectedWeight evaluation majorant center *
          moduleAverage (ring := ZMod modulus)
            (fun fibers : evaluation.ker × evaluation.ker =>
              residualBody centralForms centralValues weightForms majorant factorForms factorValues
                  active selected evaluation center fibers.1 *
                residualBody centralForms centralValues weightForms majorant factorForms factorValues
                  active selected evaluation center fibers.2)) := by
  classical
  rw [show (configuration (successorCentralForm evaluation centralForms)
      (fun index => centralValues index.2) (successorWeightForm evaluation weightForms) majorant
      (successorFactorForm evaluation factorForms) factorValues (active.erase selected)) =
      (fun value => selectedWeight evaluation majorant value.1 *
        (residualBody centralForms centralValues weightForms majorant factorForms factorValues
            active selected evaluation value.1 value.2.1 *
          residualBody centralForms centralValues weightForms majorant factorForms factorValues
            active selected evaluation value.1 value.2.2)) by
    funext value
    simpa only [mul_assoc] using successor_configuration_eval centralForms centralValues weightForms
      majorant factorForms factorValues active selected evaluation value]
  calc
    _ = moduleAverage (ring := ZMod modulus) (fun center : evaluation.range =>
        moduleAverage (ring := ZMod modulus) (fun fibers : evaluation.ker × evaluation.ker =>
          selectedWeight evaluation majorant center *
            (residualBody centralForms centralValues weightForms majorant factorForms factorValues
                active selected evaluation center fibers.1 *
              residualBody centralForms centralValues weightForms majorant factorForms factorValues
                active selected evaluation center fibers.2))) := by
      exact moduleAverage_product (ring := ZMod modulus)
        (first := evaluation.range) (second := evaluation.ker × evaluation.ker)
        (fun center fibers =>
        selectedWeight evaluation majorant center *
          (residualBody centralForms centralValues weightForms majorant factorForms factorValues
              active selected evaluation center fibers.1 *
            residualBody centralForms centralValues weightForms majorant factorForms factorValues
              active selected evaluation center fibers.2))
    _ = _ := by
      apply congrArg (moduleAverage (ring := ZMod modulus))
      funext center
      exact moduleAverage_smul (ring := ZMod modulus)
        (module := evaluation.ker × evaluation.ker)
        (selectedWeight evaluation majorant center) _

theorem eliminate
    [Finite point] [Fintype centralIndex] [Fintype weightIndex]
    [Fintype factor] [Fintype copy] [DecidableEq factor]
    (centralForms : centralIndex → point →ₗ[ZMod modulus] ZMod modulus)
    (centralValues : centralIndex → ZMod modulus → ℝ)
    (weightForms : weightIndex → point →ₗ[ZMod modulus] ZMod modulus)
    (majorant : ZMod modulus → ℝ) (hMajorant : ∀ value, 0 ≤ majorant value)
    (factorForms : factor → copy → point →ₗ[ZMod modulus] ZMod modulus)
    (factorValues : factor → ZMod modulus → ℝ)
    (hFactorValues : ∀ factorIndex value,
      |factorValues factorIndex value| ≤ majorant value + 1)
    (active : Finset factor) (selected : factor) (hSelected : selected ∈ active) :
    let evaluation := selectedEvaluation (factorForms selected)
    moduleAverage (ring := ZMod modulus)
        (configuration centralForms centralValues weightForms majorant factorForms factorValues
          active) ^ 2 ≤
      moduleAverage (ring := ZMod modulus) (selectedWeight evaluation majorant) *
        moduleAverage (ring := ZMod modulus)
          (configuration (successorCentralForm evaluation centralForms)
            (fun index => centralValues index.2)
            (successorWeightForm evaluation weightForms) majorant
            (successorFactorForm evaluation factorForms) factorValues
            (active.erase selected)) := by
  classical
  dsimp only
  let evaluation := selectedEvaluation (factorForms selected)
  rw [configuration_average_split centralForms centralValues weightForms majorant factorForms
    factorValues active selected hSelected]
  rw [successor_configuration_average centralForms centralValues weightForms majorant factorForms
    factorValues active selected evaluation]
  exact moduleAverage_weighted_fiber_cauchy (ring := ZMod modulus)
    (selectedWeight evaluation majorant) (selectedFactor evaluation (factorValues selected))
    (residualBody centralForms centralValues weightForms majorant factorForms factorValues active
      selected evaluation)
    (fun center => by
      dsimp only [selectedWeight]
      apply Finset.prod_nonneg
      intro address hAddress
      linarith [hMajorant (center.1 address)])
    (fun center => by
      dsimp only [selectedFactor, selectedWeight]
      rw [abs_prod]
      apply Finset.prod_le_prod₀
      · intro address hAddress
        exact abs_nonneg _
      · intro address hAddress
        exact hFactorValues selected (center.1 address))

lemma active_card_erase_lt [Fintype factor] [DecidableEq factor]
    (active : Finset factor) (selected : factor) (hSelected : selected ∈ active) :
    (active.erase selected).card < active.card :=
  Finset.card_erase_lt_of_mem hSelected

lemma selected_range_card_le [Fintype point] [Fintype copy]
    (forms : copy → point →ₗ[ZMod modulus] ZMod modulus) :
    Fintype.card (selectedEvaluation forms).range ≤ Fintype.card point := by
  classical
  apply Fintype.card_le_of_surjective (selectedEvaluation forms).rangeRestrict
  intro target
  rcases target.property with ⟨source, hSource⟩
  exact ⟨source, Subtype.ext hSource⟩

end Successor

end Submission.CollisionAwareCS
