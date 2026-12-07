import Submission.APStrongLinearFormsProduct

open scoped BigOperators

namespace Submission.APStrongLinearFormsStep

noncomputable section

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.APLinearFormsBudget
open Submission.APLinearForms
open Submission.APLinearFormsCenteredBox
open Submission.APStrongLinearFormsBox
open Submission.CutCauchyEnvironment
open Submission.CutCauchyTerminal
open Submission.CutCauchyAPCube
open Submission.APStrongLinearFormsPartial
open Submission.APStrongLinearFormsAddress
open Submission.APStrongLinearFormsProduct

abbrev PairedPointCenter {length modulus : ℕ} (next : Fin length) :=
  {index : Fin length // index ≠ next} → CoordinatePair modulus

def insertCoordinatePair {length modulus : ℕ} (next : Fin length)
    (center : PairedPointCenter (modulus := modulus) next)
    (pair : CoordinatePair modulus) : Fin length → CoordinatePair modulus :=
  fun index => if hIndex : index = next then pair else center ⟨index, hIndex⟩

@[simp] lemma insertCoordinatePair_selected {length modulus : ℕ} (next : Fin length)
    (center : PairedPointCenter (modulus := modulus) next)
    (pair : CoordinatePair modulus) :
    insertCoordinatePair next center pair next = pair := by
  simp [insertCoordinatePair]

@[simp] lemma insertCoordinatePair_other {length modulus : ℕ} (next index : Fin length)
    (hIndex : index ≠ next) (center : PairedPointCenter (modulus := modulus) next)
    (pair : CoordinatePair modulus) :
    insertCoordinatePair next center pair index = center ⟨index, hIndex⟩ := by
  simp [insertCoordinatePair, hIndex]

def pairedPointFiberEquiv {length modulus : ℕ} (next : Fin length) :
    (Fin length → CoordinatePair modulus) ≃
      PairedPointCenter (modulus := modulus) next × CoordinatePair modulus where
  toFun point := (fun index => point index.1, point next)
  invFun state := insertCoordinatePair next state.1 state.2
  left_inv point := by
    funext index
    by_cases hIndex : index = next
    · subst index
      simp
    · simp [insertCoordinatePair, hIndex]
  right_inv state := by
    apply Prod.ext
    · funext index
      simp [insertCoordinatePair, index.2]
    · simp

@[simp] lemma pairedPointFiberEquiv_symm_apply {length modulus : ℕ}
    (next : Fin length) (center : PairedPointCenter (modulus := modulus) next)
    (pair : CoordinatePair modulus) :
    (pairedPointFiberEquiv next).symm (center, pair) =
      insertCoordinatePair next center pair := rfl

lemma pairedAPAddressValue_fresh_second
    {length modulus : ℕ} (central next omitted : Fin length)
    (duplicated : Finset (Fin length)) (hNextCentral : next ≠ central)
    (hNextDuplicated : next ∉ duplicated)
    (address : APBlowupAddress length)
    (hAddress : address ∈ partialOmissionAddresses length central duplicated omitted)
    (center : PairedPointCenter (modulus := modulus) next)
    (first second : ZMod modulus) :
    pairedAPAddressValue address (insertCoordinatePair next center (first, second)) =
      pairedAPAddressValue address (insertCoordinatePair next center (first, first)) := by
  unfold pairedAPAddressValue
  apply Fintype.sum_congr
  intro index
  by_cases hOmitted : index = address.1
  · simp [hOmitted]
  · rw [dif_pos hOmitted, dif_pos hOmitted]
    by_cases hNext : index = next
    · subst index
      have hCopy : address.2 ⟨next, hOmitted⟩ = 0 :=
        (mem_partialOmissionAddresses_iff.mp hAddress).2
          ⟨next, hOmitted⟩ hNextCentral hNextDuplicated
      simp [insertCoordinatePair, hCopy]
    · simp [insertCoordinatePair, hNext]

lemma pairedAPAddressValue_omitted_pair
    {length modulus : ℕ} (next : Fin length) (address : APBlowupAddress length)
    (hOmitted : address.1 = next)
    (center : PairedPointCenter (modulus := modulus) next)
    (first second : CoordinatePair modulus) :
    pairedAPAddressValue address (insertCoordinatePair next center first) =
      pairedAPAddressValue address (insertCoordinatePair next center second) := by
  unfold pairedAPAddressValue
  apply Fintype.sum_congr
  intro index
  by_cases hIndex : index = address.1
  · simp [hIndex]
  · have hNext : index ≠ next := by simpa [hOmitted] using hIndex
    rw [dif_pos hIndex, dif_pos hIndex]
    simp [insertCoordinatePair, hNext]

lemma addressCentralCopy_setAPAddressCopy
    {length : ℕ} (central next : Fin length) (hNextCentral : next ≠ central)
    (address : APBlowupAddress length) (hOmitted : address.1 ≠ central)
    (hNextAddress : next ≠ address.1) (copy : Fin 2) :
    addressCentralCopy central
        (setAPAddressCopy address next hNextAddress copy) (by simpa using hOmitted) =
      addressCentralCopy central address hOmitted := by
  unfold addressCentralCopy
  apply setAPAddressCopy_other
  exact Ne.symm hNextCentral

lemma partialOmissionAddresses_insert_omitted
    {length : ℕ} (central omitted : Fin length) (duplicated : Finset (Fin length)) :
    partialOmissionAddresses length central (insert omitted duplicated) omitted =
      partialOmissionAddresses length central duplicated omitted := by
  classical
  ext address
  rw [mem_partialOmissionAddresses_iff, mem_partialOmissionAddresses_iff]
  constructor
  · rintro ⟨hOmitted, hPartial⟩
    refine ⟨hOmitted, ?_⟩
    intro index hCentral hOutside
    apply hPartial index hCentral
    intro hMember
    rcases Finset.mem_insert.mp hMember with hEqual | hMember
    · exact index.2 (by simpa [hOmitted] using hEqual)
    · exact hOutside hMember
  · rintro ⟨hOmitted, hPartial⟩
    refine ⟨hOmitted, ?_⟩
    intro index hCentral hOutside
    apply hPartial index hCentral
    intro hMember
    exact hOutside (Finset.mem_insert_of_mem hMember)

def partialSelectedInputProduct {length modulus : ℕ} (central next : Fin length)
    (duplicated : Finset (Fin length))
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (point : Fin length → CoordinatePair modulus) : ℝ :=
  ∏ address ∈ partialOmissionAddresses length central duplicated next,
    partialInputFactor central functions address point

def partialSelectedEnvelopeProduct {length modulus : ℕ} (central next : Fin length)
    (duplicated : Finset (Fin length))
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ)
    (point : Fin length → CoordinatePair modulus) : ℝ :=
  ∏ address ∈ partialOmissionAddresses length central duplicated next,
    partialEnvelopeFactor central useMajorant majorant address point

def partialResidualProduct {length modulus : ℕ} (central next : Fin length)
    (duplicated : Finset (Fin length))
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ)
    (point : Fin length → CoordinatePair modulus) : ℝ :=
  partialCenteredProduct central duplicated majorant point *
    ∏ omitted ∈ ((Finset.univ : Finset (Fin length)).erase central).erase next,
      ∏ address ∈ partialOmissionAddresses length central duplicated omitted,
        if omitted ∈ duplicated then
          partialEnvelopeFactor central useMajorant majorant address point
        else partialInputFactor central functions address point

def partialSelectedFactor {length modulus : ℕ} (central next : Fin length)
    (duplicated : Finset (Fin length))
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (center : PairedPointCenter (modulus := modulus) next) : ℝ :=
  partialSelectedInputProduct central next duplicated functions
    (insertCoordinatePair next center (0, 0))

def partialSelectedWeight {length modulus : ℕ} (central next : Fin length)
    (duplicated : Finset (Fin length))
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ)
    (center : PairedPointCenter (modulus := modulus) next) : ℝ :=
  partialSelectedEnvelopeProduct central next duplicated useMajorant majorant
    (insertCoordinatePair next center (0, 0))

def partialResidualBody {length modulus : ℕ} (central next : Fin length)
    (duplicated : Finset (Fin length))
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ)
    (center : PairedPointCenter (modulus := modulus) next) (value : ZMod modulus) : ℝ :=
  partialResidualProduct central next duplicated functions useMajorant majorant
    (insertCoordinatePair next center (value, value))

lemma partialStrongProduct_factor_selected
    {length modulus : ℕ} (central next : Fin length)
    (duplicated : Finset (Fin length)) (hNextCentral : next ≠ central)
    (hNextDuplicated : next ∉ duplicated)
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ)
    (point : Fin length → CoordinatePair modulus) :
    partialStrongProduct central duplicated functions useMajorant majorant point =
      partialSelectedInputProduct central next duplicated functions point *
        partialResidualProduct central next duplicated functions useMajorant majorant point := by
  classical
  let omittedSet := (Finset.univ : Finset (Fin length)).erase central
  let omittedProduct : Fin length → ℝ := fun omitted =>
    ∏ address ∈ partialOmissionAddresses length central duplicated omitted,
      if omitted ∈ duplicated then
        partialEnvelopeFactor central useMajorant majorant address point
      else partialInputFactor central functions address point
  have hNext : next ∈ omittedSet := by
    exact Finset.mem_erase.mpr ⟨hNextCentral, Finset.mem_univ next⟩
  have hExtract := Finset.mul_prod_erase omittedSet omittedProduct hNext
  unfold partialStrongProduct partialSelectedInputProduct partialResidualProduct
  change partialCenteredProduct central duplicated majorant point *
      (∏ omitted ∈ omittedSet, omittedProduct omitted) = _
  rw [← hExtract]
  simp only [omittedProduct, hNextDuplicated, ↓reduceIte]
  ring

lemma partialSelectedInputProduct_omitted_pair
    {length modulus : ℕ} (central next : Fin length)
    (duplicated : Finset (Fin length))
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (center : PairedPointCenter (modulus := modulus) next)
    (first second : CoordinatePair modulus) :
    partialSelectedInputProduct central next duplicated functions
        (insertCoordinatePair next center first) =
      partialSelectedInputProduct central next duplicated functions
        (insertCoordinatePair next center second) := by
  classical
  unfold partialSelectedInputProduct
  apply Finset.prod_congr rfl
  intro address hAddress
  unfold partialInputFactor
  split_ifs with hCentral
  · apply congrArg (functions (addressCentralCopy central address hCentral) address.1)
    exact pairedAPAddressValue_omitted_pair next address
      (mem_partialOmissionAddresses_iff.mp hAddress).1 center first second
  · rfl

lemma partialSelectedEnvelopeProduct_omitted_pair
    {length modulus : ℕ} (central next : Fin length)
    (duplicated : Finset (Fin length))
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ)
    (center : PairedPointCenter (modulus := modulus) next)
    (first second : CoordinatePair modulus) :
    partialSelectedEnvelopeProduct central next duplicated useMajorant majorant
        (insertCoordinatePair next center first) =
      partialSelectedEnvelopeProduct central next duplicated useMajorant majorant
        (insertCoordinatePair next center second) := by
  classical
  unfold partialSelectedEnvelopeProduct
  apply Finset.prod_congr rfl
  intro address hAddress
  unfold partialEnvelopeFactor
  split_ifs with hCentral hMajorant
  · apply congrArg majorant
    exact pairedAPAddressValue_omitted_pair next address
      (mem_partialOmissionAddresses_iff.mp hAddress).1 center first second
  · rfl
  · rfl

lemma partialResidualProduct_fresh_second
    {length modulus : ℕ} (central next : Fin length)
    (duplicated : Finset (Fin length)) (hNextCentral : next ≠ central)
    (hNextDuplicated : next ∉ duplicated)
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ)
    (center : PairedPointCenter (modulus := modulus) next)
    (first second : ZMod modulus) :
    partialResidualProduct central next duplicated functions useMajorant majorant
        (insertCoordinatePair next center (first, second)) =
      partialResidualProduct central next duplicated functions useMajorant majorant
        (insertCoordinatePair next center (first, first)) := by
  classical
  unfold partialResidualProduct partialCenteredProduct
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro address hAddress
    apply congrArg (fun value => majorant value - 1)
    exact pairedAPAddressValue_fresh_second central next central duplicated
      hNextCentral hNextDuplicated address hAddress center first second
  · apply Finset.prod_congr rfl
    intro omitted hOmitted
    apply Finset.prod_congr rfl
    intro address hAddress
    split_ifs
    · unfold partialEnvelopeFactor
      split_ifs with hCentral hMajorant
      · apply congrArg majorant
        exact pairedAPAddressValue_fresh_second central next omitted duplicated
          hNextCentral hNextDuplicated address hAddress center first second
      · rfl
      · rfl
    · unfold partialInputFactor
      split_ifs with hCentral
      · apply congrArg (functions (addressCentralCopy central address hCentral) address.1)
        exact pairedAPAddressValue_fresh_second central next omitted duplicated
          hNextCentral hNextDuplicated address hAddress center first second
      · rfl

lemma partialStrongProduct_split_insertCoordinatePair
    {length modulus : ℕ} (central next : Fin length)
    (duplicated : Finset (Fin length)) (hNextCentral : next ≠ central)
    (hNextDuplicated : next ∉ duplicated)
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ)
    (center : PairedPointCenter (modulus := modulus) next)
    (first second : ZMod modulus) :
    partialStrongProduct central duplicated functions useMajorant majorant
        (insertCoordinatePair next center (first, second)) =
      partialSelectedFactor central next duplicated functions center *
        partialResidualBody central next duplicated functions useMajorant majorant center first := by
  rw [partialStrongProduct_factor_selected central next duplicated hNextCentral
    hNextDuplicated]
  rw [partialSelectedInputProduct_omitted_pair central next duplicated functions center
    (first, second) (0, 0)]
  rw [partialResidualProduct_fresh_second central next duplicated hNextCentral
    hNextDuplicated]
  unfold partialSelectedFactor partialResidualBody
  ring

lemma extendPartialAddressEquiv_apply_address
    {length : ℕ} (central next omitted : Fin length)
    (duplicated : Finset (Fin length))
    (hNextCentral : next ≠ central) (hNextDuplicated : next ∉ duplicated)
    (hNextOmitted : next ≠ omitted)
    (state : ↥(partialOmissionAddresses length central duplicated omitted) × Fin 2) :
    (extendPartialAddressEquiv central next omitted duplicated hNextCentral
        hNextDuplicated hNextOmitted state).1 =
      setAPAddressCopy state.1.1 next (by
        have hOmitted := (mem_partialOmissionAddresses_iff.mp state.1.2).1
        simpa [hOmitted] using hNextOmitted) state.2 := by
  rfl

lemma partialAddressSubtypeProduct_insert
    {length modulus : ℕ} (central next omitted : Fin length)
    (duplicated : Finset (Fin length))
    (hNextCentral : next ≠ central) (hNextDuplicated : next ∉ duplicated)
    (hNextOmitted : next ≠ omitted)
    (factor : APBlowupAddress length →
      (Fin length → CoordinatePair modulus) → ℝ)
    (hFactor : ∀ (address : APBlowupAddress length)
      (hAddress : address ∈ partialOmissionAddresses length central duplicated omitted)
      (hIndex : next ≠ address.1) (hZero : address.2 ⟨next, hIndex⟩ = 0)
      (copy : Fin 2) (point : Fin length → CoordinatePair modulus),
      factor (setAPAddressCopy address next hIndex copy) point =
        factor address (selectPairPoint point next copy))
    (point : Fin length → CoordinatePair modulus) :
    (∏ address : ↥(partialOmissionAddresses length central
        (insert next duplicated) omitted), factor address.1 point) =
      (∏ address : ↥(partialOmissionAddresses length central duplicated omitted),
        factor address.1 (selectPairPoint point next 0)) *
      ∏ address : ↥(partialOmissionAddresses length central duplicated omitted),
        factor address.1 (selectPairPoint point next 1) := by
  classical
  let extension := extendPartialAddressEquiv central next omitted duplicated
    hNextCentral hNextDuplicated hNextOmitted
  calc
    (∏ address : ↥(partialOmissionAddresses length central
        (insert next duplicated) omitted), factor address.1 point) =
        ∏ state : ↥(partialOmissionAddresses length central duplicated omitted) × Fin 2,
          factor (extension state).1 point := by
      symm
      exact Fintype.prod_equiv extension
        (fun state => factor (extension state).1 point)
        (fun address => factor address.1 point) (fun _ => rfl)
    _ = ∏ state : ↥(partialOmissionAddresses length central duplicated omitted) × Fin 2,
          factor state.1.1 (selectPairPoint point next state.2) := by
      apply Finset.prod_congr rfl
      intro state _
      have hOmitted := (mem_partialOmissionAddresses_iff.mp state.1.2).1
      have hIndex : next ≠ state.1.1.1 := by
        simpa [hOmitted] using hNextOmitted
      have hZero : state.1.1.2 ⟨next, hIndex⟩ = 0 :=
        (mem_partialOmissionAddresses_iff.mp state.1.2).2
          ⟨next, hIndex⟩ hNextCentral hNextDuplicated
      rw [show (extension state).1 =
          setAPAddressCopy state.1.1 next hIndex state.2 by
        exact extendPartialAddressEquiv_apply_address central next omitted duplicated
          hNextCentral hNextDuplicated hNextOmitted state]
      exact hFactor state.1.1 state.1.2 hIndex hZero state.2 point
    _ = ∏ address : ↥(partialOmissionAddresses length central duplicated omitted),
          ∏ copy : Fin 2, factor address.1 (selectPairPoint point next copy) := by
      rw [Fintype.prod_prod_type]
    _ = (∏ address : ↥(partialOmissionAddresses length central duplicated omitted),
          factor address.1 (selectPairPoint point next 0)) *
        ∏ address : ↥(partialOmissionAddresses length central duplicated omitted),
          factor address.1 (selectPairPoint point next 1) := by
      simp only [Fin.prod_univ_two]
      rw [Finset.prod_mul_distrib]

lemma partialCenteredProduct_insert
    {length modulus : ℕ} (central next : Fin length)
    (duplicated : Finset (Fin length))
    (hNextCentral : next ≠ central) (hNextDuplicated : next ∉ duplicated)
    (majorant : ZMod modulus → ℝ) (point : Fin length → CoordinatePair modulus) :
    partialCenteredProduct central (insert next duplicated) majorant point =
      partialCenteredProduct central duplicated majorant
          (selectPairPoint point next 0) *
        partialCenteredProduct central duplicated majorant
          (selectPairPoint point next 1) := by
  classical
  unfold partialCenteredProduct
  rw [Finset.prod_subtype
      (partialOmissionAddresses length central (insert next duplicated) central)
      (fun _ => Iff.rfl),
    Finset.prod_subtype (partialOmissionAddresses length central duplicated central)
      (fun _ => Iff.rfl),
    Finset.prod_subtype (partialOmissionAddresses length central duplicated central)
      (fun _ => Iff.rfl)]
  refine partialAddressSubtypeProduct_insert central next central duplicated
    hNextCentral hNextDuplicated hNextCentral
    (factor := fun address currentPoint =>
      majorant (pairedAPAddressValue address currentPoint) - 1)
    (point := point) ?_
  intro address hAddress hIndex hZero copy currentPoint
  apply congrArg (fun value => majorant value - 1)
  exact pairedAPAddressValue_setAPAddressCopy address next hIndex hZero copy currentPoint

lemma partialInputProduct_insert
    {length modulus : ℕ} (central next omitted : Fin length)
    (duplicated : Finset (Fin length))
    (hNextCentral : next ≠ central) (hNextDuplicated : next ∉ duplicated)
    (hNextOmitted : next ≠ omitted)
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (point : Fin length → CoordinatePair modulus) :
    (∏ address ∈ partialOmissionAddresses length central (insert next duplicated) omitted,
      partialInputFactor central functions address point) =
      (∏ address ∈ partialOmissionAddresses length central duplicated omitted,
        partialInputFactor central functions address (selectPairPoint point next 0)) *
      ∏ address ∈ partialOmissionAddresses length central duplicated omitted,
        partialInputFactor central functions address (selectPairPoint point next 1) := by
  classical
  rw [Finset.prod_subtype
      (partialOmissionAddresses length central (insert next duplicated) omitted)
      (fun _ => Iff.rfl),
    Finset.prod_subtype (partialOmissionAddresses length central duplicated omitted)
      (fun _ => Iff.rfl),
    Finset.prod_subtype (partialOmissionAddresses length central duplicated omitted)
      (fun _ => Iff.rfl)]
  refine partialAddressSubtypeProduct_insert central next omitted duplicated
    hNextCentral hNextDuplicated hNextOmitted
    (factor := partialInputFactor central functions) (point := point) ?_
  intro address hAddress hIndex hZero copy currentPoint
  unfold partialInputFactor
  by_cases hCentral : address.1 ≠ central
  · rw [dif_pos (by simpa using hCentral), dif_pos hCentral]
    rw [addressCentralCopy_setAPAddressCopy central next hNextCentral address hCentral
      hIndex copy]
    apply congrArg (functions (addressCentralCopy central address hCentral) address.1)
    exact pairedAPAddressValue_setAPAddressCopy address next hIndex hZero copy currentPoint
  · rw [dif_neg (by simpa using hCentral), dif_neg hCentral]

lemma partialEnvelopeProduct_insert
    {length modulus : ℕ} (central next omitted : Fin length)
    (duplicated : Finset (Fin length))
    (hNextCentral : next ≠ central) (hNextDuplicated : next ∉ duplicated)
    (hNextOmitted : next ≠ omitted)
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ)
    (point : Fin length → CoordinatePair modulus) :
    (∏ address ∈ partialOmissionAddresses length central (insert next duplicated) omitted,
      partialEnvelopeFactor central useMajorant majorant address point) =
      (∏ address ∈ partialOmissionAddresses length central duplicated omitted,
        partialEnvelopeFactor central useMajorant majorant address
          (selectPairPoint point next 0)) *
      ∏ address ∈ partialOmissionAddresses length central duplicated omitted,
        partialEnvelopeFactor central useMajorant majorant address
          (selectPairPoint point next 1) := by
  classical
  rw [Finset.prod_subtype
      (partialOmissionAddresses length central (insert next duplicated) omitted)
      (fun _ => Iff.rfl),
    Finset.prod_subtype (partialOmissionAddresses length central duplicated omitted)
      (fun _ => Iff.rfl),
    Finset.prod_subtype (partialOmissionAddresses length central duplicated omitted)
      (fun _ => Iff.rfl)]
  refine partialAddressSubtypeProduct_insert central next omitted duplicated
    hNextCentral hNextDuplicated hNextOmitted
    (factor := partialEnvelopeFactor central useMajorant majorant) (point := point) ?_
  intro address hAddress hIndex hZero copy currentPoint
  unfold partialEnvelopeFactor
  by_cases hCentral : address.1 ≠ central
  · rw [dif_pos (by simpa using hCentral), dif_pos hCentral]
    rw [addressCentralCopy_setAPAddressCopy central next hNextCentral address hCentral
      hIndex copy]
    simp only [setAPAddressCopy_omitted]
    change (if useMajorant (addressCentralCopy central address hCentral) address.1 = true then
        majorant (pairedAPAddressValue (setAPAddressCopy address next hIndex copy) currentPoint)
      else 1) =
      (if useMajorant (addressCentralCopy central address hCentral) address.1 = true then
        majorant (pairedAPAddressValue address (selectPairPoint currentPoint next copy))
      else 1)
    by_cases hMajorant :
        useMajorant (addressCentralCopy central address hCentral) address.1 = true
    · rw [if_pos hMajorant, if_pos hMajorant]
      apply congrArg majorant
      exact pairedAPAddressValue_setAPAddressCopy address next hIndex hZero copy currentPoint
    · rw [if_neg hMajorant, if_neg hMajorant]
  · rw [dif_neg (by simpa using hCentral), dif_neg hCentral]

@[simp] lemma selectPairPoint_insertCoordinatePair_zero
    {length modulus : ℕ} (next : Fin length)
    (center : PairedPointCenter (modulus := modulus) next)
    (first second : ZMod modulus) :
    selectPairPoint (insertCoordinatePair next center (first, second)) next 0 =
      insertCoordinatePair next center (first, second) := by
  funext index
  by_cases hIndex : index = next
  · subst index
    simp [selectPairPoint, selectCoordinatePair, Function.update]
  · simp [selectPairPoint, Function.update, insertCoordinatePair, hIndex]

@[simp] lemma selectPairPoint_insertCoordinatePair_one
    {length modulus : ℕ} (next : Fin length)
    (center : PairedPointCenter (modulus := modulus) next)
    (first second : ZMod modulus) :
    selectPairPoint (insertCoordinatePair next center (first, second)) next 1 =
      insertCoordinatePair next center (second, second) := by
  funext index
  by_cases hIndex : index = next
  · subst index
    simp [selectPairPoint, selectCoordinatePair, Function.update]
  · simp [selectPairPoint, Function.update, insertCoordinatePair, hIndex]

lemma partialResidualProduct_insert
    {length modulus : ℕ} (central next : Fin length)
    (duplicated : Finset (Fin length))
    (hNextCentral : next ≠ central) (hNextDuplicated : next ∉ duplicated)
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ)
    (point : Fin length → CoordinatePair modulus) :
    partialResidualProduct central next (insert next duplicated) functions
        useMajorant majorant point =
      partialResidualProduct central next duplicated functions useMajorant majorant
          (selectPairPoint point next 0) *
        partialResidualProduct central next duplicated functions useMajorant majorant
          (selectPairPoint point next 1) := by
  classical
  let omittedSet := ((Finset.univ : Finset (Fin length)).erase central).erase next
  let group : Finset (Fin length) → Fin length →
      (Fin length → CoordinatePair modulus) → ℝ :=
    fun currentDuplicated omitted currentPoint =>
      ∏ address ∈ partialOmissionAddresses length central currentDuplicated omitted,
        if omitted ∈ currentDuplicated then
          partialEnvelopeFactor central useMajorant majorant address currentPoint
        else partialInputFactor central functions address currentPoint
  have hGroup : ∀ omitted ∈ omittedSet,
      group (insert next duplicated) omitted point =
        group duplicated omitted (selectPairPoint point next 0) *
          group duplicated omitted (selectPairPoint point next 1) := by
    intro omitted hOmitted
    have hOmittedNext : omitted ≠ next := (Finset.mem_erase.mp hOmitted).1
    have hNextOmitted : next ≠ omitted := Ne.symm hOmittedNext
    by_cases hDuplicated : omitted ∈ duplicated
    · simp only [group, Finset.mem_insert, hOmittedNext, false_or, hDuplicated, if_true]
      exact partialEnvelopeProduct_insert central next omitted duplicated
        hNextCentral hNextDuplicated hNextOmitted useMajorant majorant point
    · simp only [group, Finset.mem_insert, hOmittedNext, false_or, hDuplicated, if_false]
      exact partialInputProduct_insert central next omitted duplicated
        hNextCentral hNextDuplicated hNextOmitted functions point
  have hOuter :
      (∏ omitted ∈ omittedSet, group (insert next duplicated) omitted point) =
        (∏ omitted ∈ omittedSet,
          group duplicated omitted (selectPairPoint point next 0)) *
        ∏ omitted ∈ omittedSet,
          group duplicated omitted (selectPairPoint point next 1) := by
    calc
      (∏ omitted ∈ omittedSet, group (insert next duplicated) omitted point) =
          ∏ omitted ∈ omittedSet,
            (group duplicated omitted (selectPairPoint point next 0) *
              group duplicated omitted (selectPairPoint point next 1)) := by
        apply Finset.prod_congr rfl
        intro omitted hOmitted
        exact hGroup omitted hOmitted
      _ = _ := Finset.prod_mul_distrib
  unfold partialResidualProduct
  change partialCenteredProduct central (insert next duplicated) majorant point *
      (∏ omitted ∈ omittedSet, group (insert next duplicated) omitted point) = _
  rw [partialCenteredProduct_insert central next duplicated hNextCentral
    hNextDuplicated majorant point, hOuter]
  ring

lemma partialStrongProduct_factor_selected_insert
    {length modulus : ℕ} (central next : Fin length)
    (duplicated : Finset (Fin length)) (hNextCentral : next ≠ central)
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ)
    (point : Fin length → CoordinatePair modulus) :
    partialStrongProduct central (insert next duplicated) functions useMajorant majorant point =
      partialSelectedEnvelopeProduct central next duplicated useMajorant majorant point *
        partialResidualProduct central next (insert next duplicated) functions
          useMajorant majorant point := by
  classical
  let omittedSet := (Finset.univ : Finset (Fin length)).erase central
  let omittedProduct : Fin length → ℝ := fun omitted =>
    ∏ address ∈ partialOmissionAddresses length central (insert next duplicated) omitted,
      if omitted ∈ insert next duplicated then
        partialEnvelopeFactor central useMajorant majorant address point
      else partialInputFactor central functions address point
  have hNext : next ∈ omittedSet := by
    exact Finset.mem_erase.mpr ⟨hNextCentral, Finset.mem_univ next⟩
  have hExtract := Finset.mul_prod_erase omittedSet omittedProduct hNext
  unfold partialStrongProduct partialSelectedEnvelopeProduct partialResidualProduct
  change partialCenteredProduct central (insert next duplicated) majorant point *
      (∏ omitted ∈ omittedSet, omittedProduct omitted) = _
  rw [← hExtract]
  simp only [omittedProduct, Finset.mem_insert, true_or, ↓reduceIte,
    partialOmissionAddresses_insert_omitted]
  ring

lemma partialStrongProduct_insert_insertCoordinatePair
    {length modulus : ℕ} (central next : Fin length)
    (duplicated : Finset (Fin length)) (hNextCentral : next ≠ central)
    (hNextDuplicated : next ∉ duplicated)
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ)
    (center : PairedPointCenter (modulus := modulus) next)
    (first second : ZMod modulus) :
    partialStrongProduct central (insert next duplicated) functions useMajorant majorant
        (insertCoordinatePair next center (first, second)) =
      partialSelectedWeight central next duplicated useMajorant majorant center *
        partialResidualBody central next duplicated functions useMajorant majorant center first *
        partialResidualBody central next duplicated functions useMajorant majorant center second := by
  rw [partialStrongProduct_factor_selected_insert central next duplicated hNextCentral]
  rw [partialSelectedEnvelopeProduct_omitted_pair central next duplicated useMajorant
    majorant center (first, second) (0, 0)]
  rw [partialResidualProduct_insert central next duplicated hNextCentral hNextDuplicated]
  simp only [selectPairPoint_insertCoordinatePair_zero,
    selectPairPoint_insertCoordinatePair_one]
  rw [partialResidualProduct_fresh_second central next duplicated hNextCentral
    hNextDuplicated]
  unfold partialSelectedWeight partialResidualBody
  ring

def partialStrongAverage {length modulus : ℕ} [NeZero modulus]
    (central : Fin length) (duplicated : Finset (Fin length))
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ) : ℝ :=
  typeAverage Fintype.card_pos
    (partialStrongProduct central duplicated functions useMajorant majorant)

def partialStrongPrefactor {length modulus : ℕ} [NeZero modulus]
    (central next : Fin length) (duplicated : Finset (Fin length))
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ) : ℝ :=
  typeAverage Fintype.card_pos
    (partialSelectedWeight central next duplicated useMajorant majorant)

set_option maxHeartbeats 800000 in
lemma partialStrongAverage_split
    {length modulus : ℕ} [NeZero modulus]
    (central next : Fin length) (duplicated : Finset (Fin length))
    (hNextCentral : next ≠ central) (hNextDuplicated : next ∉ duplicated)
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ) :
    partialStrongAverage central duplicated functions useMajorant majorant =
      typeAverage Fintype.card_pos (fun center =>
        partialSelectedFactor central next duplicated functions center *
          typeAverage Fintype.card_pos (fun value : ZMod modulus =>
            partialResidualBody central next duplicated functions useMajorant majorant
              center value)) := by
  let split := pairedPointFiberEquiv (modulus := modulus) next
  let factor := partialSelectedFactor central next duplicated functions
  let body := partialResidualBody central next duplicated functions useMajorant majorant
  have hPointwise :
      partialStrongProduct central duplicated functions useMajorant majorant =
        fun point => factor (split point).1 * body (split point).1 (split point).2.1 := by
    funext point
    have hSplit := partialStrongProduct_split_insertCoordinatePair central next duplicated
      hNextCentral hNextDuplicated functions useMajorant majorant
      (split point).1 (split point).2.1 (split point).2.2
    rw [show insertCoordinatePair next (split point).1 (split point).2 = point by
      exact split.symm_apply_apply point] at hSplit
    exact hSplit
  unfold partialStrongAverage
  rw [hPointwise]
  calc
    typeAverage Fintype.card_pos
        (fun point => factor (split point).1 * body (split point).1 (split point).2.1) =
        typeAverage Fintype.card_pos (fun state :
          PairedPointCenter (modulus := modulus) next × CoordinatePair modulus =>
            factor state.1 * body state.1 state.2.1) :=
      by simpa only [] using (typeAverage_equiv Fintype.card_pos Fintype.card_pos split
        (fun state : PairedPointCenter (modulus := modulus) next × CoordinatePair modulus =>
          factor state.1 * body state.1 state.2.1))
    _ = typeAverage Fintype.card_pos (fun center =>
          typeAverage Fintype.card_pos (fun pair : CoordinatePair modulus =>
            factor center * body center pair.1)) :=
      by simpa only [] using (typeAverage_product Fintype.card_pos Fintype.card_pos
        (fun center (pair : CoordinatePair modulus) => factor center * body center pair.1))
    _ = typeAverage Fintype.card_pos (fun center =>
          factor center * typeAverage Fintype.card_pos (fun value : ZMod modulus =>
            body center value)) := by
      apply congrArg (typeAverage Fintype.card_pos)
      funext center
      calc
        typeAverage Fintype.card_pos (fun pair : CoordinatePair modulus =>
            factor center * body center pair.1) =
            typeAverage Fintype.card_pos (fun first : ZMod modulus =>
              typeAverage Fintype.card_pos (fun _second : ZMod modulus =>
                factor center * body center first)) := by
          simpa only [] using (typeAverage_product Fintype.card_pos Fintype.card_pos
            (fun first : ZMod modulus => fun _second : ZMod modulus =>
              factor center * body center first))
        _ = typeAverage Fintype.card_pos (fun first : ZMod modulus =>
              factor center * body center first) := by
          apply congrArg (typeAverage Fintype.card_pos)
          funext first
          rw [typeAverage_const]
        _ = factor center * typeAverage Fintype.card_pos (fun value : ZMod modulus =>
              body center value) := typeAverage_smul Fintype.card_pos _ _
    _ = _ := rfl

set_option maxHeartbeats 800000 in
lemma partialStrongAverage_insert
    {length modulus : ℕ} [NeZero modulus]
    (central next : Fin length) (duplicated : Finset (Fin length))
    (hNextCentral : next ≠ central) (hNextDuplicated : next ∉ duplicated)
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ) :
    partialStrongAverage central (insert next duplicated) functions useMajorant majorant =
      typeAverage Fintype.card_pos (fun center =>
        partialSelectedWeight central next duplicated useMajorant majorant center *
          typeAverage Fintype.card_pos (fun pair : ZMod modulus × ZMod modulus =>
            partialResidualBody central next duplicated functions useMajorant majorant
                center pair.1 *
              partialResidualBody central next duplicated functions useMajorant majorant
                center pair.2)) := by
  let split := pairedPointFiberEquiv (modulus := modulus) next
  let weight := partialSelectedWeight central next duplicated useMajorant majorant
  let body := partialResidualBody central next duplicated functions useMajorant majorant
  have hPointwise :
      partialStrongProduct central (insert next duplicated) functions useMajorant majorant =
        fun point => weight (split point).1 *
          body (split point).1 (split point).2.1 *
          body (split point).1 (split point).2.2 := by
    funext point
    have hInsert := partialStrongProduct_insert_insertCoordinatePair central next duplicated
      hNextCentral hNextDuplicated functions useMajorant majorant
      (split point).1 (split point).2.1 (split point).2.2
    rw [show insertCoordinatePair next (split point).1 (split point).2 = point by
      exact split.symm_apply_apply point] at hInsert
    exact hInsert
  unfold partialStrongAverage
  rw [hPointwise]
  calc
    typeAverage Fintype.card_pos (fun point => weight (split point).1 *
        body (split point).1 (split point).2.1 *
        body (split point).1 (split point).2.2) =
        typeAverage Fintype.card_pos (fun state :
          PairedPointCenter (modulus := modulus) next × CoordinatePair modulus =>
            weight state.1 * body state.1 state.2.1 * body state.1 state.2.2) :=
      by simpa only [] using (typeAverage_equiv Fintype.card_pos Fintype.card_pos split
        (fun state : PairedPointCenter (modulus := modulus) next × CoordinatePair modulus =>
          weight state.1 * body state.1 state.2.1 * body state.1 state.2.2))
    _ = typeAverage Fintype.card_pos (fun center =>
          typeAverage Fintype.card_pos (fun pair : CoordinatePair modulus =>
            weight center * body center pair.1 * body center pair.2)) :=
      by simpa only [] using (typeAverage_product Fintype.card_pos Fintype.card_pos
        (fun center (pair : CoordinatePair modulus) =>
          weight center * body center pair.1 * body center pair.2))
    _ = typeAverage Fintype.card_pos (fun center =>
          weight center * typeAverage Fintype.card_pos (fun pair : CoordinatePair modulus =>
            body center pair.1 * body center pair.2)) := by
      apply congrArg (typeAverage Fintype.card_pos)
      funext center
      rw [← typeAverage_smul]
      apply congrArg (typeAverage Fintype.card_pos)
      funext pair
      ring
    _ = _ := rfl

lemma partialSelectedWeight_nonnegative
    {length modulus : ℕ} (central next : Fin length)
    (duplicated : Finset (Fin length))
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ)
    (hMajorant : ∀ value, 0 ≤ majorant value)
    (center : PairedPointCenter (modulus := modulus) next) :
    0 ≤ partialSelectedWeight central next duplicated useMajorant majorant center := by
  classical
  unfold partialSelectedWeight partialSelectedEnvelopeProduct
  apply Finset.prod_nonneg
  intro address hAddress
  unfold partialEnvelopeFactor
  split_ifs
  · exact hMajorant _
  · exact zero_le_one
  · exact zero_le_one

lemma partialSelectedFactor_abs_le
    {length modulus : ℕ} (central next : Fin length)
    (duplicated : Finset (Fin length)) (hNextCentral : next ≠ central)
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ)
    (hFunctions : ∀ copy coordinate value,
      |functions copy coordinate value| ≤
        if useMajorant copy coordinate then majorant value else 1)
    (center : PairedPointCenter (modulus := modulus) next) :
    |partialSelectedFactor central next duplicated functions center| ≤
      partialSelectedWeight central next duplicated useMajorant majorant center := by
  classical
  unfold partialSelectedFactor partialSelectedWeight partialSelectedInputProduct
  unfold partialSelectedEnvelopeProduct
  rw [Finset.abs_prod]
  apply Finset.prod_le_prod₀
  · intro address hAddress
    exact abs_nonneg _
  · intro address hAddress
    have hOmitted := (mem_partialOmissionAddresses_iff.mp hAddress).1
    have hCentral : address.1 ≠ central := by simpa [hOmitted] using hNextCentral
    unfold partialInputFactor partialEnvelopeFactor
    rw [dif_pos hCentral, dif_pos hCentral]
    exact hFunctions (addressCentralCopy central address hCentral) address.1 _

theorem partialStrongAverage_cauchy_insert
    {length modulus : ℕ} [NeZero modulus]
    (central next : Fin length) (duplicated : Finset (Fin length))
    (hNextCentral : next ≠ central) (hNextDuplicated : next ∉ duplicated)
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ)
    (hMajorant : ∀ value, 0 ≤ majorant value)
    (hFunctions : ∀ copy coordinate value,
      |functions copy coordinate value| ≤
        if useMajorant copy coordinate then majorant value else 1) :
    partialStrongAverage central duplicated functions useMajorant majorant ^ 2 ≤
      partialStrongPrefactor central next duplicated useMajorant majorant *
        partialStrongAverage central (insert next duplicated) functions
          useMajorant majorant := by
  rw [partialStrongAverage_split central next duplicated hNextCentral hNextDuplicated]
  rw [partialStrongAverage_insert central next duplicated hNextCentral hNextDuplicated]
  exact typeAverage_weighted_fiber_cauchy Fintype.card_pos Fintype.card_pos
    (partialSelectedWeight central next duplicated useMajorant majorant)
    (partialSelectedFactor central next duplicated functions)
    (partialResidualBody central next duplicated functions useMajorant majorant)
    (partialSelectedWeight_nonnegative central next duplicated useMajorant majorant hMajorant)
    (partialSelectedFactor_abs_le central next duplicated hNextCentral functions
      useMajorant majorant hFunctions)

lemma partialSelectedEnvelopeProduct_eq_selected
    {length modulus : ℕ} (central next : Fin length)
    (duplicated : Finset (Fin length)) (hNextCentral : next ≠ central)
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ)
    (point : Fin length → CoordinatePair modulus) :
    partialSelectedEnvelopeProduct central next duplicated useMajorant majorant point =
      ∏ address ∈ partialEnvelopeAddresses central duplicated next useMajorant,
        majorant (pairedAPAddressValue address point) := by
  classical
  unfold partialSelectedEnvelopeProduct partialEnvelopeAddresses
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro address hAddress
  have hOmitted := (mem_partialOmissionAddresses_iff.mp hAddress).1
  have hCentral : address.1 ≠ central := by simpa [hOmitted] using hNextCentral
  have hSelected : envelopeAddressSelected central useMajorant address ↔
      useMajorant (addressCentralCopy central address hCentral) address.1 = true := by
    constructor
    · rintro ⟨hAddressCentral, hUse⟩
      simpa only using hUse
    · intro hUse
      exact ⟨hCentral, hUse⟩
  unfold partialEnvelopeFactor
  rw [dif_pos hCentral]
  by_cases hUse :
      useMajorant (addressCentralCopy central address hCentral) address.1 = true
  · rw [if_pos hUse, if_pos (hSelected.mpr hUse)]
  · rw [if_neg hUse, if_neg (fun hEnvelope => hUse (hSelected.mp hEnvelope))]

lemma partialStrongPrefactor_eq_pairedAverage
    {length modulus : ℕ} [NeZero modulus]
    (central next : Fin length) (duplicated : Finset (Fin length))
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ) :
    partialStrongPrefactor central next duplicated useMajorant majorant =
      typeAverage Fintype.card_pos (fun point : Fin length → CoordinatePair modulus =>
        partialSelectedEnvelopeProduct central next duplicated useMajorant majorant point) := by
  let split := pairedPointFiberEquiv (modulus := modulus) next
  let selectedProduct := partialSelectedEnvelopeProduct central next duplicated
    useMajorant majorant
  have hReconstruct :
      (fun point : Fin length → CoordinatePair modulus => selectedProduct point) =
        fun point => selectedProduct
          (insertCoordinatePair next (split point).1 (split point).2) := by
    funext point
    rw [show insertCoordinatePair next (split point).1 (split point).2 = point by
      exact split.symm_apply_apply point]
  unfold partialStrongPrefactor
  symm
  calc
    typeAverage Fintype.card_pos (fun point : Fin length → CoordinatePair modulus =>
        selectedProduct point) =
        typeAverage Fintype.card_pos (fun state :
          PairedPointCenter (modulus := modulus) next × CoordinatePair modulus =>
            selectedProduct (insertCoordinatePair next state.1 state.2)) := by
      rw [hReconstruct]
      exact typeAverage_equiv Fintype.card_pos Fintype.card_pos split
        (fun state : PairedPointCenter (modulus := modulus) next × CoordinatePair modulus =>
          selectedProduct (insertCoordinatePair next state.1 state.2))
    _ = typeAverage Fintype.card_pos (fun center =>
          typeAverage Fintype.card_pos (fun pair : CoordinatePair modulus =>
            selectedProduct (insertCoordinatePair next center pair))) := by
      simpa only [] using (typeAverage_product Fintype.card_pos Fintype.card_pos
        (fun center (pair : CoordinatePair modulus) =>
          selectedProduct (insertCoordinatePair next center pair)))
    _ = typeAverage Fintype.card_pos
          (partialSelectedWeight central next duplicated useMajorant majorant) := by
      apply congrArg (typeAverage Fintype.card_pos)
      funext center
      rw [show (fun pair : CoordinatePair modulus =>
          selectedProduct (insertCoordinatePair next center pair)) =
          fun _pair => partialSelectedWeight central next duplicated useMajorant majorant center by
        funext pair
        unfold selectedProduct partialSelectedWeight
        exact partialSelectedEnvelopeProduct_omitted_pair central next duplicated
          useMajorant majorant center pair (0, 0)]
      rw [typeAverage_const]

lemma pairedSelectedAverage_eq_configurationAverage
    {length modulus : ℕ} [NeZero modulus] (hModulus : 0 < modulus)
    (selected : Finset (APBlowupAddress length)) (majorant : ZMod modulus → ℝ) :
    typeAverage Fintype.card_pos (fun point : Fin length → CoordinatePair modulus =>
        ∏ address ∈ selected, majorant (pairedAPAddressValue address point)) =
      configurationAverage hModulus (fun point : Fin (length * 2) → ZMod modulus =>
        ∏ address ∈ selected, majorant ((apBlowupForm address).evalMod point)) := by
  let paired := apBlowupPointEquiv length modulus
  have hPointwise :
      (fun point : Fin (length * 2) → ZMod modulus =>
        ∏ address ∈ selected, majorant ((apBlowupForm address).evalMod point)) =
      fun point => ∏ address ∈ selected,
        majorant (pairedAPAddressValue address (paired point)) := by
    funext point
    apply Finset.prod_congr rfl
    intro address hAddress
    apply congrArg majorant
    exact apBlowupForm_evalMod_eq_pairedAPAddressValue address point
  unfold configurationAverage
  rw [hPointwise]
  exact (typeAverage_equiv Fintype.card_pos Fintype.card_pos paired _).symm

theorem partialStrongPrefactor_le_two
    {length modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error : ℝ} (hError : error ≤ 1) {majorant : ZMod modulus → ℝ}
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (central next : Fin length) (duplicated : Finset (Fin length))
    (hNextCentral : next ≠ central)
    (useMajorant : Fin 2 → Fin length → Bool) :
    letI : NeZero modulus := ⟨(Fact.out : modulus.Prime).ne_zero⟩
    partialStrongPrefactor central next duplicated useMajorant majorant ≤ 2 := by
  letI : NeZero modulus := ⟨(Fact.out : modulus.Prime).ne_zero⟩
  rw [partialStrongPrefactor_eq_pairedAverage]
  rw [show (fun point : Fin length → CoordinatePair modulus =>
      partialSelectedEnvelopeProduct central next duplicated useMajorant majorant point) =
      (fun point => ∏ address ∈ partialEnvelopeAddresses central duplicated next useMajorant,
        majorant (pairedAPAddressValue address point)) by
    funext point
    exact partialSelectedEnvelopeProduct_eq_selected central next duplicated hNextCentral
      useMajorant majorant point]
  rw [pairedSelectedAverage_eq_configurationAverage
    (Fact.out : modulus.Prime).pos]
  exact selected_apBlowup_configurationAverage_le_two hLength hLengthModulus hError
    hLinearForms (partialEnvelopeAddresses central duplicated next useMajorant)

lemma partialStrongAverage_insert_nonnegative
    {length modulus : ℕ} [NeZero modulus]
    (central next : Fin length) (duplicated : Finset (Fin length))
    (hNextCentral : next ≠ central) (hNextDuplicated : next ∉ duplicated)
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ)
    (hMajorant : ∀ value, 0 ≤ majorant value) :
    0 ≤ partialStrongAverage central (insert next duplicated) functions
      useMajorant majorant := by
  rw [partialStrongAverage_insert central next duplicated hNextCentral hNextDuplicated]
  apply typeAverage_nonneg Fintype.card_pos
  intro center
  apply mul_nonneg
  · exact partialSelectedWeight_nonnegative central next duplicated useMajorant majorant
      hMajorant center
  · rw [← typeAverage_sq_eq_independentPair Fintype.card_pos]
    exact sq_nonneg _

theorem partialStrongAverage_sq_le_two_mul_insert
    {length modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error : ℝ} (hError : error ≤ 1) {majorant : ZMod modulus → ℝ}
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (central next : Fin length) (duplicated : Finset (Fin length))
    (hNextCentral : next ≠ central) (hNextDuplicated : next ∉ duplicated)
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool)
    (hMajorant : ∀ value, 0 ≤ majorant value)
    (hFunctions : ∀ copy coordinate value,
      |functions copy coordinate value| ≤
        if useMajorant copy coordinate then majorant value else 1) :
    letI : NeZero modulus := ⟨(Fact.out : modulus.Prime).ne_zero⟩
    partialStrongAverage central duplicated functions useMajorant majorant ^ 2 ≤
      2 * partialStrongAverage central (insert next duplicated) functions
        useMajorant majorant := by
  letI : NeZero modulus := ⟨(Fact.out : modulus.Prime).ne_zero⟩
  calc
    partialStrongAverage central duplicated functions useMajorant majorant ^ 2 ≤
        partialStrongPrefactor central next duplicated useMajorant majorant *
          partialStrongAverage central (insert next duplicated) functions
            useMajorant majorant :=
      partialStrongAverage_cauchy_insert central next duplicated hNextCentral
        hNextDuplicated functions useMajorant majorant hMajorant hFunctions
    _ ≤ 2 * partialStrongAverage central (insert next duplicated) functions
          useMajorant majorant :=
      mul_le_mul_of_nonneg_right
        (partialStrongPrefactor_le_two hLength hLengthModulus hError hLinearForms
          central next duplicated hNextCentral useMajorant)
        (partialStrongAverage_insert_nonnegative central next duplicated hNextCentral
          hNextDuplicated functions useMajorant majorant hMajorant)

end

end Submission.APStrongLinearFormsStep
