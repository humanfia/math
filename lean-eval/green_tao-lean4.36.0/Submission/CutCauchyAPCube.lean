import Submission.CutCauchyTerminal

noncomputable section

open scoped BigOperators

namespace Submission.CutCauchyAPCube

open Submission.FiniteAverage
open Submission.LinearForms.AffineForm
open Submission.APLinearForms
open Submission.APLinearFormsAdmissible
open Submission.APLinearFormsCenteredBox
open Submission.CutCauchyEnvironment
open Submission.CutCauchyTerminal

def finTwoPairEquiv (value : Type*) : (Fin 2 → value) ≃ value × value where
  toFun function := (function 0, function 1)
  invFun pair := Fin.cases pair.1 (fun _ => pair.2)
  left_inv function := by
    funext copy
    fin_cases copy <;> rfl
  right_inv pair := rfl

def apBlowupPointEquiv (length modulus : ℕ) :
    (Fin (length * 2) → ZMod modulus) ≃
      (Fin length → CoordinatePair modulus) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl (ZMod modulus))).trans
    ((Equiv.curry (Fin length) (Fin 2) (ZMod modulus)).trans
      (Equiv.piCongrRight fun _ => finTwoPairEquiv (ZMod modulus)))

@[simp] lemma apBlowupPointEquiv_apply_pairValue {length modulus : ℕ}
    (point : Fin (length * 2) → ZMod modulus) (index : Fin length) (copy : Fin 2) :
  pairValue (apBlowupPointEquiv length modulus point index) copy =
      point (apBlowupCoordinate index copy) := by
  change pairValue (finTwoPairEquiv (ZMod modulus)
      (fun copy => point (finProdFinEquiv (index, copy)))) copy =
    point (finProdFinEquiv (index, copy))
  fin_cases copy <;> rfl

def splitLastEquiv (rounds : ℕ) (value : Type*) :
    (Fin (rounds + 1) → value) ≃ (Fin rounds → value) × value where
  toFun function := (fun index => function index.castSucc, function (Fin.last rounds))
  invFun state := Fin.lastCases state.2 state.1
  left_inv function := by
    funext index
    refine Fin.lastCases ?_ (fun castIndex => ?_) index
    · simp
    · simp
  right_inv state := by
    ext index <;> simp

def lastOmissionAddress {rounds : ℕ} (selection : Fin rounds → Fin 2) :
    APBlowupAddress (rounds + 1) :=
  ⟨Fin.last rounds, fun index => selection (index.1.castPred index.2)⟩

lemma lastOmissionAddress_mem {rounds : ℕ} (selection : Fin rounds → Fin 2) :
    lastOmissionAddress selection ∈
      fixedOmissionAddresses (rounds + 1) (Fin.last rounds) := by
  simp [lastOmissionAddress, fixedOmissionAddresses]

def lastOmissionAddressEquiv (rounds : ℕ) :
    (Fin rounds → Fin 2) ≃
      {address : APBlowupAddress (rounds + 1) //
        address ∈ fixedOmissionAddresses (rounds + 1) (Fin.last rounds)} where
  toFun selection := ⟨lastOmissionAddress selection, lastOmissionAddress_mem selection⟩
  invFun address index := address.1.2 ⟨index.castSucc, by
    have hOmitted : address.1.1 = Fin.last rounds :=
      (Finset.mem_filter.mp address.2).2
    intro hIndex
    exact Fin.castSucc_ne_last index (hIndex.trans hOmitted)⟩
  left_inv selection := by
    funext index
    simp [lastOmissionAddress]
  right_inv address := by
    rcases address with ⟨⟨omitted, selection⟩, hAddress⟩
    simp only [fixedOmissionAddresses, Finset.mem_filter, Finset.mem_univ, true_and] at hAddress
    subst omitted
    apply Subtype.ext
    apply Sigma.ext rfl
    apply heq_of_eq
    funext index
    simp [lastOmissionAddress, Fin.castSucc_castPred]

def lastCoefficient {rounds modulus : ℕ} (coordinate : Fin rounds) : ZMod modulus :=
  ((coordinate.castSucc.val : ℤ) - (Fin.last rounds).val : ℤ)

lemma lastCoefficient_ne_zero {rounds modulus : ℕ}
    (hLengthModulus : rounds + 1 < modulus) (coordinate : Fin rounds) :
    lastCoefficient (modulus := modulus) coordinate ≠ 0 := by
  exact intCast_fin_sub_ne_zero (Fin.castSucc_ne_last coordinate) hLengthModulus

def scalePair {rounds modulus : ℕ} (coordinate : Fin rounds)
    (pair : CoordinatePair modulus) : CoordinatePair modulus :=
  (lastCoefficient coordinate * pair.1, lastCoefficient coordinate * pair.2)

def scaledAPCube {rounds modulus : ℕ}
    (point : Fin ((rounds + 1) * 2) → ZMod modulus) :
    Fin rounds → CoordinatePair modulus :=
  fun coordinate => scalePair coordinate
    (apBlowupPointEquiv (rounds + 1) modulus point coordinate.castSucc)

lemma apBlowupForm_lastOmission_evalMod {rounds modulus : ℕ}
    (selection : Fin rounds → Fin 2)
    (point : Fin ((rounds + 1) * 2) → ZMod modulus) :
    (apBlowupForm (lastOmissionAddress selection)).evalMod point =
      ∑ coordinate : Fin rounds,
        pairValue (scaledAPCube point coordinate) (selection coordinate) := by
  simp only [evalMod, apBlowupForm_constant, Int.cast_zero, zero_add]
  calc
    (∑ flatCoordinate : Fin ((rounds + 1) * 2),
        (apBlowupForm (lastOmissionAddress selection)).coefficient flatCoordinate *
          point flatCoordinate) =
        ∑ coordinateCopy : Fin (rounds + 1) × Fin 2,
          (apBlowupForm (lastOmissionAddress selection)).coefficient
              (apBlowupCoordinate coordinateCopy.1 coordinateCopy.2) *
            point (apBlowupCoordinate coordinateCopy.1 coordinateCopy.2) := by
      exact Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun flatCoordinate => by
        simp only [apBlowupCoordinate]
        rw [finProdFinEquiv.apply_symm_apply])
    _ =
        ∑ coordinate : Fin (rounds + 1), ∑ copy : Fin 2,
          (apBlowupForm (lastOmissionAddress selection)).coefficient
              (apBlowupCoordinate coordinate copy) *
            point (apBlowupCoordinate coordinate copy) := by
      exact Fintype.sum_prod_type _
    _ = (∑ coordinate : Fin rounds, ∑ copy : Fin 2,
          (apBlowupForm (lastOmissionAddress selection)).coefficient
              (apBlowupCoordinate coordinate.castSucc copy) *
            point (apBlowupCoordinate coordinate.castSucc copy)) +
        ∑ copy : Fin 2,
          (apBlowupForm (lastOmissionAddress selection)).coefficient
              (apBlowupCoordinate (Fin.last rounds) copy) *
            point (apBlowupCoordinate (Fin.last rounds) copy) := by
      rw [Fin.sum_univ_castSucc]
    _ = ∑ coordinate : Fin rounds,
        pairValue (scaledAPCube point coordinate) (selection coordinate) := by
      have hLast :
          (∑ copy : Fin 2,
            (apBlowupForm (lastOmissionAddress selection)).coefficient
                (apBlowupCoordinate (Fin.last rounds) copy) *
              point (apBlowupCoordinate (Fin.last rounds) copy)) = 0 := by
        apply Fintype.sum_eq_zero
        intro copy
        rw [show (apBlowupForm (lastOmissionAddress selection)).coefficient
            (apBlowupCoordinate (Fin.last rounds) copy) = 0 by
          simpa [lastOmissionAddress] using
            apBlowupForm_coefficient_omitted (lastOmissionAddress selection) copy]
        simp
      rw [hLast, add_zero]
      apply Fintype.sum_congr
      intro coordinate
      rw [Fin.sum_univ_two]
      simp only [lastOmissionAddress]
      rcases show selection coordinate = 0 ∨ selection coordinate = 1 by omega with
        hSelection | hSelection
      · have hSelected := apBlowupForm_coefficient_selected
          (lastOmissionAddress selection) coordinate.castSucc
            (Fin.castSucc_ne_last coordinate)
        have hUnselected := apBlowupForm_coefficient_unselected
          (lastOmissionAddress selection) coordinate.castSucc
            (Fin.castSucc_ne_last coordinate) 1 (by
              simp [lastOmissionAddress, hSelection])
        simp [lastOmissionAddress, hSelection] at hSelected hUnselected
        rw [hSelected, hUnselected, Int.cast_zero, zero_mul, add_zero]
        simpa [scaledAPCube, scalePair, lastCoefficient, hSelection] using
          congrArg (fun value => lastCoefficient (modulus := modulus) coordinate * value)
            (apBlowupPointEquiv_apply_pairValue point coordinate.castSucc (0 : Fin 2)).symm
      · have hSelected := apBlowupForm_coefficient_selected
          (lastOmissionAddress selection) coordinate.castSucc
            (Fin.castSucc_ne_last coordinate)
        have hUnselected := apBlowupForm_coefficient_unselected
          (lastOmissionAddress selection) coordinate.castSucc
            (Fin.castSucc_ne_last coordinate) 0 (by
              simp [lastOmissionAddress, hSelection])
        simp [lastOmissionAddress, hSelection] at hSelected hUnselected
        rw [hUnselected, hSelected, Int.cast_zero, zero_mul, zero_add]
        simpa [scaledAPCube, scalePair, lastCoefficient, hSelection] using
          congrArg (fun value => lastCoefficient (modulus := modulus) coordinate * value)
            (apBlowupPointEquiv_apply_pairValue point coordinate.castSucc (1 : Fin 2)).symm

lemma terminalProduct_scaledAPCube {rounds modulus : ℕ}
    (majorant : ZMod modulus → ℝ)
    (point : Fin ((rounds + 1) * 2) → ZMod modulus) :
    (∏ selection : Fin rounds → Fin 2,
        (majorant (∑ coordinate,
          pairValue (scaledAPCube point coordinate) (selection coordinate)) - 1)) =
      ∏ address ∈ fixedOmissionAddresses (rounds + 1) (Fin.last rounds),
        (majorant ((apBlowupForm address).evalMod point) - 1) := by
  classical
  rw [Finset.prod_subtype
    (fixedOmissionAddresses (rounds + 1) (Fin.last rounds))
    (fun _address => Iff.rfl)]
  exact Fintype.prod_equiv (lastOmissionAddressEquiv rounds)
    (fun selection => majorant (∑ coordinate,
      pairValue (scaledAPCube point coordinate) (selection coordinate)) - 1)
    (fun address => majorant ((apBlowupForm address.1).evalMod point) - 1)
    (fun selection => by
      rw [show (lastOmissionAddressEquiv rounds selection).1 =
          lastOmissionAddress selection by rfl,
        apBlowupForm_lastOmission_evalMod])

def nonzeroScaleEquiv {modulus : ℕ} [Fact modulus.Prime]
    (scalar : ZMod modulus) (hScalar : scalar ≠ 0) :
    ZMod modulus ≃ ZMod modulus where
  toFun value := scalar * value
  invFun value := scalar⁻¹ * value
  left_inv value := by simp [hScalar]
  right_inv value := by simp [hScalar]

def scaledCubeEquiv {rounds modulus : ℕ} [Fact modulus.Prime]
    (hLengthModulus : rounds + 1 < modulus) :
    (Fin rounds → CoordinatePair modulus) ≃
      (Fin rounds → CoordinatePair modulus) :=
  Equiv.piCongrRight fun coordinate =>
    (nonzeroScaleEquiv (lastCoefficient coordinate)
      (lastCoefficient_ne_zero hLengthModulus coordinate)).prodCongr
    (nonzeroScaleEquiv (lastCoefficient coordinate)
      (lastCoefficient_ne_zero hLengthModulus coordinate))

@[simp] lemma scaledCubeEquiv_apply {rounds modulus : ℕ} [Fact modulus.Prime]
    (hLengthModulus : rounds + 1 < modulus)
    (cube : Fin rounds → CoordinatePair modulus) (coordinate : Fin rounds) :
    scaledCubeEquiv hLengthModulus cube coordinate = scalePair coordinate (cube coordinate) :=
  rfl

def apBlowupUsedPointEquiv (rounds modulus : ℕ) :
    (Fin ((rounds + 1) * 2) → ZMod modulus) ≃
      (Fin rounds → CoordinatePair modulus) × CoordinatePair modulus :=
  (apBlowupPointEquiv (rounds + 1) modulus).trans
    (splitLastEquiv rounds (CoordinatePair modulus))

lemma scaledAPCube_eq_scaledCubeEquiv {rounds modulus : ℕ} [Fact modulus.Prime]
    (hLengthModulus : rounds + 1 < modulus)
    (point : Fin ((rounds + 1) * 2) → ZMod modulus) :
    scaledAPCube point =
      scaledCubeEquiv hLengthModulus (apBlowupUsedPointEquiv rounds modulus point).1 := by
  rfl

theorem terminalCube_configurationAverage_eq_fixedOmission
    {rounds modulus : ℕ} [Fact modulus.Prime]
    (hLengthModulus : rounds + 1 < modulus)
    (majorant : ZMod modulus → ℝ) :
    typeAverage Fintype.card_pos
        (fun cube : Fin rounds → CoordinatePair modulus =>
          ∏ selection : Fin rounds → Fin 2,
            (majorant (∑ coordinate,
              pairValue (cube coordinate) (selection coordinate)) - 1)) =
      configurationAverage (Fact.out : modulus.Prime).pos
        (fun point : Fin ((rounds + 1) * 2) → ZMod modulus =>
          ∏ address ∈ fixedOmissionAddresses (rounds + 1) (Fin.last rounds),
            (majorant ((apBlowupForm address).evalMod point) - 1)) := by
  let terminal : (Fin rounds → CoordinatePair modulus) → ℝ := fun cube =>
    ∏ selection : Fin rounds → Fin 2,
      (majorant (∑ coordinate,
        pairValue (cube coordinate) (selection coordinate)) - 1)
  let scaleEquiv := scaledCubeEquiv hLengthModulus
  have hScale :
      typeAverage Fintype.card_pos terminal =
        typeAverage Fintype.card_pos (fun cube => terminal (scaleEquiv cube)) := by
    exact (typeAverage_equiv Fintype.card_pos Fintype.card_pos scaleEquiv terminal).symm
  have hReindex :
      configurationAverage (Fact.out : modulus.Prime).pos
          (fun point : Fin ((rounds + 1) * 2) → ZMod modulus =>
            terminal (scaledAPCube point)) =
        typeAverage Fintype.card_pos (fun cube => terminal (scaleEquiv cube)) := by
    let pointEquiv := apBlowupUsedPointEquiv rounds modulus
    let hUsed : 0 < Fintype.card (Fin rounds → CoordinatePair modulus) := Fintype.card_pos
    let hUnused : 0 < Fintype.card (CoordinatePair modulus) := Fintype.card_pos
    let hProduct : 0 < Fintype.card
        ((Fin rounds → CoordinatePair modulus) × CoordinatePair modulus) := by
      rw [Fintype.card_prod]
      exact Nat.mul_pos hUsed hUnused
    change typeAverage Fintype.card_pos
        (fun point : Fin ((rounds + 1) * 2) → ZMod modulus =>
          terminal (scaledAPCube point)) = _
    calc
      typeAverage Fintype.card_pos
          (fun point : Fin ((rounds + 1) * 2) → ZMod modulus =>
            terminal (scaledAPCube point)) =
          typeAverage hProduct
            (fun state : (Fin rounds → CoordinatePair modulus) × CoordinatePair modulus =>
              terminal (scaleEquiv state.1)) := by
        have hEquiv := typeAverage_equiv Fintype.card_pos hProduct pointEquiv
          (fun state : (Fin rounds → CoordinatePair modulus) × CoordinatePair modulus =>
            terminal (scaleEquiv state.1))
        rw [show (fun point : Fin ((rounds + 1) * 2) → ZMod modulus =>
              terminal (scaledAPCube point)) =
            (fun point => terminal (scaleEquiv (pointEquiv point).1)) by
              funext point
              rw [scaledAPCube_eq_scaledCubeEquiv hLengthModulus point]]
        exact hEquiv
      _ = typeAverage hUsed (fun cube =>
            typeAverage hUnused (fun _unused => terminal (scaleEquiv cube))) := by
        exact typeAverage_product hUsed hUnused
          (fun cube _unused => terminal (scaleEquiv cube))
      _ = typeAverage Fintype.card_pos (fun cube => terminal (scaleEquiv cube)) := by
        apply congrArg (typeAverage hUsed)
        funext cube
        exact typeAverage_const hUnused (terminal (scaleEquiv cube))
  change typeAverage Fintype.card_pos terminal = _
  calc
    typeAverage Fintype.card_pos terminal =
        typeAverage Fintype.card_pos (fun cube => terminal (scaleEquiv cube)) := hScale
    _ = configurationAverage (Fact.out : modulus.Prime).pos
          (fun point : Fin ((rounds + 1) * 2) → ZMod modulus =>
            terminal (scaledAPCube point)) := hReindex.symm
    _ = configurationAverage (Fact.out : modulus.Prime).pos
          (fun point : Fin ((rounds + 1) * 2) → ZMod modulus =>
            ∏ address ∈ fixedOmissionAddresses (rounds + 1) (Fin.last rounds),
              (majorant ((apBlowupForm address).evalMod point) - 1)) := by
      apply congrArg (configurationAverage (Fact.out : modulus.Prime).pos)
      funext point
      exact terminalProduct_scaledAPCube majorant point

end Submission.CutCauchyAPCube
