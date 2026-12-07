import Submission.CutCauchyAPCube
import Submission.CutConvolution

noncomputable section

open scoped BigOperators

namespace Submission.CutConvolutionCorrelation

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.APLinearFormsBudget
open Submission.APLinearFormsCenteredBox
open Submission.CutConvolution
open Submission.CutCauchySchwarz
open Submission.CutCauchyIteration
open Submission.CutCauchyEnvironment
open Submission.CutCauchyTerminal
open Submission.CutCauchyAPCube

def sumFiberEquiv (rank modulus : ℕ) :
    (ZMod modulus × (Fin rank → ZMod modulus)) ≃
      (Fin (rank + 1) → ZMod modulus) where
  toFun state := sumFiberPoint state.1 state.2
  invFun point := (∑ coordinate, point coordinate, fun coordinate => point coordinate.castSucc)
  left_inv state := by
    apply Prod.ext
    · exact sum_sumFiberPoint state.1 state.2
    · funext coordinate
      exact sumFiberPoint_castSucc state.1 state.2 coordinate
  right_inv point := by
    funext coordinate
    refine Fin.lastCases ?_ (fun castCoordinate => ?_) coordinate
    · simp only [sumFiberPoint_last]
      rw [Fin.sum_univ_castSucc]
      ring
    · exact sumFiberPoint_castSucc _ _ castCoordinate

@[simp] lemma sumFiberEquiv_symm_fst {rank modulus : ℕ}
    (point : Fin (rank + 1) → ZMod modulus) :
    ((sumFiberEquiv rank modulus).symm point).1 = ∑ coordinate, point coordinate := rfl

@[simp] lemma sumFiberEquiv_symm_snd {rank modulus : ℕ}
    (point : Fin (rank + 1) → ZMod modulus) :
    ((sumFiberEquiv rank modulus).symm point).2 =
      fun coordinate => point coordinate.castSucc := rfl

def convolutionCentral {rank modulus : ℕ} (majorant : ZMod modulus → ℝ) :
    PUnit → (Fin (rank + 1) → ZMod modulus) → ℝ :=
  fun _unit point => majorant (∑ coordinate, point coordinate) - 1

def convolutionFactors {rank modulus : ℕ} (factors : CutFactorFamily rank modulus) :
    CutFactorSystem (rank + 1) PUnit modulus :=
  fun coordinate _unit point => factors coordinate (deletePoint coordinate point)

lemma convolutionFactors_abs_le_one {rank modulus : ℕ}
    {factors : CutFactorFamily rank modulus} (hFactors : factors ∈ cutFactorBox rank modulus) :
    ∀ coordinate environmentValue point,
      |convolutionFactors factors coordinate environmentValue point| ≤ 1 := by
  intro coordinate environmentValue point
  change |factors coordinate (deletePoint coordinate point)| ≤ 1
  rw [abs_of_nonneg (hFactors coordinate (deletePoint coordinate point)).1]
  exact (hFactors coordinate (deletePoint coordinate point)).2

lemma convolutionFactors_independent {rank modulus : ℕ}
    (factors : CutFactorFamily rank modulus) :
    CoordinateIndependent (convolutionFactors factors) := by
  intro coordinate environmentValue first second hEqual
  apply congrArg (factors coordinate)
  funext index
  exact hEqual (coordinate.succAbove index) (Fin.succAbove_ne coordinate index)

lemma prependSelectedCubePoint_zero_eq_selectedCubePoint
    {rounds modulus : ℕ} (cube : Fin rounds → CoordinatePair modulus)
    (selection : Fin rounds → Fin 2) :
    prependSelectedCubePoint (remaining := 0) rounds cube selection
        (fun index => Fin.elim0 index) =
      selectedCubePoint cube selection ∘ Fin.cast (Nat.zero_add rounds) := by
  induction rounds with
  | zero =>
      funext index
      exact Fin.elim0 index
  | succ rounds induction =>
      funext coordinate
      refine Fin.cases rfl (fun tailCoordinate => ?_) coordinate
      exact congrFun (induction (fun coordinate => cube coordinate.succ)
        (fun coordinate => selection coordinate.succ)) tailCoordinate

def zeroAddCoordinateEquiv (rounds : ℕ) : Fin (0 + rounds) ≃ Fin rounds :=
  finCongr (Nat.zero_add rounds)

def zeroAddPointEquiv (rounds modulus : ℕ) :
    (Fin (0 + rounds) → ZMod modulus) ≃ (Fin rounds → ZMod modulus) :=
  (zeroAddCoordinateEquiv rounds).arrowCongr (Equiv.refl (ZMod modulus))

def zeroAddCentral {rounds modulus : ℕ} {environment : Type*}
    (central : environment → (Fin rounds → ZMod modulus) → ℝ) :
    environment → (Fin (0 + rounds) → ZMod modulus) → ℝ :=
  fun environmentValue point => central environmentValue (zeroAddPointEquiv rounds modulus point)

def zeroAddFactors {rounds modulus : ℕ} {environment : Type*}
    (factors : CutFactorSystem rounds environment modulus) :
    CutFactorSystem (0 + rounds) environment modulus :=
  fun coordinate environmentValue point =>
    factors (zeroAddCoordinateEquiv rounds coordinate) environmentValue
      (zeroAddPointEquiv rounds modulus point)

lemma zeroAddFactors_abs_le_one {rounds modulus : ℕ} {environment : Type*}
    {factors : CutFactorSystem rounds environment modulus}
    (hBound : ∀ coordinate environmentValue point,
      |factors coordinate environmentValue point| ≤ 1) :
    ∀ coordinate environmentValue point,
      |zeroAddFactors factors coordinate environmentValue point| ≤ 1 := by
  intro coordinate environmentValue point
  exact hBound (zeroAddCoordinateEquiv rounds coordinate) environmentValue
    (zeroAddPointEquiv rounds modulus point)

lemma zeroAddFactors_independent {rounds modulus : ℕ} {environment : Type*}
    {factors : CutFactorSystem rounds environment modulus}
    (hIndependent : CoordinateIndependent factors) :
    CoordinateIndependent (zeroAddFactors factors) := by
  intro coordinate environmentValue first second hEqual
  apply hIndependent (zeroAddCoordinateEquiv rounds coordinate) environmentValue
  intro index hIndex
  change first ((zeroAddCoordinateEquiv rounds).symm index) =
    second ((zeroAddCoordinateEquiv rounds).symm index)
  apply hEqual
  intro hCoordinate
  apply hIndex
  rw [← hCoordinate]
  exact (zeroAddCoordinateEquiv rounds).apply_symm_apply index

lemma cutConfigurationAverage_zeroAdd
    {rounds modulus : ℕ} [NeZero modulus] (hModulus : 0 < modulus)
    {environment : Type*} [Fintype environment]
    (hEnvironment : 0 < Fintype.card environment)
    (central : environment → (Fin rounds → ZMod modulus) → ℝ)
    (factors : CutFactorSystem rounds environment modulus) :
    cutConfigurationAverage hModulus hEnvironment
        (zeroAddCentral central) (zeroAddFactors factors) =
      cutConfigurationAverage hModulus hEnvironment central factors := by
  let pointEquiv := zeroAddPointEquiv rounds modulus
  let stateEquiv :
      (environment × (Fin (0 + rounds) → ZMod modulus)) ≃
        (environment × (Fin rounds → ZMod modulus)) :=
    (Equiv.refl environment).prodCongr pointEquiv
  let hZeroState : 0 < Fintype.card
      (environment × (Fin (0 + rounds) → ZMod modulus)) := by
    rw [Fintype.card_prod]
    exact Nat.mul_pos hEnvironment Fintype.card_pos
  let hState : 0 < Fintype.card
      (environment × (Fin rounds → ZMod modulus)) := by
    rw [Fintype.card_prod]
    exact Nat.mul_pos hEnvironment Fintype.card_pos
  change typeAverage hZeroState (fun state =>
      zeroAddCentral central state.1 state.2 *
        ∏ coordinate, zeroAddFactors factors coordinate state.1 state.2) =
    typeAverage hState (fun state =>
      central state.1 state.2 * ∏ coordinate, factors coordinate state.1 state.2)
  have hReindex := typeAverage_equiv hZeroState hState stateEquiv
    (fun state => central state.1 state.2 *
      ∏ coordinate, factors coordinate state.1 state.2)
  rw [show (fun state : environment × (Fin (0 + rounds) → ZMod modulus) =>
        zeroAddCentral central state.1 state.2 *
          ∏ coordinate, zeroAddFactors factors coordinate state.1 state.2) =
      (fun state => central (stateEquiv state).1 (stateEquiv state).2 *
        ∏ coordinate, factors coordinate (stateEquiv state).1 (stateEquiv state).2) by
    funext state
    apply congrArg₂ (· * ·)
    · rfl
    · exact Fintype.prod_equiv (zeroAddCoordinateEquiv rounds)
        (fun coordinate => zeroAddFactors factors coordinate state.1 state.2)
        (fun coordinate => factors coordinate (stateEquiv state).1 (stateEquiv state).2)
        (fun coordinate => rfl)]
  exact hReindex

lemma zeroAddPointEquiv_prependSelectedCubePoint
    {rounds modulus : ℕ} (cube : Fin rounds → CoordinatePair modulus)
    (selection : Fin rounds → Fin 2) :
    zeroAddPointEquiv rounds modulus
        (prependSelectedCubePoint (remaining := 0) rounds cube selection
          (fun index => Fin.elim0 index)) =
      selectedCubePoint cube selection := by
  rw [prependSelectedCubePoint_zero_eq_selectedCubePoint]
  funext coordinate
  rfl

theorem generalizedConvolution_correlation_eq_cutConfigurationAverage
    {rank modulus : ℕ} [NeZero modulus] (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) (factors : CutFactorFamily rank modulus) :
    zmodAverage hModulus (fun value =>
        (majorant value - 1) * generalizedConvolution hModulus factors value) =
      cutConfigurationAverage hModulus (by simp : 0 < Fintype.card PUnit)
        (convolutionCentral majorant) (convolutionFactors factors) := by
  let fiberIntegrand : ZMod modulus → (Fin rank → ZMod modulus) → ℝ :=
    fun value free => (majorant value - 1) *
      ∏ coordinate : Fin (rank + 1),
        factors coordinate (deletePoint coordinate (sumFiberPoint value free))
  let pointIntegrand : (Fin (rank + 1) → ZMod modulus) → ℝ :=
    fun point => (majorant (∑ coordinate, point coordinate) - 1) *
      ∏ coordinate : Fin (rank + 1),
        factors coordinate (deletePoint coordinate point)
  let hValue : 0 < Fintype.card (ZMod modulus) := Fintype.card_pos
  let hFree : 0 < Fintype.card (Fin rank → ZMod modulus) := Fintype.card_pos
  have hFiberPoint :
      configurationAverage hModulus pointIntegrand =
        configurationAverage hModulus (fun point =>
          fiberIntegrand ((sumFiberEquiv rank modulus).symm point).1
            ((sumFiberEquiv rank modulus).symm point).2) := by
    apply congrArg (configurationAverage hModulus)
    funext point
    have hReconstruct := (sumFiberEquiv rank modulus).apply_symm_apply point
    change sumFiberPoint
      ((sumFiberEquiv rank modulus).symm point).1
      ((sumFiberEquiv rank modulus).symm point).2 = point at hReconstruct
    have hReconstruct' :
        sumFiberPoint (∑ coordinate, point coordinate)
          ((sumFiberEquiv rank modulus).symm point).2 = point := by
      simpa only [sumFiberEquiv_symm_fst] using hReconstruct
    simp only [pointIntegrand, fiberIntegrand, sumFiberEquiv_symm_fst]
    rw [hReconstruct']
  have hFubini :
      configurationAverage hModulus (fun point =>
          fiberIntegrand ((sumFiberEquiv rank modulus).symm point).1
            ((sumFiberEquiv rank modulus).symm point).2) =
        typeAverage hValue (fun value =>
          typeAverage hFree (fun free => fiberIntegrand value free)) := by
    exact configurationAverage_fubini hModulus hValue hFree
      (sumFiberEquiv rank modulus).symm fiberIntegrand
  have hCut :
      cutConfigurationAverage hModulus (by simp : 0 < Fintype.card PUnit)
          (convolutionCentral majorant) (convolutionFactors factors) =
        configurationAverage hModulus pointIntegrand := by
    let hUnit : 0 < Fintype.card PUnit := by simp
    let hPoint : 0 < Fintype.card (Fin (rank + 1) → ZMod modulus) := Fintype.card_pos
    let hState : 0 < Fintype.card
        (PUnit × (Fin (rank + 1) → ZMod modulus)) := by
      rw [Fintype.card_prod]
      exact Nat.mul_pos hUnit hPoint
    change typeAverage hState (fun state :
        PUnit × (Fin (rank + 1) → ZMod modulus) =>
      convolutionCentral majorant state.1 state.2 *
        ∏ coordinate, convolutionFactors factors coordinate state.1 state.2) = _
    calc
      typeAverage hState (fun state :
          PUnit × (Fin (rank + 1) → ZMod modulus) =>
        convolutionCentral majorant state.1 state.2 *
          ∏ coordinate, convolutionFactors factors coordinate state.1 state.2) =
          typeAverage hUnit (fun unitValue => typeAverage hPoint (fun point =>
            convolutionCentral majorant unitValue point *
              ∏ coordinate, convolutionFactors factors coordinate unitValue point)) := by
        exact typeAverage_product hUnit hPoint
          (fun unitValue point => convolutionCentral majorant unitValue point *
            ∏ coordinate, convolutionFactors factors coordinate unitValue point)
      _ = typeAverage hUnit
            (fun _unit : PUnit => configurationAverage hModulus pointIntegrand) := by
        apply congrArg (typeAverage hUnit)
        funext unitValue
        rfl
      _ = configurationAverage hModulus pointIntegrand :=
        typeAverage_const hUnit (configurationAverage hModulus pointIntegrand)
  calc
    zmodAverage hModulus (fun value =>
        (majorant value - 1) * generalizedConvolution hModulus factors value) =
        typeAverage hValue (fun value =>
          typeAverage hFree (fun free => fiberIntegrand value free)) := by
      change typeAverage hValue (fun value =>
        (majorant value - 1) * typeAverage hFree (fun free =>
          ∏ coordinate : Fin (rank + 1),
            factors coordinate (deletePoint coordinate (sumFiberPoint value free)))) = _
      apply congrArg (typeAverage hValue)
      funext value
      rw [← typeAverage_smul]
    _ = configurationAverage hModulus pointIntegrand := (hFiberPoint.trans hFubini).symm
    _ = cutConfigurationAverage hModulus (by simp : 0 < Fintype.card PUnit)
          (convolutionCentral majorant) (convolutionFactors factors) := hCut.symm

theorem generalizedConvolution_correlation_pow_le
    {rank modulus : ℕ} [Fact modulus.Prime]
    (hLengthModulus : rank + 2 < modulus)
    {error : ℝ} (hError : 0 ≤ error) {majorant : ZMod modulus → ℝ}
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget (rank + 2))
      error modulus (Fact.out : modulus.Prime).pos majorant)
    {factors : CutFactorFamily rank modulus} (hFactors : factors ∈ cutFactorBox rank modulus) :
    |zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
        (majorant value - 1) * generalizedConvolution
          (Fact.out : modulus.Prime).pos factors value)| ^ (2 ^ (rank + 1)) ≤
      (centeredBoxExpansionCount (rank + 2) : ℝ) * error := by
  let hModulus : 0 < modulus := (Fact.out : modulus.Prime).pos
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  let hUnit : 0 < Fintype.card PUnit.{1} := by simp
  let naturalCentral : PUnit.{1} → (Fin (rank + 1) → ZMod modulus) → ℝ :=
    convolutionCentral (rank := rank) majorant
  let naturalFactors : CutFactorSystem (rank + 1) PUnit.{1} modulus :=
    convolutionFactors factors
  let central : PUnit.{1} → (Fin (0 + (rank + 1)) → ZMod modulus) → ℝ :=
    zeroAddCentral naturalCentral
  let cutFactors : CutFactorSystem (0 + (rank + 1)) PUnit.{1} modulus :=
    zeroAddFactors naturalFactors
  let correlation := zmodAverage hModulus (fun value =>
    (majorant value - 1) * generalizedConvolution hModulus factors value)
  have hCorrelation :
      correlation = cutConfigurationAverage hModulus hUnit central cutFactors := by
    dsimp only [correlation]
    have hIdentity := generalizedConvolution_correlation_eq_cutConfigurationAverage
      hModulus majorant factors
    have hReindex := cutConfigurationAverage_zeroAdd hModulus hUnit
      naturalCentral naturalFactors
    exact hIdentity.trans hReindex.symm
  have hBound : ∀ coordinate environmentValue point,
      |cutFactors coordinate environmentValue point| ≤ 1 := by
    exact zeroAddFactors_abs_le_one (convolutionFactors_abs_le_one hFactors)
  have hIndependent : CoordinateIndependent cutFactors := by
    exact zeroAddFactors_independent (convolutionFactors_independent factors)
  have hIterate := cutConfigurationAverage_cauchy_iterate
    (remaining := 0) (rounds := rank + 1) hModulus hUnit central cutFactors
      hBound hIndependent
  let terminalAverage := cutConfigurationAverage hModulus
    (iterationEnvironment_card_pos hUnit)
    (iteratedCentral (rank + 1) central) (iteratedFactors (rank + 1) cutFactors)
  have hIterate' : correlation ^ (2 ^ (rank + 1)) ≤ terminalAverage := by
    rw [hCorrelation]
    exact hIterate
  have hTerminal :
      terminalAverage =
        typeAverage Fintype.card_pos
          (fun cube : Fin (rank + 1) → CoordinatePair modulus =>
            ∏ selection : Fin (rank + 1) → Fin 2,
              (majorant (∑ coordinate,
                pairValue (cube coordinate) (selection coordinate)) - 1)) := by
    dsimp only [terminalAverage]
    rw [cutConfigurationAverage_zero]
    rw [typeAverage_iterationEnvironment_punit]
    apply congrArg (typeAverage Fintype.card_pos)
    funext cube
    rw [iteratedCentral_terminal_product_zero]
    apply Fintype.prod_congr
    intro selection
    change majorant (∑ coordinate,
        zeroAddPointEquiv (rank + 1) modulus
          (prependSelectedCubePoint (remaining := 0) (rank + 1) cube selection
            (fun index => Fin.elim0 index)) coordinate) - 1 = _
    rw [zeroAddPointEquiv_prependSelectedCubePoint]
    rfl
  have hAPCube := terminalCube_configurationAverage_eq_fixedOmission
    (rounds := rank + 1) (modulus := modulus) (by omega) majorant
  have hCentered := fixedOmission_centered_configurationAverage_abs_le
    (length := rank + 2) (modulus := modulus) (by omega) hLengthModulus
      hError hLinearForms (Fin.last (rank + 1))
  have hTerminalBound : terminalAverage ≤
      (centeredBoxExpansionCount (rank + 2) : ℝ) * error := by
    rw [hTerminal, hAPCube]
    exact (le_abs_self _).trans hCentered
  have hEven : Even (2 ^ (rank + 1)) := by
    rw [pow_succ]
    exact even_two.mul_left _
  change |correlation| ^ (2 ^ (rank + 1)) ≤ _
  rw [hEven.pow_abs]
  exact hIterate'.trans hTerminalBound

end Submission.CutConvolutionCorrelation
