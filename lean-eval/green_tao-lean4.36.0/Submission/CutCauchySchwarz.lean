import Submission.APLinearFormsCenteredBox

noncomputable section

open scoped BigOperators

namespace Submission.CutCauchySchwarz

open Submission.FiniteAverage

abbrev CutFactorSystem (dimension : ℕ) (environment : Type*) (modulus : ℕ) :=
  Fin dimension → environment → (Fin dimension → ZMod modulus) → ℝ

def CoordinateIndependent {dimension modulus : ℕ} {environment : Type*}
    (factors : CutFactorSystem dimension environment modulus) : Prop :=
  ∀ coordinate environment first second,
    (∀ index, index ≠ coordinate → first index = second index) →
      factors coordinate environment first = factors coordinate environment second

noncomputable def cutConfigurationAverage {dimension modulus : ℕ} [NeZero modulus]
    (hModulus : 0 < modulus) {environment : Type*} [Fintype environment]
    (hEnvironment : 0 < Fintype.card environment)
    (central : environment → (Fin dimension → ZMod modulus) → ℝ)
    (factors : CutFactorSystem dimension environment modulus) : ℝ :=
  typeAverage (by
    rw [Fintype.card_prod]
    exact Nat.mul_pos hEnvironment Fintype.card_pos)
    (fun state : environment × (Fin dimension → ZMod modulus) =>
      central state.1 state.2 * ∏ coordinate, factors coordinate state.1 state.2)

def splitHeadEquiv {dimension modulus : ℕ} {environment : Type*} :
    (environment × (Fin (dimension + 1) → ZMod modulus)) ≃
      (environment × (Fin dimension → ZMod modulus)) × ZMod modulus :=
  ((Equiv.refl environment).prodCongr
    (Fin.consEquiv (fun _ : Fin (dimension + 1) => ZMod modulus)).symm).trans {
      toFun := fun state => ((state.1, state.2.2), state.2.1)
      invFun := fun state => (state.1.1, (state.2, state.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def reassociateHeadPairEquiv {dimension modulus : ℕ} {environment : Type*} :
    ((environment × (Fin dimension → ZMod modulus)) ×
        (ZMod modulus × ZMod modulus)) ≃
      ((environment × (ZMod modulus × ZMod modulus)) ×
        (Fin dimension → ZMod modulus)) :=
  ((Equiv.prodAssoc environment (Fin dimension → ZMod modulus)
      (ZMod modulus × ZMod modulus)).trans
    ((Equiv.refl environment).prodCongr
      (Equiv.prodComm (Fin dimension → ZMod modulus)
        (ZMod modulus × ZMod modulus)))).trans
    (Equiv.prodAssoc environment (ZMod modulus × ZMod modulus)
      (Fin dimension → ZMod modulus)).symm

def headFactor {dimension modulus : ℕ} {environment : Type*}
    (factors : CutFactorSystem (dimension + 1) environment modulus)
    (environmentValue : environment) (tail : Fin dimension → ZMod modulus) : ℝ :=
  factors 0 environmentValue (Fin.cons 0 tail)

def headBody {dimension modulus : ℕ} {environment : Type*}
    (central : environment → (Fin (dimension + 1) → ZMod modulus) → ℝ)
    (factors : CutFactorSystem (dimension + 1) environment modulus)
    (environmentValue : environment) (tail : Fin dimension → ZMod modulus)
    (head : ZMod modulus) : ℝ :=
  central environmentValue (Fin.cons head tail) *
    ∏ coordinate : Fin dimension,
      factors coordinate.succ environmentValue (Fin.cons head tail)

def duplicatedCentral {dimension modulus : ℕ} {environment : Type*}
    (central : environment → (Fin (dimension + 1) → ZMod modulus) → ℝ) :
    (environment × (ZMod modulus × ZMod modulus)) →
      (Fin dimension → ZMod modulus) → ℝ :=
  fun state tail =>
    central state.1 (Fin.cons state.2.1 tail) *
      central state.1 (Fin.cons state.2.2 tail)

def duplicatedFactors {dimension modulus : ℕ} {environment : Type*}
    (factors : CutFactorSystem (dimension + 1) environment modulus) :
    CutFactorSystem dimension (environment × (ZMod modulus × ZMod modulus)) modulus :=
  fun coordinate state tail =>
    factors coordinate.succ state.1 (Fin.cons state.2.1 tail) *
      factors coordinate.succ state.1 (Fin.cons state.2.2 tail)

lemma finCons_eq_except_zero {dimension modulus : ℕ}
    (first second : ZMod modulus) (tail : Fin dimension → ZMod modulus) :
    ∀ index, index ≠ 0 →
      (Fin.cons first tail : Fin (dimension + 1) → ZMod modulus) index =
        (Fin.cons second tail : Fin (dimension + 1) → ZMod modulus) index := by
  intro index
  refine Fin.cases ?_ (fun tailIndex _ => ?_) index
  · intro hIndex
    exact (hIndex rfl).elim
  · rfl

lemma finCons_eq_except_succ {dimension modulus : ℕ}
    (head : ZMod modulus) {coordinate : Fin dimension}
    {first second : Fin dimension → ZMod modulus}
    (hEqual : ∀ index, index ≠ coordinate → first index = second index) :
    ∀ index, index ≠ coordinate.succ →
      (Fin.cons head first : Fin (dimension + 1) → ZMod modulus) index =
        (Fin.cons head second : Fin (dimension + 1) → ZMod modulus) index := by
  intro index
  refine Fin.cases (fun _ => rfl) (fun tailIndex hIndex => ?_) index
  apply hEqual tailIndex
  intro equality
  subst tailIndex
  exact hIndex rfl

lemma cutConfigurationAverage_succ {dimension modulus : ℕ}
    [NeZero modulus] (hModulus : 0 < modulus)
    {environment : Type*} [Fintype environment]
    (hEnvironment : 0 < Fintype.card environment)
    (central : environment → (Fin (dimension + 1) → ZMod modulus) → ℝ)
    (factors : CutFactorSystem (dimension + 1) environment modulus)
    (hIndependent : CoordinateIndependent factors) :
    cutConfigurationAverage hModulus hEnvironment central factors =
      typeAverage (by
        rw [Fintype.card_prod]
        exact Nat.mul_pos hEnvironment Fintype.card_pos)
        (fun state : environment × (Fin dimension → ZMod modulus) =>
          headFactor factors state.1 state.2 *
            typeAverage Fintype.card_pos
              (headBody central factors state.1 state.2)) := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  let hFull : 0 < Fintype.card
      (environment × (Fin (dimension + 1) → ZMod modulus)) := by
    rw [Fintype.card_prod]
    exact Nat.mul_pos hEnvironment Fintype.card_pos
  let hOuter : 0 < Fintype.card
      (environment × (Fin dimension → ZMod modulus)) := by
    rw [Fintype.card_prod]
    exact Nat.mul_pos hEnvironment Fintype.card_pos
  let hSplit : 0 < Fintype.card
      ((environment × (Fin dimension → ZMod modulus)) × ZMod modulus) := by
    rw [Fintype.card_prod]
    exact Nat.mul_pos hOuter Fintype.card_pos
  let integrand : environment × (Fin (dimension + 1) → ZMod modulus) → ℝ :=
    fun state => central state.1 state.2 *
      ∏ coordinate, factors coordinate state.1 state.2
  let splitIntegrand :
      (environment × (Fin dimension → ZMod modulus)) × ZMod modulus → ℝ :=
    fun state => headFactor factors state.1.1 state.1.2 *
      headBody central factors state.1.1 state.1.2 state.2
  have hPointwise : ∀ state,
      integrand ((splitHeadEquiv (dimension := dimension)
        (modulus := modulus) (environment := environment)).symm state) =
        splitIntegrand state := by
    rintro ⟨⟨environmentValue, tail⟩, head⟩
    change central environmentValue (Fin.cons head tail) *
        ∏ coordinate, factors coordinate environmentValue (Fin.cons head tail) =
      factors 0 environmentValue (Fin.cons 0 tail) *
        (central environmentValue (Fin.cons head tail) *
          ∏ coordinate : Fin dimension,
            factors coordinate.succ environmentValue (Fin.cons head tail))
    rw [Fin.prod_univ_succ]
    have hHead := hIndependent 0 environmentValue (Fin.cons head tail) (Fin.cons 0 tail)
      (finCons_eq_except_zero head 0 tail)
    rw [hHead]
    ring
  calc
    cutConfigurationAverage hModulus hEnvironment central factors =
        typeAverage hFull integrand := by
      simp only [cutConfigurationAverage, integrand]
    _ = typeAverage hSplit splitIntegrand := by
      rw [← typeAverage_equiv hFull hSplit
        (splitHeadEquiv (dimension := dimension) (modulus := modulus)
          (environment := environment)) splitIntegrand]
      apply congrArg (typeAverage hFull)
      funext state
      simpa using hPointwise
        ((splitHeadEquiv (dimension := dimension) (modulus := modulus)
          (environment := environment)) state)
    _ = typeAverage hOuter (fun state =>
          headFactor factors state.1 state.2 *
            typeAverage Fintype.card_pos
              (headBody central factors state.1 state.2)) := by
      exact typeAverage_product hOuter Fintype.card_pos
        (fun state head => headFactor factors state.1 state.2 *
          headBody central factors state.1 state.2 head)
        |>.trans (by
          apply congrArg (typeAverage hOuter)
          funext state
          rw [← typeAverage_smul])

lemma duplicatedFactors_abs_le_one {dimension modulus : ℕ} {environment : Type*}
    {factors : CutFactorSystem (dimension + 1) environment modulus}
    (hBound : ∀ coordinate environmentValue point,
      |factors coordinate environmentValue point| ≤ 1) :
    ∀ coordinate environmentValue point,
      |duplicatedFactors factors coordinate environmentValue point| ≤ 1 := by
  intro coordinate environmentValue point
  rw [duplicatedFactors, abs_mul]
  exact mul_le_one₀ (hBound coordinate.succ environmentValue.1 _) (abs_nonneg _)
    (hBound coordinate.succ environmentValue.1 _)

lemma duplicatedFactors_independent {dimension modulus : ℕ} {environment : Type*}
    {factors : CutFactorSystem (dimension + 1) environment modulus}
    (hIndependent : CoordinateIndependent factors) :
    CoordinateIndependent (duplicatedFactors factors) := by
  intro coordinate environmentValue first second hEqual
  simp only [duplicatedFactors]
  apply congrArg₂ (· * ·)
  · apply hIndependent coordinate.succ environmentValue.1
    exact finCons_eq_except_succ environmentValue.2.1 hEqual
  · apply hIndependent coordinate.succ environmentValue.1
    exact finCons_eq_except_succ environmentValue.2.2 hEqual

theorem cutConfigurationAverage_cauchy_succ {dimension modulus : ℕ}
    [NeZero modulus] (hModulus : 0 < modulus)
    {environment : Type*} [Fintype environment]
    (hEnvironment : 0 < Fintype.card environment)
    (central : environment → (Fin (dimension + 1) → ZMod modulus) → ℝ)
    (factors : CutFactorSystem (dimension + 1) environment modulus)
    (hBound : ∀ coordinate environmentValue point,
      |factors coordinate environmentValue point| ≤ 1)
    (hIndependent : CoordinateIndependent factors) :
    cutConfigurationAverage hModulus hEnvironment central factors ^ 2 ≤
      cutConfigurationAverage hModulus (by
        rw [Fintype.card_prod, Fintype.card_prod]
        exact Nat.mul_pos hEnvironment (Nat.mul_pos Fintype.card_pos Fintype.card_pos))
        (duplicatedCentral central) (duplicatedFactors factors) := by
  let hOuter : 0 < Fintype.card
      (environment × (Fin dimension → ZMod modulus)) := by
    rw [Fintype.card_prod]
    exact Nat.mul_pos hEnvironment Fintype.card_pos
  rw [cutConfigurationAverage_succ hModulus hEnvironment central factors hIndependent]
  have hCauchy := typeAverage_weighted_fiber_cauchy hOuter Fintype.card_pos
    (fun _state : environment × (Fin dimension → ZMod modulus) => 1)
    (fun state => headFactor factors state.1 state.2)
    (fun state => headBody central factors state.1 state.2)
    (fun _ => zero_le_one)
    (fun state => by
      simpa only [headFactor] using hBound 0 state.1 (Fin.cons 0 state.2))
  simp only [typeAverage_const, one_mul] at hCauchy
  apply hCauchy.trans_eq
  let hPair : 0 < Fintype.card (ZMod modulus × ZMod modulus) := by
    rw [Fintype.card_prod]
    exact Nat.mul_pos Fintype.card_pos Fintype.card_pos
  let hCauchyState : 0 < Fintype.card
      ((environment × (Fin dimension → ZMod modulus)) ×
        (ZMod modulus × ZMod modulus)) := by
    rw [Fintype.card_prod]
    exact Nat.mul_pos hOuter hPair
  let hDuplicatedEnvironment : 0 < Fintype.card
      (environment × (ZMod modulus × ZMod modulus)) := by
    rw [Fintype.card_prod]
    exact Nat.mul_pos hEnvironment hPair
  let hDuplicatedState : 0 < Fintype.card
      ((environment × (ZMod modulus × ZMod modulus)) ×
        (Fin dimension → ZMod modulus)) := by
    rw [Fintype.card_prod]
    exact Nat.mul_pos hDuplicatedEnvironment Fintype.card_pos
  let cauchyIntegrand :
      ((environment × (Fin dimension → ZMod modulus)) ×
        (ZMod modulus × ZMod modulus)) → ℝ := fun state =>
    headBody central factors state.1.1 state.1.2 state.2.1 *
      headBody central factors state.1.1 state.1.2 state.2.2
  have hCauchyAverage :
      typeAverage hOuter (fun state =>
        typeAverage hPair (fun pair =>
          headBody central factors state.1 state.2 pair.1 *
            headBody central factors state.1 state.2 pair.2)) =
        typeAverage hCauchyState cauchyIntegrand := by
    exact (typeAverage_product hOuter hPair
      (fun state pair => headBody central factors state.1 state.2 pair.1 *
        headBody central factors state.1 state.2 pair.2)).symm
  rw [hCauchyAverage]
  change typeAverage hCauchyState cauchyIntegrand =
    typeAverage hDuplicatedState (fun state =>
      duplicatedCentral central state.1 state.2 *
        ∏ coordinate, duplicatedFactors factors coordinate state.1 state.2)
  rw [← typeAverage_equiv hCauchyState hDuplicatedState
    (reassociateHeadPairEquiv (dimension := dimension) (modulus := modulus)
      (environment := environment))]
  apply congrArg (typeAverage hCauchyState)
  funext state
  rcases state with ⟨⟨environmentValue, tail⟩, pair⟩
  change (central environmentValue (Fin.cons pair.1 tail) *
      ∏ coordinate : Fin dimension,
        factors coordinate.succ environmentValue (Fin.cons pair.1 tail)) *
      (central environmentValue (Fin.cons pair.2 tail) *
        ∏ coordinate : Fin dimension,
          factors coordinate.succ environmentValue (Fin.cons pair.2 tail)) =
    (central environmentValue (Fin.cons pair.1 tail) *
      central environmentValue (Fin.cons pair.2 tail)) *
      ∏ coordinate : Fin dimension,
        (factors coordinate.succ environmentValue (Fin.cons pair.1 tail) *
          factors coordinate.succ environmentValue (Fin.cons pair.2 tail))
  rw [Finset.prod_mul_distrib]
  ring

end Submission.CutCauchySchwarz
