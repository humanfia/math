import Submission.DualProductExpansion

open scoped BigOperators

namespace Submission.CubeCS

open Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.Pseudorandom
open Submission.Transference
open Submission.DualProductExpansion

abbrev Factor {length terms : ℕ} (coordinates : Fin terms → Fin length) :=
  MixedDualFactorIndex length terms coordinates

def factorCount {length terms : ℕ} (coordinates : Fin terms → Fin length) : ℕ :=
  Fintype.card (Factor coordinates)

noncomputable def factorSchedule {length terms : ℕ}
    (coordinates : Fin terms → Fin length) :
    Fin (factorCount coordinates) ≃ Factor coordinates :=
  (Fintype.equivFin (Factor coordinates)).symm

def directionCoefficient {length terms : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : Factor coordinates)
    (item : MixedDualFamilyIndex length terms coordinates) : ℤ :=
  (mixedDualForm coordinates item).coefficient selected.1.succ -
    apOffsetInt (coordinates selected.1) selected.2 *
      (mixedDualForm coordinates item).coefficient 0

@[simp] lemma directionCoefficient_none {length terms : ℕ}
    (coordinates : Fin terms → Fin length) (selected : Factor coordinates) :
    directionCoefficient coordinates selected none =
      -apOffsetInt (coordinates selected.1) selected.2 := by
  simp [directionCoefficient, mixedDualForm]

@[simp] lemma directionCoefficient_self {length terms : ℕ}
    (coordinates : Fin terms → Fin length) (selected : Factor coordinates) :
    directionCoefficient coordinates selected (some selected) = 0 := by
  simp [directionCoefficient, mixedDualForm]

noncomputable def cubeForm {length terms rounds : ℕ}
    (coordinates : Fin terms → Fin length)
    (hRounds : rounds ≤ factorCount coordinates)
    (item : MixedDualFamilyIndex length terms coordinates)
    (address : Fin rounds → Bool) : AffineForm ((terms + 1) + rounds) where
  constant := 0
  coefficient := Fin.addCases (mixedDualForm coordinates item).coefficient fun round =>
    if address round then
      directionCoefficient coordinates
        (factorSchedule coordinates (Fin.castLE hRounds round)) item
    else 0

@[simp] lemma cubeForm_constant {length terms rounds : ℕ}
    (coordinates : Fin terms → Fin length)
    (hRounds : rounds ≤ factorCount coordinates)
    (item : MixedDualFamilyIndex length terms coordinates)
    (address : Fin rounds → Bool) :
    (cubeForm coordinates hRounds item address).constant = 0 :=
  rfl

@[simp] lemma cubeForm_base_coefficient {length terms rounds : ℕ}
    (coordinates : Fin terms → Fin length)
    (hRounds : rounds ≤ factorCount coordinates)
    (item : MixedDualFamilyIndex length terms coordinates)
    (address : Fin rounds → Bool) (index : Fin (terms + 1)) :
    (cubeForm coordinates hRounds item address).coefficient
        (Fin.castAdd rounds index) =
      (mixedDualForm coordinates item).coefficient index := by
  simp [cubeForm]

@[simp] lemma cubeForm_shift_coefficient {length terms rounds : ℕ}
    (coordinates : Fin terms → Fin length)
    (hRounds : rounds ≤ factorCount coordinates)
    (item : MixedDualFamilyIndex length terms coordinates)
    (address : Fin rounds → Bool) (round : Fin rounds) :
    (cubeForm coordinates hRounds item address).coefficient
        (Fin.natAdd (terms + 1) round) =
      if address round then
        directionCoefficient coordinates
          (factorSchedule coordinates (Fin.castLE hRounds round)) item
      else 0 := by
  simp [cubeForm]

def oldPoint {terms rounds modulus : ℕ}
    (point : Fin ((terms + 1) + rounds) → ZMod modulus) :
    Fin (terms + 1) → ZMod modulus :=
  fun index => point (Fin.castAdd rounds index)

def shiftPoint {terms rounds modulus : ℕ}
    (point : Fin ((terms + 1) + rounds) → ZMod modulus) :
    Fin rounds → ZMod modulus :=
  fun round => point (Fin.natAdd (terms + 1) round)

lemma cubeForm_evalMod {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hRounds : rounds ≤ factorCount coordinates)
    (item : MixedDualFamilyIndex length terms coordinates)
    (address : Fin rounds → Bool)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus) :
    (cubeForm coordinates hRounds item address).evalMod point =
      (mixedDualForm coordinates item).evalMod (oldPoint point) +
        ∑ round : Fin rounds,
          if address round then
            directionCoefficient coordinates
                (factorSchedule coordinates (Fin.castLE hRounds round)) item *
              shiftPoint point round
          else 0 := by
  simp only [AffineForm.evalMod, cubeForm_constant, Int.cast_zero, zero_add,
    Fin.sum_univ_add, cubeForm_base_coefficient, cubeForm_shift_coefficient,
    oldPoint, shiftPoint]
  rw [show (mixedDualForm coordinates item).constant = 0 by
    cases item <;> rfl]
  simp only [Int.cast_zero, zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro round _
  split <;> simp_all

def extendAddress {rounds : ℕ} (side : Bool) (address : Fin rounds → Bool) :
    Fin (rounds + 1) → Bool :=
  Fin.lastCases side address

def restrictAddress {rounds : ℕ} (address : Fin (rounds + 1) → Bool) :
    Fin rounds → Bool :=
  fun round => address round.castSucc

@[simp] lemma extendAddress_castSucc {rounds : ℕ} (side : Bool)
    (address : Fin rounds → Bool) (round : Fin rounds) :
    extendAddress side address round.castSucc = address round := by
  simp [extendAddress]

@[simp] lemma extendAddress_last {rounds : ℕ} (side : Bool)
    (address : Fin rounds → Bool) :
    extendAddress side address (Fin.last rounds) = side := by
  simp [extendAddress]

@[simp] lemma restrictAddress_extendAddress {rounds : ℕ} (side : Bool)
    (address : Fin rounds → Bool) :
    restrictAddress (extendAddress side address) = address := by
  funext round
  simp [restrictAddress]

lemma extendAddress_restrictAddress {rounds : ℕ}
    (address : Fin (rounds + 1) → Bool) :
    extendAddress (address (Fin.last rounds)) (restrictAddress address) = address := by
  funext round
  refine Fin.lastCases ?_ (fun oldRound => ?_) round
  · simp
  · simp [restrictAddress]

def addressSuccEquiv (rounds : ℕ) :
    Bool × (Fin rounds → Bool) ≃ (Fin (rounds + 1) → Bool) where
  toFun pair := extendAddress pair.1 pair.2
  invFun address := (address (Fin.last rounds), restrictAddress address)
  left_inv pair := by
    rcases pair with ⟨side, address⟩
    simp
  right_inv := extendAddress_restrictAddress

def oldWeightAddressEquiv {rounds : ℕ} (round : Fin rounds) :
    {address : Fin (rounds + 1) → Bool // address round.castSucc = false} ≃
      Bool × {address : Fin rounds → Bool // address round = false} where
  toFun address :=
    (address.1 (Fin.last rounds), ⟨restrictAddress address.1, by
      simpa [restrictAddress] using address.2⟩)
  invFun pair :=
    ⟨extendAddress pair.1 pair.2.1, by simpa using pair.2.2⟩
  left_inv address := by
    apply Subtype.ext
    exact extendAddress_restrictAddress address.1
  right_inv pair := by
    rcases pair with ⟨side, address⟩
    apply Prod.ext
    · simp
    · apply Subtype.ext
      simp

def newWeightAddressEquiv (rounds : ℕ) :
    {address : Fin (rounds + 1) → Bool // address (Fin.last rounds) = false} ≃
      (Fin rounds → Bool) where
  toFun address := restrictAddress address.1
  invFun address := ⟨extendAddress false address, by simp⟩
  left_inv address := by
    apply Subtype.ext
    have hLast : address.1 (Fin.last rounds) = false := address.2
    simpa [hLast] using extendAddress_restrictAddress address.1
  right_inv address := by
    simp

lemma addressProduct_succ {rounds : ℕ} {monoid : Type*} [CommMonoid monoid]
    (function : (Fin (rounds + 1) → Bool) → monoid) :
    (∏ address, function address) =
      (∏ address : Fin rounds → Bool, function (extendAddress false address)) *
        ∏ address : Fin rounds → Bool, function (extendAddress true address) := by
  rw [← Fintype.prod_equiv (addressSuccEquiv rounds)
    (fun pair : Bool × (Fin rounds → Bool) => function ((addressSuccEquiv rounds) pair))
    function (fun _ => rfl)]
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  rw [mul_comm]
  rfl

def appendPoint {arity modulus : ℕ} (point : Fin arity → ZMod modulus)
    (last : ZMod modulus) : Fin (arity + 1) → ZMod modulus :=
  Fin.lastCases last point

@[simp] lemma appendPoint_castSucc {arity modulus : ℕ}
    (point : Fin arity → ZMod modulus) (last : ZMod modulus) (index : Fin arity) :
    appendPoint point last index.castSucc = point index := by
  simp [appendPoint]

@[simp] lemma appendPoint_last {arity modulus : ℕ}
    (point : Fin arity → ZMod modulus) (last : ZMod modulus) :
    appendPoint point last (Fin.last arity) = last := by
  simp [appendPoint]

def fiberTranslate {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length) (selected : Factor coordinates)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) : Fin ((terms + 1) + rounds) → ZMod modulus :=
  Function.update
    (Function.update point (Fin.castAdd rounds (0 : Fin (terms + 1)))
      (point (Fin.castAdd rounds (0 : Fin (terms + 1))) -
        apOffset (coordinates selected.1) selected.2 * shift))
    (Fin.castAdd rounds selected.1.succ)
    (point (Fin.castAdd rounds selected.1.succ) + shift)

def nextPoint {terms rounds modulus : ℕ}
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) :
    Fin ((terms + 1) + (rounds + 1)) → ZMod modulus :=
  Fin.addCases (oldPoint point) (Fin.lastCases shift (shiftPoint point))

def previousPoint {terms rounds modulus : ℕ}
    (point : Fin ((terms + 1) + (rounds + 1)) → ZMod modulus) :
    Fin ((terms + 1) + rounds) → ZMod modulus :=
  Fin.addCases
    (fun index => point (Fin.castAdd (rounds + 1) index))
    (fun round => point (Fin.natAdd (terms + 1) round.castSucc))

def lastShift {terms rounds modulus : ℕ}
    (point : Fin ((terms + 1) + (rounds + 1)) → ZMod modulus) : ZMod modulus :=
  point (Fin.natAdd (terms + 1) (Fin.last rounds))

@[simp] lemma nextPoint_base {terms rounds modulus : ℕ}
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) (index : Fin (terms + 1)) :
    nextPoint point shift (Fin.castAdd (rounds + 1) index) =
      point (Fin.castAdd rounds index) := by
  simp [nextPoint, oldPoint]

@[simp] lemma nextPoint_old_shift {terms rounds modulus : ℕ}
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) (round : Fin rounds) :
    nextPoint point shift
        (Fin.natAdd (terms + 1) round.castSucc) =
      point (Fin.natAdd (terms + 1) round) := by
  simp [nextPoint, shiftPoint]

@[simp] lemma nextPoint_last_shift {terms rounds modulus : ℕ}
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) :
    nextPoint point shift
        (Fin.natAdd (terms + 1) (Fin.last rounds)) = shift := by
  simp only [nextPoint, Fin.addCases_right, Fin.lastCases_last]

@[simp] lemma previousPoint_nextPoint {terms rounds modulus : ℕ}
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) :
    previousPoint (nextPoint point shift) = point := by
  funext index
  refine Fin.addCases (motive := fun index =>
    previousPoint (nextPoint point shift) index = point index)
    (fun base => ?_) (fun round => ?_) index
  · simp [previousPoint]
  · simp [previousPoint]

@[simp] lemma lastShift_nextPoint {terms rounds modulus : ℕ}
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) :
    lastShift (nextPoint point shift) = shift := by
  exact nextPoint_last_shift point shift

@[simp] lemma nextPoint_previousPoint {terms rounds modulus : ℕ}
    (point : Fin ((terms + 1) + (rounds + 1)) → ZMod modulus) :
    nextPoint (previousPoint point) (lastShift point) = point := by
  funext index
  refine Fin.addCases (motive := fun index =>
    nextPoint (previousPoint point) (lastShift point) index = point index)
    (fun base => ?_) (fun round => ?_) index
  · simp [previousPoint]
  · refine Fin.lastCases ?_ (fun oldRound => ?_) round
    · exact nextPoint_last_shift (previousPoint point) (lastShift point)
    · simp [previousPoint]

def nextPointEquiv {terms rounds modulus : ℕ} :
    ((Fin ((terms + 1) + rounds) → ZMod modulus) × ZMod modulus) ≃
      (Fin ((terms + 1) + (rounds + 1)) → ZMod modulus) where
  toFun pair := nextPoint pair.1 pair.2
  invFun point := (previousPoint point, lastShift point)
  left_inv pair := by
    rcases pair with ⟨point, shift⟩
    simp
  right_inv := nextPoint_previousPoint

noncomputable def selectedAt {length terms rounds : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates) : Factor coordinates :=
  factorSchedule coordinates ⟨rounds, by omega⟩

lemma directionCoefficient_ne_zero_of_ne {length terms modulus : ℕ}
    (hLengthModulus : length < modulus)
    (coordinates : Fin terms → Fin length)
    (selected other : Factor coordinates) (hOther : other ≠ selected) :
    (directionCoefficient coordinates selected (some other) : ZMod modulus) ≠ 0 := by
  rcases selected with ⟨selectedTerm, selectedIndex⟩
  rcases other with ⟨otherTerm, otherIndex⟩
  by_cases hTerm : otherTerm = selectedTerm
  · subst otherTerm
    have hIndex : (otherIndex : Fin length) ≠ selectedIndex := by
      intro hEqual
      apply hOther
      cases Subtype.ext hEqual
      rfl
    have hOffset := apOffset_injective hLengthModulus (coordinates selectedTerm)
    intro hZero
    apply hIndex
    apply hOffset
    have hZero' :
        (apOffset (modulus := modulus) (coordinates selectedTerm) otherIndex) -
            apOffset (coordinates selectedTerm) selectedIndex = 0 := by
      simpa [directionCoefficient, mixedDualForm, apOffset] using hZero
    exact sub_eq_zero.mp hZero'
  · intro hZero
    have hSelectedNonzero := apOffset_ne_zero hLengthModulus selectedIndex.property
    apply hSelectedNonzero
    have hNegative :
        -(apOffset (modulus := modulus) (coordinates selectedTerm) selectedIndex) = 0 := by
      simpa [directionCoefficient, mixedDualForm, hTerm, Ne.symm hTerm, apOffset] using hZero
    exact neg_eq_zero.mp hNegative

@[simp] lemma fiberTranslate_anchor {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length) (selected : Factor coordinates)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) :
    fiberTranslate coordinates selected point shift
        (Fin.castAdd rounds (0 : Fin (terms + 1))) =
      point (Fin.castAdd rounds (0 : Fin (terms + 1))) -
        apOffset (coordinates selected.1) selected.2 * shift := by
  have hDifferent :
      Fin.castAdd rounds (0 : Fin (terms + 1)) ≠
        Fin.castAdd rounds selected.1.succ := by
    intro hEqual
    have := congrArg Fin.val hEqual
    simp at this
  simp [fiberTranslate, hDifferent]

@[simp] lemma fiberTranslate_selected {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length) (selected : Factor coordinates)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) :
    fiberTranslate coordinates selected point shift
        (Fin.castAdd rounds selected.1.succ) =
      point (Fin.castAdd rounds selected.1.succ) + shift := by
  simp [fiberTranslate]

lemma fiberTranslate_other {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length) (selected : Factor coordinates)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) (term : Fin terms) (hTerm : term ≠ selected.1) :
    fiberTranslate coordinates selected point shift (Fin.castAdd rounds term.succ) =
      point (Fin.castAdd rounds term.succ) := by
  have hSelected :
      Fin.castAdd rounds term.succ ≠ Fin.castAdd rounds selected.1.succ := by
    intro hEqual
    apply hTerm
    have hValue := congrArg Fin.val hEqual
    simp only [Fin.val_castAdd, Fin.val_succ] at hValue
    exact Fin.ext (Nat.succ.inj hValue)
  have hAnchor : Fin.castAdd rounds term.succ ≠
      (0 : Fin ((terms + 1) + rounds)) := by
    intro hEqual
    have hValue := congrArg Fin.val hEqual
    simp at hValue
  simp [fiberTranslate, hSelected, hAnchor]

@[simp] lemma fiberTranslate_shift {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length) (selected : Factor coordinates)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) (round : Fin rounds) :
    fiberTranslate coordinates selected point shift
        (Fin.natAdd (terms + 1) round) =
      point (Fin.natAdd (terms + 1) round) := by
  have hSelected :
      Fin.natAdd (terms + 1) round ≠ Fin.castAdd rounds selected.1.succ := by
    intro hEqual
    have hValue := congrArg Fin.val hEqual
    simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_succ] at hValue
    omega
  have hAnchor : Fin.natAdd (terms + 1) round ≠
      Fin.castAdd rounds (0 : Fin (terms + 1)) := by
    intro hEqual
    have hValue := congrArg Fin.val hEqual
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hValue
    omega
  simp [fiberTranslate, hSelected, hAnchor]

lemma mixedDualForm_evalMod_fiberTranslate {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length) (selected : Factor coordinates)
    (item : MixedDualFamilyIndex length terms coordinates)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) :
    (mixedDualForm coordinates item).evalMod
        (oldPoint (fiberTranslate coordinates selected point shift)) =
      (mixedDualForm coordinates item).evalMod (oldPoint point) +
        directionCoefficient coordinates selected item * shift := by
  cases item with
  | none =>
      simp [mixedDualForm, AffineForm.evalMod, Fin.sum_univ_succ, oldPoint,
        directionCoefficient, apOffset]
      ring
  | some other =>
      rcases selected with ⟨selectedTerm, selectedIndex⟩
      rcases other with ⟨otherTerm, otherIndex⟩
      by_cases hTerm : otherTerm = selectedTerm
      · subst otherTerm
        simp [AffineForm.evalMod, Fin.sum_univ_succ, oldPoint,
          directionCoefficient, mixedDualForm, apOffset]
        rw [fiberTranslate_selected coordinates
          ⟨selectedTerm, selectedIndex⟩ point shift]
        ring
      · simp [AffineForm.evalMod, Fin.sum_univ_succ, oldPoint,
          directionCoefficient, mixedDualForm, hTerm, Ne.symm hTerm, apOffset]
        rw [fiberTranslate_other coordinates
          ⟨selectedTerm, selectedIndex⟩ point shift otherTerm hTerm]
        ring

lemma scheduled_castSucc {length terms rounds : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates) (round : Fin rounds) :
    factorSchedule coordinates (Fin.castLE hNext round.castSucc) =
      factorSchedule coordinates
        (Fin.castLE (show rounds ≤ factorCount coordinates by omega) round) := by
  apply congrArg (factorSchedule coordinates)
  apply Fin.ext
  rfl

lemma scheduled_last {length terms rounds : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates) :
    factorSchedule coordinates (Fin.castLE hNext (Fin.last rounds)) =
      selectedAt coordinates hNext := by
  apply congrArg (factorSchedule coordinates)
  apply Fin.ext
  rfl

lemma oldPoint_nextPoint {terms rounds modulus : ℕ}
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) :
    oldPoint (nextPoint point shift) = oldPoint point := by
  funext index
  simp [oldPoint]

lemma shiftPoint_nextPoint_castSucc {terms rounds modulus : ℕ}
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) (round : Fin rounds) :
    shiftPoint (nextPoint point shift) round.castSucc = shiftPoint point round := by
  simp [shiftPoint]

lemma shiftPoint_nextPoint_last {terms rounds modulus : ℕ}
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) :
    shiftPoint (nextPoint point shift) (Fin.last rounds) = shift := by
  exact nextPoint_last_shift point shift

lemma cubeForm_evalMod_next_false {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (item : MixedDualFamilyIndex length terms coordinates)
    (address : Fin rounds → Bool)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) :
    (cubeForm coordinates hNext item (extendAddress false address)).evalMod
        (nextPoint point shift) =
      (cubeForm coordinates (show rounds ≤ factorCount coordinates by omega)
        item address).evalMod point := by
  rw [cubeForm_evalMod, cubeForm_evalMod, oldPoint_nextPoint]
  rw [Fin.sum_univ_castSucc]
  simp only [extendAddress_castSucc, extendAddress_last, Bool.false_eq_true,
    ↓reduceIte, add_zero]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro round _
  rw [scheduled_castSucc]
  simp only [shiftPoint_nextPoint_castSucc]

lemma cubeForm_evalMod_next_true {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (item : MixedDualFamilyIndex length terms coordinates)
    (address : Fin rounds → Bool)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) :
    (cubeForm coordinates hNext item (extendAddress true address)).evalMod
        (nextPoint point shift) =
      (cubeForm coordinates (show rounds ≤ factorCount coordinates by omega)
        item address).evalMod
          (fiberTranslate coordinates (selectedAt coordinates hNext) point shift) := by
  rw [cubeForm_evalMod, cubeForm_evalMod, oldPoint_nextPoint,
    mixedDualForm_evalMod_fiberTranslate]
  rw [Fin.sum_univ_castSucc]
  simp only [extendAddress_castSucc, extendAddress_last, ↓reduceIte,
    shiftPoint_nextPoint_last, scheduled_last]
  have hShift (round : Fin rounds) :
      shiftPoint
          (fiberTranslate coordinates (selectedAt coordinates hNext) point shift) round =
        shiftPoint point round := by
    exact fiberTranslate_shift coordinates (selectedAt coordinates hNext) point shift round
  simp_rw [hShift, scheduled_castSucc, shiftPoint_nextPoint_castSucc]
  ring

def selectedCoordinate {length terms rounds : ℕ}
    {coordinates : Fin terms → Fin length} (selected : Factor coordinates) :
    Fin ((terms + 1) + rounds) :=
  Fin.castAdd rounds selected.1.succ

noncomputable def recenterPointEquiv {length terms rounds modulus : ℕ}
    {coordinates : Fin terms → Fin length} (selected : Factor coordinates) :
    (Fin ((terms + 1) + rounds) → ZMod modulus) ≃
      (Fin ((terms + 1) + rounds) → ZMod modulus) where
  toFun point := Function.update point (Fin.castAdd rounds (0 : Fin (terms + 1)))
    (point (Fin.castAdd rounds (0 : Fin (terms + 1))) +
      apOffset (coordinates selected.1) selected.2 * point (selectedCoordinate selected))
  invFun point := Function.update point (Fin.castAdd rounds (0 : Fin (terms + 1)))
    (point (Fin.castAdd rounds (0 : Fin (terms + 1))) -
      apOffset (coordinates selected.1) selected.2 * point (selectedCoordinate selected))
  left_inv point := by
    funext index
    by_cases hAnchor : index = Fin.castAdd rounds (0 : Fin (terms + 1))
    · subst index
      have hDifferent :
          Fin.castAdd rounds (0 : Fin (terms + 1)) ≠ selectedCoordinate selected := by
        intro hEqual
        have hValue := congrArg Fin.val hEqual
        simp [selectedCoordinate] at hValue
      simp [hDifferent, Ne.symm hDifferent]
    · by_cases hSelected : index = selectedCoordinate selected
      · subst index
        have hDifferent :
            selectedCoordinate selected ≠ Fin.castAdd rounds (0 : Fin (terms + 1)) := by
          intro hEqual
          have hValue := congrArg Fin.val hEqual
          simp [selectedCoordinate] at hValue
        simp [hDifferent]
      · simp [hAnchor, hSelected]
  right_inv point := by
    funext index
    by_cases hAnchor : index = Fin.castAdd rounds (0 : Fin (terms + 1))
    · subst index
      have hDifferent :
          Fin.castAdd rounds (0 : Fin (terms + 1)) ≠ selectedCoordinate selected := by
        intro hEqual
        have hValue := congrArg Fin.val hEqual
        simp [selectedCoordinate] at hValue
      simp [hDifferent, Ne.symm hDifferent]
    · by_cases hSelected : index = selectedCoordinate selected
      · subst index
        have hDifferent :
            selectedCoordinate selected ≠ Fin.castAdd rounds (0 : Fin (terms + 1)) := by
          intro hEqual
          have hValue := congrArg Fin.val hEqual
          simp [selectedCoordinate] at hValue
        simp [hDifferent]
      · simp [hAnchor, hSelected]

abbrev CenterIndex {length terms rounds : ℕ}
    {coordinates : Fin terms → Fin length} (selected : Factor coordinates) :=
  {index : Fin ((terms + 1) + rounds) // index ≠ selectedCoordinate selected}

noncomputable def fiberPointEquiv {length terms rounds modulus : ℕ}
    {coordinates : Fin terms → Fin length} (selected : Factor coordinates) :
    (Fin ((terms + 1) + rounds) → ZMod modulus) ≃
      (CenterIndex (rounds := rounds) selected → ZMod modulus) × ZMod modulus :=
  (recenterPointEquiv (modulus := modulus) selected).trans <|
    (Equiv.funSplitAt (selectedCoordinate selected) (ZMod modulus)).trans (Equiv.prodComm _ _)

lemma recenterPointEquiv_fiberTranslate_other {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length) (selected : Factor coordinates)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) (index : Fin ((terms + 1) + rounds))
    (hSelected : index ≠ selectedCoordinate selected) :
    recenterPointEquiv selected (fiberTranslate coordinates selected point shift) index =
      recenterPointEquiv selected point index := by
  by_cases hAnchor : index = Fin.castAdd rounds (0 : Fin (terms + 1))
  · subst index
    simp [recenterPointEquiv, selectedCoordinate]
    ring
  · have hSelected' : index ≠ Fin.castAdd rounds selected.1.succ := by
      simpa [selectedCoordinate] using hSelected
    simp [recenterPointEquiv, fiberTranslate, hAnchor, hSelected']

lemma fiberPointEquiv_fiberTranslate {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length) (selected : Factor coordinates)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) :
    fiberPointEquiv selected (fiberTranslate coordinates selected point shift) =
      ((fiberPointEquiv selected point).1, (fiberPointEquiv selected point).2 + shift) := by
  apply Prod.ext
  · funext index
    exact recenterPointEquiv_fiberTranslate_other coordinates selected point shift
      index.1 index.2
  · change
      recenterPointEquiv selected (fiberTranslate coordinates selected point shift)
          (selectedCoordinate selected) =
        recenterPointEquiv selected point (selectedCoordinate selected) + shift
    simp [recenterPointEquiv, selectedCoordinate]

lemma fiberPointEquiv_symm_pair {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length) (selected : Factor coordinates)
    (center : CenterIndex (rounds := rounds) selected → ZMod modulus)
    (first second : ZMod modulus) :
    (fiberPointEquiv selected).symm (center, second) =
      fiberTranslate coordinates selected
        ((fiberPointEquiv selected).symm (center, first)) (second - first) := by
  apply (fiberPointEquiv selected).injective
  rw [fiberPointEquiv_fiberTranslate]
  simp

def fiberShearEquiv (modulus : ℕ) :
    ZMod modulus × ZMod modulus ≃ ZMod modulus × ZMod modulus where
  toFun pair := (pair.1, pair.1 + pair.2)
  invFun pair := (pair.1, pair.2 - pair.1)
  left_inv pair := by
    rcases pair with ⟨first, shift⟩
    simp
  right_inv pair := by
    rcases pair with ⟨first, second⟩
    simp

noncomputable def nextFiberPairEquiv {length terms rounds modulus : ℕ}
    {coordinates : Fin terms → Fin length} (selected : Factor coordinates) :
    (Fin ((terms + 1) + (rounds + 1)) → ZMod modulus) ≃
      (CenterIndex (rounds := rounds) selected → ZMod modulus) ×
        (ZMod modulus × ZMod modulus) :=
  (nextPointEquiv (terms := terms) (rounds := rounds) (modulus := modulus)).symm |>.trans
    (Equiv.prodCongr (fiberPointEquiv selected) (Equiv.refl _)) |>.trans
      (Equiv.prodAssoc _ _ _) |>.trans
        (Equiv.prodCongr (Equiv.refl _) (fiberShearEquiv modulus))

@[simp] lemma recenterPointEquiv_apply_anchor {length terms rounds modulus : ℕ}
    {coordinates : Fin terms → Fin length} (selected : Factor coordinates)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus) :
    recenterPointEquiv selected point (Fin.castAdd rounds (0 : Fin (terms + 1))) =
      point (Fin.castAdd rounds (0 : Fin (terms + 1))) +
        apOffset (coordinates selected.1) selected.2 * point (selectedCoordinate selected) := by
  simp [recenterPointEquiv]

@[simp] lemma recenterPointEquiv_apply_selected {length terms rounds modulus : ℕ}
    {coordinates : Fin terms → Fin length} (selected : Factor coordinates)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus) :
    recenterPointEquiv selected point (selectedCoordinate selected) =
      point (selectedCoordinate selected) := by
  have hDifferent : selectedCoordinate selected ≠
      Fin.castAdd rounds (0 : Fin (terms + 1)) := by
    intro hEqual
    have hValue := congrArg Fin.val hEqual
    simp [selectedCoordinate] at hValue
  simp [recenterPointEquiv, hDifferent]

lemma recenterPointEquiv_apply_other {length terms rounds modulus : ℕ}
    {coordinates : Fin terms → Fin length} (selected : Factor coordinates)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (index : Fin ((terms + 1) + rounds))
    (hAnchor : index ≠ Fin.castAdd rounds (0 : Fin (terms + 1))) :
    recenterPointEquiv selected point index = point index := by
  simp [recenterPointEquiv, hAnchor]

lemma mixedDualForm_selected_recenter {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length) (selected : Factor coordinates)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus) :
    (mixedDualForm coordinates (some selected)).evalMod (oldPoint point) =
      recenterPointEquiv selected point (Fin.castAdd rounds (0 : Fin (terms + 1))) := by
  simp [mixedDualForm, AffineForm.evalMod, Fin.sum_univ_succ, oldPoint,
    recenterPointEquiv, selectedCoordinate, apOffset]

lemma cubeForm_selected_recenter {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (address : Fin rounds → Bool)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus) :
    (cubeForm coordinates (show rounds ≤ factorCount coordinates by omega)
        (some (selectedAt coordinates hNext)) address).evalMod point =
      recenterPointEquiv (selectedAt coordinates hNext) point
          (Fin.castAdd rounds (0 : Fin (terms + 1))) +
        ∑ round : Fin rounds,
          if address round then
            directionCoefficient coordinates
                (factorSchedule coordinates
                  (Fin.castLE (show rounds ≤ factorCount coordinates by omega) round))
                (some (selectedAt coordinates hNext)) * shiftPoint point round
          else 0 := by
  rw [cubeForm_evalMod, mixedDualForm_selected_recenter]

abbrev WeightIndex (rounds : ℕ) :=
  (round : Fin rounds) × {address : Fin rounds → Bool // address round = false}

noncomputable def cubePure {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hRounds : rounds ≤ factorCount coordinates)
    (central majorant : ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus) : ℝ :=
  (∏ address : Fin rounds → Bool,
      central ((cubeForm coordinates hRounds none address).evalMod point)) *
    ∏ index : WeightIndex rounds,
      (majorant ((cubeForm coordinates hRounds
        (some (factorSchedule coordinates (Fin.castLE hRounds index.1)))
        index.2.1).evalMod point) + 1)

noncomputable def cubeCentralProduct {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hRounds : rounds ≤ factorCount coordinates)
    (central : ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus) : ℝ :=
  ∏ address : Fin rounds → Bool,
    central ((cubeForm coordinates hRounds none address).evalMod point)

noncomputable def cubeWeightProduct {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hRounds : rounds ≤ factorCount coordinates)
    (majorant : ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus) : ℝ :=
  ∏ index : WeightIndex rounds,
    (majorant ((cubeForm coordinates hRounds
      (some (factorSchedule coordinates (Fin.castLE hRounds index.1)))
      index.2.1).evalMod point) + 1)

lemma cubePure_eq_products {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hRounds : rounds ≤ factorCount coordinates)
    (central majorant : ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus) :
    cubePure coordinates hRounds central majorant point =
      cubeCentralProduct coordinates hRounds central point *
        cubeWeightProduct coordinates hRounds majorant point :=
  rfl

noncomputable def remainingFactor {length terms rounds : ℕ}
    (coordinates : Fin terms → Fin length)
    (hRounds : rounds ≤ factorCount coordinates)
    (index : Fin (factorCount coordinates - rounds)) : Factor coordinates :=
  factorSchedule coordinates <|
    Fin.cast (Nat.add_sub_of_le hRounds)
      (Fin.natAdd rounds index)

noncomputable def cubeActive {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hRounds : rounds ≤ factorCount coordinates)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus) : ℝ :=
  ∏ remaining : Fin (factorCount coordinates - rounds),
    ∏ address : Fin rounds → Bool,
      functions (remainingFactor coordinates hRounds remaining).1
        (remainingFactor coordinates hRounds remaining).2
        ((cubeForm coordinates hRounds
          (some (remainingFactor coordinates hRounds remaining)) address).evalMod point)

noncomputable def cubeConfiguration {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hRounds : rounds ≤ factorCount coordinates)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central majorant : ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus) : ℝ :=
  cubePure coordinates hRounds central majorant point *
    cubeActive coordinates hRounds functions point

lemma remainingFactor_zero {length terms rounds : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates) :
    remainingFactor coordinates (show rounds ≤ factorCount coordinates by omega)
        (⟨0, by omega⟩ : Fin (factorCount coordinates - rounds)) =
      selectedAt coordinates hNext := by
  unfold remainingFactor selectedAt
  apply congrArg (factorSchedule coordinates)
  apply Fin.ext
  simp [remainingFactor, selectedAt]

lemma remainingFactor_succ {length terms rounds : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (index : Fin (factorCount coordinates - (rounds + 1))) :
    remainingFactor coordinates (show rounds ≤ factorCount coordinates by omega)
        ⟨index.val + 1, by omega⟩ =
      remainingFactor coordinates hNext index := by
  unfold remainingFactor
  apply congrArg (factorSchedule coordinates)
  apply Fin.ext
  simp [remainingFactor]
  omega

lemma cubeForm_evalMod_zero {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (item : MixedDualFamilyIndex length terms coordinates)
    (point : Fin ((terms + 1) + 0) → ZMod modulus) :
    (cubeForm coordinates (Nat.zero_le _) item default).evalMod point =
      (mixedDualForm coordinates item).evalMod (oldPoint point) := by
  simpa using cubeForm_evalMod coordinates (Nat.zero_le _) item default point

lemma cubeForm_evalMod_zero_point {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (item : MixedDualFamilyIndex length terms coordinates)
    (point : Fin ((terms + 1) + 0) → ZMod modulus) :
    (cubeForm coordinates (Nat.zero_le _) item default).evalMod point =
      (mixedDualForm coordinates item).evalMod point := by
  rw [cubeForm_evalMod_zero]
  rfl

lemma remainingFactor_round_zero {length terms : ℕ}
    (coordinates : Fin terms → Fin length)
    (index : Fin (factorCount coordinates)) :
    remainingFactor coordinates (Nat.zero_le _) index = factorSchedule coordinates index := by
  unfold remainingFactor
  apply congrArg (factorSchedule coordinates)
  apply Fin.ext
  simp [remainingFactor]

lemma directionCoefficient_natAbs_le {length terms : ℕ}
    (hLength : 2 ≤ length) (coordinates : Fin terms → Fin length)
    (selected : Factor coordinates)
    (item : MixedDualFamilyIndex length terms coordinates) :
    (directionCoefficient coordinates selected item).natAbs ≤ 2 * length := by
  have hForm := mixedDualForm_coefficientsBounded hLength coordinates item
  calc
    (directionCoefficient coordinates selected item).natAbs ≤
        ((mixedDualForm coordinates item).coefficient selected.1.succ).natAbs +
          (apOffsetInt (coordinates selected.1) selected.2 *
            (mixedDualForm coordinates item).coefficient 0).natAbs :=
      Int.natAbs_sub_le _ _
    _ ≤ length + length := by
      apply Nat.add_le_add (hForm.2 selected.1.succ)
      rw [Int.natAbs_mul]
      have hOffset := (apOffsetInt_natAbs_lt
        (coordinates selected.1) selected.2).le
      simpa [mixedDualForm] using hOffset
    _ = 2 * length := by omega

lemma cubeForm_coefficientsBounded {length terms rounds : ℕ}
    (hLength : 2 ≤ length) (coordinates : Fin terms → Fin length)
    (hRounds : rounds ≤ factorCount coordinates)
    (item : MixedDualFamilyIndex length terms coordinates)
    (address : Fin rounds → Bool) :
    AffineForm.CoefficientsBounded (2 * length)
      (cubeForm coordinates hRounds item address) := by
  constructor
  · simp
  · intro index
    refine Fin.addCases (motive := fun index =>
      ((cubeForm coordinates hRounds item address).coefficient index).natAbs ≤
        2 * length) (fun base => ?_) (fun round => ?_) index
    · rw [cubeForm_base_coefficient]
      exact (mixedDualForm_coefficientsBounded hLength coordinates item).2 base |>.trans (by omega)
    · rw [cubeForm_shift_coefficient]
      split
      · exact directionCoefficient_natAbs_le hLength coordinates _ item
      · simp

@[simp] lemma cubeForm_anchor_coefficient {length terms rounds : ℕ}
    (coordinates : Fin terms → Fin length)
    (hRounds : rounds ≤ factorCount coordinates)
    (item : MixedDualFamilyIndex length terms coordinates)
    (address : Fin rounds → Bool) :
    (cubeForm coordinates hRounds item address).coefficient
        (Fin.castAdd rounds (0 : Fin (terms + 1))) = 1 := by
  simp [mixedDualForm, cubeForm]

@[simp] lemma cubeForm_none_term_coefficient {length terms rounds : ℕ}
    (coordinates : Fin terms → Fin length)
    (hRounds : rounds ≤ factorCount coordinates)
    (address : Fin rounds → Bool) (term : Fin terms) :
    (cubeForm coordinates hRounds none address).coefficient
        (Fin.castAdd rounds term.succ) = 0 := by
  simp [mixedDualForm, cubeForm]

@[simp] lemma cubeForm_some_term_coefficient {length terms rounds : ℕ}
    (coordinates : Fin terms → Fin length)
    (hRounds : rounds ≤ factorCount coordinates)
    (address : Fin rounds → Bool) (factor : Factor coordinates)
    (term : Fin terms) :
    (cubeForm coordinates hRounds (some factor) address).coefficient
        (Fin.castAdd rounds term.succ) =
      if term = factor.1 then apOffsetInt (coordinates factor.1) factor.2 else 0 := by
  simp [mixedDualForm, cubeForm]

abbrev PureIndex {length terms : ℕ} (coordinates : Fin terms → Fin length) :=
  (Fin (factorCount coordinates) → Bool) ⊕ WeightIndex (factorCount coordinates)

noncomputable def pureForm {length terms : ℕ}
    (coordinates : Fin terms → Fin length) (index : PureIndex coordinates) :
    AffineForm ((terms + 1) + factorCount coordinates) :=
  match index with
  | Sum.inl address => cubeForm coordinates le_rfl none address
  | Sum.inr weight => cubeForm coordinates le_rfl
      (some (factorSchedule coordinates weight.1)) weight.2.1

lemma pureForm_coefficientsBounded {length terms : ℕ}
    (hLength : 2 ≤ length) (coordinates : Fin terms → Fin length)
    (index : PureIndex coordinates) :
    AffineForm.CoefficientsBounded (2 * length) (pureForm coordinates index) := by
  cases index with
  | inl address => exact cubeForm_coefficientsBounded hLength coordinates le_rfl none address
  | inr weight =>
      exact cubeForm_coefficientsBounded hLength coordinates le_rfl
        (some (factorSchedule coordinates weight.1)) weight.2.1

@[simp] lemma pureForm_anchor_coefficient {length terms : ℕ}
    (coordinates : Fin terms → Fin length) (index : PureIndex coordinates) :
    (pureForm coordinates index).coefficient
        (Fin.castAdd (factorCount coordinates) (0 : Fin (terms + 1))) = 1 := by
  cases index <;> simp [pureForm]
  all_goals simp [mixedDualForm]

@[simp] lemma pureForm_central_shift_coefficient {length terms : ℕ}
    (coordinates : Fin terms → Fin length)
    (address : Fin (factorCount coordinates) → Bool)
    (round : Fin (factorCount coordinates)) :
    (pureForm coordinates (Sum.inl address)).coefficient (Fin.natAdd (terms + 1) round) =
      if address round then
        directionCoefficient coordinates (factorSchedule coordinates round) none else 0 := by
  simp [pureForm, cubeForm]

@[simp] lemma pureForm_weight_shift_coefficient {length terms : ℕ}
    (coordinates : Fin terms → Fin length)
    (weight : WeightIndex (factorCount coordinates))
    (round : Fin (factorCount coordinates)) :
    (pureForm coordinates (Sum.inr weight)).coefficient (Fin.natAdd (terms + 1) round) =
      if weight.2.1 round then
        directionCoefficient coordinates (factorSchedule coordinates round)
          (some (factorSchedule coordinates weight.1)) else 0 := by
  simp [pureForm, cubeForm]

@[simp] lemma pureForm_central_term_coefficient {length terms : ℕ}
    (coordinates : Fin terms → Fin length)
    (address : Fin (factorCount coordinates) → Bool) (term : Fin terms) :
    (pureForm coordinates (Sum.inl address)).coefficient
        (Fin.castAdd (factorCount coordinates) term.succ) = 0 := by
  simp [pureForm, cubeForm, mixedDualForm]

@[simp] lemma pureForm_weight_term_coefficient {length terms : ℕ}
    (coordinates : Fin terms → Fin length)
    (weight : WeightIndex (factorCount coordinates)) (term : Fin terms) :
    (pureForm coordinates (Sum.inr weight)).coefficient
        (Fin.castAdd (factorCount coordinates) term.succ) =
      if term = (factorSchedule coordinates weight.1).1 then
        apOffsetInt (coordinates (factorSchedule coordinates weight.1).1)
          (factorSchedule coordinates weight.1).2 else 0 := by
  simp [pureForm, cubeForm, mixedDualForm]

lemma proportional_pureForms_coefficients_eq {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length) (first second : PureIndex coordinates)
    (hProportional : AffineForm.LinearPartsProportionalMod (N := modulus)
      (pureForm coordinates first) (pureForm coordinates second)) :
    ∀ coordinate,
      ((pureForm coordinates first).coefficient coordinate : ZMod modulus) =
        (pureForm coordinates second).coefficient coordinate := by
  intro coordinate
  have h := hProportional
    (Fin.castAdd (factorCount coordinates) (0 : Fin (terms + 1))) coordinate
  simpa using h.symm

lemma pureForm_central_address_eq {length terms modulus : ℕ}
    (hLengthModulus : length < modulus)
    (coordinates : Fin terms → Fin length)
    (first second : Fin (factorCount coordinates) → Bool)
    (hCoefficients : ∀ coordinate,
      ((pureForm coordinates (Sum.inl first)).coefficient coordinate : ZMod modulus) =
        (pureForm coordinates (Sum.inl second)).coefficient coordinate) :
    first = second := by
  funext round
  let selected := factorSchedule coordinates round
  have hOffset :
      ((-apOffsetInt (coordinates selected.1) selected.2 : ℤ) : ZMod modulus) ≠ 0 := by
    simpa [apOffset] using
      neg_ne_zero.mpr (apOffset_ne_zero hLengthModulus selected.2.property)
  have h := hCoefficients
    (Fin.natAdd (terms + 1) round)
  simp only [pureForm_central_shift_coefficient] at h
  cases hFirst : first round <;> cases hSecond : second round
  · rfl
  · exfalso
    apply hOffset
    simpa [hFirst, hSecond, selected] using h.symm
  · exfalso
    apply hOffset
    simpa [hFirst, hSecond, selected] using h
  · rfl

lemma pureForm_central_ne_weight {length terms modulus : ℕ}
    (hLengthModulus : length < modulus)
    (coordinates : Fin terms → Fin length)
    (central : Fin (factorCount coordinates) → Bool)
    (weight : WeightIndex (factorCount coordinates)) :
    ¬AffineForm.LinearPartsProportionalMod (N := modulus)
      (pureForm coordinates (Sum.inl central))
      (pureForm coordinates (Sum.inr weight)) := by
  intro hProportional
  have hCoefficients := proportional_pureForms_coefficients_eq coordinates _ _ hProportional
  let factor := factorSchedule coordinates weight.1
  have h := hCoefficients
    (Fin.castAdd (factorCount coordinates) factor.1.succ)
  have hNonzero := apOffset_ne_zero (modulus := modulus)
    hLengthModulus factor.2.property
  rw [pureForm_central_term_coefficient, pureForm_weight_term_coefficient] at h
  simp [factor] at h
  exact hNonzero (by simpa [apOffset] using h.symm)

lemma pureForm_weight_address_eq {length terms modulus : ℕ}
    (hLengthModulus : length < modulus)
    (coordinates : Fin terms → Fin length)
    (round : Fin (factorCount coordinates))
    (first second : {address : Fin (factorCount coordinates) → Bool //
      address round = false})
    (hCoefficients : ∀ coordinate,
      ((pureForm coordinates (Sum.inr ⟨round, first⟩)).coefficient coordinate :
          ZMod modulus) =
        (pureForm coordinates (Sum.inr ⟨round, second⟩)).coefficient coordinate) :
    first = second := by
  apply Subtype.ext
  funext otherRound
  by_cases hRound : otherRound = round
  · subst otherRound
    rw [first.property, second.property]
  · let selected := factorSchedule coordinates otherRound
    let factor := factorSchedule coordinates round
    have hFactor : factor ≠ selected := by
      intro hEqual
      apply hRound
      exact (factorSchedule coordinates).injective hEqual.symm
    have hNonzero := directionCoefficient_ne_zero_of_ne
      hLengthModulus coordinates selected factor hFactor
    have h := hCoefficients (Fin.natAdd (terms + 1) otherRound)
    simp only [pureForm_weight_shift_coefficient] at h
    cases hFirst : first.1 otherRound <;> cases hSecond : second.1 otherRound
    · rfl
    · exfalso
      apply hNonzero
      simpa [hFirst, hSecond, selected, factor] using h.symm
    · exfalso
      apply hNonzero
      simpa [hFirst, hSecond, selected, factor] using h
    · rfl

lemma pureForm_weights_round_eq {length terms modulus : ℕ}
    (hLengthModulus : length < modulus)
    (coordinates : Fin terms → Fin length)
    (first second : WeightIndex (factorCount coordinates))
    (hCoefficients : ∀ coordinate,
      ((pureForm coordinates (Sum.inr first)).coefficient coordinate : ZMod modulus) =
        (pureForm coordinates (Sum.inr second)).coefficient coordinate) :
    first.1 = second.1 := by
  generalize hFirstFactor : factorSchedule coordinates first.1 = firstFactor
  generalize hSecondFactor : factorSchedule coordinates second.1 = secondFactor
  rcases firstFactor with ⟨firstTerm, firstIndex⟩
  rcases secondFactor with ⟨secondTerm, secondIndex⟩
  by_cases hTerm : firstTerm = secondTerm
  · subst secondTerm
    have h := hCoefficients
      (Fin.castAdd (factorCount coordinates) firstTerm.succ)
    rw [pureForm_weight_term_coefficient, pureForm_weight_term_coefficient] at h
    rw [hFirstFactor, hSecondFactor] at h
    simp at h
    have hOffsets : apOffset (modulus := modulus)
        (coordinates firstTerm) firstIndex =
      apOffset (coordinates firstTerm) secondIndex := by
      simpa [apOffset] using h
    have hIndex := apOffset_injective hLengthModulus
      (coordinates firstTerm) hOffsets
    apply (factorSchedule coordinates).injective
    rw [hFirstFactor, hSecondFactor]
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hIndex))
  · have h := hCoefficients
      (Fin.castAdd (factorCount coordinates) firstTerm.succ)
    rw [pureForm_weight_term_coefficient, pureForm_weight_term_coefficient] at h
    rw [hFirstFactor, hSecondFactor] at h
    simp [hTerm] at h
    have hNonzero := apOffset_ne_zero (modulus := modulus)
      hLengthModulus firstIndex.property
    exfalso
    apply hNonzero
    simpa [apOffset] using h

lemma pureForm_injective_mod {length terms modulus : ℕ}
    (hLengthModulus : length < modulus)
    (coordinates : Fin terms → Fin length)
    (first second : PureIndex coordinates)
    (hCoefficients : ∀ coordinate,
      ((pureForm coordinates first).coefficient coordinate : ZMod modulus) =
        (pureForm coordinates second).coefficient coordinate) :
    first = second := by
  cases first with
  | inl firstAddress =>
      cases second with
      | inl secondAddress =>
          exact congrArg Sum.inl
            (pureForm_central_address_eq hLengthModulus coordinates
              firstAddress secondAddress hCoefficients)
      | inr secondWeight =>
          exact False.elim <| pureForm_central_ne_weight hLengthModulus coordinates
            firstAddress secondWeight <| by
              intro left right
              rw [hCoefficients left, hCoefficients right]
              ring
  | inr firstWeight =>
      cases second with
      | inl secondAddress =>
          exact False.elim <| pureForm_central_ne_weight hLengthModulus coordinates
            secondAddress firstWeight <| by
              intro left right
              rw [← hCoefficients left, ← hCoefficients right]
              ring
      | inr secondWeight =>
          rcases firstWeight with ⟨firstRound, firstAddress⟩
          rcases secondWeight with ⟨secondRound, secondAddress⟩
          have hRound := pureForm_weights_round_eq hLengthModulus coordinates
            ⟨firstRound, firstAddress⟩ ⟨secondRound, secondAddress⟩ hCoefficients
          change firstRound = secondRound at hRound
          have hAddress : firstAddress.1 = secondAddress.1 := by
            funext otherRound
            by_cases hOther : otherRound = firstRound
            · subst otherRound
              rw [firstAddress.property]
              have hSecond : secondAddress.1 firstRound = false := by
                rw [hRound]
                exact secondAddress.property
              rw [hSecond]
            · let selected := factorSchedule coordinates otherRound
              let factor := factorSchedule coordinates firstRound
              have hFactor : factor ≠ selected := by
                intro hEqual
                apply hOther
                exact (factorSchedule coordinates).injective hEqual.symm
              have hNonzero := directionCoefficient_ne_zero_of_ne
                hLengthModulus coordinates selected factor hFactor
              have h := hCoefficients (Fin.natAdd (terms + 1) otherRound)
              simp only [pureForm_weight_shift_coefficient] at h
              have hScheduled : factorSchedule coordinates secondRound = factor := by
                rw [← hRound]
              rw [hScheduled] at h
              cases hFirst : firstAddress.1 otherRound <;>
                  cases hSecond : secondAddress.1 otherRound
              · rfl
              · exfalso
                apply hNonzero
                simpa [hFirst, hSecond, selected, factor] using h.symm
              · exfalso
                apply hNonzero
                simpa [hFirst, hSecond, selected, factor] using h
              · rfl
          apply congrArg Sum.inr
          apply Sigma.ext hRound
          change firstAddress ≍ secondAddress
          apply (@Subtype.heq_iff_coe_eq (Fin (factorCount coordinates) → Bool)
            (fun address => address firstRound = false)
            (fun address => address secondRound = false) (fun address => by
            constructor
            · intro hValue
              exact hRound ▸ hValue
            · intro hValue
              exact hRound.symm ▸ hValue) firstAddress secondAddress).2
          exact hAddress

theorem pureFamily_admissibleMod {length terms modulus : ℕ}
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    (coordinates : Fin terms → Fin length) :
    ∀ selected : Finset (PureIndex coordinates),
      AffineForm.AdmissibleFamilyMod (N := modulus)
        (fun index : Fin selected.card => pureForm coordinates (selected.equivFin.symm index).1) := by
  intro selected
  constructor
  · intro index
    refine ⟨Fin.castAdd (factorCount coordinates) (0 : Fin (terms + 1)), ?_⟩
    letI : Fact (1 < modulus) := ⟨by omega⟩
    simp
  · intro first second hDifferent hProportional
    have hCoefficients := proportional_pureForms_coefficients_eq coordinates _ _ hProportional
    have hItems := pureForm_injective_mod hLengthModulus coordinates _ _ hCoefficients
    apply hDifferent
    apply selected.equivFin.symm.injective
    exact Subtype.ext hItems

noncomputable def selectedProduct {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus) : ℝ :=
  ∏ address : Fin rounds → Bool,
    functions (selectedAt coordinates hNext).1 (selectedAt coordinates hNext).2
      ((cubeForm coordinates (show rounds ≤ factorCount coordinates by omega)
        (some (selectedAt coordinates hNext)) address).evalMod point)

noncomputable def remainingProduct {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus) : ℝ :=
  ∏ remaining : Fin (factorCount coordinates - (rounds + 1)),
    ∏ address : Fin rounds → Bool,
      functions (remainingFactor coordinates hNext remaining).1
        (remainingFactor coordinates hNext remaining).2
        ((cubeForm coordinates (show rounds ≤ factorCount coordinates by omega)
          (some (remainingFactor coordinates hNext remaining)) address).evalMod point)

lemma cubeActive_split {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus) :
    cubeActive coordinates (show rounds ≤ factorCount coordinates by omega) functions point =
      selectedProduct coordinates hNext functions point *
        remainingProduct coordinates hNext functions point := by
  let oldCount := factorCount coordinates - rounds
  let tailCount := factorCount coordinates - (rounds + 1)
  have hCount : oldCount = tailCount + 1 := by
    dsimp only [oldCount, tailCount]
    omega
  let indexEquiv : Fin oldCount ≃ Fin (tailCount + 1) := finCongr hCount
  unfold cubeActive selectedProduct remainingProduct
  rw [Fintype.prod_equiv indexEquiv
    (fun remaining : Fin oldCount =>
      ∏ address : Fin rounds → Bool,
        functions (remainingFactor coordinates (show rounds ≤ factorCount coordinates by omega)
            remaining).1
          (remainingFactor coordinates (show rounds ≤ factorCount coordinates by omega)
            remaining).2
          ((cubeForm coordinates (show rounds ≤ factorCount coordinates by omega)
            (some (remainingFactor coordinates
              (show rounds ≤ factorCount coordinates by omega) remaining)) address).evalMod point))
    (Fin.cases (selectedProduct coordinates hNext functions point)
      (fun tail : Fin tailCount =>
        ∏ address : Fin rounds → Bool,
          functions (remainingFactor coordinates hNext tail).1
            (remainingFactor coordinates hNext tail).2
            ((cubeForm coordinates (show rounds ≤ factorCount coordinates by omega)
              (some (remainingFactor coordinates hNext tail)) address).evalMod point)))]
  · rw [Fin.prod_univ_succ]
    rfl
  · intro oldIndex
    generalize hImage : indexEquiv oldIndex = imageIndex
    refine Fin.cases (motive := fun imageIndex => indexEquiv oldIndex = imageIndex →
      (∏ address : Fin rounds → Bool,
        functions (remainingFactor coordinates
            (show rounds ≤ factorCount coordinates by omega) oldIndex).1
          (remainingFactor coordinates
            (show rounds ≤ factorCount coordinates by omega) oldIndex).2
          ((cubeForm coordinates (show rounds ≤ factorCount coordinates by omega)
            (some (remainingFactor coordinates
              (show rounds ≤ factorCount coordinates by omega) oldIndex)) address).evalMod point)) =
        Fin.cases (selectedProduct coordinates hNext functions point)
          (fun tail : Fin tailCount =>
            ∏ address : Fin rounds → Bool,
              functions (remainingFactor coordinates hNext tail).1
                (remainingFactor coordinates hNext tail).2
                ((cubeForm coordinates (show rounds ≤ factorCount coordinates by omega)
                  (some (remainingFactor coordinates hNext tail)) address).evalMod point)) imageIndex)
      (fun hZero => ?_) (fun tail hTail => ?_) imageIndex hImage
    · have hValue := congrArg Fin.val hZero
      have hOld : oldIndex = ⟨0, by
          dsimp only [oldCount]
          omega⟩ := by
        apply Fin.ext
        simpa [indexEquiv] using hValue
      rw [hOld, remainingFactor_zero coordinates hNext]
      rfl
    · have hValue := congrArg Fin.val hTail
      have hOld : oldIndex = ⟨tail.val + 1, by
          dsimp only [oldCount, tailCount]
          omega⟩ := by
        apply Fin.ext
        simpa [indexEquiv] using hValue
      rw [hOld, remainingFactor_succ coordinates hNext tail]
      rfl

lemma cubeCentralProduct_succ {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (central : ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) :
    cubeCentralProduct coordinates hNext central (nextPoint point shift) =
      cubeCentralProduct coordinates (show rounds ≤ factorCount coordinates by omega)
          central point *
        cubeCentralProduct coordinates (show rounds ≤ factorCount coordinates by omega)
          central (fiberTranslate coordinates (selectedAt coordinates hNext) point shift) := by
  unfold cubeCentralProduct
  rw [addressProduct_succ]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro address _
    apply congrArg central
    exact cubeForm_evalMod_next_false coordinates hNext none address point shift
  · apply Finset.prod_congr rfl
    intro address _
    apply congrArg central
    exact cubeForm_evalMod_next_true coordinates hNext none address point shift

noncomputable def selectedMajorantProduct {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (majorant : ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus) : ℝ :=
  ∏ address : Fin rounds → Bool,
    (majorant ((cubeForm coordinates (show rounds ≤ factorCount coordinates by omega)
      (some (selectedAt coordinates hNext)) address).evalMod point) + 1)

lemma cubeWeightRound_succ {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (majorant : ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) (round : Fin rounds) :
    (∏ address : {address : Fin (rounds + 1) → Bool //
        address round.castSucc = false},
      (majorant ((cubeForm coordinates hNext
        (some (factorSchedule coordinates (Fin.castLE hNext round.castSucc)))
        address.1).evalMod (nextPoint point shift)) + 1)) =
      (∏ address : {address : Fin rounds → Bool // address round = false},
        (majorant ((cubeForm coordinates
          (show rounds ≤ factorCount coordinates by omega)
          (some (factorSchedule coordinates
            (Fin.castLE (show rounds ≤ factorCount coordinates by omega) round)))
          address.1).evalMod
            (fiberTranslate coordinates (selectedAt coordinates hNext) point shift)) + 1)) *
      ∏ address : {address : Fin rounds → Bool // address round = false},
        (majorant ((cubeForm coordinates
          (show rounds ≤ factorCount coordinates by omega)
          (some (factorSchedule coordinates
            (Fin.castLE (show rounds ≤ factorCount coordinates by omega) round)))
          address.1).evalMod point) + 1) := by
  let source := fun address : {address : Fin (rounds + 1) → Bool //
      address round.castSucc = false} =>
    (majorant ((cubeForm coordinates hNext
      (some (factorSchedule coordinates (Fin.castLE hNext round.castSucc)))
      address.1).evalMod (nextPoint point shift)) + 1)
  let equivalence := oldWeightAddressEquiv round
  change (∏ address, source address) = _
  rw [Fintype.prod_equiv equivalence source
    (fun pair => source (equivalence.symm pair))]
  · rw [Fintype.prod_prod_type, Fintype.prod_bool]
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro address _
      change
        majorant ((cubeForm coordinates hNext
          (some (factorSchedule coordinates (Fin.castLE hNext round.castSucc)))
          (extendAddress true address.1)).evalMod (nextPoint point shift)) + 1 = _
      rw [cubeForm_evalMod_next_true, scheduled_castSucc]
    · apply Finset.prod_congr rfl
      intro address _
      change
        majorant ((cubeForm coordinates hNext
          (some (factorSchedule coordinates (Fin.castLE hNext round.castSucc)))
          (extendAddress false address.1)).evalMod (nextPoint point shift)) + 1 = _
      rw [cubeForm_evalMod_next_false, scheduled_castSucc]
  · intro address
    simp

lemma cubeWeightLast_succ {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (majorant : ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) :
    (∏ address : {address : Fin (rounds + 1) → Bool //
        address (Fin.last rounds) = false},
      (majorant ((cubeForm coordinates hNext
        (some (factorSchedule coordinates (Fin.castLE hNext (Fin.last rounds))))
        address.1).evalMod (nextPoint point shift)) + 1)) =
      selectedMajorantProduct coordinates hNext majorant point := by
  let source := fun address : {address : Fin (rounds + 1) → Bool //
      address (Fin.last rounds) = false} =>
    (majorant ((cubeForm coordinates hNext
      (some (factorSchedule coordinates (Fin.castLE hNext (Fin.last rounds))))
      address.1).evalMod (nextPoint point shift)) + 1)
  let equivalence := newWeightAddressEquiv rounds
  change (∏ address, source address) = _
  rw [Fintype.prod_equiv equivalence source
    (fun address => source (equivalence.symm address))]
  · unfold selectedMajorantProduct
    apply Finset.prod_congr rfl
    intro address _
    change
      majorant ((cubeForm coordinates hNext
        (some (factorSchedule coordinates (Fin.castLE hNext (Fin.last rounds))))
        (extendAddress false address)).evalMod (nextPoint point shift)) + 1 = _
    rw [cubeForm_evalMod_next_false, scheduled_last]
  · intro address
    simp

lemma cubeWeightProduct_succ {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (majorant : ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) :
    cubeWeightProduct coordinates hNext majorant (nextPoint point shift) =
      selectedMajorantProduct coordinates hNext majorant point *
        cubeWeightProduct coordinates
          (show rounds ≤ factorCount coordinates by omega) majorant point *
        cubeWeightProduct coordinates
          (show rounds ≤ factorCount coordinates by omega) majorant
            (fiberTranslate coordinates (selectedAt coordinates hNext) point shift) := by
  simp only [cubeWeightProduct, Fintype.prod_sigma]
  rw [Fin.prod_univ_castSucc]
  have hOld :
      (∏ round : Fin rounds,
        ∏ address : {address : Fin (rounds + 1) → Bool //
            address round.castSucc = false},
          (majorant ((cubeForm coordinates hNext
            (some (factorSchedule coordinates (Fin.castLE hNext round.castSucc)))
            address.1).evalMod (nextPoint point shift)) + 1)) =
        (∏ round : Fin rounds,
          ∏ address : {address : Fin rounds → Bool // address round = false},
            (majorant ((cubeForm coordinates
              (show rounds ≤ factorCount coordinates by omega)
              (some (factorSchedule coordinates
                (Fin.castLE (show rounds ≤ factorCount coordinates by omega) round)))
              address.1).evalMod
                (fiberTranslate coordinates (selectedAt coordinates hNext) point shift)) + 1)) *
        ∏ round : Fin rounds,
          ∏ address : {address : Fin rounds → Bool // address round = false},
            (majorant ((cubeForm coordinates
              (show rounds ≤ factorCount coordinates by omega)
              (some (factorSchedule coordinates
                (Fin.castLE (show rounds ≤ factorCount coordinates by omega) round)))
              address.1).evalMod point) + 1) := by
    calc
      _ = ∏ round : Fin rounds,
          ((∏ address : {address : Fin rounds → Bool // address round = false},
              (majorant ((cubeForm coordinates
                (show rounds ≤ factorCount coordinates by omega)
                (some (factorSchedule coordinates
                  (Fin.castLE (show rounds ≤ factorCount coordinates by omega) round)))
                address.1).evalMod
                  (fiberTranslate coordinates (selectedAt coordinates hNext) point shift)) + 1)) *
            ∏ address : {address : Fin rounds → Bool // address round = false},
              (majorant ((cubeForm coordinates
                (show rounds ≤ factorCount coordinates by omega)
                (some (factorSchedule coordinates
                  (Fin.castLE (show rounds ≤ factorCount coordinates by omega) round)))
                address.1).evalMod point) + 1)) := by
        apply Finset.prod_congr rfl
        intro round _
        exact cubeWeightRound_succ coordinates hNext majorant point shift round
      _ = _ := by
        rw [Finset.prod_mul_distrib]
  rw [hOld, cubeWeightLast_succ coordinates hNext majorant point shift]
  ring

lemma cubeActive_succ {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) :
    cubeActive coordinates hNext functions (nextPoint point shift) =
      remainingProduct coordinates hNext functions point *
        remainingProduct coordinates hNext functions
          (fiberTranslate coordinates (selectedAt coordinates hNext) point shift) := by
  unfold cubeActive remainingProduct
  calc
    (∏ remaining : Fin (factorCount coordinates - (rounds + 1)),
        ∏ address : Fin (rounds + 1) → Bool,
          functions (remainingFactor coordinates hNext remaining).1
            (remainingFactor coordinates hNext remaining).2
            ((cubeForm coordinates hNext
              (some (remainingFactor coordinates hNext remaining)) address).evalMod
                (nextPoint point shift))) =
        ∏ remaining : Fin (factorCount coordinates - (rounds + 1)),
          ((∏ address : Fin rounds → Bool,
              functions (remainingFactor coordinates hNext remaining).1
                (remainingFactor coordinates hNext remaining).2
                ((cubeForm coordinates
                  (show rounds ≤ factorCount coordinates by omega)
                  (some (remainingFactor coordinates hNext remaining)) address).evalMod point)) *
            ∏ address : Fin rounds → Bool,
              functions (remainingFactor coordinates hNext remaining).1
                (remainingFactor coordinates hNext remaining).2
                ((cubeForm coordinates
                  (show rounds ≤ factorCount coordinates by omega)
                  (some (remainingFactor coordinates hNext remaining)) address).evalMod
                    (fiberTranslate coordinates (selectedAt coordinates hNext) point shift))) := by
      apply Finset.prod_congr rfl
      intro remaining _
      rw [addressProduct_succ]
      apply congrArg₂ (· * ·)
      · apply Finset.prod_congr rfl
        intro address _
        apply congrArg (functions (remainingFactor coordinates hNext remaining).1
          (remainingFactor coordinates hNext remaining).2)
        exact cubeForm_evalMod_next_false coordinates hNext _ address point shift
      · apply Finset.prod_congr rfl
        intro address _
        apply congrArg (functions (remainingFactor coordinates hNext remaining).1
          (remainingFactor coordinates hNext remaining).2)
        exact cubeForm_evalMod_next_true coordinates hNext _ address point shift
    _ = _ := by
      rw [Finset.prod_mul_distrib]

lemma cubePure_succ {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (central majorant : ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) :
    cubePure coordinates hNext central majorant (nextPoint point shift) =
      selectedMajorantProduct coordinates hNext majorant point *
        cubePure coordinates (show rounds ≤ factorCount coordinates by omega)
          central majorant point *
        cubePure coordinates (show rounds ≤ factorCount coordinates by omega)
          central majorant
            (fiberTranslate coordinates (selectedAt coordinates hNext) point shift) := by
  rw [cubePure_eq_products, cubePure_eq_products, cubePure_eq_products,
    cubeCentralProduct_succ, cubeWeightProduct_succ]
  ring

lemma cubeConfiguration_succ {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central majorant : ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) :
    cubeConfiguration coordinates hNext functions central majorant (nextPoint point shift) =
      selectedMajorantProduct coordinates hNext majorant point *
        (cubePure coordinates (show rounds ≤ factorCount coordinates by omega)
            central majorant point * remainingProduct coordinates hNext functions point) *
        (cubePure coordinates (show rounds ≤ factorCount coordinates by omega)
            central majorant
              (fiberTranslate coordinates (selectedAt coordinates hNext) point shift) *
          remainingProduct coordinates hNext functions
            (fiberTranslate coordinates (selectedAt coordinates hNext) point shift)) := by
  rw [cubeConfiguration, cubePure_succ, cubeActive_succ]
  ring

lemma cubeForm_selected_fiberTranslate {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (address : Fin rounds → Bool)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) :
    (cubeForm coordinates (show rounds ≤ factorCount coordinates by omega)
        (some (selectedAt coordinates hNext)) address).evalMod
          (fiberTranslate coordinates (selectedAt coordinates hNext) point shift) =
      (cubeForm coordinates (show rounds ≤ factorCount coordinates by omega)
        (some (selectedAt coordinates hNext)) address).evalMod point := by
  rw [cubeForm_evalMod, cubeForm_evalMod, mixedDualForm_evalMod_fiberTranslate]
  simp only [directionCoefficient_self, Int.cast_zero, zero_mul, add_zero]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro round _
  rw [show shiftPoint
      (fiberTranslate coordinates (selectedAt coordinates hNext) point shift) round =
      shiftPoint point round by
    exact fiberTranslate_shift coordinates (selectedAt coordinates hNext) point shift round]

lemma selectedProduct_fiberTranslate {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) :
    selectedProduct coordinates hNext functions
        (fiberTranslate coordinates (selectedAt coordinates hNext) point shift) =
      selectedProduct coordinates hNext functions point := by
  unfold selectedProduct
  apply Finset.prod_congr rfl
  intro address _
  apply congrArg (functions (selectedAt coordinates hNext).1
    (selectedAt coordinates hNext).2)
  exact cubeForm_selected_fiberTranslate coordinates hNext address point shift

lemma selectedMajorantProduct_fiberTranslate {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (majorant : ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus)
    (shift : ZMod modulus) :
    selectedMajorantProduct coordinates hNext majorant
        (fiberTranslate coordinates (selectedAt coordinates hNext) point shift) =
      selectedMajorantProduct coordinates hNext majorant point := by
  unfold selectedMajorantProduct
  apply Finset.prod_congr rfl
  intro address _
  apply congrArg (fun value => majorant value + 1)
  exact cubeForm_selected_fiberTranslate coordinates hNext address point shift

noncomputable def selectedCenterFactor {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (center : CenterIndex (rounds := rounds) (selectedAt coordinates hNext) →
      ZMod modulus) : ℝ :=
  selectedProduct coordinates hNext functions
    ((fiberPointEquiv (selectedAt coordinates hNext)).symm (center, 0))

noncomputable def selectedCenterWeight {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (majorant : ZMod modulus → ℝ)
    (center : CenterIndex (rounds := rounds) (selectedAt coordinates hNext) →
      ZMod modulus) : ℝ :=
  selectedMajorantProduct coordinates hNext majorant
    ((fiberPointEquiv (selectedAt coordinates hNext)).symm (center, 0))

noncomputable def cubeResidualBody {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central majorant : ZMod modulus → ℝ)
    (center : CenterIndex (rounds := rounds) (selectedAt coordinates hNext) →
      ZMod modulus)
    (fiber : ZMod modulus) : ℝ :=
  let point := (fiberPointEquiv (selectedAt coordinates hNext)).symm (center, fiber)
  cubePure coordinates (show rounds ≤ factorCount coordinates by omega)
      central majorant point *
    remainingProduct coordinates hNext functions point

lemma selectedProduct_fiberPoint {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (center : CenterIndex (rounds := rounds) (selectedAt coordinates hNext) →
      ZMod modulus)
    (fiber : ZMod modulus) :
    selectedProduct coordinates hNext functions
        ((fiberPointEquiv (selectedAt coordinates hNext)).symm (center, fiber)) =
      selectedCenterFactor coordinates hNext functions center := by
  rw [fiberPointEquiv_symm_pair coordinates (selectedAt coordinates hNext) center 0 fiber]
  exact selectedProduct_fiberTranslate coordinates hNext functions _ _

lemma selectedMajorantProduct_fiberPoint {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (majorant : ZMod modulus → ℝ)
    (center : CenterIndex (rounds := rounds) (selectedAt coordinates hNext) →
      ZMod modulus)
    (fiber : ZMod modulus) :
    selectedMajorantProduct coordinates hNext majorant
        ((fiberPointEquiv (selectedAt coordinates hNext)).symm (center, fiber)) =
      selectedCenterWeight coordinates hNext majorant center := by
  rw [fiberPointEquiv_symm_pair coordinates (selectedAt coordinates hNext) center 0 fiber]
  exact selectedMajorantProduct_fiberTranslate coordinates hNext majorant _ _

@[simp] lemma nextFiberPairEquiv_symm_apply {length terms rounds modulus : ℕ}
    {coordinates : Fin terms → Fin length} (selected : Factor coordinates)
    (center : CenterIndex (rounds := rounds) selected → ZMod modulus)
    (first second : ZMod modulus) :
    (nextFiberPairEquiv selected).symm (center, (first, second)) =
      nextPoint ((fiberPointEquiv selected).symm (center, first)) (second - first) :=
  rfl

lemma cubeConfiguration_nextFiberPair {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central majorant : ZMod modulus → ℝ)
    (center : CenterIndex (rounds := rounds) (selectedAt coordinates hNext) →
      ZMod modulus)
    (first second : ZMod modulus) :
    cubeConfiguration coordinates hNext functions central majorant
        ((nextFiberPairEquiv (selectedAt coordinates hNext)).symm
          (center, (first, second))) =
      selectedCenterWeight coordinates hNext majorant center *
        cubeResidualBody coordinates hNext functions central majorant center first *
        cubeResidualBody coordinates hNext functions central majorant center second := by
  rw [nextFiberPairEquiv_symm_apply, cubeConfiguration_succ]
  rw [selectedMajorantProduct_fiberPoint coordinates hNext majorant center first]
  have hSecond := fiberPointEquiv_symm_pair coordinates
    (selectedAt coordinates hNext) center first second
  rw [← hSecond]
  simp only [cubeResidualBody]

lemma cubeConfiguration_split {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central majorant : ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + rounds) → ZMod modulus) :
    cubeConfiguration coordinates (show rounds ≤ factorCount coordinates by omega)
        functions central majorant point =
      selectedCenterFactor coordinates hNext functions
          (fiberPointEquiv (selectedAt coordinates hNext) point).1 *
        cubeResidualBody coordinates hNext functions central majorant
          (fiberPointEquiv (selectedAt coordinates hNext) point).1
          (fiberPointEquiv (selectedAt coordinates hNext) point).2 := by
  rw [cubeConfiguration, cubeActive_split coordinates hNext functions point]
  have hSelected := selectedProduct_fiberPoint coordinates hNext functions
    (fiberPointEquiv (selectedAt coordinates hNext) point).1
    (fiberPointEquiv (selectedAt coordinates hNext) point).2
  rw [Equiv.symm_apply_apply] at hSelected
  rw [hSelected]
  have hPoint :
      (fiberPointEquiv (selectedAt coordinates hNext)).symm
          ((fiberPointEquiv (selectedAt coordinates hNext) point).1,
            (fiberPointEquiv (selectedAt coordinates hNext) point).2) = point :=
    (fiberPointEquiv (selectedAt coordinates hNext)).symm_apply_apply point
  simp only [cubeResidualBody]
  rw [hPoint]
  ring

lemma cubeConfiguration_average_split {length terms rounds modulus : ℕ}
    [NeZero modulus]
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (hModulus : 0 < modulus)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central majorant : ZMod modulus → ℝ) :
    configurationAverage hModulus
        (cubeConfiguration coordinates (show rounds ≤ factorCount coordinates by omega)
          functions central majorant) =
      typeAverage Fintype.card_pos (fun center =>
        selectedCenterFactor coordinates hNext functions center *
          typeAverage Fintype.card_pos (fun fiber =>
            cubeResidualBody coordinates hNext functions central majorant center fiber)) := by
  rw [show cubeConfiguration coordinates
      (show rounds ≤ factorCount coordinates by omega) functions central majorant =
      (fun point =>
        selectedCenterFactor coordinates hNext functions
            (fiberPointEquiv (selectedAt coordinates hNext) point).1 *
          cubeResidualBody coordinates hNext functions central majorant
            (fiberPointEquiv (selectedAt coordinates hNext) point).1
            (fiberPointEquiv (selectedAt coordinates hNext) point).2) by
    funext point
    exact cubeConfiguration_split coordinates hNext functions central majorant point]
  exact configurationAverage_fubini_mul hModulus Fintype.card_pos Fintype.card_pos
    (fiberPointEquiv (selectedAt coordinates hNext))
    (selectedCenterFactor coordinates hNext functions)
    (cubeResidualBody coordinates hNext functions central majorant)

lemma cubeConfiguration_average_succ {length terms rounds modulus : ℕ}
    [NeZero modulus]
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (hModulus : 0 < modulus)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central majorant : ZMod modulus → ℝ) :
    configurationAverage hModulus
        (cubeConfiguration coordinates hNext functions central majorant) =
      typeAverage Fintype.card_pos (fun center =>
        selectedCenterWeight coordinates hNext majorant center *
          typeAverage Fintype.card_pos (fun pair : ZMod modulus × ZMod modulus =>
            cubeResidualBody coordinates hNext functions central majorant center pair.1 *
              cubeResidualBody coordinates hNext functions central majorant center pair.2)) := by
  rw [show cubeConfiguration coordinates hNext functions central majorant =
      (fun point =>
        selectedCenterWeight coordinates hNext majorant
            (nextFiberPairEquiv (selectedAt coordinates hNext) point).1 *
          (cubeResidualBody coordinates hNext functions central majorant
              (nextFiberPairEquiv (selectedAt coordinates hNext) point).1
              (nextFiberPairEquiv (selectedAt coordinates hNext) point).2.1 *
            cubeResidualBody coordinates hNext functions central majorant
              (nextFiberPairEquiv (selectedAt coordinates hNext) point).1
              (nextFiberPairEquiv (selectedAt coordinates hNext) point).2.2)) by
    funext point
    have hEvaluation := cubeConfiguration_nextFiberPair coordinates hNext functions
      central majorant
      (nextFiberPairEquiv (selectedAt coordinates hNext) point).1
      (nextFiberPairEquiv (selectedAt coordinates hNext) point).2.1
      (nextFiberPairEquiv (selectedAt coordinates hNext) point).2.2
    rw [Equiv.symm_apply_apply] at hEvaluation
    simpa only [mul_assoc] using hEvaluation]
  exact configurationAverage_fubini_mul hModulus Fintype.card_pos Fintype.card_pos
    (nextFiberPairEquiv (selectedAt coordinates hNext))
    (selectedCenterWeight coordinates hNext majorant)
    (fun center pair =>
      cubeResidualBody coordinates hNext functions central majorant center pair.1 *
        cubeResidualBody coordinates hNext functions central majorant center pair.2)

lemma selectedCenterWeight_nonnegative {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (majorant : ZMod modulus → ℝ)
    (hMajorant : ∀ value, 0 ≤ majorant value)
    (center : CenterIndex (rounds := rounds) (selectedAt coordinates hNext) →
      ZMod modulus) :
    0 ≤ selectedCenterWeight coordinates hNext majorant center := by
  unfold selectedCenterWeight selectedMajorantProduct
  apply Finset.prod_nonneg
  intro address _
  linarith [hMajorant ((cubeForm coordinates
    (show rounds ≤ factorCount coordinates by omega)
    (some (selectedAt coordinates hNext)) address).evalMod
      ((fiberPointEquiv (selectedAt coordinates hNext)).symm (center, 0)))]

lemma selectedCenterFactor_abs_le {length terms rounds modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (majorant : ZMod modulus → ℝ)
    (hFunctions : ∀ term coordinate value,
      |functions term coordinate value| ≤ majorant value + 1)
    (center : CenterIndex (rounds := rounds) (selectedAt coordinates hNext) →
      ZMod modulus) :
    |selectedCenterFactor coordinates hNext functions center| ≤
      selectedCenterWeight coordinates hNext majorant center := by
  unfold selectedCenterFactor selectedCenterWeight selectedProduct selectedMajorantProduct
  rw [abs_prod]
  apply Finset.prod_le_prod₀
  · intro address _
    exact abs_nonneg _
  · intro address _
    exact hFunctions (selectedAt coordinates hNext).1 (selectedAt coordinates hNext).2 _

noncomputable def cubePrefactorAverage {length terms rounds modulus : ℕ}
    [NeZero modulus]
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (majorant : ZMod modulus → ℝ) : ℝ :=
  typeAverage Fintype.card_pos (selectedCenterWeight coordinates hNext majorant)

lemma cubePrefactorAverage_nonnegative {length terms rounds modulus : ℕ}
    [NeZero modulus]
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (majorant : ZMod modulus → ℝ)
    (hMajorant : ∀ value, 0 ≤ majorant value) :
    0 ≤ cubePrefactorAverage coordinates hNext majorant := by
  exact typeAverage_nonneg Fintype.card_pos
    (selectedCenterWeight_nonnegative coordinates hNext majorant hMajorant)

theorem cubeConfiguration_cauchy_succ {length terms rounds modulus : ℕ}
    [NeZero modulus]
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (hModulus : 0 < modulus)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central majorant : ZMod modulus → ℝ)
    (hMajorant : ∀ value, 0 ≤ majorant value)
    (hFunctions : ∀ term coordinate value,
      |functions term coordinate value| ≤ majorant value + 1) :
    configurationAverage hModulus
        (cubeConfiguration coordinates (show rounds ≤ factorCount coordinates by omega)
          functions central majorant) ^ 2 ≤
      cubePrefactorAverage coordinates hNext majorant *
        configurationAverage hModulus
          (cubeConfiguration coordinates hNext functions central majorant) := by
  rw [cubeConfiguration_average_split coordinates hNext hModulus functions central majorant,
    cubeConfiguration_average_succ coordinates hNext hModulus functions central majorant]
  exact typeAverage_weighted_fiber_cauchy Fintype.card_pos Fintype.card_pos
    (selectedCenterWeight coordinates hNext majorant)
    (selectedCenterFactor coordinates hNext functions)
    (cubeResidualBody coordinates hNext functions central majorant)
    (selectedCenterWeight_nonnegative coordinates hNext majorant hMajorant)
    (selectedCenterFactor_abs_le coordinates hNext functions majorant hFunctions)

lemma cubeConfiguration_zero {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central majorant : ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + 0) → ZMod modulus) :
    cubeConfiguration coordinates (Nat.zero_le _) functions central majorant point =
      mixedDualConfiguration coordinates functions central point := by
  rw [cubeConfiguration, cubePure_eq_products]
  have hCentral :
      cubeCentralProduct coordinates (Nat.zero_le _) central point =
        central ((mixedDualForm coordinates none).evalMod point) := by
    unfold cubeCentralProduct
    rw [Fintype.prod_unique]
    apply congrArg central
    rw [show (@default (Fin 0 → Bool) Unique.instInhabited) =
        (@default (Fin 0 → Bool) Pi.instInhabited) by apply Subsingleton.elim]
    exact cubeForm_evalMod_zero_point coordinates none point
  have hWeight :
      cubeWeightProduct coordinates (Nat.zero_le _) majorant point = 1 := by
    unfold cubeWeightProduct
    rw [Fintype.prod_sigma, Fin.prod_univ_zero]
  have hActive :
      cubeActive coordinates (Nat.zero_le _) functions point =
        ∏ index : Fin (factorCount coordinates),
          functions (factorSchedule coordinates index).1
            (factorSchedule coordinates index).2
            ((mixedDualForm coordinates (some (factorSchedule coordinates index))).evalMod
              point) := by
    unfold cubeActive
    apply Finset.prod_congr rfl
    intro index _
    rw [Fintype.prod_unique, remainingFactor_round_zero]
    apply congrArg (functions (factorSchedule coordinates index).1
      (factorSchedule coordinates index).2)
    rw [show (@default (Fin 0 → Bool) Unique.instInhabited) =
        (@default (Fin 0 → Bool) Pi.instInhabited) by apply Subsingleton.elim]
    exact cubeForm_evalMod_zero_point coordinates (some (factorSchedule coordinates index)) point
  rw [hCentral, hWeight, hActive, mul_one]
  unfold mixedDualConfiguration
  apply congrArg₂ (· * ·) rfl
  rw [Fintype.prod_equiv (factorSchedule coordinates)
    (fun index : Fin (factorCount coordinates) =>
      functions (factorSchedule coordinates index).1
        (factorSchedule coordinates index).2
        ((mixedDualForm coordinates (some (factorSchedule coordinates index))).evalMod point))
    (fun factor : Factor coordinates =>
      functions factor.1 factor.2
        ((mixedDualForm coordinates (some factor)).evalMod point))]
  · exact Fintype.prod_sigma _
  · intro index
    rfl

noncomputable def terminalCubeConfiguration {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (central majorant : ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + factorCount coordinates) → ZMod modulus) : ℝ :=
  ∏ index : PureIndex coordinates,
    match index with
    | Sum.inl address => central ((pureForm coordinates (Sum.inl address)).evalMod point)
    | Sum.inr weight =>
        majorant ((pureForm coordinates (Sum.inr weight)).evalMod point) + 1

lemma cubeConfiguration_terminal {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central majorant : ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + factorCount coordinates) → ZMod modulus) :
    cubeConfiguration coordinates le_rfl functions central majorant point =
      terminalCubeConfiguration coordinates central majorant point := by
  have hActive : cubeActive coordinates le_rfl functions point = 1 := by
    unfold cubeActive
    apply Finset.prod_eq_one
    intro remaining _
    exact Fin.elim0 (Fin.cast (Nat.sub_self (factorCount coordinates)) remaining)
  rw [cubeConfiguration, hActive, mul_one]
  unfold cubePure terminalCubeConfiguration
  rw [Fintype.prod_sum_type]
  rfl

def repeatedSquaringPrefactor (prefactors : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | steps + 1 => repeatedSquaringPrefactor prefactors steps ^ 2 * prefactors steps

noncomputable def explicitRepeatedSquaringPrefactor (prefactors : ℕ → ℝ)
    (steps : ℕ) : ℝ :=
  ∏ round : Fin steps,
    prefactors round ^ (2 ^ (steps - 1 - round.val))

lemma explicitRepeatedSquaringPrefactor_succ (prefactors : ℕ → ℝ) (steps : ℕ) :
    explicitRepeatedSquaringPrefactor prefactors (steps + 1) =
      explicitRepeatedSquaringPrefactor prefactors steps ^ 2 * prefactors steps := by
  unfold explicitRepeatedSquaringPrefactor
  rw [Fin.prod_univ_castSucc]
  have hOld :
      (∏ round : Fin steps,
        prefactors round.castSucc ^ (2 ^ (steps + 1 - 1 - round.castSucc.val))) =
        (∏ round : Fin steps,
          prefactors round ^ (2 ^ (steps - 1 - round.val))) ^ 2 := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro round _
    rw [← pow_mul]
    apply congrArg (HPow.hPow (prefactors round))
    have hExponent : steps - round.val = (steps - 1 - round.val) + 1 := by
      omega
    rw [show steps + 1 - 1 - round.castSucc.val = steps - round.val by
        simp only [Fin.val_castSucc]
        omega,
      hExponent, pow_succ]
  rw [hOld]
  simp

lemma repeatedSquaringPrefactor_eq_explicit (prefactors : ℕ → ℝ) :
    ∀ steps,
      repeatedSquaringPrefactor prefactors steps =
        explicitRepeatedSquaringPrefactor prefactors steps := by
  intro steps
  induction steps with
  | zero => simp [repeatedSquaringPrefactor, explicitRepeatedSquaringPrefactor]
  | succ steps induction =>
      rw [repeatedSquaringPrefactor, explicitRepeatedSquaringPrefactor_succ, induction]

lemma repeatedSquaringPrefactor_nonnegative (prefactors : ℕ → ℝ)
    (hPrefactors : ∀ round, 0 ≤ prefactors round) :
    ∀ steps, 0 ≤ repeatedSquaringPrefactor prefactors steps := by
  intro steps
  induction steps with
  | zero => simp [repeatedSquaringPrefactor]
  | succ steps induction =>
      simp only [repeatedSquaringPrefactor]
      exact mul_nonneg (sq_nonneg _) (hPrefactors steps)

theorem repeatedSquaring_iterate (values prefactors : ℕ → ℝ) (steps : ℕ)
    (hStep : ∀ round, round < steps →
      values round ^ 2 ≤ prefactors round * values (round + 1)) :
    values 0 ^ (2 ^ steps) ≤
      repeatedSquaringPrefactor prefactors steps * values steps := by
  cases steps with
  | zero => simp [repeatedSquaringPrefactor]
  | succ steps =>
      induction steps with
      | zero =>
          simpa [repeatedSquaringPrefactor] using hStep 0 (by omega)
      | succ steps induction =>
          have hInduction :
              values 0 ^ (2 ^ (steps + 1)) ≤
                repeatedSquaringPrefactor prefactors (steps + 1) * values (steps + 1) :=
            induction (fun round hRound => hStep round (by omega))
          have hLeftNonnegative : 0 ≤ values 0 ^ (2 ^ (steps + 1)) := by
            rw [pow_succ, pow_mul]
            exact sq_nonneg _
          have hSquared := mul_self_le_mul_self hLeftNonnegative hInduction
          have hNext := hStep (steps + 1) (by omega)
          calc
            values 0 ^ (2 ^ (steps + 2)) =
                (values 0 ^ (2 ^ (steps + 1))) ^ 2 := by
              rw [show steps + 2 = (steps + 1) + 1 by omega, pow_succ, pow_mul]
            _ ≤ (repeatedSquaringPrefactor prefactors (steps + 1) *
                values (steps + 1)) ^ 2 := by
              simpa only [pow_two] using hSquared
            _ = repeatedSquaringPrefactor prefactors (steps + 1) ^ 2 *
                values (steps + 1) ^ 2 := by ring
            _ ≤ repeatedSquaringPrefactor prefactors (steps + 1) ^ 2 *
                (prefactors (steps + 1) * values (steps + 2)) :=
              mul_le_mul_of_nonneg_left hNext (sq_nonneg _)
            _ = repeatedSquaringPrefactor prefactors (steps + 2) *
                values (steps + 2) := by
              simp only [repeatedSquaringPrefactor]
              ring

noncomputable def cubeRoundAverage {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hModulus : 0 < modulus)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central majorant : ZMod modulus → ℝ) (round : ℕ) : ℝ :=
  if hRound : round ≤ factorCount coordinates then
    configurationAverage hModulus
      (cubeConfiguration coordinates hRound functions central majorant)
  else 0

noncomputable def cubeRoundPrefactor {length terms modulus : ℕ}
    [NeZero modulus]
    (coordinates : Fin terms → Fin length)
    (majorant : ZMod modulus → ℝ) (round : ℕ) : ℝ :=
  if hRound : round + 1 ≤ factorCount coordinates then
    cubePrefactorAverage coordinates hRound majorant
  else 0

lemma cubeRoundPrefactor_nonnegative {length terms modulus : ℕ}
    [NeZero modulus]
    (coordinates : Fin terms → Fin length)
    (majorant : ZMod modulus → ℝ)
    (hMajorant : ∀ value, 0 ≤ majorant value) :
    ∀ round, 0 ≤ cubeRoundPrefactor coordinates majorant round := by
  intro round
  unfold cubeRoundPrefactor
  split
  · exact cubePrefactorAverage_nonnegative coordinates _ majorant hMajorant
  · exact le_rfl

lemma cubeRoundAverage_of_le {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hModulus : 0 < modulus)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central majorant : ZMod modulus → ℝ) (round : ℕ)
    (hRound : round ≤ factorCount coordinates) :
    cubeRoundAverage coordinates hModulus functions central majorant round =
      configurationAverage hModulus
        (cubeConfiguration coordinates hRound functions central majorant) := by
  simp [cubeRoundAverage, hRound]

lemma cubeRoundPrefactor_of_lt {length terms modulus : ℕ}
    [NeZero modulus]
    (coordinates : Fin terms → Fin length)
    (majorant : ZMod modulus → ℝ) (round : ℕ)
    (hRound : round < factorCount coordinates) :
    cubeRoundPrefactor coordinates majorant round =
      cubePrefactorAverage coordinates (show round + 1 ≤ factorCount coordinates by omega)
        majorant := by
  simp [cubeRoundPrefactor, show round + 1 ≤ factorCount coordinates by omega]

lemma cubeRoundAverage_zero {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hModulus : 0 < modulus)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central majorant : ZMod modulus → ℝ) :
    cubeRoundAverage coordinates hModulus functions central majorant 0 =
      configurationAverage hModulus
        (mixedDualConfiguration coordinates functions central) := by
  rw [cubeRoundAverage_of_le coordinates hModulus functions central majorant 0
    (Nat.zero_le _)]
  apply congrArg (configurationAverage hModulus)
  funext point
  exact cubeConfiguration_zero coordinates functions central majorant point

lemma cubeRoundAverage_terminal {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (hModulus : 0 < modulus)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central majorant : ZMod modulus → ℝ) :
    cubeRoundAverage coordinates hModulus functions central majorant
        (factorCount coordinates) =
      configurationAverage hModulus
        (terminalCubeConfiguration coordinates central majorant) := by
  rw [cubeRoundAverage_of_le coordinates hModulus functions central majorant
    (factorCount coordinates) le_rfl]
  apply congrArg (configurationAverage hModulus)
  funext point
  exact cubeConfiguration_terminal coordinates functions central majorant point

theorem cubeConfiguration_cauchy_iterate {length terms modulus : ℕ}
    [NeZero modulus]
    (coordinates : Fin terms → Fin length)
    (hModulus : 0 < modulus)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central majorant : ZMod modulus → ℝ)
    (hMajorant : ∀ value, 0 ≤ majorant value)
    (hFunctions : ∀ term coordinate value,
      |functions term coordinate value| ≤ majorant value + 1) :
    cubeRoundAverage coordinates hModulus functions central majorant 0 ^
        (2 ^ factorCount coordinates) ≤
      repeatedSquaringPrefactor (cubeRoundPrefactor coordinates majorant)
          (factorCount coordinates) *
        cubeRoundAverage coordinates hModulus functions central majorant
          (factorCount coordinates) := by
  apply repeatedSquaring_iterate
  intro round hRound
  rw [cubeRoundAverage_of_le coordinates hModulus functions central majorant round
      (by omega),
    cubeRoundPrefactor_of_lt coordinates majorant round hRound,
    cubeRoundAverage_of_le coordinates hModulus functions central majorant (round + 1)
      (by omega)]
  exact cubeConfiguration_cauchy_succ coordinates (show round + 1 ≤
    factorCount coordinates by omega) hModulus functions central majorant hMajorant hFunctions

theorem mixedDualConfiguration_cauchy_terminal {length terms modulus : ℕ}
    [NeZero modulus]
    (coordinates : Fin terms → Fin length)
    (hModulus : 0 < modulus)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central majorant : ZMod modulus → ℝ)
    (hMajorant : ∀ value, 0 ≤ majorant value)
    (hFunctions : ∀ term coordinate value,
      |functions term coordinate value| ≤ majorant value + 1) :
    configurationAverage hModulus
        (mixedDualConfiguration coordinates functions central) ^
          (2 ^ factorCount coordinates) ≤
      explicitRepeatedSquaringPrefactor (cubeRoundPrefactor coordinates majorant)
          (factorCount coordinates) *
        configurationAverage hModulus
          (terminalCubeConfiguration coordinates central majorant) := by
  rw [← repeatedSquaringPrefactor_eq_explicit]
  rw [← cubeRoundAverage_zero coordinates hModulus functions central majorant,
    ← cubeRoundAverage_terminal coordinates hModulus functions central majorant]
  exact cubeConfiguration_cauchy_iterate coordinates hModulus functions central majorant
    hMajorant hFunctions


end Submission.CubeCS
