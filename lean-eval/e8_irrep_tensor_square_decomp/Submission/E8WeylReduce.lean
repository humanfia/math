import Submission.E8WeightLabels
import Submission.TargetCharacterData

namespace Submission.E8WeylReduce

open LieModule
open Submission.E8Complex Submission.E8HighestWeight
open Submission.E8WeightCombinatorics Submission.E8WeightLabels

noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 200000

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan

local instance targetComplementAddCommGroup :
    AddCommGroup E8TargetWeights.M :=
  E8TargetWeights.targetComplementAddCommGroup

local instance targetComplementModule : Module ℂ E8TargetWeights.M :=
  E8TargetWeights.targetComplementModule

local instance targetComplementFinite :
    FiniteDimensional ℂ E8TargetWeights.M :=
  E8TargetWeights.targetComplementFinite

def ambientNatLabel : Fin 10 → AmbientDominant.Label :=
  ![![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 2],
    ![0, 0, 0, 0, 0, 0, 0, 3],
    ![0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 1]]

def ambientLabel (n : Fin 10) : ZLabel :=
  fun i => ambientNatLabel n i

theorem dominantLabels_eq_ofFn :
    AmbientDominant.dominantLabels = List.ofFn ambientNatLabel := by
  rfl

@[simp]
theorem ambientLabel_nonneg (n : Fin 10) (i : Fin 8) :
    0 ≤ ambientLabel n i := by
  fin_cases n <;> fin_cases i <;> decide

def negativeIndex (l : ZLabel) : Option (Fin 8) :=
  if l 0 < 0 then some 0 else
  if l 1 < 0 then some 1 else
  if l 2 < 0 then some 2 else
  if l 3 < 0 then some 3 else
  if l 4 < 0 then some 4 else
  if l 5 < 0 then some 5 else
  if l 6 < 0 then some 6 else
  if l 7 < 0 then some 7 else none

def reduce : ℕ → ZLabel → ZLabel
  | 0, l => l
  | n + 1, l =>
      match negativeIndex l with
      | none => l
      | some i => reduce n (reflectLabel i l)

/-- Materialize all eight coordinates so finite reflection calculations do not
re-expand a long tower of function-valued reflections at every lookup. -/
def materialize (l : ZLabel) : ZLabel :=
  ![l 0, l 1, l 2, l 3, l 4, l 5, l 6, l 7]

@[simp]
theorem materialize_apply (l : ZLabel) (i : Fin 8) :
    materialize l i = l i := by
  fin_cases i <;> rfl

theorem materialize_eq (l : ZLabel) : materialize l = l := by
  funext i
  exact materialize_apply l i

def reduceFast : ℕ → ZLabel → ZLabel
  | 0, l => l
  | n + 1, l =>
      match negativeIndex l with
      | none => l
      | some i => reduceFast n (materialize (reflectLabel i l))

theorem reduceFast_eq_reduce (n : ℕ) (l : ZLabel) :
    reduceFast n l = reduce n l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
      rw [reduceFast, reduce]
      cases negativeIndex l with
      | none => rfl
      | some i =>
          simp only
          rw [ih, materialize_eq]

/-- A strict, eight-field representation used by the finite certificates. -/
structure PackedLabel where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
deriving DecidableEq

def PackedLabel.get (p : PackedLabel) : ZLabel :=
  ![p.c0, p.c1, p.c2, p.c3, p.c4, p.c5, p.c6, p.c7]

def PackedLabel.ofLabel (l : ZLabel) : PackedLabel :=
  ⟨l 0, l 1, l 2, l 3, l 4, l 5, l 6, l 7⟩

@[simp]
theorem PackedLabel.get_ofLabel (l : ZLabel) :
    (PackedLabel.ofLabel l).get = l := by
  funext i
  fin_cases i <;> rfl

@[simp]
theorem PackedLabel.ofLabel_get (p : PackedLabel) :
    PackedLabel.ofLabel p.get = p := by
  rcases p with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
  rfl

def PackedLabel.negativeIndex (p : PackedLabel) : Option (Fin 8) :=
  E8WeylReduce.negativeIndex p.get

def PackedLabel.reflect (i : Fin 8) (p : PackedLabel) : PackedLabel :=
  PackedLabel.ofLabel (reflectLabel i p.get)

@[simp]
theorem PackedLabel.get_reflect (i : Fin 8) (p : PackedLabel) :
    (p.reflect i).get = reflectLabel i p.get := by
  exact PackedLabel.get_ofLabel _

def PackedLabel.reduce : ℕ → PackedLabel → PackedLabel
  | 0, p => p
  | n + 1, p =>
      match p.negativeIndex with
      | none => p
      | some i => PackedLabel.reduce n (p.reflect i)

theorem PackedLabel.get_reduce (n : ℕ) (p : PackedLabel) :
    (p.reduce n).get = E8WeylReduce.reduce n p.get := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
      rw [PackedLabel.reduce, E8WeylReduce.reduce]
      cases h : p.negativeIndex with
      | none =>
          have h' : E8WeylReduce.negativeIndex p.get = none := h
          rw [h']
      | some i =>
          have h' : E8WeylReduce.negativeIndex p.get = some i := h
          rw [h']
          exact (ih (p.reflect i)).trans (by
            rw [PackedLabel.get_reflect])

def reducePacked (n : ℕ) (l : ZLabel) : ZLabel :=
  (PackedLabel.ofLabel l).reduce n |>.get

theorem reducePacked_eq_reduce (n : ℕ) (l : ZLabel) :
    reducePacked n l = reduce n l := by
  rw [reducePacked, PackedLabel.get_reduce, PackedLabel.get_ofLabel]

def ambientIndex (l : ZLabel) : Option (Fin 10) :=
  if l = ambientLabel 0 then some 0 else
  if l = ambientLabel 1 then some 1 else
  if l = ambientLabel 2 then some 2 else
  if l = ambientLabel 3 then some 3 else
  if l = ambientLabel 4 then some 4 else
  if l = ambientLabel 5 then some 5 else
  if l = ambientLabel 6 then some 6 else
  if l = ambientLabel 7 then some 7 else
  if l = ambientLabel 8 then some 8 else
  if l = ambientLabel 9 then some 9 else none

theorem ambientIndex_eq_some {l : ZLabel} {n : Fin 10}
    (h : ambientIndex l = some n) : l = ambientLabel n := by
  unfold ambientIndex at h
  split_ifs at h with h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  all_goals first | contradiction | injections
  all_goals subst n
  all_goals assumption

@[simp]
theorem ambientIndex_ambientLabel (n : Fin 10) :
    ambientIndex (ambientLabel n) = some n := by
  fin_cases n <;> decide

theorem ambientIndex_eq_none {l : ZLabel} (h : ambientIndex l = none) :
    ∀ n : Fin 10, l ≠ ambientLabel n := by
  intro n hn
  subst l
  rw [ambientIndex_ambientLabel] at h
  contradiction

def lookup (a : Fin 10 → ℕ) (l : ZLabel) : ℕ :=
  match ambientIndex l with
  | none => 0
  | some n => a n

theorem multiplicity_reduce
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule L M] [LieModule ℂ L M] [FiniteDimensional ℂ M]
    (n : ℕ) (l : ZLabel) :
    E8FreudenthalFormula.multiplicity (M := M) (weightOfLabel (reduce n l)) =
      E8FreudenthalFormula.multiplicity (M := M) (weightOfLabel l) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
      rw [reduce]
      cases h : negativeIndex l with
      | none => rfl
      | some i =>
          rw [ih]
          exact multiplicity_reflectLabel (M := M) i l

theorem exists_ambientLabel_of_dominant_multiplicity_ne_zero
    (l : ZLabel) (hl : ∀ i, 0 ≤ l i)
    (hmult : E8FreudenthalFormula.multiplicity
      (M := E8TargetWeights.M) (weightOfLabel l) ≠ 0) :
    ∃ n : Fin 10, l = ambientLabel n := by
  let ln : AmbientDominant.Label := fun i => (l i).toNat
  have hcast (i : Fin 8) : (ln i : ℤ) = l i :=
    Int.natCast_toNat_eq_self.mpr (hl i)
  have hmem : ln ∈ AmbientDominant.dominantLabels := by
    apply E8TargetWeights.dominant_label_mem_of_multiplicity_ne_zero
      (weightOfLabel l) ln hmult
    intro i
    rw [dynkinValue_weightOfLabel]
    exact_mod_cast (hcast i).symm
  rw [dominantLabels_eq_ofFn, List.mem_ofFn', Set.mem_range] at hmem
  obtain ⟨n, hn⟩ := hmem
  refine ⟨n, ?_⟩
  funext i
  change l i = (ambientNatLabel n i : ℤ)
  rw [← hcast]
  exact_mod_cast (congrFun hn i).symm

theorem multiplicity_eq_zero_of_reduce_not_ambient
    (fuel : ℕ) (l : ZLabel)
    (hdom : ∀ i, 0 ≤ reduce fuel l i)
    (hout : ∀ n : Fin 10, reduce fuel l ≠ ambientLabel n) :
    E8FreudenthalFormula.multiplicity
        (M := E8TargetWeights.M) (weightOfLabel l) = 0 := by
  by_contra hne
  have hne' : E8FreudenthalFormula.multiplicity
      (M := E8TargetWeights.M) (weightOfLabel (reduce fuel l)) ≠ 0 := by
    rwa [multiplicity_reduce]
  obtain ⟨n, hn⟩ :=
    exists_ambientLabel_of_dominant_multiplicity_ne_zero
      (reduce fuel l) hdom hne'
  exact hout n hn

theorem multiplicity_eq_lookup
    (a : Fin 10 → ℕ)
    (ha : ∀ n : Fin 10, a n = E8FreudenthalFormula.multiplicity
      (M := E8TargetWeights.M) (weightOfLabel (ambientLabel n)))
    (fuel : ℕ) (l : ZLabel)
    (hdom : ∀ i, 0 ≤ reduce fuel l i) :
    E8FreudenthalFormula.multiplicity
        (M := E8TargetWeights.M) (weightOfLabel l) =
      lookup a (reduce fuel l) := by
  rw [← multiplicity_reduce (M := E8TargetWeights.M) fuel l]
  cases hidx : ambientIndex (reduce fuel l) with
  | none =>
      rw [lookup, hidx]
      by_contra hne
      obtain ⟨n, hn⟩ :=
        exists_ambientLabel_of_dominant_multiplicity_ne_zero
          (reduce fuel l) hdom hne
      exact ambientIndex_eq_none hidx n hn
  | some n =>
      rw [lookup, hidx]
      rw [ambientIndex_eq_some hidx]
      exact (ha n).symm

def rootLabel (a : E8RootSystem.Index) : ZLabel :=
  fun i => E8Killing.pairingInt a (E8RootSystem.simple i)

def shiftLabel (l : ZLabel) (a : E8RootSystem.Index) (n : ℕ) : ZLabel :=
  fun i => l i + n * rootLabel a i

theorem shiftWeight_weightOfLabel (l : ZLabel)
    (a : E8RootSystem.Index) (n : ℕ) :
    FreudenthalTrace.shiftWeight H (AdjointHighestWeight.rootWeight a)
        (weightOfLabel l) n = weightOfLabel (shiftLabel l a n) := by
  apply weight_ext
  intro i
  rw [FreudenthalTrace.shiftWeight_eq_nsmul_add]
  simp only [dynkinValue, LinearMap.add_apply]
  change n • AdjointHighestWeight.rootWeight a
        (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i)) +
      weightOfLabel l
        (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i)) =
    weightOfLabel (shiftLabel l a n)
      (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i))
  simp only [nsmul_eq_mul]
  change n * dynkinValue (AdjointHighestWeight.rootWeight a) i +
      dynkinValue (weightOfLabel l) i =
    dynkinValue (weightOfLabel (shiftLabel l a n)) i
  rw [dynkinValue_weightOfLabel, dynkinValue_weightOfLabel]
  rw [dynkinValue, AdjointHighestWeight.rootWeight_h']
  change (n : ℂ) *
      (E8Complex.e8Pairing.pairingIn ℤ a
        (E8RootSystem.simple i) : ℂ) + (l i : ℂ) = _
  rw [show (E8Complex.e8Pairing.pairingIn ℤ a
      (E8RootSystem.simple i) : ℂ) =
      (E8Killing.pairingInt a (E8RootSystem.simple i) : ℂ) by
    exact (E8Complex.e8Pairing.algebraMap_pairingIn ℤ a
      (E8RootSystem.simple i)).trans
        (E8Killing.pairing_eq_int a (E8RootSystem.simple i))]
  simp only [shiftLabel, rootLabel]
  push_cast
  ring

end

end Submission.E8WeylReduce
