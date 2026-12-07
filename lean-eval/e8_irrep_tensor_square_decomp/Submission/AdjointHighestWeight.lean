import Submission.E8HighestWeight
import Submission.HighestWeightCyclic
import Submission.HighestWeightQuotient
import Mathlib.RingTheory.TensorProduct.Finite

namespace Submission.AdjointHighestWeight

open RootPairing.GeckConstruction
open Submission.E8Complex Submission.E8HighestWeight Submission.E8RootSystem
open scoped TensorProduct

noncomputable section

abbrev AdjointSpace := Submission.E8Complex.AdjointSpace

def highestRoot : Index :=
  .inl ⟨6, 7, by decide, true, true⟩

def rootVector (a : Index) : AdjointSpace :=
  v E8Complex.simpleBase a

def highestVector : AdjointSpace :=
  rootVector highestRoot

theorem rootVector_ne_zero (a : Index) : rootVector a ≠ 0 := by
  intro h
  have ha := congrFun h (Sum.inr a)
  simp [rootVector, v] at ha

theorem e_lie_rootVector_eq_zero
    (i : E8Complex.simpleBase.support) (a : Index)
    (hneg : a ≠ E8Complex.e8Pairing.reflectionPerm i i)
    (hup : ¬ ∃ b : Index, E8Complex.e8Pairing.root b =
      E8Complex.e8Pairing.root i + E8Complex.e8Pairing.root a) :
    ⁅e8Basis.e i, rootVector a⁆ = 0 := by
  ext j
  rcases j with j | j
  · simp [e8Basis, RootPairing.GeckConstruction.basis, rootVector,
      e, Matrix.mulVec, dotProduct, Pi.single_apply, hneg]
  · have hj : E8Complex.e8Pairing.root j ≠
        E8Complex.e8Pairing.root i + E8Complex.e8Pairing.root a :=
      fun h => hup ⟨j, h⟩
    simp [e8Basis, RootPairing.GeckConstruction.basis, rootVector,
      e, Matrix.mulVec, dotProduct, Pi.single_apply, hj]

theorem e_lie_rootVector_of_add
    {i : E8Complex.simpleBase.support} {a b : Index}
    (hadd : E8Complex.e8Pairing.root b =
      E8Complex.e8Pairing.root i + E8Complex.e8Pairing.root a)
    (hbot : E8Complex.e8Pairing.chainBotCoeff i a = 0) :
    ⁅e8Basis.e i, rootVector a⁆ = rootVector b := by
  simpa [e8Basis, RootPairing.GeckConstruction.basis, rootVector, hbot] using
    (RootPairing.GeckConstruction.e_lie_v_ne (R := ℂ)
      (b := E8Complex.simpleBase) hadd)

theorem highestVector_ne_zero : highestVector ≠ 0 :=
  rootVector_ne_zero highestRoot

theorem highestRoot_simpleCoeff :
    simpleCoeff highestRoot = ![2, 3, 4, 6, 5, 4, 3, 2] := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem no_root_above_highest (i : Fin 8) :
    ¬ ∃ a : Index, latticeRootValue a =
      latticeRootValue (E8RootSystem.simple i) + latticeRootValue highestRoot := by
  decide +revert

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem highestRoot_root_ne_neg_simple (i : Fin 8) :
    latticeRootValue highestRoot ≠ -latticeRootValue (E8RootSystem.simple i) := by
  decide +revert

theorem no_complex_root_above_highest (i : Fin 8) :
    ¬ ∃ a : Index, E8Complex.e8Pairing.root a =
      E8Complex.e8Pairing.root (E8RootSystem.simple i) +
        E8Complex.e8Pairing.root highestRoot := by
  rintro ⟨a, ha⟩
  apply no_root_above_highest i
  refine ⟨a, funext fun k => ?_⟩
  have hk := congrFun ha k
  change (latticeRootValue a k : ℂ) =
    (latticeRootValue (E8RootSystem.simple i) k : ℂ) +
      (latticeRootValue highestRoot k : ℂ) at hk
  exact_mod_cast hk

theorem highestRoot_ne_reflection_simple (i : Fin 8) :
    highestRoot ≠ E8Complex.e8Pairing.reflectionPerm
      (E8RootSystem.simple i) (E8RootSystem.simple i) := by
  intro h
  apply highestRoot_root_ne_neg_simple i
  funext k
  have hroot := congrArg E8Complex.e8Pairing.root h
  rw [E8Complex.e8Pairing.root_reflectionPerm,
    E8Complex.e8Pairing.reflection_apply_self] at hroot
  have hk := congrFun hroot k
  change (latticeRootValue highestRoot k : ℂ) =
    -(latticeRootValue (E8RootSystem.simple i) k : ℂ) at hk
  exact_mod_cast hk

theorem highestVector_raising_fin (i : Fin 8) :
    ⁅e8Basis.e (E8Complex.simpleEquiv i), highestVector⁆ = 0 := by
  ext j
  rcases j with j | j
  · simp [e8Basis, RootPairing.GeckConstruction.basis, highestVector, rootVector,
      e, Matrix.mulVec, dotProduct, Pi.single_apply,
      highestRoot_ne_reflection_simple i]
  · have hj : E8Complex.e8Pairing.root j ≠
        E8Complex.e8Pairing.root (E8RootSystem.simple i) +
          E8Complex.e8Pairing.root highestRoot :=
      fun h => no_complex_root_above_highest i ⟨j, h⟩
    simp [e8Basis, RootPairing.GeckConstruction.basis, highestVector, rootVector,
      e, Matrix.mulVec, dotProduct, Pi.single_apply, hj]

def diagonalCoordinate (a : Index) : Module.Dual ℂ E8HighestWeight.E8Lie where
  toFun x := (x : Matrix (E8Complex.simpleBase.support ⊕ Index)
    (E8Complex.simpleBase.support ⊕ Index) ℂ) (Sum.inr a) (Sum.inr a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rootWeight (a : Index) : Module.Dual ℂ e8Basis.cartan where
  toFun x := diagonalCoordinate a (x : E8HighestWeight.E8Lie)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def highestWeight : Module.Dual ℂ e8Basis.cartan :=
  rootWeight highestRoot

theorem rootVector_weight_h (a : Index) (i : E8Complex.simpleBase.support) :
    ⁅e8Basis.h i, rootVector a⁆ =
      diagonalCoordinate a (e8Basis.h i) • rootVector a := by
  ext j
  rcases j with j | j
  · simp [e8Basis, RootPairing.GeckConstruction.basis, rootVector, v,
      diagonalCoordinate, h, Matrix.mulVec, dotProduct, Pi.single_apply]
  · by_cases hj : j = a <;>
      simp [e8Basis, RootPairing.GeckConstruction.basis, rootVector, v,
        diagonalCoordinate, h, Matrix.mulVec, dotProduct, Pi.single_apply,
        hj]

theorem rootVector_weight_of_mem_cartan (a : Index)
    (x : E8HighestWeight.E8Lie) (hx : x ∈ e8Basis.cartan) :
    ⁅x, rootVector a⁆ = diagonalCoordinate a x • rootVector a := by
  have hxspan : x ∈ Submodule.span ℂ (Set.range e8Basis.h) := by
    rw [← e8Basis.coe_cartan_eq_span]
    exact hx
  refine Submodule.span_induction
    (p := fun y _ => ⁅y, rootVector a⁆ =
      diagonalCoordinate a y • rootVector a) ?_ ?_ ?_ ?_ hxspan
  · intro y hy
    obtain ⟨i, rfl⟩ := hy
    exact rootVector_weight_h a i
  · simp
  · intro y z _ _ hy hz
    rw [add_lie, map_add, add_smul, hy, hz]
  · intro t y _ hy
    rw [smul_lie, map_smul, hy, smul_assoc]

theorem highestVector_weight_h (i : E8Complex.simpleBase.support) :
    ⁅e8Basis.h i, highestVector⁆ =
      diagonalCoordinate highestRoot (e8Basis.h i) • highestVector :=
  rootVector_weight_h highestRoot i

theorem highestVector_weight_of_mem_cartan
    (x : E8HighestWeight.E8Lie) (hx : x ∈ e8Basis.cartan) :
    ⁅x, highestVector⁆ = diagonalCoordinate highestRoot x • highestVector :=
  rootVector_weight_of_mem_cartan highestRoot x hx

theorem rootVector_weight (a : Index) (x : e8Basis.cartan) :
    ⁅(x : E8HighestWeight.E8Lie), rootVector a⁆ =
      rootWeight a x • rootVector a :=
  rootVector_weight_of_mem_cartan a x x.property

theorem highestVector_weight (x : e8Basis.cartan) :
    ⁅(x : E8HighestWeight.E8Lie), highestVector⁆ =
      highestWeight x • highestVector :=
  highestVector_weight_of_mem_cartan x x.property

theorem highestVector_raising (i : E8Complex.simpleBase.support) :
    ⁅e8Basis.e i, highestVector⁆ = 0 := by
  obtain ⟨k, rfl⟩ := E8Complex.simpleEquiv.surjective i
  exact highestVector_raising_fin k

theorem rootWeight_h' (a : Index) (i : E8Complex.simpleBase.support) :
    rootWeight a (e8Basis.h' i) =
      (E8Complex.e8Pairing.pairingIn ℤ a i : ℂ) := by
  change (RootPairing.GeckConstruction.h i)
    (Sum.inr a) (Sum.inr a) = _
  simp [RootPairing.GeckConstruction.h]

theorem highestWeight_h' (i : E8Complex.simpleBase.support) :
    highestWeight (e8Basis.h' i) =
      (E8Complex.e8Pairing.pairingIn ℤ highestRoot i : ℂ) :=
  rootWeight_h' highestRoot i

theorem highestWeight_dynkin (i : Fin 8) :
    highestWeight (e8Basis.h' (E8Complex.simpleEquiv i)) =
      (![0, 0, 0, 0, 0, 0, 0, 1] : Fin 8 → ℂ) i := by
  rw [highestWeight_h']
  change algebraMap ℤ ℂ
    (E8Complex.e8Pairing.pairingIn ℤ highestRoot (E8RootSystem.simple i)) = _
  rw [E8Complex.e8Pairing.algebraMap_pairingIn]
  change E8Complex.dotEquiv.flip
    (E8Complex.coroot (E8RootSystem.simple i))
    (E8Complex.root highestRoot) = _
  rw [E8Complex.pairing_eq_cast_ediv]
  fin_cases i <;>
    norm_num [highestRoot, E8RootSystem.simple, E8RootSystem.dotInt,
      E8RootSystem.latticeRoot, E8RootSystem.latticeRootValue,
      E8RootSystem.pairRoot, E8RootSystem.halfRoot, E8RootSystem.sign,
      Fin.sum_univ_succ] <;> decide

theorem highestVector_cyclic :
    HighestWeightQuotient.cyclicSubmodule
      (R := ℂ) (L := E8HighestWeight.E8Lie) highestVector = ⊤ := by
  let N := HighestWeightQuotient.cyclicSubmodule
    (R := ℂ) (L := E8HighestWeight.E8Lie) highestVector
  have hN : N ≠ ⊥ := by
    intro hbot
    apply highestVector_ne_zero
    have hv : highestVector ∈ N :=
      LieSubmodule.subset_lieSpan (Set.mem_singleton highestVector)
    rw [hbot] at hv
    simpa using hv
  letI : Nontrivial N :=
    (LieSubmodule.nontrivial_iff_ne_bot ℂ E8HighestWeight.E8Lie AdjointSpace).mpr hN
  exact LieSubmodule.eq_top_of_isIrreducible
    ℂ E8HighestWeight.E8Lie AdjointSpace N

def omegaOnePlusRoot (k : Fin 7) : Index :=
  .inl ⟨k.castSucc, 7, k.isLt, true, true⟩

def omegaOneMinusRoot (k : Fin 7) : Index :=
  .inl ⟨k.castSucc, 7, k.isLt, false, true⟩

def omegaOneRaisePlus (i : Fin 8) (k : Fin 7) : Option Index :=
  if i = 2 ∧ k = 0 then some (omegaOnePlusRoot 1)
  else if i = 3 ∧ k = 1 then some (omegaOnePlusRoot 2)
  else if i = 4 ∧ k = 2 then some (omegaOnePlusRoot 3)
  else if i = 5 ∧ k = 3 then some (omegaOnePlusRoot 4)
  else if i = 6 ∧ k = 4 then some (omegaOnePlusRoot 5)
  else if i = 7 ∧ k = 5 then some (omegaOnePlusRoot 6)
  else none

def omegaOneRaiseMinus (i : Fin 8) (k : Fin 7) : Option Index :=
  if i = 1 ∧ k = 0 then some (omegaOnePlusRoot 1)
  else if i = 1 ∧ k = 1 then some (omegaOnePlusRoot 0)
  else if i = 2 ∧ k = 1 then some (omegaOneMinusRoot 0)
  else if i = 3 ∧ k = 2 then some (omegaOneMinusRoot 1)
  else if i = 4 ∧ k = 3 then some (omegaOneMinusRoot 2)
  else if i = 5 ∧ k = 4 then some (omegaOneMinusRoot 3)
  else if i = 6 ∧ k = 5 then some (omegaOneMinusRoot 4)
  else if i = 7 ∧ k = 6 then some (omegaOneMinusRoot 5)
  else none

theorem rootLattice_eq_iff (u v : RootLattice) :
    u = v ↔ ∀ i, u i = v i :=
  funext_iff

theorem rootLattice_ne_iff (u v : RootLattice) :
    u ≠ v ↔ ¬ ∀ i, u i = v i :=
  not_congr (rootLattice_eq_iff u v)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem omegaOneRaisePlus_spec (i : Fin 8) (k : Fin 7) :
    match omegaOneRaisePlus i k with
    | some a => latticeRootValue a =
        latticeRootValue (E8RootSystem.simple i) +
          latticeRootValue (omegaOnePlusRoot k)
    | none => ¬ ∃ a : Index, latticeRootValue a =
        latticeRootValue (E8RootSystem.simple i) +
          latticeRootValue (omegaOnePlusRoot k) := by
  fin_cases i <;> fin_cases k <;>
    simp [omegaOneRaisePlus, rootLattice_eq_iff] <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem omegaOneRaiseMinus_spec (i : Fin 8) (k : Fin 7) :
    match omegaOneRaiseMinus i k with
    | some a => latticeRootValue a =
        latticeRootValue (E8RootSystem.simple i) +
          latticeRootValue (omegaOneMinusRoot k)
    | none => ¬ ∃ a : Index, latticeRootValue a =
        latticeRootValue (E8RootSystem.simple i) +
          latticeRootValue (omegaOneMinusRoot k) := by
  fin_cases i <;> fin_cases k <;>
    simp [omegaOneRaiseMinus, rootLattice_eq_iff] <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem omegaOnePlus_ne_neg_simple (i : Fin 8) (k : Fin 7) :
    latticeRootValue (omegaOnePlusRoot k) ≠
      -latticeRootValue (E8RootSystem.simple i) := by
  rw [rootLattice_ne_iff]
  fin_cases i <;> fin_cases k <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem omegaOneMinus_ne_neg_simple (i : Fin 8) (k : Fin 7) :
    latticeRootValue (omegaOneMinusRoot k) ≠
      -latticeRootValue (E8RootSystem.simple i) := by
  rw [rootLattice_ne_iff]
  fin_cases i <;> fin_cases k <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem omegaOneRaisePlus_no_lower (i : Fin 8) (k : Fin 7) (a : Index)
    (h : omegaOneRaisePlus i k = some a) :
    ¬ ∃ b : Index, latticeRootValue b =
      latticeRootValue (omegaOnePlusRoot k) -
        latticeRootValue (E8RootSystem.simple i) := by
  fin_cases i <;> fin_cases k <;>
    simp_all [omegaOneRaisePlus, rootLattice_eq_iff] <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem omegaOneRaiseMinus_no_lower (i : Fin 8) (k : Fin 7) (a : Index)
    (h : omegaOneRaiseMinus i k = some a) :
    ¬ ∃ b : Index, latticeRootValue b =
      latticeRootValue (omegaOneMinusRoot k) -
        latticeRootValue (E8RootSystem.simple i) := by
  fin_cases i <;> fin_cases k <;>
    simp_all [omegaOneRaiseMinus, rootLattice_eq_iff] <;> decide

theorem complex_root_add_of_lattice_add {a b c : Index}
    (h : latticeRootValue a = latticeRootValue b + latticeRootValue c) :
    E8Complex.e8Pairing.root a =
      E8Complex.e8Pairing.root b + E8Complex.e8Pairing.root c := by
  funext i
  change (latticeRootValue a i : ℂ) =
    (latticeRootValue b i : ℂ) + (latticeRootValue c i : ℂ)
  exact_mod_cast congrFun h i

theorem no_complex_root_add_of_no_lattice_add {b c : Index}
    (h : ¬ ∃ a : Index, latticeRootValue a =
      latticeRootValue b + latticeRootValue c) :
    ¬ ∃ a : Index, E8Complex.e8Pairing.root a =
      E8Complex.e8Pairing.root b + E8Complex.e8Pairing.root c := by
  rintro ⟨a, ha⟩
  apply h
  refine ⟨a, funext fun i => ?_⟩
  have hi := congrFun ha i
  change (latticeRootValue a i : ℂ) =
    (latticeRootValue b i : ℂ) + (latticeRootValue c i : ℂ) at hi
  exact_mod_cast hi

theorem ne_reflection_simple_of_lattice_ne_neg (a : Index) (i : Fin 8)
    (h : latticeRootValue a ≠ -latticeRootValue (E8RootSystem.simple i)) :
    a ≠ E8Complex.e8Pairing.reflectionPerm
      (E8RootSystem.simple i) (E8RootSystem.simple i) := by
  intro hai
  apply h
  funext k
  have hroot := congrArg E8Complex.e8Pairing.root hai
  rw [E8Complex.e8Pairing.root_reflectionPerm,
    E8Complex.e8Pairing.reflection_apply_self] at hroot
  have hk := congrFun hroot k
  change (latticeRootValue a k : ℂ) =
    -(latticeRootValue (E8RootSystem.simple i) k : ℂ) at hk
  exact_mod_cast hk

theorem chainBotCoeff_eq_zero_of_no_lattice_lower (i : Fin 8) (a : Index)
    (h : ¬ ∃ b : Index, latticeRootValue b =
      latticeRootValue a - latticeRootValue (E8RootSystem.simple i)) :
    E8Complex.e8Pairing.chainBotCoeff (E8RootSystem.simple i) a = 0 := by
  rw [E8Complex.e8Pairing.chainBotCoeff_eq_zero_iff]
  right
  rintro ⟨b, hb⟩
  apply h
  refine ⟨b, funext fun k => ?_⟩
  have hk := congrFun hb k
  change (latticeRootValue b k : ℂ) =
    (latticeRootValue a k : ℂ) -
      (latticeRootValue (E8RootSystem.simple i) k : ℂ) at hk
  exact_mod_cast hk

theorem omegaOneRaisePlus_action (i : Fin 8) (k : Fin 7) :
    ⁅e8Basis.e (E8Complex.simpleEquiv i),
      rootVector (omegaOnePlusRoot k)⁆ =
      match omegaOneRaisePlus i k with
      | some a => rootVector a
      | none => 0 := by
  cases hraise : omegaOneRaisePlus i k with
  | none =>
      simp only
      apply e_lie_rootVector_eq_zero
      · exact ne_reflection_simple_of_lattice_ne_neg
          (omegaOnePlusRoot k) i (omegaOnePlus_ne_neg_simple i k)
      · apply no_complex_root_add_of_no_lattice_add
        simpa [hraise] using omegaOneRaisePlus_spec i k
  | some a =>
      simp only
      apply e_lie_rootVector_of_add
      · apply complex_root_add_of_lattice_add
        simpa [hraise] using omegaOneRaisePlus_spec i k
      · simpa using chainBotCoeff_eq_zero_of_no_lattice_lower i
          (omegaOnePlusRoot k) (omegaOneRaisePlus_no_lower i k a hraise)

theorem omegaOneRaiseMinus_action (i : Fin 8) (k : Fin 7) :
    ⁅e8Basis.e (E8Complex.simpleEquiv i),
      rootVector (omegaOneMinusRoot k)⁆ =
      match omegaOneRaiseMinus i k with
      | some a => rootVector a
      | none => 0 := by
  cases hraise : omegaOneRaiseMinus i k with
  | none =>
      simp only
      apply e_lie_rootVector_eq_zero
      · exact ne_reflection_simple_of_lattice_ne_neg
          (omegaOneMinusRoot k) i (omegaOneMinus_ne_neg_simple i k)
      · apply no_complex_root_add_of_no_lattice_add
        simpa [hraise] using omegaOneRaiseMinus_spec i k
  | some a =>
      simp only
      apply e_lie_rootVector_of_add
      · apply complex_root_add_of_lattice_add
        simpa [hraise] using omegaOneRaiseMinus_spec i k
      · simpa using chainBotCoeff_eq_zero_of_no_lattice_lower i
          (omegaOneMinusRoot k) (omegaOneRaiseMinus_no_lower i k a hraise)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem omegaOne_pairing (k : Fin 7) (i : Fin 8) :
    (E8Complex.e8Pairing.pairingIn ℤ (omegaOnePlusRoot k)
        (E8RootSystem.simple i) : ℂ) +
      (E8Complex.e8Pairing.pairingIn ℤ (omegaOneMinusRoot k)
        (E8RootSystem.simple i) : ℂ) =
        (![1, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℂ) i := by
  change algebraMap ℤ ℂ
      (E8Complex.e8Pairing.pairingIn ℤ (omegaOnePlusRoot k)
        (E8RootSystem.simple i)) +
    algebraMap ℤ ℂ
      (E8Complex.e8Pairing.pairingIn ℤ (omegaOneMinusRoot k)
        (E8RootSystem.simple i)) = _
  rw [E8Complex.e8Pairing.algebraMap_pairingIn,
    E8Complex.e8Pairing.algebraMap_pairingIn]
  change E8Complex.dotEquiv.flip
      (E8Complex.coroot (E8RootSystem.simple i))
      (E8Complex.root (omegaOnePlusRoot k)) +
    E8Complex.dotEquiv.flip
      (E8Complex.coroot (E8RootSystem.simple i))
      (E8Complex.root (omegaOneMinusRoot k)) = _
  rw [E8Complex.pairing_eq_cast_ediv, E8Complex.pairing_eq_cast_ediv]
  fin_cases k <;> fin_cases i <;>
    norm_num [omegaOnePlusRoot, omegaOneMinusRoot, E8RootSystem.simple,
      E8RootSystem.dotInt, E8RootSystem.latticeRoot,
      E8RootSystem.latticeRootValue, E8RootSystem.pairRoot,
      E8RootSystem.halfRoot, E8RootSystem.sign, Fin.sum_univ_succ] <;>
    simp_all

def omegaOneWeight : Module.Dual ℂ e8Basis.cartan :=
  rootWeight (omegaOnePlusRoot 0) + rootWeight (omegaOneMinusRoot 0)

theorem omegaOneWeight_dynkin (i : Fin 8) :
    omegaOneWeight (e8Basis.h' (E8Complex.simpleEquiv i)) =
      (![1, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℂ) i := by
  simp [omegaOneWeight, rootWeight_h', omegaOne_pairing]

theorem omegaOne_pair_weight (k : Fin 7) :
    rootWeight (omegaOnePlusRoot k) + rootWeight (omegaOneMinusRoot k) =
      omegaOneWeight := by
  apply LinearMap.ext_on
    (RootPairing.GeckConstruction.span_range_h'_eq_top E8Complex.simpleBase)
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, rfl⟩ := E8Complex.simpleEquiv.surjective i
  change rootWeight (omegaOnePlusRoot k)
      (e8Basis.h' (E8Complex.simpleEquiv j)) +
    rootWeight (omegaOneMinusRoot k)
      (e8Basis.h' (E8Complex.simpleEquiv j)) =
    rootWeight (omegaOnePlusRoot 0)
      (e8Basis.h' (E8Complex.simpleEquiv j)) +
    rootWeight (omegaOneMinusRoot 0)
      (e8Basis.h' (E8Complex.simpleEquiv j))
  rw [rootWeight_h', rootWeight_h', rootWeight_h', rootWeight_h']
  simp only [E8Complex.simpleEquiv_apply]
  rw [omegaOne_pairing k j, omegaOne_pairing 0 j]

def omegaOneCoeff : Fin 7 → ℂ :=
  ![1, -1, 1, -1, 1, -1, 1]

def omegaOnePair (k : Fin 7) : AdjointSpace ⊗[ℂ] AdjointSpace :=
  rootVector (omegaOnePlusRoot k) ⊗ₜ[ℂ] rootVector (omegaOneMinusRoot k) +
    rootVector (omegaOneMinusRoot k) ⊗ₜ[ℂ] rootVector (omegaOnePlusRoot k)

theorem omegaOnePair_weight (k : Fin 7) (x : e8Basis.cartan) :
    ⁅(x : E8HighestWeight.E8Lie), omegaOnePair k⁆ =
      omegaOneWeight x • omegaOnePair k := by
  have hw := LinearMap.congr_fun (omegaOne_pair_weight k) x
  change rootWeight (omegaOnePlusRoot k) x +
    rootWeight (omegaOneMinusRoot k) x = omegaOneWeight x at hw
  have hplus :
      ⁅(x : E8HighestWeight.E8Lie),
        rootVector (omegaOnePlusRoot k) ⊗ₜ[ℂ]
          rootVector (omegaOneMinusRoot k)⁆ =
        ⁅(x : E8HighestWeight.E8Lie), rootVector (omegaOnePlusRoot k)⁆ ⊗ₜ[ℂ]
            rootVector (omegaOneMinusRoot k) +
          rootVector (omegaOnePlusRoot k) ⊗ₜ[ℂ]
            ⁅(x : E8HighestWeight.E8Lie), rootVector (omegaOneMinusRoot k)⁆ :=
    TensorProduct.LieModule.lie_tmul_right (R := ℂ) _ _ _
  have hminus :
      ⁅(x : E8HighestWeight.E8Lie),
        rootVector (omegaOneMinusRoot k) ⊗ₜ[ℂ]
          rootVector (omegaOnePlusRoot k)⁆ =
        ⁅(x : E8HighestWeight.E8Lie), rootVector (omegaOneMinusRoot k)⁆ ⊗ₜ[ℂ]
            rootVector (omegaOnePlusRoot k) +
          rootVector (omegaOneMinusRoot k) ⊗ₜ[ℂ]
            ⁅(x : E8HighestWeight.E8Lie), rootVector (omegaOnePlusRoot k)⁆ :=
    TensorProduct.LieModule.lie_tmul_right (R := ℂ) _ _ _
  rw [omegaOnePair, lie_add, hplus, hminus]
  simp_rw [rootVector_weight]
  simp_rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  rw [← add_smul, ← add_smul, hw,
    add_comm (rootWeight (omegaOneMinusRoot k) x)
      (rootWeight (omegaOnePlusRoot k) x), hw, smul_add]

def omegaOneVector : AdjointSpace ⊗[ℂ] AdjointSpace :=
  ∑ k, omegaOneCoeff k • omegaOnePair k

theorem omegaOneVector_weight (x : e8Basis.cartan) :
    ⁅(x : E8HighestWeight.E8Lie), omegaOneVector⁆ =
      omegaOneWeight x • omegaOneVector := by
  rw [omegaOneVector, lie_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  calc
    ⁅(x : E8HighestWeight.E8Lie), omegaOneCoeff k • omegaOnePair k⁆ =
        omegaOneCoeff k • ⁅(x : E8HighestWeight.E8Lie), omegaOnePair k⁆ :=
      lie_smul (R := ℂ) (L := E8HighestWeight.E8Lie)
        (M := AdjointSpace ⊗[ℂ] AdjointSpace) _ _ _
    _ = omegaOneCoeff k • (omegaOneWeight x • omegaOnePair k) := by
      rw [omegaOnePair_weight]
    _ = omegaOneWeight x • (omegaOneCoeff k • omegaOnePair k) :=
      smul_comm _ _ _

theorem omegaOnePair_raising_fin (i : Fin 8) (k : Fin 7) :
    ⁅e8Basis.e (E8Complex.simpleEquiv i), omegaOnePair k⁆ =
      ((match omegaOneRaisePlus i k with
        | some a => rootVector a
        | none => 0) ⊗ₜ[ℂ] rootVector (omegaOneMinusRoot k) +
        rootVector (omegaOnePlusRoot k) ⊗ₜ[ℂ]
          (match omegaOneRaiseMinus i k with
          | some a => rootVector a
          | none => 0)) +
      ((match omegaOneRaiseMinus i k with
        | some a => rootVector a
        | none => 0) ⊗ₜ[ℂ] rootVector (omegaOnePlusRoot k) +
        rootVector (omegaOneMinusRoot k) ⊗ₜ[ℂ]
          (match omegaOneRaisePlus i k with
          | some a => rootVector a
          | none => 0)) := by
  have hplus :
      ⁅e8Basis.e (E8Complex.simpleEquiv i),
        rootVector (omegaOnePlusRoot k) ⊗ₜ[ℂ]
          rootVector (omegaOneMinusRoot k)⁆ =
        ⁅e8Basis.e (E8Complex.simpleEquiv i), rootVector (omegaOnePlusRoot k)⁆ ⊗ₜ[ℂ]
            rootVector (omegaOneMinusRoot k) +
          rootVector (omegaOnePlusRoot k) ⊗ₜ[ℂ]
            ⁅e8Basis.e (E8Complex.simpleEquiv i), rootVector (omegaOneMinusRoot k)⁆ :=
    TensorProduct.LieModule.lie_tmul_right (R := ℂ) _ _ _
  have hminus :
      ⁅e8Basis.e (E8Complex.simpleEquiv i),
        rootVector (omegaOneMinusRoot k) ⊗ₜ[ℂ]
          rootVector (omegaOnePlusRoot k)⁆ =
        ⁅e8Basis.e (E8Complex.simpleEquiv i), rootVector (omegaOneMinusRoot k)⁆ ⊗ₜ[ℂ]
            rootVector (omegaOnePlusRoot k) +
          rootVector (omegaOneMinusRoot k) ⊗ₜ[ℂ]
            ⁅e8Basis.e (E8Complex.simpleEquiv i), rootVector (omegaOnePlusRoot k)⁆ :=
    TensorProduct.LieModule.lie_tmul_right (R := ℂ) _ _ _
  rw [omegaOnePair, lie_add, hplus, hminus,
    omegaOneRaisePlus_action, omegaOneRaiseMinus_action]

theorem omegaOneSummand_raising_fin (i : Fin 8) (k : Fin 7) :
    ⁅e8Basis.e (E8Complex.simpleEquiv i), omegaOneCoeff k • omegaOnePair k⁆ =
      omegaOneCoeff k • ⁅e8Basis.e (E8Complex.simpleEquiv i), omegaOnePair k⁆ :=
  lie_smul (R := ℂ) (L := E8HighestWeight.E8Lie)
    (M := AdjointSpace ⊗[ℂ] AdjointSpace) _ _ _

theorem omegaOneVector_raising_fin (i : Fin 8) :
    ⁅e8Basis.e (E8Complex.simpleEquiv i), omegaOneVector⁆ = 0 := by
  rw [omegaOneVector, lie_sum]
  simp_rw [omegaOneSummand_raising_fin, omegaOnePair_raising_fin]
  fin_cases i <;>
    simp [omegaOneRaisePlus, omegaOneRaiseMinus, omegaOneCoeff,
      Fin.sum_univ_succ] <;> abel

theorem omegaOneVector_raising (i : E8Complex.simpleBase.support) :
    ⁅e8Basis.e i, omegaOneVector⁆ = 0 := by
  obtain ⟨k, rfl⟩ := E8Complex.simpleEquiv.surjective i
  exact omegaOneVector_raising_fin k

def tensorCoordinate (a b : Index) :
    (AdjointSpace ⊗[ℂ] AdjointSpace) →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    ((LinearMap.proj (Sum.inr a)).smulRight (LinearMap.proj (Sum.inr b)))

@[simp]
theorem tensorCoordinate_rootVector (a b c d : Index) :
    tensorCoordinate a b
      (rootVector c ⊗ₜ[ℂ] rootVector d) =
        (if c = a then 1 else 0) * (if d = b then 1 else 0) := by
  by_cases hca : c = a <;> by_cases hdb : d = b <;>
    simp [tensorCoordinate, rootVector, v, hca, hdb]

theorem omegaOneVector_ne_zero : omegaOneVector ≠ 0 := by
  intro h
  have hc := congrArg
    (tensorCoordinate (omegaOnePlusRoot 0) (omegaOneMinusRoot 0)) h
  simp [omegaOneVector, omegaOnePair, omegaOneCoeff, Fin.sum_univ_succ] at hc
  norm_num [omegaOnePlusRoot, omegaOneMinusRoot] at hc
  have h2 : (2 : Fin 7) ≠ 0 := by decide
  have h3 : (3 : Fin 7) ≠ 0 := by decide
  have h4 : (4 : Fin 7) ≠ 0 := by decide
  have h5 : (5 : Fin 7) ≠ 0 := by decide
  have h6 : (6 : Fin 7) ≠ 0 := by decide
  simp [h2, h3, h4, h5, h6] at hc

theorem tmul_ne_zero
    {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N]
    (v : M) (w : N) (hv : v ≠ 0) (hw : w ≠ 0) :
    v ⊗ₜ[ℂ] w ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one ℂ hw
  let B : M →ₗ[ℂ] N →ₗ[ℂ] ℂ := LinearMap.smulRight f g
  intro hzero
  have h := congrArg (TensorProduct.lift B) hzero
  simp [B, hf, hg] at h

abbrev TargetAmbient :=
  (AdjointSpace ⊗[ℂ] AdjointSpace) ⊗[ℂ] AdjointSpace

def targetVector : TargetAmbient :=
  omegaOneVector ⊗ₜ[ℂ] highestVector

def targetWeight : Module.Dual ℂ e8Basis.cartan :=
  omegaOneWeight + highestWeight

theorem targetVector_ne_zero : targetVector ≠ 0 :=
  tmul_ne_zero omegaOneVector highestVector
    omegaOneVector_ne_zero highestVector_ne_zero

theorem targetVector_weight (x : e8Basis.cartan) :
    ⁅(x : E8HighestWeight.E8Lie), targetVector⁆ =
      targetWeight x • targetVector := by
  have htensor :
      ⁅(x : E8HighestWeight.E8Lie), omegaOneVector ⊗ₜ[ℂ] highestVector⁆ =
        ⁅(x : E8HighestWeight.E8Lie), omegaOneVector⁆ ⊗ₜ[ℂ] highestVector +
          omegaOneVector ⊗ₜ[ℂ] ⁅(x : E8HighestWeight.E8Lie), highestVector⁆ :=
    TensorProduct.LieModule.lie_tmul_right (R := ℂ) _ _ _
  rw [targetVector, htensor, omegaOneVector_weight, highestVector_weight]
  calc
    (omegaOneWeight x • omegaOneVector) ⊗ₜ[ℂ] highestVector +
        omegaOneVector ⊗ₜ[ℂ] (highestWeight x • highestVector) =
      omegaOneWeight x • (omegaOneVector ⊗ₜ[ℂ] highestVector) +
        highestWeight x • (omegaOneVector ⊗ₜ[ℂ] highestVector) := by
      rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul,
        TensorProduct.tmul_smul]
    _ = (omegaOneWeight x + highestWeight x) •
        (omegaOneVector ⊗ₜ[ℂ] highestVector) := (add_smul _ _ _).symm
    _ = targetWeight x • targetVector := rfl

theorem targetVector_raising (i : E8Complex.simpleBase.support) :
    ⁅e8Basis.e i, targetVector⁆ = 0 := by
  have htensor :
      ⁅e8Basis.e i, omegaOneVector ⊗ₜ[ℂ] highestVector⁆ =
        ⁅e8Basis.e i, omegaOneVector⁆ ⊗ₜ[ℂ] highestVector +
          omegaOneVector ⊗ₜ[ℂ] ⁅e8Basis.e i, highestVector⁆ :=
    TensorProduct.LieModule.lie_tmul_right (R := ℂ) _ _ _
  rw [targetVector, htensor, omegaOneVector_raising, highestVector_raising]
  simp

theorem targetWeight_dynkin (i : Fin 8) :
    targetWeight (e8Basis.h' (E8Complex.simpleEquiv i)) =
      (![1, 0, 0, 0, 0, 0, 0, 1] : Fin 8 → ℂ) i := by
  fin_cases i <;>
    simp [targetWeight, omegaOneWeight_dynkin, highestWeight_dynkin]

theorem exists_target_irreducible_subquotient :
    ∃ N : LieSubmodule ℂ E8HighestWeight.E8Lie
        (HighestWeightQuotient.cyclicSubmodule
          (R := ℂ) (L := E8HighestWeight.E8Lie) targetVector),
      let q := LieSubmodule.Quotient.mk' N
        (HighestWeightQuotient.cyclicVector
          (R := ℂ) (L := E8HighestWeight.E8Lie) targetVector)
      IsCoatom N ∧ q ≠ 0 ∧
      LieModule.IsIrreducible ℂ E8HighestWeight.E8Lie
        (HighestWeightQuotient.cyclicSubmodule
          (R := ℂ) (L := E8HighestWeight.E8Lie) targetVector ⧸ N) ∧
      (∀ x : e8Basis.cartan,
        ⁅(x : E8HighestWeight.E8Lie), q⁆ = targetWeight x • q) ∧
      ∀ i, ⁅e8Basis.e i, q⁆ = 0 := by
  exact HighestWeightQuotient.exists_irreducible_highestWeight_subquotient
    e8Basis targetVector targetVector_ne_zero targetWeight
      targetVector_weight targetVector_raising

noncomputable def targetKernel : LieSubmodule ℂ E8HighestWeight.E8Lie
    (HighestWeightQuotient.cyclicSubmodule
      (R := ℂ) (L := E8HighestWeight.E8Lie) targetVector) :=
  Classical.choose exists_target_irreducible_subquotient

abbrev TargetModule :=
  HighestWeightQuotient.cyclicSubmodule
    (R := ℂ) (L := E8HighestWeight.E8Lie) targetVector ⧸ targetKernel

noncomputable def targetHighestVector : TargetModule :=
  LieSubmodule.Quotient.mk' targetKernel
    (HighestWeightQuotient.cyclicVector
      (R := ℂ) (L := E8HighestWeight.E8Lie) targetVector)

theorem targetKernel_spec :
    IsCoatom targetKernel ∧ targetHighestVector ≠ 0 ∧
      LieModule.IsIrreducible ℂ E8HighestWeight.E8Lie TargetModule ∧
      (∀ x : e8Basis.cartan,
        ⁅(x : E8HighestWeight.E8Lie), targetHighestVector⁆ =
          targetWeight x • targetHighestVector) ∧
      ∀ i, ⁅e8Basis.e i, targetHighestVector⁆ = 0 :=
  Classical.choose_spec exists_target_irreducible_subquotient

theorem targetHighestVector_ne_zero : targetHighestVector ≠ 0 :=
  targetKernel_spec.2.1

theorem targetModule_isIrreducible :
    LieModule.IsIrreducible ℂ E8HighestWeight.E8Lie TargetModule :=
  targetKernel_spec.2.2.1

theorem targetHighestVector_weight (x : e8Basis.cartan) :
    ⁅(x : E8HighestWeight.E8Lie), targetHighestVector⁆ =
      targetWeight x • targetHighestVector :=
  targetKernel_spec.2.2.2.1 x

theorem targetHighestVector_raising (i : E8Complex.simpleBase.support) :
    ⁅e8Basis.e i, targetHighestVector⁆ = 0 :=
  targetKernel_spec.2.2.2.2 i

theorem targetModule_nontrivial : Nontrivial TargetModule := by
  letI : LieModule.IsIrreducible ℂ E8HighestWeight.E8Lie TargetModule :=
    targetModule_isIrreducible
  exact LieModule.nontrivial_of_isIrreducible ℂ E8HighestWeight.E8Lie TargetModule

theorem targetHighestVector_cyclic
    (N : LieSubmodule ℂ E8HighestWeight.E8Lie TargetModule)
    (hN : targetHighestVector ∈ N) : N = ⊤ := by
  letI : LieModule.IsIrreducible ℂ E8HighestWeight.E8Lie TargetModule :=
    targetModule_isIrreducible
  have hNbot : N ≠ ⊥ := by
    intro hbot
    apply targetHighestVector_ne_zero
    have : targetHighestVector ∈
        (⊥ : LieSubmodule ℂ E8HighestWeight.E8Lie TargetModule) := by
      simpa [hbot] using hN
    exact (LieSubmodule.mem_bot targetHighestVector).mp this
  exact (IsSimpleOrder.eq_bot_or_eq_top N).resolve_left hNbot

theorem targetHighestVector_lieSpan_eq_top :
    LieSubmodule.lieSpan ℂ E8HighestWeight.E8Lie {targetHighestVector} = ⊤ :=
  targetHighestVector_cyclic _ (LieSubmodule.subset_lieSpan rfl)

theorem targetHighestVector_loweringCyclic_eq_top :
    (HighestWeightCyclic.loweringCyclic e8Basis targetHighestVector :
      Submodule ℂ TargetModule) = ⊤ :=
  HighestWeightCyclic.loweringCyclic_eq_top_of_cyclic e8Basis
    targetHighestVector targetWeight targetHighestVector_weight
    targetHighestVector_raising targetHighestVector_lieSpan_eq_top

theorem targetHighestWeight_multiplicity :
    Module.finrank ℂ (LieModule.genWeightSpace TargetModule targetWeight) = 1 :=
  HighestWeightCyclic.finrank_genWeightSpace_eq_one_of_loweringCyclic_eq_top
    e8Basis targetHighestVector targetWeight targetHighestVector_weight
    targetHighestVector_ne_zero targetHighestVector_loweringCyclic_eq_top

set_option synthInstance.maxHeartbeats 200000 in
theorem targetModule_finrank_pos : 0 < Module.finrank ℂ TargetModule := by
  letI : Nontrivial TargetModule := targetModule_nontrivial
  let C := HighestWeightQuotient.cyclicSubmodule
    (R := ℂ) (L := E8HighestWeight.E8Lie) targetVector
  letI : Module.Finite ℂ C :=
    FiniteDimensional.of_injective (K := ℂ) (V := C) (V₂ := TargetAmbient)
      C.incl.toLinearMap C.injective_incl
  letI : Module.Finite ℂ TargetModule :=
    FiniteDimensional.of_surjective (K := ℂ) (V := C) (V₂ := TargetModule)
      (LieSubmodule.Quotient.mk' targetKernel).toLinearMap
      (LieSubmodule.Quotient.surjective_mk' targetKernel)
  exact Module.finrank_pos

end

end Submission.AdjointHighestWeight
