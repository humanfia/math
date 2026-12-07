import Submission.E8CasimirPairs

namespace Submission.E8WeightCombinatorics

open LieAlgebra LieModule
open Submission.E8Complex Submission.E8HighestWeight Submission.E8Killing
open Submission.E8Freudenthal Submission.E8FreudenthalScratch

noncomputable section

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan

def dynkinValue (χ : Module.Dual ℂ H) (i : Fin 8) : ℂ :=
  χ (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i))

theorem weight_ext {χ ψ : Module.Dual ℂ H}
    (h : ∀ i : Fin 8, dynkinValue χ i = dynkinValue ψ i) : χ = ψ := by
  apply LinearMap.ext_on
    (RootPairing.GeckConstruction.span_range_h'_eq_top E8Complex.simpleBase)
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, rfl⟩ := E8Complex.simpleEquiv.surjective i
  exact h j

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem pairingInt_eq_sum_simpleCoeff (a : E8RootSystem.Index) (j : Fin 8) :
    pairingInt a (E8RootSystem.simple j) =
      ∑ i : Fin 8, E8RootSystem.simpleCoeff a i * CartanMatrix.E₈ j i := by
  fin_cases j <;> decide +revert

theorem rootWeight_eq_sum_simple (a : E8RootSystem.Index) :
    (rootWeight a : Module.Dual ℂ H) =
      ∑ i : Fin 8, (E8RootSystem.simpleCoeff a i : ℂ) •
        E8HighestWeight.e8Basis.baseSupp (E8Complex.simpleEquiv i) := by
  apply weight_ext
  intro j
  change rootWeight a
      (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv j)) = _
  rw [rootWeight_h'_simple,
    E8Complex.simpleEquiv_apply, pairing_eq_int]
  simp only [dynkinValue, LinearMap.sum_apply, LinearMap.smul_apply,
    LieAlgebra.Basis.baseSupp_apply_h', smul_eq_mul]
  rw [show pairingInt a (E8RootSystem.simple j) =
      ∑ i : Fin 8, E8RootSystem.simpleCoeff a i * CartanMatrix.E₈ j i from
    pairingInt_eq_sum_simpleCoeff a j]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [show E8HighestWeight.e8Basis.A (E8Complex.simpleEquiv i)
      (E8Complex.simpleEquiv j) = CartanMatrix.E₈ j i by
    exact E8Complex.simpleBase_cartan j i]

def positiveCoeff (a : E8RootSystem.Index) : Fin 8 → ℕ :=
  fun i => (E8RootSystem.simpleCoeff a i).toNat

theorem positiveCoeff_cast {a : E8RootSystem.Index}
    (ha : a ∈ Submission.HighestWeightData.positiveRoots) (i : Fin 8) :
    (positiveCoeff a i : ℤ) = E8RootSystem.simpleCoeff a i := by
  have ha' : ∀ j, 0 ≤ E8RootSystem.simpleCoeff a j := by
    simpa [Submission.HighestWeightData.positiveRoots] using ha
  exact Int.natCast_toNat_eq_self.mpr (ha' i)

theorem positiveCoeff_ne_zero {a : E8RootSystem.Index}
    (ha : a ∈ Submission.HighestWeightData.positiveRoots) :
    positiveCoeff a ≠ 0 := by
  intro hzero
  have hcoeff : E8RootSystem.simpleCoeff a = 0 := by
    funext i
    have hi := congrFun hzero i
    change positiveCoeff a i = 0 at hi
    have hcast := positiveCoeff_cast ha i
    rw [hi] at hcast
    simpa using hcast.symm
  have hlattice : E8RootSystem.latticeRoot a = 0 := by
    funext k
    rw [E8RootSystem.simpleCoeff_reconstruct]
    simp [hcoeff]
  apply E8Complex.e8Pairing.ne_zero a
  change E8Complex.root a = 0
  ext k
  change (E8RootSystem.latticeRoot a k : ℂ) = 0
  rw [show E8RootSystem.latticeRoot a k = 0 by
    exact congrFun hlattice k]
  simp

theorem rootWeight_eq_positive_sum {a : E8RootSystem.Index}
    (ha : a ∈ Submission.HighestWeightData.positiveRoots) :
    (rootWeight a : Module.Dual ℂ H) =
      ∑ i : Fin 8, positiveCoeff a i •
        E8HighestWeight.e8Basis.baseSupp (E8Complex.simpleEquiv i) := by
  rw [rootWeight_eq_sum_simple]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.cast_smul_eq_nsmul ℂ, show (positiveCoeff a i : ℂ) =
      (E8RootSystem.simpleCoeff a i : ℂ) by
        exact_mod_cast positiveCoeff_cast ha i]

def positiveCoeffSupport (a : E8RootSystem.Index) :
    E8Complex.simpleBase.support → ℕ :=
  fun i => positiveCoeff a (E8Complex.simpleEquiv.symm i)

theorem positiveCoeffSupport_ne_zero {a : E8RootSystem.Index}
    (ha : a ∈ Submission.HighestWeightData.positiveRoots) :
    positiveCoeffSupport a ≠ 0 := by
  intro hzero
  apply positiveCoeff_ne_zero ha
  funext i
  have hi := congrFun hzero (E8Complex.simpleEquiv i)
  simpa [positiveCoeffSupport] using hi

theorem rootWeight_eq_positive_support_sum {a : E8RootSystem.Index}
    (ha : a ∈ Submission.HighestWeightData.positiveRoots) :
    (rootWeight a : Module.Dual ℂ H) =
      ∑ i : E8Complex.simpleBase.support,
        positiveCoeffSupport a i • E8HighestWeight.e8Basis.baseSupp i := by
  rw [← E8Complex.simpleEquiv.sum_comp
    (fun i : E8Complex.simpleBase.support =>
      positiveCoeffSupport a i • E8HighestWeight.e8Basis.baseSupp i)]
  simpa [positiveCoeffSupport] using rootWeight_eq_positive_sum ha

theorem chosenRootTriple_e_mem_borelUpper {a : E8RootSystem.Index}
    (ha : a ∈ Submission.HighestWeightData.positiveRoots) :
    (chosenRootTriple a).e ∈ E8HighestWeight.e8Basis.borelUpper := by
  rw [E8HighestWeight.e8Basis.borelUpper_eq]
  apply LieSubmodule.mem_iSup_of_mem (positiveCoeffSupport a)
  apply LieSubmodule.mem_iSup_of_mem (positiveCoeffSupport_ne_zero ha)
  have hweight :
      (∑ i : E8Complex.simpleBase.support,
          positiveCoeffSupport a i •
            (E8HighestWeight.e8Basis.baseSupp i : H → ℂ)) =
        (rootWeight a : H → ℂ) := by
    funext x
    have hx := LinearMap.congr_fun
      (rootWeight_eq_positive_support_sum ha) x
    simpa using hx.symm
  rw [hweight]
  exact (chosenRootTriple a).e_mem

theorem borelUpper_annihilates_of_simple
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule L M] [LieModule ℂ L M]
    {v : M} (hv : ∀ i, ⁅E8HighestWeight.e8Basis.e i, v⁆ = 0)
    {x : L} (hx : x ∈ E8HighestWeight.e8Basis.borelUpper) :
    ⁅x, v⁆ = 0 := by
  change x ∈ LieSubalgebra.lieSpan ℂ L
      (Set.range E8HighestWeight.e8Basis.e) at hx
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hv i
  | zero => simp
  | add x y _ _ hx hy => rw [add_lie, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_lie, hx, smul_zero]
  | lie x y _ _ hx hy =>
      rw [lie_lie, hx, hy]
      simp

theorem chosenRootTriple_e_annihilates_of_simple
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule L M] [LieModule ℂ L M]
    {v : M} (hv : ∀ i, ⁅E8HighestWeight.e8Basis.e i, v⁆ = 0)
    {a : E8RootSystem.Index}
    (ha : a ∈ Submission.HighestWeightData.positiveRoots) :
    ⁅(chosenRootTriple a).e, v⁆ = 0 :=
  borelUpper_annihilates_of_simple hv (chosenRootTriple_e_mem_borelUpper ha)

theorem apply_rootCoroot (χ : Module.Dual ℂ H) (a : E8RootSystem.Index) :
    χ (rootCoroot a) =
      ∑ i : Fin 8, (E8RootSystem.simpleCoeff a i : ℂ) * dynkinValue χ i := by
  rw [rootCoroot_eq_sum_simple, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

end

end Submission.E8WeightCombinatorics
