import Submission.E8Complex
import Submission.HighestWeight
import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basis

namespace Submission.E8HighestWeight

open LieModule RootPairing.GeckConstruction
open Submission.E8Complex

noncomputable section

abbrev E8Lie := lieAlgebra simpleBase

noncomputable abbrev e8Basis := basis simpleBase

/-- Coefficients of the sum of the E8 fundamental coweights in the simple
coroot basis. -/
def rhoCoeff : Fin 8 → ℤ :=
  ![46, 68, 91, 135, 110, 84, 57, 29]

theorem rhoCoeff_cartan (i : Fin 8) :
    ∑ j, rhoCoeff j * CartanMatrix.E₈ i j = 1 := by
  fin_cases i <;> norm_num [rhoCoeff, CartanMatrix.E₈, Fin.sum_univ_succ]

def heightCoeff (i : simpleBase.support) : ℤ :=
  rhoCoeff (simpleEquiv.symm i)

theorem heightCoeff_cartan (i : simpleBase.support) :
    ∑ j, heightCoeff j * e8Basis.A i j = 1 := by
  let k := simpleEquiv.symm i
  have hi : i = simpleEquiv k := (simpleEquiv.apply_symm_apply i).symm
  rw [hi, ← simpleEquiv.sum_comp
    (fun j => heightCoeff j * e8Basis.A (simpleEquiv k) j)]
  simp only [heightCoeff, Equiv.symm_apply_apply]
  have hentry (j : Fin 8) :
      e8Basis.A (simpleEquiv k) (simpleEquiv j) = CartanMatrix.E₈ k j := by
    calc
      e8Basis.A (simpleEquiv k) (simpleEquiv j) = CartanMatrix.E₈ j k :=
        simpleBase_cartan j k
      _ = CartanMatrix.E₈ k j := by
        simpa using congrFun (congrFun CartanMatrix.E₈_transpose k) j
  simp_rw [hentry]
  exact rhoCoeff_cartan k

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  [LieRingModule E8Lie M] [LieModule ℂ E8Lie M]
  [FiniteDimensional ℂ M] [Nontrivial M]

/-- Every nonzero finite-dimensional module for the concrete E8 Lie algebra
contains a highest-weight vector for the checked simple system. -/
theorem exists_highest_weight_vector :
    ∃ (χ : Weight ℂ e8Basis.cartan M) (v : M),
      v ≠ 0 ∧
      (∀ x : e8Basis.cartan, ⁅(x : E8Lie), v⁆ = χ x • v) ∧
      ∀ i, ⁅e8Basis.e i, v⁆ = 0 := by
  exact Submission.HighestWeight.exists_highest_weight_vector
    (M := M) e8Basis heightCoeff heightCoeff_cartan

/-- Concrete E8 form of the cyclic highest-line irreducibility criterion. -/
theorem isIrreducible_of_cyclic_highest_line (v₀ : M)
    (cyclic : ∀ N : LieSubmodule ℂ E8Lie M, v₀ ∈ N → N = ⊤)
    (highest_line : ∀ v : M, (∀ i, ⁅e8Basis.e i, v⁆ = 0) →
      ∃ a : ℂ, v = a • v₀) :
    LieModule.IsIrreducible ℂ E8Lie M := by
  exact Submission.HighestWeight.isIrreducible_of_cyclic_highest_line
    (M := M) e8Basis heightCoeff heightCoeff_cartan v₀ cyclic highest_line

end

end Submission.E8HighestWeight
