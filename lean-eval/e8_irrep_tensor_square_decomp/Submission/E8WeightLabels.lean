import Submission.E8TargetWeights

namespace Submission.E8WeightLabels

open LieModule Module
open Submission.E8Complex Submission.E8HighestWeight
open Submission.E8WeightCombinatorics

noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan
abbrev ZLabel := Fin 8 → ℤ

def cartanBasisSupport :
    Module.Basis E8Complex.simpleBase.support ℂ H :=
  (Module.Basis.span E8HighestWeight.e8Basis.linInd).map
    (LinearEquiv.ofEq _ _
      E8HighestWeight.e8Basis.coe_cartan_eq_span).symm

def cartanBasis : Module.Basis (Fin 8) ℂ H :=
  cartanBasisSupport.reindex E8Complex.simpleEquiv.symm

@[simp]
theorem cartanBasis_apply (i : Fin 8) :
    cartanBasis i =
      E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i) := by
  apply Subtype.ext
  simp [cartanBasis, cartanBasisSupport,
    Module.Basis.reindex_apply]
  apply Subtype.ext
  rfl

def weightOfLabel (l : ZLabel) : Module.Dual ℂ H :=
  ∑ i : Fin 8, (l i : ℂ) • cartanBasis.coord i

@[simp]
theorem dynkinValue_weightOfLabel (l : ZLabel) (i : Fin 8) :
    dynkinValue (weightOfLabel l) i = (l i : ℂ) := by
  classical
  simp only [dynkinValue, weightOfLabel, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, ← cartanBasis_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

theorem weightOfLabel_injective : Function.Injective weightOfLabel := by
  intro l k hlk
  funext i
  have hi := congrArg (fun χ : Module.Dual ℂ H => dynkinValue χ i) hlk
  rw [dynkinValue_weightOfLabel, dynkinValue_weightOfLabel] at hi
  exact_mod_cast hi

def reflectLabel (i : Fin 8) (l : ZLabel) : ZLabel :=
  fun j => l j - l i * CartanMatrix.E₈ i j

theorem reflectLabel_apply (i : Fin 8) (l : ZLabel) (j : Fin 8) :
    reflectLabel i l j = l j - l i * CartanMatrix.E₈ i j :=
  rfl

theorem cartan_entry (i j : Fin 8) :
    E8HighestWeight.e8Basis.A (E8Complex.simpleEquiv i)
        (E8Complex.simpleEquiv j) = CartanMatrix.E₈ i j := by
  calc
    E8HighestWeight.e8Basis.A (E8Complex.simpleEquiv i)
        (E8Complex.simpleEquiv j) = CartanMatrix.E₈ j i :=
      E8Complex.simpleBase_cartan j i
    _ = CartanMatrix.E₈ i j := by
      simpa using congrFun (congrFun CartanMatrix.E₈_transpose i) j

theorem reflectWeight_weightOfLabel (i : Fin 8) (l : ZLabel) :
    Submission.Sl2Weyl.reflectWeight H
        (E8HighestWeight.e8Basis.baseSupp
          (E8Complex.simpleEquiv i)) (weightOfLabel l)
          (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i)) =
      weightOfLabel (reflectLabel i l) := by
  apply weight_ext
  intro j
  change (Submission.Sl2Weyl.reflectWeight H
      (E8HighestWeight.e8Basis.baseSupp (E8Complex.simpleEquiv i))
        (weightOfLabel l)
          (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i)))
      (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv j)) =
    weightOfLabel (reflectLabel i l)
      (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv j))
  rw [Submission.Sl2Weyl.reflectWeight_apply]
  change dynkinValue (weightOfLabel l) j -
      dynkinValue (weightOfLabel l) i *
        E8HighestWeight.e8Basis.baseSupp (E8Complex.simpleEquiv i)
          (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv j)) =
    dynkinValue (weightOfLabel (reflectLabel i l)) j
  rw [dynkinValue_weightOfLabel, dynkinValue_weightOfLabel,
    dynkinValue_weightOfLabel]
  rw [E8HighestWeight.e8Basis.baseSupp_apply_h', cartan_entry]
  simp only [reflectLabel]
  push_cast
  rfl

theorem reflectLabel_involutive (i : Fin 8) :
    Function.Involutive (reflectLabel i) := by
  intro l
  funext j
  have hii : CartanMatrix.E₈ i i = 2 := by
    fin_cases i <;> rfl
  simp only [reflectLabel, hii]
  ring

def labelHeight (l : ZLabel) : ℤ :=
  ∑ i : Fin 8, E8HighestWeight.rhoCoeff i * l i

theorem labelHeight_reflect (i : Fin 8) (l : ZLabel) :
    labelHeight (reflectLabel i l) = labelHeight l - l i := by
  rw [labelHeight, labelHeight]
  simp only [reflectLabel, mul_sub, Finset.sum_sub_distrib]
  rw [show (∑ x : Fin 8,
      E8HighestWeight.rhoCoeff x * (l i * CartanMatrix.E₈ i x)) =
      l i * ∑ x : Fin 8,
        E8HighestWeight.rhoCoeff x * CartanMatrix.E₈ i x by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring]
  rw [E8HighestWeight.rhoCoeff_cartan]
  ring

theorem multiplicity_reflectLabel
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule L M] [LieModule ℂ L M] [FiniteDimensional ℂ M]
    (i : Fin 8) (l : ZLabel) :
    E8FreudenthalFormula.multiplicity (M := M)
        (weightOfLabel (reflectLabel i l)) =
      E8FreudenthalFormula.multiplicity (M := M) (weightOfLabel l) := by
  rw [← reflectWeight_weightOfLabel]
  exact Submission.Sl2Weyl.finrank_genWeightSpace_simple_reflect
    (M := M) E8HighestWeight.e8Basis (E8Complex.simpleEquiv i)
      (weightOfLabel l)

end

end Submission.E8WeightLabels
