import Submission.E8WeightCombinatorics

namespace Submission.E8FreudenthalFormula

open LieAlgebra LieModule
open Submission.E8Complex Submission.E8HighestWeight Submission.E8Killing
open Submission.E8Freudenthal Submission.E8FreudenthalScratch
open Submission.E8WeightCombinatorics Submission.FreudenthalTrace

noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan
abbrev Weight := Module.Dual ℂ H

local instance e8IndexNeg : InvolutiveNeg E8RootSystem.Index :=
  E8Complex.e8Pairing.indexNeg

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  [LieRingModule L M] [LieModule ℂ L M] [FiniteDimensional ℂ M]

def multiplicity (χ : Weight) : ℕ :=
  Module.finrank ℂ (genWeightSpace M χ)

def cartanQuadratic (χ : Weight) : ℂ :=
  ∑ i : Fin 8, ∑ j : Fin 8,
    (Submission.AmbientDominant.inverseCartan i j : ℂ) *
      dynkinValue χ i * dynkinValue χ j

def rootLinear (χ : Weight) : ℂ :=
  ∑ a ∈ Submission.HighestWeightData.positiveRoots, χ (rootCoroot a)

def rootPairEnd (χ : Weight) (a : E8RootSystem.Index) :
    Module.End ℂ (genWeightSpace M χ) :=
  (2 : ℂ) • ((loweringMapAfterRaise (M := M) H (rootWeight a) χ
          (chosenRootTriple a).f (chosenRootTriple a).f_mem).comp
        (raisingMap (M := M) H (rootWeight a) χ
          (chosenRootTriple a).e (chosenRootTriple a).e_mem)) +
    LieModule.toEnd ℂ H (genWeightSpace M χ) (rootCoroot a)

omit [FiniteDimensional ℂ M] in
theorem rootPairEnd_apply (χ : Weight) (a : E8RootSystem.Index)
    (m : genWeightSpace M χ) :
    ((rootPairEnd (M := M) χ a m : genWeightSpace M χ) : M) =
      ⁅(chosenRootTriple a).e, ⁅(chosenRootTriple a).f, (m : M)⁆⁆ +
        ⁅(chosenRootTriple (-a)).e,
          ⁅(chosenRootTriple (-a)).f, (m : M)⁆⁆ := by
  rw [Submission.E8CasimirPairs.chosenRootTriple_neg_double_lie]
  change (2 : ℂ) • ⁅(chosenRootTriple a).f,
      ⁅(chosenRootTriple a).e, (m : M)⁆⁆ +
        ⁅((rootCoroot a : H) : L), (m : M)⁆ = _
  rw [← chosenRootTriple_h a]
  have hleibniz :
      ⁅(chosenRootTriple a).e,
          ⁅(chosenRootTriple a).f, (m : M)⁆⁆ =
        ⁅(chosenRootTriple a).h, (m : M)⁆ +
          ⁅(chosenRootTriple a).f,
            ⁅(chosenRootTriple a).e, (m : M)⁆⁆ := by
    calc
      ⁅(chosenRootTriple a).e,
          ⁅(chosenRootTriple a).f, (m : M)⁆⁆ =
          ⁅⁅(chosenRootTriple a).e, (chosenRootTriple a).f⁆, (m : M)⁆ +
            ⁅(chosenRootTriple a).f,
              ⁅(chosenRootTriple a).e, (m : M)⁆⁆ := by
        rw [leibniz_lie]
      _ = _ := by rw [(chosenRootTriple a).triple.lie_e_f]
  rw [hleibniz]
  module

theorem trace_rootPairEnd (χ : Weight) (a : E8RootSystem.Index) :
    LinearMap.trace ℂ (genWeightSpace M χ) (rootPairEnd (M := M) χ a) =
      2 * lowerRaiseTrace (M := M) H (rootWeight a) χ
          (chosenRootTriple a).e (chosenRootTriple a).f
          (chosenRootTriple a).e_mem (chosenRootTriple a).f_mem 0 +
        multiplicity (M := M) χ * χ (rootCoroot a) := by
  rw [rootPairEnd, map_add, map_smul,
    LieModule.trace_toEnd_genWeightSpace]
  unfold lowerRaiseTrace multiplicity
  simp only [shiftWeight_zero, nsmul_eq_mul]
  change (2 : ℂ) * _ + _ = (2 : ℂ) * _ + _
  rfl

def cartanEnd (χ : Weight) : Module.End ℂ (genWeightSpace M χ) :=
  cartanQuadratic χ • LinearMap.id

theorem trace_cartanEnd (χ : Weight) :
    LinearMap.trace ℂ (genWeightSpace M χ) (cartanEnd (M := M) χ) =
      cartanQuadratic χ * multiplicity (M := M) χ := by
  rw [cartanEnd, map_smul, LinearMap.trace_id]
  rfl

def explicitEnd (χ : Weight) : Module.End ℂ (genWeightSpace M χ) :=
  cartanEnd (M := M) χ +
    ∑ a ∈ Submission.HighestWeightData.positiveRoots,
      rootPairEnd (M := M) χ a

omit [FiniteDimensional ℂ M] in
theorem explicitEnd_eq_smul_id
    (χ : Weight)
    (hEigen : ∀ (i : Fin 8) (m : M), m ∈ genWeightSpace M χ →
      ⁅(E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i) : L), m⁆ =
        dynkinValue χ i • m)
    (c : ℂ)
    (hscalar : ∀ m : M,
      (∑ i : Fin 8, ∑ j : Fin 8,
          (Submission.AmbientDominant.inverseCartan i j : ℂ) •
            ⁅(E8HighestWeight.e8Basis.h'
                (E8Complex.simpleEquiv i) : L),
              ⁅(E8HighestWeight.e8Basis.h'
                  (E8Complex.simpleEquiv j) : L), m⁆⁆) +
        ∑ a : E8RootSystem.Index,
          ⁅(chosenRootTriple a).e, ⁅(chosenRootTriple a).f, m⁆⁆ = c • m) :
    explicitEnd (M := M) χ = c • LinearMap.id := by
  apply LinearMap.ext
  intro m
  apply Subtype.ext
  rw [explicitEnd, LinearMap.add_apply, LinearMap.sum_apply]
  change cartanQuadratic χ • (m : M) +
      (∑ a ∈ Submission.HighestWeightData.positiveRoots,
        (((rootPairEnd (M := M) χ a m : genWeightSpace M χ) : M))) =
    c • (m : M)
  simp_rw [rootPairEnd_apply]
  rw [← Submission.E8CasimirPairs.sum_roots_eq_sum_positive_pairs]
  rw [← hscalar (m : M)]
  congr 1
  rw [cartanQuadratic]
  symm
  calc
    (∑ i : Fin 8, ∑ j : Fin 8,
        (Submission.AmbientDominant.inverseCartan i j : ℂ) •
          ⁅(E8HighestWeight.e8Basis.h'
              (E8Complex.simpleEquiv i) : L),
            ⁅(E8HighestWeight.e8Basis.h'
                (E8Complex.simpleEquiv j) : L), (m : M)⁆⁆) =
      ∑ i : Fin 8, ∑ j : Fin 8,
        ((Submission.AmbientDominant.inverseCartan i j : ℂ) *
          dynkinValue χ i * dynkinValue χ j) • (m : M) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hEigen j m m.property, lie_smul, hEigen i m m.property,
        smul_smul, smul_smul]
      ring_nf
    _ = (∑ i : Fin 8, ∑ j : Fin 8,
        (Submission.AmbientDominant.inverseCartan i j : ℂ) *
          dynkinValue χ i * dynkinValue χ j) • (m : M) := by
      calc
        (∑ i : Fin 8, ∑ j : Fin 8,
            ((Submission.AmbientDominant.inverseCartan i j : ℂ) *
              dynkinValue χ i * dynkinValue χ j) • (m : M)) =
            ∑ i : Fin 8, (∑ j : Fin 8,
              (Submission.AmbientDominant.inverseCartan i j : ℂ) *
                dynkinValue χ i * dynkinValue χ j) • (m : M) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_smul]
        _ = _ := by rw [Finset.sum_smul]

theorem trace_identity
    (χ : Weight)
    (hEigen : ∀ (i : Fin 8) (m : M), m ∈ genWeightSpace M χ →
      ⁅(E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i) : L), m⁆ =
        dynkinValue χ i • m)
    (c : ℂ)
    (hscalar : ∀ m : M,
      (∑ i : Fin 8, ∑ j : Fin 8,
          (Submission.AmbientDominant.inverseCartan i j : ℂ) •
            ⁅(E8HighestWeight.e8Basis.h'
                (E8Complex.simpleEquiv i) : L),
              ⁅(E8HighestWeight.e8Basis.h'
                  (E8Complex.simpleEquiv j) : L), m⁆⁆) +
        ∑ a : E8RootSystem.Index,
          ⁅(chosenRootTriple a).e, ⁅(chosenRootTriple a).f, m⁆⁆ = c • m) :
    c * multiplicity (M := M) χ =
      cartanQuadratic χ * multiplicity (M := M) χ +
        ∑ a ∈ Submission.HighestWeightData.positiveRoots,
          (2 * lowerRaiseTrace (M := M) H (rootWeight a) χ
              (chosenRootTriple a).e (chosenRootTriple a).f
              (chosenRootTriple a).e_mem (chosenRootTriple a).f_mem 0 +
            multiplicity (M := M) χ * χ (rootCoroot a)) := by
  have htrace := congrArg
    (LinearMap.trace ℂ (genWeightSpace M χ))
    (explicitEnd_eq_smul_id (M := M) χ hEigen c hscalar)
  rw [explicitEnd, map_add, map_sum, map_smul, LinearMap.trace_id] at htrace
  simp_rw [trace_cartanEnd, trace_rootPairEnd] at htrace
  simpa [multiplicity, smul_eq_mul] using htrace.symm

theorem recurrence
    (χ : Weight)
    (hEigen : ∀ (i : Fin 8) (m : M), m ∈ genWeightSpace M χ →
      ⁅(E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i) : L), m⁆ =
        dynkinValue χ i • m)
    (c : ℂ)
    (hscalar : ∀ m : M,
      (∑ i : Fin 8, ∑ j : Fin 8,
          (Submission.AmbientDominant.inverseCartan i j : ℂ) •
            ⁅(E8HighestWeight.e8Basis.h'
                (E8Complex.simpleEquiv i) : L),
              ⁅(E8HighestWeight.e8Basis.h'
                  (E8Complex.simpleEquiv j) : L), m⁆⁆) +
        ∑ a : E8RootSystem.Index,
          ⁅(chosenRootTriple a).e, ⁅(chosenRootTriple a).f, m⁆⁆ = c • m)
    (n : E8RootSystem.Index → ℕ)
    (hbot : ∀ a ∈ Submission.HighestWeightData.positiveRoots,
      genWeightSpace M (shiftWeight H (rootWeight a) χ (n a)) = ⊥) :
    (c - cartanQuadratic χ - rootLinear χ) * multiplicity (M := M) χ =
      2 * ∑ a ∈ Submission.HighestWeightData.positiveRoots,
        ∑ k ∈ Finset.range (n a),
          multiplicity (M := M)
              (shiftWeight H (rootWeight a) χ (Nat.succ k)) *
            shiftWeight H (rootWeight a) χ (Nat.succ k) (rootCoroot a) := by
  have htrace := trace_identity (M := M) χ hEigen c hscalar
  have htelescope (a : E8RootSystem.Index)
      (ha : a ∈ Submission.HighestWeightData.positiveRoots) :
      lowerRaiseTrace (M := M) H (rootWeight a) χ
          (chosenRootTriple a).e (chosenRootTriple a).f
          (chosenRootTriple a).e_mem (chosenRootTriple a).f_mem 0 =
        ∑ k ∈ Finset.range (n a),
          multiplicity (M := M)
              (shiftWeight H (rootWeight a) χ (Nat.succ k)) *
            shiftWeight H (rootWeight a) χ (Nat.succ k) (rootCoroot a) := by
    have htriple : IsSl2Triple ((rootCoroot a : H) : L)
        (chosenRootTriple a).e (chosenRootTriple a).f := by
      rw [← chosenRootTriple_h a]
      exact (chosenRootTriple a).triple
    rw [lowerRaiseTrace_eq_sum (M := M) H (rootWeight a) χ
      (rootCoroot a) (chosenRootTriple a).e (chosenRootTriple a).f
      htriple (chosenRootTriple a).e_mem
      (chosenRootTriple a).f_mem (n a) (hbot a ha)]
    apply Finset.sum_congr rfl
    intro k _
    simp only [multiplicity, nsmul_eq_mul]
  rw [show
      (∑ a ∈ Submission.HighestWeightData.positiveRoots,
        (2 * lowerRaiseTrace (M := M) H (rootWeight a) χ
            (chosenRootTriple a).e (chosenRootTriple a).f
            (chosenRootTriple a).e_mem (chosenRootTriple a).f_mem 0 +
          multiplicity (M := M) χ * χ (rootCoroot a))) =
      ∑ a ∈ Submission.HighestWeightData.positiveRoots,
        (2 * (∑ k ∈ Finset.range (n a),
          multiplicity (M := M)
              (shiftWeight H (rootWeight a) χ (Nat.succ k)) *
            shiftWeight H (rootWeight a) χ (Nat.succ k) (rootCoroot a)) +
          multiplicity (M := M) χ * χ (rootCoroot a)) by
    apply Finset.sum_congr rfl
    intro a ha
    rw [htelescope a ha]] at htrace
  rw [rootLinear] at *
  have hsum :
      (∑ a ∈ Submission.HighestWeightData.positiveRoots,
        (2 * (∑ k ∈ Finset.range (n a),
          multiplicity (M := M)
              (shiftWeight H (rootWeight a) χ (Nat.succ k)) *
            shiftWeight H (rootWeight a) χ (Nat.succ k) (rootCoroot a)) +
          multiplicity (M := M) χ * χ (rootCoroot a))) =
        2 * ∑ a ∈ Submission.HighestWeightData.positiveRoots,
          ∑ k ∈ Finset.range (n a),
            multiplicity (M := M)
                (shiftWeight H (rootWeight a) χ (Nat.succ k)) *
              shiftWeight H (rootWeight a) χ (Nat.succ k) (rootCoroot a) +
        multiplicity (M := M) χ *
          ∑ a ∈ Submission.HighestWeightData.positiveRoots,
            χ (rootCoroot a) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [hsum] at htrace
  calc
    (c - cartanQuadratic χ -
          ∑ a ∈ Submission.HighestWeightData.positiveRoots,
            χ (rootCoroot a)) * multiplicity (M := M) χ =
        2 * ∑ a ∈ Submission.HighestWeightData.positiveRoots,
          ∑ k ∈ Finset.range (n a),
            multiplicity (M := M)
                (shiftWeight H (rootWeight a) χ (Nat.succ k)) *
              shiftWeight H (rootWeight a) χ (Nat.succ k)
                (rootCoroot a) := by
      linear_combination htrace
    _ = _ := rfl

end

end Submission.E8FreudenthalFormula
