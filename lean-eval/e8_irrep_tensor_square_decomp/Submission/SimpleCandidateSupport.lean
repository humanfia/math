import Submission.TensorShiftRows
import Submission.TensorOrderCertificate

namespace Submission.SimpleCandidateSupport

open LieModule Module
open Submission.E8Complex Submission.E8HighestWeight
open Submission.E8WeightLabels Submission.E8WeylReduce
open Submission.HighestWeightCyclic Submission.TensorHighestWeights
open Submission.TensorRecurrenceData

noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 200000

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan

variable {N : Type*} [AddCommGroup N] [Module ℂ N]
  [LieRingModule L N] [LieModule ℂ L N] [FiniteDimensional ℂ N]

theorem loweringCyclic_eq_top
    (irreducible : LieModule.IsIrreducible ℂ L N)
    (h : Fin 40) {v : N} (hv : v ≠ 0)
    (hvWeight : ∀ x : H,
      ⁅(x : L), v⁆ = candidateWeight h x • v)
    (hvRaise : ∀ i, ⁅E8HighestWeight.e8Basis.e i, v⁆ = 0) :
    (HighestWeightCyclic.loweringCyclic E8HighestWeight.e8Basis v :
      Submodule ℂ N) = ⊤ := by
  have hspan :
      LieSubmodule.lieSpan ℂ L {v} = ⊤ := by
    letI : LieModule.IsIrreducible ℂ L N := irreducible
    have hne : LieSubmodule.lieSpan ℂ L {v} ≠ ⊥ := by
      intro hbot
      apply hv
      have hvMem :
          v ∈ LieSubmodule.lieSpan ℂ L {v} :=
        LieSubmodule.subset_lieSpan (Set.mem_singleton v)
      rw [hbot] at hvMem
      exact LieSubmodule.mem_bot v |>.mp hvMem
    letI : Nontrivial (LieSubmodule.lieSpan ℂ L {v}) :=
      (LieSubmodule.nontrivial_iff_ne_bot ℂ L N).mpr hne
    exact LieSubmodule.eq_top_of_isIrreducible
      ℂ L N (LieSubmodule.lieSpan ℂ L {v})
  exact HighestWeightCyclic.loweringCyclic_eq_top_of_cyclic
    E8HighestWeight.e8Basis v (candidateWeight h)
      hvWeight hvRaise hspan

theorem exists_candidate_of_dominant_multiplicity_ne_zero
    (irreducible : LieModule.IsIrreducible ℂ L N)
    (h : Fin 40) {v : N} (hv : v ≠ 0)
    (hvWeight : ∀ x : H,
      ⁅(x : L), v⁆ = candidateWeight h x • v)
    (hvRaise : ∀ i, ⁅E8HighestWeight.e8Basis.e i, v⁆ = 0)
    (l : ZLabel) (hl : ∀ i, 0 ≤ l i)
    (hmult : E8FreudenthalFormula.multiplicity (M := N)
      (weightOfLabel l) ≠ 0) :
    ∃ i : Fin 40, weightOfLabel l = candidateWeight i := by
  have hspace : genWeightSpace N (weightOfLabel l) ≠ ⊥ := by
    intro hbot
    apply hmult
    rw [E8FreudenthalFormula.multiplicity, hbot]
    simp
  have htop :=
    loweringCyclic_eq_top irreducible h hv hvWeight hvRaise
  have hsupport :=
    HighestWeightCyclic.weight_eq_or_exists_lowerWeight_of_loweringCyclic_eq_top
      E8HighestWeight.e8Basis v (candidateWeight h)
        (weightOfLabel l) hvWeight htop hspace
  let current : TensorDominant.Label := fun i => (l i).toNat
  have hcurrentCast (i : Fin 8) : (current i : Int) = l i :=
    Int.natCast_toNat_eq_self.mpr (hl i)
  have hbelow : TensorDominant.BelowDoubleHighest current := by
    rcases hsupport with hsame | ⟨n, hn, hlower⟩
    · have hlabel :
          current = TensorDominant.label h := by
        funext j
        have hj := congrArg
          (fun χ : Module.Dual ℂ H => dynkinValue χ j)
          (LinearMap.coe_injective hsame)
        simp only [dynkinValue_weightOfLabel, candidateWeight] at hj
        exact_mod_cast hj
      rw [hlabel]
      exact TensorDominant.label_below h
    · let n' : Fin 8 → Nat :=
        fun i => n (E8Complex.simpleEquiv i)
      apply TensorDominant.below_of_lower_of_below
        (TensorDominant.label h) current n'
      · intro j
        have hj := congrFun hlower
          (E8HighestWeight.e8Basis.h'
            (E8Complex.simpleEquiv j))
        simp only [HighestWeightCyclic.lowerWeight,
          HighestWeightCyclic.negativeWeight, Finset.sum_apply,
          Pi.smul_apply, Pi.neg_apply, Nat.cast_smul_eq_nsmul,
          nsmul_eq_mul,
          E8HighestWeight.e8Basis.baseSupp_apply_h',
          E8WeightLabels.cartan_entry, neg_mul] at hj
        change (l j : ℂ) =
          ((TensorDominant.label h j : Int) : ℂ) +
            ∑ i : E8Complex.simpleBase.support,
              -((n i : Int) : ℂ) *
                E8HighestWeight.e8Basis.A i
                  (E8Complex.simpleEquiv j) at hj
        have hj' :
            (current j : Int) =
              TensorDominant.label h j -
                ∑ i : Fin 8,
                  (n' i : Int) * CartanMatrix.E₈ i j := by
          rw [hcurrentCast]
          apply_mod_cast hj
          rw [← E8Complex.simpleEquiv.sum_comp]
          rfl
        exact hj'
      · exact TensorDominant.label_below h
  obtain ⟨i, hi⟩ :=
    TensorDominant.mem_label_of_below current hbelow
  refine ⟨i, ?_⟩
  apply weightOfLabel_injective
  funext j
  change l j = (TensorDominant.label i j : Int)
  rw [← hcurrentCast, hi]

theorem multiplicity_eq_zero_of_dominant_not_candidate
    (irreducible : LieModule.IsIrreducible ℂ L N)
    (h : Fin 40) {v : N} (hv : v ≠ 0)
    (hvWeight : ∀ x : H,
      ⁅(x : L), v⁆ = candidateWeight h x • v)
    (hvRaise : ∀ i, ⁅E8HighestWeight.e8Basis.e i, v⁆ = 0)
    (l : ZLabel) (hl : ∀ i, 0 ≤ l i)
    (hout : ∀ i : Fin 40, l ≠ (label i).get) :
    E8FreudenthalFormula.multiplicity (M := N)
      (weightOfLabel l) = 0 := by
  by_contra hne
  obtain ⟨i, hi⟩ :=
    exists_candidate_of_dominant_multiplicity_ne_zero
      irreducible h hv hvWeight hvRaise l hl hne
  apply hout i
  apply weightOfLabel_injective
  rw [hi, candidateWeight_eq_dataWeight]
  rfl

theorem inverseCoordinate_le_of_candidate_multiplicity_ne_zero
    (irreducible : LieModule.IsIrreducible ℂ L N)
    (h : Fin 40) {v : N} (hv : v ≠ 0)
    (hvWeight : ∀ x : H,
      ⁅(x : L), v⁆ = candidateWeight h x • v)
    (hvRaise : ∀ i, ⁅E8HighestWeight.e8Basis.e i, v⁆ = 0)
    (d : Fin 40)
    (hmult : E8FreudenthalFormula.multiplicity (M := N)
      (candidateWeight d) ≠ 0)
    (k : Fin 8) :
    TensorDominant.inverseCoordinate (TensorDominant.label d) k ≤
      TensorDominant.inverseCoordinate (TensorDominant.label h) k := by
  have hspace : genWeightSpace N (candidateWeight d) ≠ ⊥ := by
    intro hbot
    apply hmult
    rw [E8FreudenthalFormula.multiplicity, hbot]
    simp
  have htop :=
    loweringCyclic_eq_top irreducible h hv hvWeight hvRaise
  have hsupport :=
    HighestWeightCyclic.weight_eq_or_exists_lowerWeight_of_loweringCyclic_eq_top
      E8HighestWeight.e8Basis v (candidateWeight h)
        (candidateWeight d) hvWeight htop hspace
  rcases hsupport with hsame | ⟨n, hn, hlower⟩
  · have hd : d = h := by
      apply candidateWeight_injective
      exact LinearMap.coe_injective hsame
    rw [hd]
  · let n' : Fin 8 → Nat :=
      fun i => n (E8Complex.simpleEquiv i)
    have hcurrent (j : Fin 8) :
        (TensorDominant.label d j : Int) =
          TensorDominant.label h j -
            ∑ i : Fin 8,
              (n' i : Int) * CartanMatrix.E₈ i j := by
      have hj := congrFun hlower
        (E8HighestWeight.e8Basis.h'
          (E8Complex.simpleEquiv j))
      simp only [HighestWeightCyclic.lowerWeight,
        HighestWeightCyclic.negativeWeight, Finset.sum_apply,
        Pi.smul_apply, Pi.neg_apply, Nat.cast_smul_eq_nsmul,
        nsmul_eq_mul,
        E8HighestWeight.e8Basis.baseSupp_apply_h',
        E8WeightLabels.cartan_entry, neg_mul] at hj
      change ((TensorDominant.label d j : Int) : ℂ) =
        ((TensorDominant.label h j : Int) : ℂ) +
          ∑ i : E8Complex.simpleBase.support,
            -((n i : Int) : ℂ) *
              E8HighestWeight.e8Basis.A i
                (E8Complex.simpleEquiv j) at hj
      apply_mod_cast hj
      rw [← E8Complex.simpleEquiv.sum_comp]
      rfl
    have hcoordinate :=
      TensorDominant.inverseCoordinate_sub_simpleRoots
        (fun j => (TensorDominant.label h j : Int))
        (fun j => (TensorDominant.label d j : Int))
        n' hcurrent k
    have hcoordinateNat :
        TensorDominant.inverseCoordinate (TensorDominant.label d) k +
            n' k =
          TensorDominant.inverseCoordinate (TensorDominant.label h) k := by
      exact_mod_cast hcoordinate
    omega

theorem multiplicity_eq_zero_of_casimir_le
    (irreducible : LieModule.IsIrreducible ℂ L N)
    (h : Fin 40) {v : N} (hv : v ≠ 0)
    (hvWeight : ∀ x : H,
      ⁅(x : L), v⁆ = candidateWeight h x • v)
    (hvRaise : ∀ i, ⁅E8HighestWeight.e8Basis.e i, v⁆ = 0)
    (d : Fin 40) (hne : d ≠ h)
    (hcas : casimir h ≤ casimir d) :
    E8FreudenthalFormula.multiplicity (M := N)
      (candidateWeight d) = 0 := by
  by_contra hmult
  obtain ⟨k, hk⟩ :=
    TensorOrderCertificate.exists_inverseCoordinate_gt_of_ne_of_casimir_le
      h d hne hcas
  have hle :=
    inverseCoordinate_le_of_candidate_multiplicity_ne_zero
      irreducible h hv hvWeight hvRaise d hmult k
  omega

theorem shifted_multiplicity
    (irreducible : LieModule.IsIrreducible ℂ L N)
    (h : Fin 40) {v : N} (hv : v ≠ 0)
    (hvWeight : ∀ x : H,
      ⁅(x : L), v⁆ = candidateWeight h x • v)
    (hvRaise : ∀ i, ⁅E8HighestWeight.e8Basis.e i, v⁆ = 0)
    (d : Fin 40) (a : E8RootSystem.Index)
    (ha : a ∈ HighestWeightData.positiveRoots)
    (k : Nat) (hk : k < 16) :
    E8FreudenthalFormula.multiplicity (M := N)
        (FreudenthalTrace.shiftWeight H
          (AdjointHighestWeight.rootWeight a)
          (candidateWeight d) (k + 1)) =
      match shiftedIndex d a k with
      | none => 0
      | some j =>
          E8FreudenthalFormula.multiplicity (M := N)
            (candidateWeight ⟨j,
              (TensorShiftCertificate.shifted_certificate
                d ⟨a, ha⟩ ⟨k, hk⟩).2.1.1⟩) := by
  rw [candidateWeight_eq_dataWeight, TensorCasimirData.weight,
    E8WeylReduce.shiftWeight_weightOfLabel]
  let q := shiftLabel (label d).get a (k + 1)
  let r := reducePacked 100 q
  have hcert :=
    TensorShiftCertificate.shifted_certificate d ⟨a, ha⟩ ⟨k, hk⟩
  have hreduce :
      E8FreudenthalFormula.multiplicity (M := N)
          (weightOfLabel q) =
        E8FreudenthalFormula.multiplicity (M := N)
          (weightOfLabel r) := by
    exact (multiplicity_reduce (M := N) 100 q).symm.trans (by
      rw [← reducePacked_eq_reduce])
  rw [hreduce]
  change _ =
    match labelIndex (PackedLabel.ofLabel r) with
    | none => 0
    | some j =>
        E8FreudenthalFormula.multiplicity (M := N)
          (candidateWeight ⟨j, hcert.2.1.1⟩)
  cases hindex : labelIndex (PackedLabel.ofLabel r) with
  | none =>
      rw [hindex]
      exact multiplicity_eq_zero_of_dominant_not_candidate
        irreducible h hv hvWeight hvRaise r hcert.1
          (by simpa [hindex] using hcert.2.1)
  | some j =>
      rw [hindex]
      have hj := hcert.2.1
      rw [hindex] at hj
      obtain ⟨hjlt, hr⟩ := hj
      congr 1
      rw [candidateWeight, ← hr, PackedLabel.get_ofLabel]

theorem shifted_sixteen_space_eq_bot
    (irreducible : LieModule.IsIrreducible ℂ L N)
    (h : Fin 40) {v : N} (hv : v ≠ 0)
    (hvWeight : ∀ x : H,
      ⁅(x : L), v⁆ = candidateWeight h x • v)
    (hvRaise : ∀ i, ⁅E8HighestWeight.e8Basis.e i, v⁆ = 0)
    (d : Fin 40) (a : E8RootSystem.Index)
    (ha : a ∈ HighestWeightData.positiveRoots) :
    genWeightSpace N
        (FreudenthalTrace.shiftWeight H
          (AdjointHighestWeight.rootWeight a)
          (candidateWeight d) 16) = ⊥ := by
  have hzero :
      E8FreudenthalFormula.multiplicity (M := N)
          (FreudenthalTrace.shiftWeight H
            (AdjointHighestWeight.rootWeight a)
            (candidateWeight d) 16) = 0 := by
    rw [candidateWeight_eq_dataWeight, TensorCasimirData.weight,
      E8WeylReduce.shiftWeight_weightOfLabel]
    let q := shiftLabel (label d).get a 16
    let r := reducePacked 100 q
    have hcert :=
      TensorShiftCertificate.shifted_certificate d ⟨a, ha⟩ ⟨15, by omega⟩
    rw [show E8FreudenthalFormula.multiplicity (M := N)
          (weightOfLabel q) =
        E8FreudenthalFormula.multiplicity (M := N)
          (weightOfLabel r) by
      exact (multiplicity_reduce (M := N) 100 q).symm.trans (by
        rw [← reducePacked_eq_reduce])]
    exact multiplicity_eq_zero_of_dominant_not_candidate
      irreducible h hv hvWeight hvRaise r hcert.1
        (hcert.2.2 rfl)
  by_contra hne
  have hpos : 0 < Module.finrank ℂ
      (genWeightSpace N
        (FreudenthalTrace.shiftWeight H
          (AdjointHighestWeight.rootWeight a)
          (candidateWeight d) 16)) := by
    letI : Nontrivial
        (genWeightSpace N
          (FreudenthalTrace.shiftWeight H
            (AdjointHighestWeight.rootWeight a)
            (candidateWeight d) 16)) :=
      (LieSubmodule.nontrivial_iff_ne_bot ℂ H N).mpr hne
    exact Module.finrank_pos
  exact Nat.ne_of_gt hpos hzero

end

end Submission.SimpleCandidateSupport
