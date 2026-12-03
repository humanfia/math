/-
Adapted from: here:o016

Generic finite assigned-table adapters around accepted BR3AssignedRows.
-/

/-
The arbitrary-alphabet real-log-mass score now imports the ACCEPTED
Submission.Lib.BR3AssignedRows finite calculation. Finite equivalences and
log_abs extend that formula; its proof body is not copied. The provenance
of the generic table helpers developed before its acceptance follows.
-/

/-
Adapted from this LOT tree, obligation o150, session x0544, branch x0544 at
bae7eebb882e23c386e57fcf6615d29e5c91a9c4, files FiniteCut/RootClassTest.lean
and FiniteCut/KeyTableScore.lean under br3_critical_packet_forced_root_reduction.
Those files adapt o133, x0474 at270e36b1bcdeda3392531c0a2273622a918162ae,
RootClassTest.lean and KeyTableScore.lean; earlier source: o084, x0311 at
a2d0eb6615d19eed2d988d06fd83f5d325a07bc9, Prelim/RootCompare.lean under
br3_gevrey_unit_population_moment. The finite table calculation is generalized
here to arbitrary finite sources/labels and real masses/weights.
-/

import Submission.Lib.BR3AssignedRows
import Submission.Lib.BR3PacketClasses.SourceReindex
import Submission.Lib.BR3PacketFinite.Retained

namespace Submission.Lib.BR3PacketClasses

open Finset
open scoped BigOperators Classical
open Submission.Lib.BR3PacketScore

section Uniform

variable {I K L : Type*} [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq K]
  (cls : Finset I) (E : I → K) (κ : L → K)

/-- The uniform table on a class with its assigned keys. -/
noncomputable def assignedTable (T : I) (j : L) : ℝ :=
  if T ∈ cls ∧ E T = κ j then 1 / (cls.card : ℝ) else 0

variable {cls E κ}

omit [Fintype I] [DecidableEq I] in
theorem sum_assigned_eq (hinj : Function.Injective κ) {T : I} {j₀ : L} (hj₀ : κ j₀ = E T)
    (f : L → ℝ) : ∑ j, (if E T = κ j then f j else 0) = f j₀ := by
  classical
  let e : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
  have hh := Submission.Lib.BR3AssignedRows.sum_key_eq
    (E:=fun _ : Fin 1 => E T) (κ:=fun j => κ (e j)) (T:=0) (j₀:=e.symm j₀)
    (hinj.comp e.injective) (by simpa only [e.apply_symm_apply] using hj₀) (fun j => f (e j))
  have hsum := e.sum_comp (fun j : L => if E T=κ j then f j else 0)
  calc
    _ = ∑ j : Fin (Fintype.card L), if E T=κ (e j) then f (e j) else 0 := hsum.symm
    _ = f (e (e.symm j₀)) := by
      convert hh using 1 <;>
        (apply Finset.sum_congr rfl; intro j _; by_cases hj : E T=κ (e j) <;> simp only [hj,ite_true,ite_false])
    _ = f j₀ := by rw [e.apply_symm_apply]


theorem assignedTable_row_mem (hinj : Function.Injective κ) {T : I} (hT : T ∈ cls)
    {j₀ : L} (hj₀ : κ j₀ = E T) (f : L → ℝ) :
    ∑ j, assignedTable cls E κ T j * f j = 1 / (cls.card : ℝ) * f j₀ := by
  have := sum_assigned_eq hinj hj₀ (fun j => 1 / (cls.card : ℝ) * f j)
  rw [← this]
  apply Finset.sum_congr rfl
  intro j _
  unfold assignedTable
  by_cases h : E T = κ j
  · simp [hT, h]
  · simp [h]

omit [Fintype I] in
theorem assignedTable_row_not_mem {T : I} (hT : T ∉ cls) (f : L → ℝ) :
    ∑ j, assignedTable cls E κ T j * f j = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  simp [assignedTable, hT]

theorem assignedTable_row (hinj : Function.Injective κ) (hcov : ∀ T ∈ cls, ∃ j, κ j = E T)
    (T : I) (f : K → ℝ) :
    ∑ j, assignedTable cls E κ T j * f (κ j) = if T ∈ cls then 1 / (cls.card : ℝ) * f (E T) else 0 := by
  by_cases hT : T ∈ cls
  · rw [ite_eq_left hT]
    obtain ⟨j₀, hj₀⟩ := hcov T hT
    rw [assignedTable_row_mem hinj hT hj₀ (fun j => f (κ j)), hj₀]
  · rw [ite_eq_right hT]
    exact assignedTable_row_not_mem hT _

end Uniform

theorem negMulLog_uniform_card (N : ℕ) :
    Real.negMulLog (1 / (N : ℝ)) = 1 / (N : ℝ) * Real.log N := by
  by_cases hN : 0 < N
  · exact Submission.Lib.BR3AssignedRows.negMulLog_inv_natCast hN
  · have hz : N=0 := Nat.eq_zero_of_not_pos hN
    simp only [hz,Nat.cast_zero,div_zero,Real.negMulLog_zero,Real.log_zero,zero_mul]


section Scores

variable {I K L : Type*} [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq K]
  (cls : Finset I) (E : I → K) (κ : L → K)

omit [Fintype I] [Fintype L] in
theorem assignedTable_nonneg (i : I) (j : L) : 0 ≤ assignedTable cls E κ i j := by
  unfold assignedTable
  split_ifs <;> positivity

omit [Fintype L] in
theorem assignedTable_column (j : L) :
    (∑ i, assignedTable cls E κ i j) = ((cls.filter (fun i => E i = κ j)).card : ℝ) / cls.card := by
  classical
  unfold assignedTable
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hf : Finset.univ.filter (fun i => i ∈ cls ∧ E i = κ j) =
      cls.filter (fun i => E i = κ j) := by ext i; simp
  rw [hf]
  ring

variable {cls E κ}

theorem assignedTable_probability (hinj : Function.Injective κ)
    (hcov : ∀ i ∈ cls, ∃ j, κ j = E i) (hne : cls.Nonempty) :
    (∑ i, ∑ j, assignedTable cls E κ i j) = 1 := by
  classical
  have hrow (i : I) : (∑ j, assignedTable cls E κ i j) =
      if i ∈ cls then 1 / (cls.card : ℝ) else 0 := by
    simpa only [mul_one] using assignedTable_row hinj hcov i (fun _ => (1 : ℝ))
  simp_rw [hrow]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hN : 0 < (cls.card : ℝ) := by exact_mod_cast hne.card_pos
  exact mul_one_div_cancel hN.ne'

theorem sum_assigned_fiber_card (hinj : Function.Injective κ)
    (hcov : ∀ i ∈ cls, ∃ j, κ j = E i) (hne : cls.Nonempty) :
    (∑ j, ((cls.filter (fun i => E i = κ j)).card : ℝ)) = cls.card := by
  have h := assignedTable_probability hinj hcov hne
  rw [Finset.sum_comm] at h
  simp_rw [assignedTable_column, ← Finset.sum_div] at h
  have hN : 0 < (cls.card : ℝ) := by exact_mod_cast hne.card_pos
  exact (div_eq_one_iff_eq hN.ne').mp h

/-- Exact score of the actual uniform table assigned to its geometric
keys. This remains valid after an arbitrary restriction of the rows. -/
theorem assignedTable_score (hinj : Function.Injective κ)
    (hcov : ∀ i ∈ cls, ∃ j, κ j = E i) (hne : cls.Nonempty)
    (m : I → ℝ) (wt : L → ℝ) (ℓ : ℝ) :
    Submission.Lib.BR3PacketScore.packetScoreNat (assignedTable cls E κ) m wt ℓ =
      Real.log cls.card + (3 / 2 : ℝ) *
        (∑ i ∈ cls, (1 / (cls.card : ℝ)) * Real.log (m i)) +
      (1 / 2 : ℝ) * ∑ j,
        (((cls.filter (fun i => E i = κ j)).card : ℝ) / cls.card) *
          (Real.log ((cls.filter (fun i => E i = κ j)).card : ℝ) +
            ℓ * wt j) := by
  classical
  let ei : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let el : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
  let s := cls.preimage ei ei.injective.injOn
  let et := fun i => E (ei i)
  let kt := fun l => κ (el l)
  let co := fun i => ((Real.sqrt |m (ei i)| : ℝ) : ℂ)
  have hc : s.card=cls.card := finset_preimage_card_equiv ei cls
  have ht (i : Fin (Fintype.card I)) (l : Fin (Fintype.card L)) :
      Submission.Lib.BR3AssignedRows.keyTable s et kt i l=assignedTable cls E κ (ei i) (el l) := by
    dsimp only [Submission.Lib.BR3AssignedRows.keyTable,assignedTable]
    rw [hc]
    dsimp only [s,et,kt]
    simp only [mem_preimage]
  have hn : s.Nonempty := by
    obtain ⟨i,hi⟩ := hne
    exact ⟨ei.symm i,mem_preimage.mpr (by simpa only [ei.apply_symm_apply] using hi)⟩
  have hkt : Function.Injective kt := hinj.comp el.injective
  have hct (i) (hi : i ∈ s) : ∃ l, kt l=et i := by
    obtain ⟨l,hl⟩ := hcov (ei i) (mem_preimage.mp hi)
    exact ⟨el.symm l,by simpa only [kt,et,el.apply_symm_apply] using hl⟩
  have hmass (i) : ‖co i‖^2=|m (ei i)| := by
    simp only [co,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sq_sqrt (abs_nonneg _)
  have hlog (i) : Real.log (‖co i‖^2)=Real.log (m (ei i)) := by rw [hmass,Real.log_abs]
  have htable : Submission.Lib.BR3AssignedRows.keyTable s et kt=
      (fun i l => assignedTable cls E κ (ei i) (el l)) := funext (fun i => funext (ht i))
  have hscore : packetScoreNat (Submission.Lib.BR3AssignedRows.keyTable s et kt)
      (fun i => ‖co i‖^2) (fun l => wt (el l)) ℓ=
      packetScoreNat (assignedTable cls E κ) m wt ℓ := by
    rw [htable]
    calc
      _ = packetScoreNat (fun i l => assignedTable cls E κ (ei i) (el l))
          (fun i => m (ei i)) (fun l => wt (el l)) ℓ :=
        packetScoreNat_mass_log_congr _ _ _ hlog _ _
      _ = packetScoreNat (fun i l => assignedTable cls E κ i (el l)) m (fun l => wt (el l)) ℓ :=
        packetScoreNat_source_equiv ei (fun i l => assignedTable cls E κ i (el l)) m (fun l => wt (el l)) ℓ
      _ = _ := packetScoreNat_label_equiv el (assignedTable cls E κ) m wt ℓ
  have hmean : (∑ i ∈ s, (1/(cls.card : ℝ))*Real.log (‖co i‖^2))=
      ∑ i ∈ cls, (1/(cls.card : ℝ))*Real.log (m i) := by
    simp_rw [hlog]
    exact finset_preimage_sum_equiv ei cls (fun i => (1/(cls.card : ℝ))*Real.log (m i))
  have hcounts (l) (dec : DecidablePred (fun i => et i=kt l)) :
      (@Finset.filter _ (fun i => et i=kt l) dec s).card=
      (cls.filter (fun i => E i=κ (el l))).card := by
    have heq : @Finset.filter _ (fun i => et i=kt l) dec s=
        (cls.filter (fun i => E i=κ (el l))).preimage ei ei.injective.injOn := by
      ext i
      simp only [s,et,kt,mem_filter,mem_preimage]
    rw [heq,finset_preimage_card_equiv]
  have hs := Submission.Lib.BR3AssignedRows.keyTable_packetScore hkt hct hn co ℓ (fun l => wt (el l))
  rw [hscore,hc,hmean] at hs
  simp_rw [hcounts] at hs
  have hsum := el.sum_comp (fun l : L => (((cls.filter (fun i => E i=κ l)).card : ℝ)/cls.card)*
    (Real.log ((cls.filter (fun i => E i=κ l)).card : ℝ)+ℓ*wt l))
  rw [hsum] at hs
  exact hs


end Scores

end Submission.Lib.BR3PacketClasses
