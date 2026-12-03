import Submission.Lib.RankedDilation

/-! Atomic empirical measures of the enumeration. Adapted from the supplied Erdos197
Enumeration and RankLimits files, using the shared model's rankAt and Realizes. -/

namespace Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues

open Submission.Lib.RankedDilation
open MeasureTheory Set Filter Function ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal NNReal BoundedContinuousFunction

noncomputable section

def IsEnumerationPartition (enumeration : Bool → ℕ → ℕ) : Prop :=
  (∀ colour, Function.Injective (enumeration colour)) ∧
    Disjoint (Set.range (enumeration false)) (Set.range (enumeration true)) ∧
    Set.range (enumeration false) ∪ Set.range (enumeration true) = Set.Ioi 0

def HasMonotoneThreeTermAP (enumeration : ℕ → ℕ) : Prop :=
  ∃ first middle last : ℕ, first < middle ∧ middle < last ∧
    enumeration first ≠ enumeration last ∧
    enumeration first + enumeration last = enumeration middle + enumeration middle

abbrev RankedPhase (Phase : Type*) := (ℝ × Phase) × Bool × ℝ

theorem monotone_rankAt (enumeration : ℕ → ℕ) {scale : ℝ} (hscale : 0 ≤ scale) :
    Monotone (rankAt enumeration scale) := by
  intro first last horder
  apply div_le_div_of_nonneg_right _ hscale
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono horder)
    (fun _ _ _ ↦ (Real.exp_pos _).le)

theorem IsEnumerationPartition.pos {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration) (entry : Bool × ℕ) :
    0 < enumeration entry.1 entry.2 := by
  rw [← mem_Ioi, ← hpartition.2.2]
  rcases entry with ⟨colour, position⟩
  cases colour
  · exact Or.inl ⟨position, rfl⟩
  · exact Or.inr ⟨position, rfl⟩

noncomputable def IsEnumerationPartition.equiv {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration) : (Bool × ℕ) ≃ ℕ := by
  refine Equiv.ofBijective (fun entry ↦ enumeration entry.1 entry.2 - 1) ⟨?_, ?_⟩
  · rintro ⟨first, firstPos⟩ ⟨last, lastPos⟩ heq
    have hfirst := hpartition.pos (first, firstPos)
    have hlast := hpartition.pos (last, lastPos)
    have hvalue : enumeration first firstPos = enumeration last lastPos := by
      dsimp at heq hfirst hlast
      omega
    cases first <;> cases last
    · exact congrArg (Prod.mk false) (hpartition.1 false hvalue)
    · exact (Set.disjoint_left.mp hpartition.2.1 ⟨firstPos, rfl⟩ ⟨lastPos, hvalue.symm⟩).elim
    · exact (Set.disjoint_left.mp hpartition.2.1 ⟨lastPos, rfl⟩ ⟨firstPos, hvalue⟩).elim
    · exact congrArg (Prod.mk true) (hpartition.1 true hvalue)
  · intro position
    have hmem : position + 1 ∈ Ioi (0 : ℕ) := by simp
    rw [← hpartition.2.2] at hmem
    rcases hmem with ⟨entry, hentry⟩ | ⟨entry, hentry⟩
    · exact ⟨(false, entry), by simp [hentry]⟩
    · exact ⟨(true, entry), by simp [hentry]⟩

theorem IsEnumerationPartition.equiv_add_one {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration) (entry : Bool × ℕ) :
    hpartition.equiv entry + 1 = enumeration entry.1 entry.2 := by
  change enumeration entry.1 entry.2 - 1 + 1 = _
  have := hpartition.pos entry
  omega

theorem IsEnumerationPartition.injective {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration) :
    Function.Injective (fun entry : Bool × ℕ ↦ enumeration entry.1 entry.2) := by
  intro first last heq
  apply hpartition.equiv.injective
  change enumeration first.1 first.2 - 1 = enumeration last.1 last.2 - 1
  exact congrArg (· - 1) heq

noncomputable def enumerationWeight (scale : ℝ) (value : ℕ) : ℝ :=
  Real.exp (-(value : ℝ) / scale) / scale

private theorem enumerationWeight_pos {scale : ℝ} (hscale : 0 < scale) (value : ℕ) :
    0 < enumerationWeight scale value := div_pos (Real.exp_pos _) hscale

private theorem enumerationWeight_succ (scale : ℝ) (position : ℕ) :
    enumerationWeight scale (position + 1) =
      enumerationWeight scale 1 * Real.exp (-scale⁻¹) ^ position := by
  simp only [enumerationWeight, Nat.cast_add, Nat.cast_one, ← Real.exp_nat_mul, div_eq_mul_inv]
  rw [mul_right_comm, ← Real.exp_add]
  congr 2
  ring

private theorem summable_enumerationWeight {scale : ℝ} (hscale : 0 < scale) :
    Summable (fun position : ℕ ↦ enumerationWeight scale (position + 1)) := by
  have hratio : Real.exp (-scale⁻¹) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr hscale))
  have heq : (fun position : ℕ ↦ enumerationWeight scale (position + 1)) =
      (fun position : ℕ ↦ enumerationWeight scale 1 * Real.exp (-scale⁻¹) ^ position) :=
    funext (enumerationWeight_succ scale)
  rw [heq]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le hratio).mul_left _

theorem summable_partitionWeight {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration) {scale : ℝ} (hscale : 0 < scale) :
    Summable (fun entry : Bool × ℕ ↦ enumerationWeight scale (enumeration entry.1 entry.2)) := by
  simpa only [Function.comp_def, hpartition.equiv_add_one] using
    (hpartition.equiv.summable_iff).mpr (summable_enumerationWeight hscale)

noncomputable def rankedPoint {Phase : Type*} (enumeration : Bool → ℕ → ℕ) (scale : ℝ)
    (phase : ℕ → Phase) (entry : Bool × ℕ) : RankedPhase Phase :=
  let value := enumeration entry.1 entry.2
  (((value : ℝ) / scale, phase value), entry.1,
    rankAt (enumeration entry.1) scale entry.2)

noncomputable def rankedAtomic {Phase : Type*} [MeasurableSpace Phase]
    (enumeration : Bool → ℕ → ℕ) (scale : ℝ) (phase : ℕ → Phase) : Measure (RankedPhase Phase) :=
  Measure.sum (fun entry : Bool × ℕ ↦
    ENNReal.ofReal (enumerationWeight scale (enumeration entry.1 entry.2)) •
      Measure.dirac (rankedPoint enumeration scale phase entry))

theorem isFiniteMeasure_rankedAtomic {Phase : Type*} [MeasurableSpace Phase]
    {enumeration : Bool → ℕ → ℕ} (hpartition : IsEnumerationPartition enumeration)
    {scale : ℝ} (hscale : 0 < scale) (phase : ℕ → Phase) :
    IsFiniteMeasure (rankedAtomic enumeration scale phase) := by
  refine ⟨?_⟩
  simpa only [rankedAtomic, Measure.sum_apply _ MeasurableSet.univ, smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one] using
      (summable_partitionWeight hpartition hscale).tsum_ofReal_lt_top

noncomputable def rankedFiniteMeasure {Phase : Type*} [MeasurableSpace Phase]
    {enumeration : Bool → ℕ → ℕ} (hpartition : IsEnumerationPartition enumeration)
    {scale : ℝ} (hscale : 0 < scale) (phase : ℕ → Phase) : FiniteMeasure (RankedPhase Phase) :=
  ⟨rankedAtomic enumeration scale phase, isFiniteMeasure_rankedAtomic hpartition hscale phase⟩

theorem rankedFiniteMeasure_eq_sum {Phase : Type*} [MeasurableSpace Phase]
    {enumeration : Bool → ℕ → ℕ} (hpartition : IsEnumerationPartition enumeration)
    {scale : ℝ} (hscale : 0 < scale) (phase : ℕ → Phase) :
    (rankedFiniteMeasure hpartition hscale phase : Measure _) =
      Measure.sum (fun entry : Bool × ℕ ↦
        ENNReal.ofReal (enumerationWeight scale (enumeration entry.1 entry.2)) •
          Measure.dirac (rankedPoint enumeration scale phase entry)) := by
  unfold rankedFiniteMeasure rankedAtomic
  rfl

theorem integral_rankedAtomic {Phase : Type*} [MeasurableSpace Phase]
    [MeasurableSingletonClass Phase]
    (enumeration : Bool → ℕ → ℕ) {scale : ℝ} (hscale : 0 < scale) (phase : ℕ → Phase)
    (test : RankedPhase Phase → ℝ) :
    (∫ point, test point ∂rankedAtomic enumeration scale phase) =
      ∑' entry : Bool × ℕ, enumerationWeight scale (enumeration entry.1 entry.2) *
        test (rankedPoint enumeration scale phase entry) := by
  rw [rankedAtomic, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (enumerationWeight_pos hscale _).le]

theorem integral_rankedFiniteMeasure {Phase : Type*} [MeasurableSpace Phase]
    [MeasurableSingletonClass Phase]
    {enumeration : Bool → ℕ → ℕ} (hpartition : IsEnumerationPartition enumeration)
    {scale : ℝ} (hscale : 0 < scale) (phase : ℕ → Phase) (test : RankedPhase Phase → ℝ) :
    (∫ point, test point ∂(rankedFiniteMeasure hpartition hscale phase : Measure _)) =
      ∑' entry : Bool × ℕ, enumerationWeight scale (enumeration entry.1 entry.2) *
        test (rankedPoint enumeration scale phase entry) :=
  integral_rankedAtomic enumeration hscale phase test

theorem integral_rankedFiniteMeasure_fst {Phase : Type*} [MeasurableSpace Phase]
    [MeasurableSingletonClass Phase] {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration) {scale : ℝ} (hscale : 0 < scale)
    (phase : ℕ → Phase) (test : ℝ × Phase → ℝ) :
    (∫ point : RankedPhase Phase, test point.1
      ∂(rankedFiniteMeasure hpartition hscale phase : Measure (RankedPhase Phase))) =
      ∑' index : ℕ, enumerationWeight scale (index + 1) *
        test (((index + 1 : ℕ) : ℝ) / scale, phase (index + 1)) := by
  rw [integral_rankedFiniteMeasure]
  simpa only [rankedPoint, IsEnumerationPartition.equiv_add_one] using
    hpartition.equiv.tsum_eq (fun index ↦
      enumerationWeight scale (index + 1) * test (((index + 1 : ℕ) : ℝ) / scale, phase (index + 1)))

theorem rows_tendsto {m : Model} {e : Bool → ℕ → ℕ} (hp : IsEnumerationPartition e)
    (hm : m.Realizes e) :
    Tendsto (fun j ↦ rankedFiniteMeasure hp (hm.1 j) (fun n ↦ n • m.frequency j)) atTop
      (𝓝 m.law.toFiniteMeasure) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hw⟩ := hm
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro test
  simpa only [integral_rankedFiniteMeasure, rankedPoint, enumerationWeight, neg_div,
    div_mul_eq_mul_div, tsum_div_const,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using hw test

end
end Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues
