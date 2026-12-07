import Mathlib

/-! Combine per-block observation menus with a uniform cost of at most two. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set

noncomputable section

/-- Both adjacent blocks are allowed at an exact dyadic endpoint. -/
def compatibleClockBins (T : ℕ) (t : ℝ) : Finset (Fin (2 ^ T)) := by
  classical
  exact Finset.univ.filter (fun b => b.val = ⌊(2 : ℝ) ^ T * t⌋₊ ∨
    b.val + 1 = ⌊(2 : ℝ) ^ T * t⌋₊)

theorem compatibleClockBins_card (T : ℕ) (t : ℝ) : (compatibleClockBins T t).card ≤ 2 := by
  classical
  let n := ⌊(2 : ℝ) ^ T * t⌋₊
  have hsub : (compatibleClockBins T t).image Fin.val ⊆ ({n, n - 1} : Finset ℕ) := by
    intro k hk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
    have hh : b.val = n ∨ b.val + 1 = n := (Finset.mem_filter.mp hb).2
    rcases hh with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl h
    · have heq : b.val = n - 1 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr heq
  calc (compatibleClockBins T t).card = ((compatibleClockBins T t).image Fin.val).card :=
         (Finset.card_image_of_injective _ Fin.val_injective).symm
       _ ≤ ({n, n - 1} : Finset ℕ).card := Finset.card_le_card hsub
       _ ≤ 2 := by simpa using Finset.card_insert_le n ({n - 1} : Finset ℕ)

theorem measurableSet_compatibleClockBins (T : ℕ) (b : Fin (2 ^ T)) :
    MeasurableSet {t : ℝ | b ∈ compatibleClockBins T t} := by
  have hm : Measurable (fun t : ℝ => ⌊(2 : ℝ) ^ T * t⌋₊) :=
    Nat.measurable_floor.comp (measurable_id.const_mul _)
  have heq : {t : ℝ | b ∈ compatibleClockBins T t} =
      {t | b.val = ⌊(2 : ℝ) ^ T * t⌋₊} ∪ {t | b.val + 1 = ⌊(2 : ℝ) ^ T * t⌋₊} := by
    ext t
    simp only [compatibleClockBins, Finset.mem_filter, Finset.mem_univ, true_and, mem_union, mem_ofPred_eq]
  rw [heq]
  exact (measurableSet_eq_fun measurable_const hm).union (measurableSet_eq_fun measurable_const hm)

theorem mem_compatibleClockBins {T : ℕ} (b : Fin (2 ^ T)) {t : ℝ}
    (ht : t ∈ Icc ((b.val : ℝ) / (2 : ℝ) ^ T) (((b.val : ℝ) + 1) / (2 : ℝ) ^ T)) :
    b ∈ compatibleClockBins T t := by
  have hc : 0 < (2 : ℝ) ^ T := by positivity
  have hlo : (b.val : ℝ) ≤ (2 : ℝ) ^ T * t := by
    have hh := (div_le_iff₀ hc).mp ht.1
    linarith only [hh]
  have hhi : (2 : ℝ) ^ T * t ≤ (b.val : ℝ) + 1 := by
    have hh := (le_div_iff₀ hc).mp ht.2
    linarith only [hh]
  have hfl := Nat.le_floor hlo
  have hfu : ⌊(2 : ℝ) ^ T * t⌋₊ ≤ b.val + 1 := by
    have hh := Nat.floor_mono hhi
    rw [show (b.val : ℝ) + 1 = ((b.val + 1 : ℕ) : ℝ) by norm_cast, Nat.floor_natCast] at hh
    exact hh
  have hcases : b.val = ⌊(2 : ℝ) ^ T * t⌋₊ ∨ b.val + 1 = ⌊(2 : ℝ) ^ T * t⌋₊ := by omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcases⟩

def clockMenu {O ι : Type*} [DecidableEq ι] (T : ℕ) (time : O → ℝ)
    (menus : Fin (2 ^ T) → O → Finset ι) (o : O) : Finset ι :=
  (compatibleClockBins T (time o)).biUnion (fun b => menus b o)

theorem clockMenu_measurable {O ι : Type*} [MeasurableSpace O] [DecidableEq ι]
    (T : ℕ) (time : O → ℝ) (htime : Measurable time)
    (menus : Fin (2 ^ T) → O → Finset ι)
    (hmenu : ∀ b i, MeasurableSet {o | i ∈ menus b o}) (i : ι) :
    MeasurableSet {o | i ∈ clockMenu T time menus o} := by
  have heq : {o | i ∈ clockMenu T time menus o} =
      ⋃ b : Fin (2 ^ T), {o | b ∈ compatibleClockBins T (time o)} ∩ {o | i ∈ menus b o} := by
    ext o
    simp only [clockMenu, Finset.mem_biUnion, mem_iUnion, mem_inter_iff, mem_setOf_eq]
  rw [heq]
  exact MeasurableSet.iUnion (fun b => ((measurableSet_compatibleClockBins T b).preimage htime).inter (hmenu b i))

theorem clockMenu_card {O ι : Type*} [DecidableEq ι]
    (T : ℕ) (time : O → ℝ) (menus : Fin (2 ^ T) → O → Finset ι)
    {K : ℝ} (hK : 0 ≤ K) (hcard : ∀ b o, ((menus b o).card : ℝ) ≤ K) (o : O) :
    ((clockMenu T time menus o).card : ℝ) ≤ 2 * K := by
  calc _ ≤ ∑ b ∈ compatibleClockBins T (time o), ((menus b o).card : ℝ) := by
         exact_mod_cast (Finset.card_biUnion_le (s := compatibleClockBins T (time o)) (t := fun b => menus b o))
       _ ≤ ∑ b ∈ compatibleClockBins T (time o), K := Finset.sum_le_sum (fun b hb => hcard b o)
       _ = ((compatibleClockBins T (time o)).card : ℝ) * K := by simp
       _ ≤ 2 * K := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (compatibleClockBins_card T (time o))) hK

theorem mem_clockMenu {O ι : Type*} [DecidableEq ι]
    {T : ℕ} (time : O → ℝ) (menus : Fin (2 ^ T) → O → Finset ι)
    (b : Fin (2 ^ T)) (o : O) {i : ι}
    (ht : time o ∈ Icc ((b.val : ℝ) / (2 : ℝ) ^ T) (((b.val : ℝ) + 1) / (2 : ℝ) ^ T))
    (hi : i ∈ menus b o) : i ∈ clockMenu T time menus o :=
  Finset.mem_biUnion.mpr ⟨b, mem_compatibleClockBins b ht, hi⟩

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
