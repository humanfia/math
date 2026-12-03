import Submission.Obl.k4_cap_class_terminal_charts.BooleanFormat

namespace Submission.Obl.k4_cap_class_terminal_charts

open Set MeasureTheory
open scoped BigOperators

/-- Assign a trajectory to the first fitting member of an ordered family. -/
def firstAssignment {α : Type*} {C : ℕ} (S : Fin C → Set α) (i : Fin C) : Set α :=
  {x | x ∈ S i ∧ ∀ j, j < i → x ∉ S j}

/-- Priority assignments are pairwise disjoint, even when the original fits overlap. -/
theorem firstAssignment_disjoint {α : Type*} {C : ℕ} (S : Fin C → Set α) :
    Pairwise (fun i j => Disjoint (firstAssignment S i) (firstAssignment S j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hij with h | h
  · exact hy.2 i h hx.1
  · exact hx.2 j h hy.1

/-- Priority assignment retains the full union of the original candidates. -/
theorem iUnion_firstAssignment {α : Type*} {C : ℕ} (S : Fin C → Set α) :
    (⋃ i, firstAssignment S i) = ⋃ i, S i := by
  classical
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, hi.1⟩
  · rintro ⟨i, hi⟩
    have hex : ∃ n : ℕ, ∃ j : Fin C, j.val = n ∧ x ∈ S j := ⟨i, i, rfl, hi⟩
    obtain ⟨j, hjn, hj⟩ := Nat.find_spec hex
    refine ⟨j, hj, ?_⟩
    intro k hkj hk
    have hminimal := Nat.find_min' hex ⟨k, rfl, hk⟩
    have hlt : k.val < j.val := hkj
    omega

/-- Priority assignment only adds finite Boolean operations and remains measurable. -/
theorem measurableSet_firstAssignment {α : Type*} [MeasurableSpace α] {C : ℕ}
    (S : Fin C → Set α) (hS : ∀ i, MeasurableSet (S i)) (i : Fin C) :
    MeasurableSet (firstAssignment S i) := by
  have heq : firstAssignment S i = S i ∩ ⋂ j ∈ {j : Fin C | j < i}, (S j)ᶜ := by
    ext x
    simp only [firstAssignment, mem_ofPred_eq, mem_inter_iff, mem_iInter,
      mem_compl_iff]
  rw [heq]
  exact (hS i).inter (MeasurableSet.biInter (Set.to_countable _) (fun j _ => (hS j).compl))

/-- A polynomial number of polynomial-format fits can be assigned by priority
with a common format bound. The total degree bound is unchanged. -/
theorem firstAssignment_polynomialFormat {n C : ℕ} {N : ℝ} {M D : ℕ}
    (S : Fin C → Set (Fin n → ℝ)) (hN : 1 ≤ N) (hC : (C : ℝ) ≤ N ^ M)
    (hS : ∀ i, PolynomialFormat N M D (S i)) (i : Fin C) :
    PolynomialFormat N (M + M) D (firstAssignment S i) := by
  classical
  choose m hm p hp b hb using hS
  let e := Fintype.equivFin ((j : Fin C) × Fin (m j))
  let q : Fin (Fintype.card ((j : Fin C) × Fin (m j))) → MvPolynomial (Fin n) ℝ :=
    fun j => p (e.symm j).1 (e.symm j).2
  let a : (Fin (Fintype.card ((j : Fin C) × Fin (m j))) → Bool) → Bool := fun v =>
    decide (b i (fun j => v (e ⟨i, j⟩)) = true ∧
      ∀ k, k < i → b k (fun j => v (e ⟨k, j⟩)) ≠ true)
  have hcard : (Fintype.card ((j : Fin C) × Fin (m j)) : ℝ) ≤ N ^ (M + M) := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    calc
      ∑ j, (m j : ℝ) ≤ ∑ _j : Fin C, N ^ M := Finset.sum_le_sum (fun j _ => hm j)
      _ = (C : ℝ) * N ^ M := by simp
      _ ≤ N ^ M * N ^ M :=
        mul_le_mul_of_nonneg_right hC (pow_nonneg (le_trans zero_le_one hN) M)
      _ = N ^ (M + M) := (pow_add ..).symm
  refine ⟨_, hcard, q, (fun j => hp (e.symm j).1 (e.symm j).2), a, ?_⟩
  have htest (k : Fin C) (j : Fin (m k)) : q (e ⟨k, j⟩) = p k j :=
    congrArg (fun z : (k : Fin C) × Fin (m k) => p z.1 z.2)
      (e.symm_apply_apply ⟨k, j⟩)
  intro x
  change (x ∈ S i ∧ ∀ j, j < i → x ∉ S j) ↔ _
  simp only [a, htest, decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hprev⟩
    exact ⟨(hb i x).mp hi, fun k hk hfit => hprev k hk ((hb k x).mpr hfit)⟩
  · rintro ⟨hi, hprev⟩
    exact ⟨(hb i x).mpr hi, fun k hk hfit => hprev k hk ((hb k x).mp hfit)⟩

end Submission.Obl.k4_cap_class_terminal_charts
