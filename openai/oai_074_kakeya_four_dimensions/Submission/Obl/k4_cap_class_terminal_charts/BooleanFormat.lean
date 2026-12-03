import Submission.Obl.k4_cap_class_terminal_charts.Charts
import Submission.Obl.k4_eligibility_sign_description.Signs

namespace Submission.Obl.k4_cap_class_terminal_charts

open Submission.Obl.k4_eligibility_sign_description

/-- Two nonnegative predicates recover all three possible signs. -/
def signOfBits (a b : Bool) : SignType :=
  if a then (if b then 0 else 1) else -1

lemma signOfBits_nonneg (x : ℝ) :
    signOfBits (decide (0 ≤ x)) (decide (0 ≤ -x)) = SignType.sign x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · simp [signOfBits, not_le.mpr hx, sign_neg hx]
  · simp [hx, signOfBits]
  · simp [signOfBits, hx.le, not_le.mpr (neg_neg_of_pos hx), sign_pos hx]

/-- A polynomial sign description is expressible using the frozen Boolean
nonnegative format with twice as many polynomials and the same degree bound. -/
theorem polynomialFormat_of_signRep {n m d : ℕ} {N : ℝ} {M : ℕ}
    {S : Set (Fin n → ℝ)}
    (h : SignRep (fun x : Fin n → ℝ => x) m d (fun x => x ∈ S))
    (hcount : ((m + m : ℕ) : ℝ) ≤ N ^ M) : PolynomialFormat N M d S := by
  classical
  obtain ⟨p, B, hp, hB⟩ := h
  let q : Fin (m + m) → MvPolynomial (Fin n) ℝ := Fin.addCases p (fun i => -p i)
  let b : (Fin (m + m) → Bool) → Bool := fun v =>
    decide ((fun i => signOfBits (v (Fin.castAdd m i)) (v (Fin.natAdd m i))) ∈ B)
  refine ⟨m + m, hcount, q, ?_, b, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [q, Fin.addCases_left] using hp j
    · simpa only [q, Fin.addCases_right, MvPolynomial.totalDegree_neg] using hp j
  · intro x
    change x ∈ S ↔ decide ((fun i => signOfBits
      (decide (0 ≤ MvPolynomial.eval x (q (Fin.castAdd m i))))
      (decide (0 ≤ MvPolynomial.eval x (q (Fin.natAdd m i))))) ∈ B) = true
    simp only [q, Fin.addCases_left, Fin.addCases_right, map_neg, signOfBits_nonneg,
      decide_eq_true_eq]
    exact (hB x).symm

/-- Every predicate in the frozen Boolean polynomial format is measurable. -/
theorem PolynomialFormat.measurableSet {n : ℕ} {N : ℝ} {M D : ℕ}
    {S : Set (Fin n → ℝ)} (h : PolynomialFormat N M D S) : MeasurableSet S := by
  classical
  obtain ⟨m, hm, p, hp, b, hb⟩ := h
  have heval : Measurable (fun x : Fin n → ℝ =>
      fun i : Fin m => decide (0 ≤ MvPolynomial.eval x (p i))) := by
    apply Measurable.of_eval
    intro i
    apply measurable_to_bool
    simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq] using
      (measurableSet_le measurable_const (MvPolynomial.continuous_eval (p i)).measurable)
  have hmeas := (measurable_of_countable b).comp heval
  have heq : S = (fun x : Fin n → ℝ => b
      (fun i : Fin m => decide (0 ≤ MvPolynomial.eval x (p i)))) ⁻¹' {true} := by
    ext x
    exact hb x
  rw [heq]
  exact hmeas (measurableSet_singleton true)

/-- Countably many indexed polynomial-format coefficient sets give a measurable
trajectory assignment, without imposing a global finite bound on the unused indices. -/
theorem measurableSet_indexed_polynomialFormat {n : ℕ} {N : ℝ} {M D : ℕ}
    {S : Set (ℕ × (Fin n → ℝ))}
    (h : ∀ i, PolynomialFormat N M D {x | (i, x) ∈ S}) : MeasurableSet S := by
  have heq : S = ⋃ i : ℕ, ({i} : Set ℕ) ×ˢ {x | (i, x) ∈ S} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Set.mem_setOf]
    simp
  rw [heq]
  exact MeasurableSet.iUnion (fun i => (measurableSet_singleton i).prod ((h i).measurableSet))

end Submission.Obl.k4_cap_class_terminal_charts
