import Submission.Lib.K4ModelReduction.NativeSmoothing

/-!
Adapted from: here:o009
Original proofs developed for Theorem 2.17 of the supplied Kakeya paper.
 The selected raw incidence event has bounded polynomial Boolean format. -/

namespace Submission.Lib.K4ModelReduction

open MeasureTheory Metric Set MvPolynomial
open scoped ENNReal

noncomputable def rawCoordinatePolynomial : Fin 4 → MvPolynomial (Fin 7) ℝ :=
  ![X 6, X 0 + X 6 * X 3, X 1 + X 6 * X 4, X 2 + X 6 * X 5]

theorem rawCoordinatePolynomial_degree (i : Fin 4) :
    (rawCoordinatePolynomial i).totalDegree ≤ 2 := by
  have hX (j : Fin 7) : (X j : MvPolynomial (Fin 7) ℝ).totalDegree ≤ 2 := by simp
  have htrace (a b : Fin 7) :
      (X a + X 6 * X b : MvPolynomial (Fin 7) ℝ).totalDegree ≤ 2 :=
    (totalDegree_add _ _).trans
      (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
  fin_cases i
  · exact hX 6
  · exact htrace 0 3
  · exact htrace 1 4
  · exact htrace 2 5

theorem rawCoordinatePolynomial_eval (x : Fin 7 → ℝ) (i : ℕ) (j : Fin 4) :
    eval x (rawCoordinatePolynomial j) =
      rawGraphPoint (i, fun k : Fin 6 => x k.castSucc) (x 6) j := by
  fin_cases j <;> simp [rawCoordinatePolynomial, rawGraphPoint]

noncomputable def rawPointBallPolynomial (z : EuclideanSpace ℝ (Fin 4)) (r : ℝ) :
    MvPolynomial (Fin 7) ℝ :=
  (∑ j, (rawCoordinatePolynomial j - C (z j)) ^ 2) - C (r ^ 2)

theorem rawPointBallPolynomial_degree (z : EuclideanSpace ℝ (Fin 4)) (r : ℝ) :
    (rawPointBallPolynomial z r).totalDegree ≤ 4 := by
  apply (totalDegree_sub_C_le _ _).trans
  apply totalDegree_finsetSum_le
  intro j _
  refine (totalDegree_pow _ 2).trans ?_
  have h := (totalDegree_sub_C_le (rawCoordinatePolynomial j) (z j)).trans
    (rawCoordinatePolynomial_degree j)
  omega

theorem rawPointBallPolynomial_eval (z : EuclideanSpace ℝ (Fin 4)) (r : ℝ)
    (x : Fin 7 → ℝ) (i : ℕ) :
    eval x (rawPointBallPolynomial z r) =
      ‖rawGraphPoint (i, fun k : Fin 6 => x k.castSucc) (x 6) - z‖ ^ 2 - r ^ 2 := by
  simp only [rawPointBallPolynomial, map_sub, map_sum, map_pow, eval_C,
    EuclideanSpace.real_norm_sq_eq, rawCoordinatePolynomial_eval x i]
  rfl

theorem rawPointBallPolynomial_neg_iff (z : EuclideanSpace ℝ (Fin 4))
    {r : ℝ} (hr : 0 < r) (x : Fin 7 → ℝ) (i : ℕ) :
    eval x (rawPointBallPolynomial z r) < 0 ↔
      rawGraphPoint (i, fun k : Fin 6 => x k.castSucc) (x 6) ∈ ball z r := by
  rw [rawPointBallPolynomial_eval z r x i, mem_ball, dist_eq_norm]
  have hn := norm_nonneg (rawGraphPoint (i, fun k : Fin 6 => x k.castSucc) (x 6) - z)
  constructor <;> intro h <;> nlinarith

def rawDomainLower (R : ℝ) (j : Fin 7) : ℝ := if j = 6 then 0 else -R

def rawDomainUpper (R : ℝ) (j : Fin 7) : ℝ := if j = 6 then 1 else R

theorem rawDomain_bounds_iff (R : ℝ) (x : Fin 7 → ℝ) :
    (∀ j, rawDomainLower R j ≤ x j ∧ x j ≤ rawDomainUpper R j) ↔
      (∀ j : Fin 6, |x j.castSucc| ≤ R) ∧ x 6 ∈ Icc (0 : ℝ) 1 := by
  have hne (j : Fin 6) : j.castSucc ≠ (6 : Fin 7) := by
    intro h
    have hv := congrArg Fin.val h
    exact (Nat.ne_of_lt j.isLt) hv
  constructor
  · intro h
    exact ⟨fun j => abs_le.mpr (by simpa [rawDomainLower, rawDomainUpper, hne j] using h j.castSucc),
      by simpa [rawDomainLower, rawDomainUpper] using h 6⟩
  · rintro ⟨hc, ht⟩ j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa [rawDomainLower, rawDomainUpper] using ht
    · simpa [rawDomainLower, rawDomainUpper, hne k] using abs_le.mp (hc k)

noncomputable def rawDomainPolynomial (R : ℝ) (q : Fin 7 × Bool) : MvPolynomial (Fin 7) ℝ :=
  if q.2 then C (rawDomainUpper R q.1) - X q.1 else X q.1 - C (rawDomainLower R q.1)

theorem rawDomainPolynomial_degree (R : ℝ) (q : Fin 7 × Bool) :
    (rawDomainPolynomial R q).totalDegree ≤ 1 := by
  rcases q with ⟨j, b⟩
  cases b
  · exact (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _)
  · exact (totalDegree_sub _ _).trans (by simp)

theorem rawDomainPolynomial_nonneg (R : ℝ) (x : Fin 7 → ℝ) :
    (∀ j, 0 ≤ eval x (rawDomainPolynomial R (j, false)) ∧
      0 ≤ eval x (rawDomainPolynomial R (j, true))) ↔
      (∀ j : Fin 6, |x j.castSucc| ≤ R) ∧ x 6 ∈ Icc (0 : ℝ) 1 := by
  rw [← rawDomain_bounds_iff]
  simp only [rawDomainPolynomial, Bool.false_eq_true, ite_false, ite_true,
    map_sub, eval_X, eval_C, sub_nonneg]

/-- The event has fourteen linear box/time tests and one quartic test
per covering ball. The original label contributes only a constant Boolean. -/
theorem boundedRawIncidenceEvent_format {m : ℕ}
    (n : ℕ) (R : ℝ) (z : Fin m → EuclideanSpace ℝ (Fin 4)) {δ : ℝ} (hδ : 0 < δ)
    (i : ℕ) :
    ∃ p : Fin (14 + m) → MvPolynomial (Fin 7) ℝ,
      (∀ j, (p j).totalDegree ≤ 4) ∧
      ∃ B : (Fin (14 + m) → Bool) → Bool,
        ∀ x, ((i, fun j : Fin 6 => x j.castSucc), x 6) ∈
          boundedRawIncidenceEvent n R δ z ↔
            B (fun j => decide (0 ≤ eval x (p j))) = true := by
  classical
  let J := (Fin 7 × Bool) ⊕ Fin m
  have hcard : Fintype.card J = 14 + m := by simp [J]
  let e : J ≃ Fin (14 + m) := (Fintype.equivFin J).trans (finCongr hcard)
  let pJ : J → MvPolynomial (Fin 7) ℝ :=
    Sum.elim (rawDomainPolynomial R) (fun b => rawPointBallPolynomial (z b) (2 * δ))
  let p : Fin (14 + m) → MvPolynomial (Fin 7) ℝ := fun j => pJ (e.symm j)
  let B : (Fin (14 + m) → Bool) → Bool := fun v =>
    decide (i < n ∧ (∀ j : Fin 7, v (e (.inl (j, false))) = true ∧
      v (e (.inl (j, true))) = true) ∧ ∃ b : Fin m, v (e (.inr b)) = false)
  refine ⟨p, ?_, B, ?_⟩
  · intro j
    change (pJ (e.symm j)).totalDegree ≤ 4
    rcases e.symm j with q | b
    · exact (rawDomainPolynomial_degree R q).trans (by omega)
    · exact rawPointBallPolynomial_degree _ _
  · intro x
    have hball (b : Fin m) : eval x (rawPointBallPolynomial (z b) (2 * δ)) < 0 ↔
        rawGraphPoint (i, fun j : Fin 6 => x j.castSucc) (x 6) ∈ ball (z b) (2 * δ) :=
      rawPointBallPolynomial_neg_iff _ (by positivity) x i
    change (i < n ∧ (∀ j : Fin 6, |x j.castSucc| ≤ R)) ∧
      x 6 ∈ Icc (0 : ℝ) 1 ∧
        rawGraphPoint (i, fun j : Fin 6 => x j.castSucc) (x 6) ∈ ⋃ b, ball (z b) (2 * δ) ↔ _
    simp only [B, p, Equiv.symm_apply_apply, pJ, Sum.elim_inl, Sum.elim_inr,
      decide_eq_true_eq, decide_eq_false_iff_not, not_le, mem_iUnion]
    rw [rawDomainPolynomial_nonneg]
    simp_rw [hball]
    tauto

end Submission.Lib.K4ModelReduction
