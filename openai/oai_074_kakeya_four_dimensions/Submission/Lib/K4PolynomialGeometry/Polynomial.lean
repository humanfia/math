import WangZahlLot.Obl.wz_polynomial_grains_partition.PolyMethod.HamSandwich

/-
Adapted from: here:o003
Original proofs by session x0004 in this LOT tree, obligation o003,
Submission/Obl/k4_multilinear_kakeya/Polynomial.lean.
-/

namespace Submission.Lib.K4PolynomialGeometry

open MeasureTheory

/-- Polynomial ham sandwich in any ambient dimension and any independent finite polynomial
family. The degree is inherited from the family, so the caller can choose a monomial box. -/
theorem polynomial_ham_sandwich {n m D : ℕ}
    (p : Fin (m + 1) → MvPolynomial (Fin n) ℝ) (hp : LinearIndependent ℝ p)
    (hD : ∀ j, (p j).totalDegree ≤ D)
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin n))) [∀ i, IsFiniteMeasure (μ i)] :
    ∃ P : MvPolynomial (Fin n) ℝ, P ≠ 0 ∧ P.totalDegree ≤ D ∧ ∀ i,
      2 * μ i {x | 0 < MvPolynomial.eval (WithLp.ofLp x) P} ≤ μ i Set.univ ∧
      2 * μ i {x | MvPolynomial.eval (WithLp.ofLp x) P < 0} ≤ μ i Set.univ := by
  let f : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ := fun j x =>
    MvPolynomial.eval (WithLp.ofLp x) (p j)
  have hf (j : Fin (m + 1)) : Measurable (f j) :=
    ((MvPolynomial.continuous_eval (p j)).comp (PiLp.continuous_ofLp 2 (fun _ => ℝ))).measurable
  obtain ⟨c, hc, hbisect⟩ :=
    WangZahlLot.Obl.wz_polynomial_grains_partition.PolyMethod.stone_tukey f hf μ
  let P : MvPolynomial (Fin n) ℝ := ∑ j, c j • p j
  have hP : P ≠ 0 := by
    intro hz
    have hc0 : c = 0 := by
      funext j
      exact (Fintype.linearIndependent_iff.mp hp c hz) j
    rw [hc0, norm_zero] at hc
    norm_num at hc
  have hdegree : P.totalDegree ≤ D := by
    apply (MvPolynomial.totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro j _
    exact (MvPolynomial.totalDegree_smul_le _ _).trans (hD j)
  have heval (x : EuclideanSpace ℝ (Fin n)) :
      MvPolynomial.eval (WithLp.ofLp x) P = ∑ j, c j * f j x := by
    simp [P, f, Algebra.smul_def]
  refine ⟨P, hP, hdegree, ?_⟩
  intro i
  simpa only [heval] using hbisect i

end Submission.Lib.K4PolynomialGeometry
