import Submission.Obl.k4_cap_class_terminal_charts.BooleanFormat
import Submission.Obl.k4_eligibility_sign_description.Descriptions

namespace Submission.Obl.k4_cap_class_terminal_charts

open Set
open Submission.Obl.k4_eligibility_sign_description

/-- A coordinate pullback by a permutation (or any coordinate map) preserves
the number and degree of polynomial sign tests. -/
theorem signRep_pullback {σ X : Type*} {n m d : ℕ} {v : X → σ → ℝ}
    {P : X → Prop} (h : SignRep v m d P) (F : (Fin n → ℝ) → X)
    (ρ : σ → Fin n) (hρ : ∀ x i, v (F x) i = x (ρ i)) :
    SignRep (fun x : Fin n → ℝ => x) m d (fun x => P (F x)) := by
  obtain ⟨p, A, hp, hA⟩ := h
  refine ⟨fun i => MvPolynomial.rename ρ (p i), A,
    fun i => (MvPolynomial.totalDegree_rename_le ρ (p i)).trans (hp i), ?_⟩
  intro x
  have hcoords : x ∘ ρ = v (F x) := funext (fun i => (hρ x i).symm)
  simpa only [MvPolynomial.eval_rename, hcoords] using hA (F x)

/-- The paper's slope/intercept pair in the frozen trajectory coordinate order. -/
def coefficientPair (x : Fin 6 → ℝ) : E3 × E3 :=
  (WithLp.toLp 2 (fun i : Fin 3 => x (Fin.natAdd 3 i)),
    WithLp.toLp 2 (fun i : Fin 3 => x (Fin.castAdd 3 i)))

/-- A geometric fit asks for all four terminal bounds on the complete time block. -/
def WholeBlockFit (P : MvPolynomial (Fin 4) ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (c u : Plane) (K B δ l r : ℝ) (x : Fin 6 → ℝ) : Prop :=
  ∀ t ∈ Icc l r,
    ‖Matrix.toEuclideanLin (Q⁻¹) (planarPoint (0, x) t - c - t • u)‖ ≤ K ∧
    |MvPolynomial.eval (graphPoint (0, x) t) P| ≤ K * δ ∧
    |MvPolynomial.eval (graphPoint (0, x) t) (MvPolynomial.pderiv (3 : Fin 4) P)| ≤ K * B ∧
    |MvPolynomial.eval (graphPoint (0, x) t)
      (MvPolynomial.pderiv (3 : Fin 4) (MvPolynomial.pderiv (3 : Fin 4) P))| ≤ K * B ^ 2 / δ

/-- Uniform semialgebraic complexity of a whole-block geometric fit, including
both derivative upper bounds. No time discretization or measurable search is used. -/
theorem wholeBlockFit_signRep (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (Q : Matrix (Fin 2) (Fin 2) ℝ) (c u : Plane)
    (K B δ l r : ℝ) (hK : 0 ≤ K) (hlr : l ≤ r) :
    SignRep (fun x : Fin 6 → ℝ => x) 42 4 (WholeBlockFit P Q c u K B δ l r) := by
  let P₁ := MvPolynomial.pderiv (3 : Fin 4) P
  let P₂ := MvPolynomial.pderiv (3 : Fin 4) P₁
  have hP₁ : P₁.totalDegree ≤ 2 := (degree_pderiv_le P _).trans hP
  have hP₂ : P₂.totalDegree ≤ 2 := (degree_pderiv_le P₁ _).trans hP₁
  have hnorm := SignRep.transverse_norm (Q⁻¹) c u K l r hK hlr
  have hvalue := SignRep.trace_abs P hP (K * δ) l r hlr
  have hfirst := SignRep.trace_abs P₁ hP₁ (K * B) l r hlr
  have hsecond := SignRep.trace_abs P₂ hP₂ (K * B ^ 2 / δ) l r hlr
  have h := signRep_pullback (((hnorm.and hvalue).and hfirst).and hsecond)
    coefficientPair
    (Sum.elim (fun i : Fin 3 => Fin.natAdd 3 i) (fun i : Fin 3 => Fin.castAdd 3 i))
    (by intro x i; cases i <;> rfl)
  apply h.congr
  intro x
  have hplanar (t : ℝ) :
      WithLp.toLp 2 (fun j : Fin 2 =>
        ((coefficientPair x).2 + t • (coefficientPair x).1) j.castSucc - c j - t * u j) =
      planarPoint (0, x) t - c - t • u := by
    ext j
    fin_cases j <;> rfl
  have hgraph (t : ℝ) :
      ![t, ((coefficientPair x).2 + t • (coefficientPair x).1) 0,
        ((coefficientPair x).2 + t • (coefficientPair x).1) 1,
        ((coefficientPair x).2 + t • (coefficientPair x).1) 2] = graphPoint (0, x) t := by
    ext j
    fin_cases j <;> rfl
  simp only [hplanar, hgraph, WholeBlockFit, forall_and, P₁, P₂]
  tauto

/-- Whole-block fits have a Boolean nonnegative description with 84 polynomial
conditions, each of total degree at most four. -/
theorem wholeBlockFit_polynomialFormat (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (Q : Matrix (Fin 2) (Fin 2) ℝ) (c u : Plane)
    (K B δ l r N : ℝ) (M : ℕ) (hK : 0 ≤ K) (hlr : l ≤ r)
    (hcount : (84 : ℝ) ≤ N ^ M) :
    PolynomialFormat N M 4 {x | WholeBlockFit P Q c u K B δ l r x} := by
  exact polynomialFormat_of_signRep (wholeBlockFit_signRep P hP Q c u K B δ l r hK hlr)
    (by norm_num; exact hcount)

end Submission.Obl.k4_cap_class_terminal_charts
