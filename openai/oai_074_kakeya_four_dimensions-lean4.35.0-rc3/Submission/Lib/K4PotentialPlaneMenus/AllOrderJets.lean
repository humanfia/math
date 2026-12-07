/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/AllOrderJets.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4PotentialPlaneMenus.PencilQuadraticNorming
import Submission.Lib.K4PotentialPlaneMenus.PotentialThirdJets
import Submission.Lib.K4ChartLifting.Normalize

namespace Submission.Lib.K4PotentialPlaneMenus.AllOrderJets

open MvPolynomial Set
open Submission.Lib.K4ChartLifting
open scoped BigOperators

noncomputable section

def translate {σ : Type*} (P : MvPolynomial σ ℝ) (x : σ → ℝ) : MvPolynomial σ ℝ :=
  bind₁ (fun i => X i + C (x i)) P

theorem translate_degree {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    (translate P x).totalDegree ≤ P.totalDegree := by
  apply totalDegree_bind₁_le_of_le_one
  intro i
  exact (totalDegree_add _ _).trans (by simp)

theorem eval_translate {σ : Type*} (P : MvPolynomial σ ℝ) (x z : σ → ℝ) :
    eval z (translate P x) = eval (fun i => x i + z i) P := by
  rw [translate, eval_bind₁']
  apply congrArg (fun z : σ → ℝ => eval z P)
  funext i
  simp [add_comm]

theorem translate_inverse {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    translate (translate P x) (fun i => -x i) = P := by
  apply MvPolynomial.funext
  intro z
  rw [eval_translate, eval_translate]
  apply congrArg (fun z : Fin n → ℝ => eval z P)
  funext i
  ring

def jet {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (k : ℕ) :
    MvPolynomial (Fin n) ℝ := homogeneousComponent k (translate P x)

theorem jet_homogeneous {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (k : ℕ) :
    (jet P x k).IsHomogeneous k := homogeneousComponent_isHomogeneous k _

theorem eval_jet {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x v : Fin n → ℝ) (k : ℕ) :
    eval v (jet P x k) = (lineRestrR P x v).coeff k := by
  rw [jet, ← PencilQuadraticNorming.radial_row_coefficient]
  have he : lineRestrR (translate P x) 0 v = lineRestrR P x v := by
    apply Polynomial.funext
    intro t
    rw [eval_lineRestrR, eval_translate, eval_lineRestrR]
    apply congrArg (fun z : Fin n → ℝ => eval z P)
    funext i
    simp
  rw [he]

def velocityJet (P : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) (k : ℕ) :
    MvPolynomial (Fin 2) ℝ := bind₁ PotentialThirdJets.timeOneSubstitution (jet P x k)

theorem velocityJet_degree (P : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) (k : ℕ) :
    (velocityJet P x k).totalDegree ≤ k := by
  apply (Submission.Lib.K4PotentialPlaneMenus.totalDegree_bind_affine _ ?_ _).trans
    (jet_homogeneous P x k).totalDegree_le
  intro i
  fin_cases i <;> simp [PotentialThirdJets.timeOneSubstitution]

theorem eval_velocityJet (P : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) (k : ℕ)
    (v : Fin 2 → ℝ) :
    eval v (velocityJet P x k) = (lineRestrR P x ![1, v 0, v 1]).coeff k := by
  rw [velocityJet, eval_bind₁']
  have he : (fun i => eval v (PotentialThirdJets.timeOneSubstitution i)) = ![1, v 0, v 1] := by
    funext i
    fin_cases i <;> simp [PotentialThirdJets.timeOneSubstitution]
  rw [he, eval_jet]

/-- A plane's higher coefficients simultaneously control EVERY higher
row jet on its velocity pencil. The arbitrary quadratic part cancels. -/
theorem jet_pencil_bound (q : ℕ) (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ q)
    (x a b : Fin 3 → ℝ) (K E s : ℝ) (hK : 1 ≤ K) (hE : 0 ≤ E) (hs : |s| ≤ K)
    (htail : ∀ m : Fin 2 →₀ ℕ, 3 ≤ m.degree →
      |(affinePlaneRestriction P x a b).coeff m| ≤ E)
    (k : ℕ) (hk : 3 ≤ k) (hkq : k ≤ q) :
    |eval (fun i => a i + s * b i) (jet P x k)| ≤ ((q : ℝ) + 1) ^ 2 * K ^ q * E := by
  let Q := affinePlaneRestriction P x a b
  have he : lineRestrR P x (fun i => a i + s * b i) = lineRestrR Q 0 ![1, s] := by
    apply Polynomial.funext
    intro t
    rw [eval_lineRestrR, eval_lineRestrR]
    have hz : (fun i : Fin 2 => (0 : Fin 2 → ℝ) i + t * (![1, s] : Fin 2 → ℝ) i) = ![t, t * s] := by
      funext i
      fin_cases i <;> simp
    rw [hz, eval_affinePlaneRestriction]
    apply congrArg (fun z : Fin 3 → ℝ => eval z P)
    funext i
    ring
  rw [eval_jet, he, PencilQuadraticNorming.radial_row_coefficient]
  apply PlaneTailTransport.abs_eval_le_of_coefficient_bound q (homogeneousComponent k Q)
    ((homogeneousComponent_isHomogeneous k Q).totalDegree_le.trans hkq) E K hE hK
  · intro m
    rw [coeff_homogeneousComponent]
    by_cases hm : m.degree = k
    · rw [if_pos hm]
      exact htail m (by omega)
    · simp only [if_neg hm, abs_zero]
      exact hE
  · intro i
    fin_cases i
    · simpa using hK
    · exact hs

end

end Submission.Lib.K4PotentialPlaneMenus.AllOrderJets
