/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/PlaneCoefficientTests.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4PotentialPlaneMenus.GridCoefficients
import Submission.Lib.K4PotentialPlaneMenus.PlaneRestriction
import Submission.Lib.K4XInterface.Formats
import Submission.Lib.K4ScalarSwitching.PolynomialDegree

namespace Submission.Lib.K4PotentialPlaneMenus.PlaneCoefficientTests

open MvPolynomial Set
open Submission.Lib.K4XInterface
open scoped BigOperators

noncomputable section

def planeValuePolynomial {n : ℕ} (P : MvPolynomial (Fin 3) ℝ)
    (x a b : Fin 3 → MvPolynomial (Fin n) ℝ) (s t : ℝ) : MvPolynomial (Fin n) ℝ :=
  bind₁ (fun i => x i + C s * a i + C t * b i) P

theorem planeValuePolynomial_degree {n : ℕ} (P : MvPolynomial (Fin 3) ℝ)
    (x a b : Fin 3 → MvPolynomial (Fin n) ℝ)
    (hx : ∀ i, (x i).totalDegree ≤ 1) (ha : ∀ i, (a i).totalDegree ≤ 1)
    (hb : ∀ i, (b i).totalDegree ≤ 1) (s t : ℝ) :
    (planeValuePolynomial P x a b s t).totalDegree ≤ P.totalDegree := by
  apply Submission.Lib.K4PotentialPlaneMenus.totalDegree_bind_affine
  intro i
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    exact max_le (hx i)
      ((Submission.Lib.K4ScalarSwitching.PolynomialDegree.degree_C_mul_le _ _).trans (ha i))
  · exact (Submission.Lib.K4ScalarSwitching.PolynomialDegree.degree_C_mul_le _ _).trans (hb i)

theorem eval_planeValuePolynomial {n : ℕ} (P : MvPolynomial (Fin 3) ℝ)
    (x a b : Fin 3 → MvPolynomial (Fin n) ℝ) (s t : ℝ) (z : Fin n → ℝ) :
    eval z (planeValuePolynomial P x a b s t) =
      eval (fun i => eval z (x i) + s * eval z (a i) + t * eval z (b i)) P := by
  change eval₂Hom (RingHom.id ℝ) z (bind₁ _ P) = _
  rw [eval₂Hom_bind₁]
  apply congrArg (fun f : Fin 3 → ℝ => eval₂Hom (RingHom.id ℝ) f P)
  funext i
  simp

/-- A genuine polynomial in the trajectory parameters representing one
coefficient of its affine plane restriction. The grid weights are fixed. -/
def planeCoefficientPolynomial {n : ℕ} (P : MvPolynomial (Fin 3) ℝ)
    (q : ℕ) (v : Fin (q + 1) → ℝ) (m : Fin 2 →₀ ℕ)
    (x a b : Fin 3 → MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, ∑ j, C ((GridCoefficients.gridBasis q v i j).coeff m) *
    planeValuePolynomial P x a b (v i) (v j)

theorem planeCoefficientPolynomial_degree {n : ℕ} (P : MvPolynomial (Fin 3) ℝ)
    (q : ℕ) (v : Fin (q + 1) → ℝ) (m : Fin 2 →₀ ℕ)
    (x a b : Fin 3 → MvPolynomial (Fin n) ℝ)
    (hx : ∀ i, (x i).totalDegree ≤ 1) (ha : ∀ i, (a i).totalDegree ≤ 1)
    (hb : ∀ i, (b i).totalDegree ≤ 1) :
    (planeCoefficientPolynomial P q v m x a b).totalDegree ≤ P.totalDegree := by
  apply totalDegree_finsetSum_le
  intro i hi
  apply totalDegree_finsetSum_le
  intro j hj
  exact (Submission.Lib.K4ScalarSwitching.PolynomialDegree.degree_C_mul_le _ _).trans
    (planeValuePolynomial_degree P x a b hx ha hb _ _)

theorem eval_planeCoefficientPolynomial {n : ℕ} (P : MvPolynomial (Fin 3) ℝ)
    (q : ℕ) (hP : P.totalDegree ≤ q) (v : Fin (q + 1) → ℝ) (hv : Function.Injective v)
    (m : Fin 2 →₀ ℕ) (x a b : Fin 3 → MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ) :
    eval z (planeCoefficientPolynomial P q v m x a b) =
      (affinePlaneRestriction P (fun i => eval z (x i))
        (fun i => eval z (a i)) (fun i => eval z (b i))).coeff m := by
  rw [GridCoefficients.coefficient_from_grid q _
    ((affinePlaneRestriction_degree P _ _ _).trans hP) v hv m]
  simp only [planeCoefficientPolynomial, map_sum, map_mul, eval_C,
    eval_planeValuePolynomial, eval_affinePlaneRestriction]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

def planeExponent (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

/-- The canonical finite condition that all coefficients above degree two
of the trajectory's plane restriction are small. -/
def planeTailSmall {n : ℕ} (P : MvPolynomial (Fin 3) ℝ) (q : ℕ)
    (x a b : Fin 3 → MvPolynomial (Fin n) ℝ) (ε : ℝ) : Set (Fin n → ℝ) :=
  {z | ∀ i j : Fin (q + 1), 3 ≤ i.val + j.val →
    |(affinePlaneRestriction P (fun k => eval z (x k))
      (fun k => eval z (a k)) (fun k => eval z (b k))).coeff
        (planeExponent i.val j.val)| ≤ ε}

/-- The fixed exponent box includes every possible nonzero coefficient.
Consequently the finite formatted tests control ALL higher coefficients. -/
theorem planeTailSmall_all_coefficients {n : ℕ} (P : MvPolynomial (Fin 3) ℝ) (q : ℕ)
    (hP : P.totalDegree ≤ q) (x a b : Fin 3 → MvPolynomial (Fin n) ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (z : Fin n → ℝ) (hz : z ∈ planeTailSmall P q x a b ε)
    (m : Fin 2 →₀ ℕ) (hm : 3 ≤ m.degree) :
    |(affinePlaneRestriction P (fun k => eval z (x k))
      (fun k => eval z (a k)) (fun k => eval z (b k))).coeff m| ≤ ε := by
  let Q := affinePlaneRestriction P (fun k => eval z (x k))
    (fun k => eval z (a k)) (fun k => eval z (b k))
  have hQ : Q.totalDegree ≤ q := (affinePlaneRestriction_degree P _ _ _).trans hP
  change |Q.coeff m| ≤ ε
  by_cases hzero : Q.coeff m = 0
  · simpa only [hzero, abs_zero] using hε
  · have hs : m ∈ Q.support := mem_support_iff.mpr hzero
    have h0 : m 0 ≤ q := (le_degreeOf_of_mem_support 0 hs).trans
      ((degreeOf_le_totalDegree Q 0).trans hQ)
    have h1 : m 1 ≤ q := (le_degreeOf_of_mem_support 1 hs).trans
      ((degreeOf_le_totalDegree Q 1).trans hQ)
    have hdeg : 3 ≤ m 0 + m 1 := by
      simpa only [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hm
    have heq : planeExponent (m 0) (m 1) = m := by
      ext i
      fin_cases i <;> simp [planeExponent]
    have hh := hz ⟨m 0, by omega⟩ ⟨m 1, by omega⟩ hdeg
    simpa only [heq] using hh

/-- Plane-fit trajectory predicates have EXACT frozen Boolean polynomial
format. There is no quantifier over possible approximating coefficients;
the degree remains q and the number of tests depends only on q. -/
theorem planeTailSmall_format {n : ℕ} (P : MvPolynomial (Fin 3) ℝ) (q : ℕ)
    (hP : P.totalDegree ≤ q) (x a b : Fin 3 → MvPolynomial (Fin n) ℝ)
    (hx : ∀ i, (x i).totalDegree ≤ 1) (ha : ∀ i, (a i).totalDegree ≤ 1)
    (hb : ∀ i, (b i).totalDegree ≤ 1) (ε : ℝ) :
    gfmt n (2 * ((q : ℝ) + 1) ^ 2) q (planeTailSmall P q x a b ε) := by
  classical
  let v : Fin (q + 1) → ℝ := fun i => i
  have hv : Function.Injective v := by
    intro i j h
    apply Fin.ext
    change (i.val : ℝ) = (j.val : ℝ) at h
    exact_mod_cast h
  let I := Fin (q + 1) × Fin (q + 1) × Fin 2
  let e := Fintype.equivFin I
  let atom (s : I) : MvPolynomial (Fin n) ℝ :=
    if s.2.2 = 0 then C ε - planeCoefficientPolynomial P q v (planeExponent s.1.val s.2.1.val) x a b
    else C ε + planeCoefficientPolynomial P q v (planeExponent s.1.val s.2.1.val) x a b
  have hdeg (s : I) : (atom s).totalDegree ≤ q := by
    have hp := (planeCoefficientPolynomial_degree P q v
      (planeExponent s.1.val s.2.1.val) x a b hx ha hb).trans hP
    dsimp only [atom]
    split_ifs
    · exact (totalDegree_sub _ _).trans (max_le (by simp) hp)
    · exact (totalDegree_add _ _).trans (max_le (by simp) hp)
  refine ⟨Fintype.card I, ?_, (fun i => atom (e.symm i)),
    (fun i => hdeg _), (fun w => decide (∀ i j : Fin (q + 1), 3 ≤ i.val + j.val →
      w (e (i, j, 0)) = true ∧ w (e (i, j, 1)) = true)), ?_⟩
  · simp only [I, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]
    nlinarith
  · intro z
    simp only [planeTailSmall, mem_ofPred_eq, decide_eq_true_eq, e.symm_apply_apply]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    apply imp_congr_right
    intro hij
    simp only [atom, Fin.isValue, ite_eq_left,
      show (1 : Fin 2) ≠ 0 by decide, ite_false, map_sub, map_add, eval_C,
      eval_planeCoefficientPolynomial P q hP v hv, decide_eq_true_eq]
    rw [abs_le]
    constructor <;> intro h
    · exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · exact ⟨by linarith [h.2], by linarith [h.1]⟩

end

end Submission.Lib.K4PotentialPlaneMenus.PlaneCoefficientTests
